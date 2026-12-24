/* glibc_openssl_poc.c — Self-contained defensive verification harness for the
 * glibc 2.39+ free() speculative coalescing side channel and padded_secret.h mitigation.
 *
 * Strictly self-contained: touches ONLY memory buffers allocated within this process.
 * Compares unpadded allocations (BARE) against padded_secret.h (PADDED: >=32B head + >=8B
 * zero-slack tail filled with non-canonical 0x55 bytes) across:
 *   1. Raw malloc forward-coalescing timing (freeing block before a live 4096B buffer)
 *   2. Raw malloc backward-coalescing timing (freeing block after a live 24B secret)
 *   3. OpenSSL BIGNUM (BN_bin2bn) & EVP_PKEY (X25519) heap allocation comparison
 *   4. Self-allocated sentinel cache-line verification (line0 vs line1, BARE vs PADDED)
 *
 * Build (Linux x86-64 / AArch64):
 *   gcc -O2 -Wall -Wextra -Werror -I../c glibc_openssl_poc.c -lcrypto -lm -o glibc_openssl_poc
 *
 * Recommended runtime environment on native Linux hardware:
 *   GLIBC_TUNABLES=glibc.malloc.tcache_count=0 taskset -c 0 ./glibc_openssl_poc
 */
#define _GNU_SOURCE
#include "padded_secret.h"

#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#include <openssl/bn.h>
#include <openssl/evp.h>
#include <openssl/opensslv.h>

#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#include <malloc.h>
#endif

#define BLK_LEN    2048u
#define BLK_STEP   (BLK_LEN + 16u)
#define DECOY_CNT  8u
#define CACHE_DECOYS 16u
#define ROOM_BYTES (1u << 22)

static inline uint64_t read_ticks(void) {
#if defined(__aarch64__)
    uint64_t v;
    __asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(v) :: "memory");
    return v;
#elif defined(__x86_64__)
    unsigned aux = 0;
    uint32_t lo = 0, hi = 0;
    __asm__ volatile("lfence\n\trdtscp\n\tlfence"
                     : "=a"(lo), "=d"(hi), "=c"(aux)
                     :
                     : "memory");
    (void)aux;
    return ((uint64_t)hi << 32) | (uint64_t)lo;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
#endif
}

static inline void flush_cache_line(const void *p) {
#if defined(__aarch64__)
    __asm__ volatile("dc civac, %0\n\tdsb sy\n\tisb" :: "r"(p) : "memory");
#elif defined(__x86_64__)
    __asm__ volatile("clflush (%0)\n\tmfence" :: "r"(p) : "memory");
#else
    (void)p;
#endif
}

static inline uint64_t time_single_load(const volatile uint8_t *p) {
    uint64_t t0, t1;
    uint8_t v;
#if defined(__aarch64__)
    __asm__ volatile("dsb sy\n\tisb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t0) :: "memory");
    v = *p;
    __asm__ volatile("dsb sy\n\tisb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t1) : "r"(v) : "memory");
#elif defined(__x86_64__)
    unsigned aux = 0;
    uint32_t lo0 = 0, hi0 = 0, lo1 = 0, hi1 = 0;
    __asm__ volatile("lfence\n\trdtscp\n\tlfence"
                     : "=a"(lo0), "=d"(hi0), "=c"(aux) :: "memory");
    v = *p;
    __asm__ volatile("lfence\n\trdtscp\n\tlfence"
                     : "=a"(lo1), "=d"(hi1), "=c"(aux) : "r"(v) : "memory");
    (void)aux;
    t0 = ((uint64_t)hi0 << 32) | (uint64_t)lo0;
    t1 = ((uint64_t)hi1 << 32) | (uint64_t)lo1;
#else
    t0 = read_ticks();
    v = *p;
    t1 = read_ticks();
#endif
    (void)v;
    return t1 - t0;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ull;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static void *volatile sink_ptr;
static void *alloc_block(size_t n) {
    void *p = malloc(n);
    sink_ptr = p;
    return p;
}

/* Fill any small arena holes so subsequent allocations are contiguous. */
static void prime_arena(void) {
    void *big = alloc_block(1u << 20);
    free(big);
}

typedef struct {
    double mean[2];
    double m2[2];
    long   cnt[2];
    long   aligned_ok;
    long   aligned_miss;
} welch_stats_t;

static void welch_record(welch_stats_t *st, int cls, uint64_t dt, uint64_t cap) {
    if (dt >= cap) {
        return;
    }
    st->cnt[cls]++;
    double d = (double)dt - st->mean[cls];
    st->mean[cls] += d / (double)st->cnt[cls];
    st->m2[cls] += d * ((double)dt - st->mean[cls]);
}

static void welch_print(const char *label, const welch_stats_t *st) {
    double diff = st->mean[0] - st->mean[1];
    double tstat = 0.0;
    if (st->cnt[0] > 1 && st->cnt[1] > 1) {
        double var0 = st->m2[0] / (double)(st->cnt[0] - 1);
        double var1 = st->m2[1] / (double)(st->cnt[1] - 1);
        double se = sqrt(var0 / (double)st->cnt[0] + var1 / (double)st->cnt[1]);
        if (se > 0.0) {
            tstat = diff / se;
        }
    }
    printf("  %-34s | aligned=%6ld/%-6ld | n=(%5ld,%5ld) | mean=(%7.2f, %7.2f) | diff=%+7.3f | Welch t=%+6.2f\n",
           label, st->aligned_ok, st->aligned_ok + st->aligned_miss,
           st->cnt[0], st->cnt[1], st->mean[0], st->mean[1], diff, tstat);
}

/* --------------------------------------------------------------------------
 * 1. Forward-coalescing timing test: [before (2048B)] [live 4096B secret]
 * -------------------------------------------------------------------------- */
static void run_forward_timing(int use_padded, const char *label, int trials) {
    uint8_t *mapped = (uint8_t *)malloc(ROOM_BYTES);
    if (!mapped) {
        fprintf(stderr, "OOM allocating mapped room\n");
        return;
    }
    memset(mapped, 1, ROOM_BYTES);
    prime_arena();

    welch_stats_t st;
    memset(&st, 0, sizeof(st));
    int warmup = trials / 10;

    void *decoy_a[DECOY_CNT], *decoy_b[DECOY_CNT], *sep[DECOY_CNT];

    for (int t = 0; t < trials; t++) {
        int cls = (t & 1) ^ (int)(xorshift64() & 1u);

        for (size_t i = 0; i < DECOY_CNT; i++) {
            decoy_a[i] = alloc_block(BLK_LEN);
            decoy_b[i] = alloc_block(BLK_LEN);
            sep[i]     = alloc_block(BLK_LEN);
        }

        void *before = alloc_block(BLK_LEN);
        uint8_t *bare_buf = NULL;
        padded_secret_t ps;
        memset(&ps, 0, sizeof(ps));
        uint8_t *alloc_base = NULL;
        uint8_t *payload = NULL;

        if (use_padded) {
            if (padded_secret_alloc(&ps, 4096u) == 0) {
                alloc_base = ps.alloc_ptr;
                payload = ps.data;
            }
        } else {
            bare_buf = (uint8_t *)alloc_block(4096u);
            alloc_base = bare_buf;
            payload = bare_buf;
        }
        void *after_guard = alloc_block(BLK_LEN);

        if (!before || !alloc_base || (uintptr_t)alloc_base != (uintptr_t)before + BLK_STEP) {
            st.aligned_miss++;
            for (size_t i = 0; i < DECOY_CNT; i++) {
                free(decoy_a[i]); free(decoy_b[i]); free(sep[i]);
            }
            free(before);
            if (use_padded) padded_secret_free(&ps); else free(bare_buf);
            free(after_guard);
            continue;
        }
        st.aligned_ok++;

        uint64_t words[4];
        if (cls == 0) {
            for (int k = 0; k < 4; k++) {
                uintptr_t addr = ((uintptr_t)mapped + (xorshift64() % (ROOM_BYTES - 64u))) & ~(uintptr_t)15u;
                words[k] = (uint64_t)addr;
            }
        } else {
            memset(words, 0, sizeof(words));
        }
        memcpy(payload, words, sizeof(words));

        void *batch[DECOY_CNT + 1u];
        for (size_t i = 0; i < DECOY_CNT; i++) {
            batch[i] = decoy_a[i];
            free(decoy_b[i]);
        }
        batch[DECOY_CNT] = before;
        size_t pos = (size_t)(xorshift64() % (DECOY_CNT + 1u));
        void *tmp = batch[pos]; batch[pos] = batch[DECOY_CNT]; batch[DECOY_CNT] = tmp;

        uint64_t t0 = read_ticks();
        for (size_t i = 0; i <= DECOY_CNT; i++) {
            free(batch[i]);
        }
        uint64_t dt = read_ticks() - t0;

        if (use_padded) padded_secret_free(&ps); else free(bare_buf);
        free(after_guard);
        for (size_t i = 0; i < DECOY_CNT; i++) {
            free(sep[i]);
        }

        if (t >= warmup) {
            welch_record(&st, cls, dt, 100000ull);
        }
    }

    welch_print(label, &st);
    free(mapped);
}

/* --------------------------------------------------------------------------
 * 2. Backward-coalescing timing test: [live 24B secret] [after (2048B)]
 *    Tests whether next_chunk->mchunk_prev_size overlaps the final 8 bytes
 *    of a live 24-byte allocation (BARE) vs 0x55 tail guard (PADDED).
 * -------------------------------------------------------------------------- */
static void run_backward_timing(int use_padded, const char *label, int trials) {
    uint8_t *mapped = (uint8_t *)malloc(ROOM_BYTES);
    if (!mapped) {
        return;
    }
    memset(mapped, 1, ROOM_BYTES);
    prime_arena();

    welch_stats_t st;
    memset(&st, 0, sizeof(st));
    int warmup = trials / 10;

    void *decoy_a[DECOY_CNT], *decoy_b[DECOY_CNT], *sep[DECOY_CNT];
    const size_t secret_len = 24u;
    const size_t expected_step = use_padded
        ? ((padded_secret_alloc_len(secret_len) + 23u) & ~(size_t)15u)
        : 32u; /* glibc chunk size for malloc(24) is 32 bytes */

    for (int t = 0; t < trials; t++) {
        int cls = (t & 1) ^ (int)(xorshift64() & 1u);

        for (size_t i = 0; i < DECOY_CNT; i++) {
            /* Free decoy_a first so freeing decoy_b coalesces backward into decoy_a */
            decoy_a[i] = alloc_block(BLK_LEN);
            decoy_b[i] = alloc_block(BLK_LEN);
            sep[i]     = alloc_block(BLK_LEN);
        }

        void *before_guard = alloc_block(BLK_LEN);
        uint8_t *bare_buf = NULL;
        padded_secret_t ps;
        memset(&ps, 0, sizeof(ps));
        uint8_t *alloc_base = NULL;
        uint8_t *payload = NULL;

        if (use_padded) {
            if (padded_secret_alloc(&ps, secret_len) == 0) {
                alloc_base = ps.alloc_ptr;
                payload = ps.data;
            }
        } else {
            bare_buf = (uint8_t *)alloc_block(secret_len);
            alloc_base = bare_buf;
            payload = bare_buf;
        }
        void *after = alloc_block(BLK_LEN);

        if (!alloc_base || !after || (uintptr_t)after != (uintptr_t)alloc_base + expected_step) {
            st.aligned_miss++;
            for (size_t i = 0; i < DECOY_CNT; i++) {
                free(decoy_a[i]); free(decoy_b[i]); free(sep[i]);
            }
            free(before_guard);
            if (use_padded) padded_secret_free(&ps); else free(bare_buf);
            free(after);
            continue;
        }
        st.aligned_ok++;

        /* Write final 8 bytes of the 24-byte secret:
         * Class 0 encodes an offset from (after - 16) to a valid mapped address.
         * Class 1 writes zero. */
        memset(payload, 0x11, secret_len);
        uint64_t last_word = 0;
        if (cls == 0) {
            uintptr_t target = ((uintptr_t)mapped + (xorshift64() % (ROOM_BYTES - 64u))) & ~(uintptr_t)15u;
            last_word = ((uint64_t)(uintptr_t)after - 16ull) - (uint64_t)target;
        }
        memcpy(payload + secret_len - 8u, &last_word, sizeof(last_word));

        void *batch[DECOY_CNT + 1u];
        for (size_t i = 0; i < DECOY_CNT; i++) {
            free(decoy_a[i]); /* Preceding neighbor is free -> decoy_b coalesces backward */
            batch[i] = decoy_b[i];
        }
        batch[DECOY_CNT] = after;
        size_t pos = (size_t)(xorshift64() % (DECOY_CNT + 1u));
        void *tmp = batch[pos]; batch[pos] = batch[DECOY_CNT]; batch[DECOY_CNT] = tmp;

        uint64_t t0 = read_ticks();
        for (size_t i = 0; i <= DECOY_CNT; i++) {
            free(batch[i]);
        }
        uint64_t dt = read_ticks() - t0;

        if (use_padded) padded_secret_free(&ps); else free(bare_buf);
        free(before_guard);
        for (size_t i = 0; i < DECOY_CNT; i++) {
            free(sep[i]);
        }

        if (t >= warmup) {
            welch_record(&st, cls, dt, 100000ull);
        }
    }

    welch_print(label, &st);
    free(mapped);
}

/* --------------------------------------------------------------------------
 * 3. OpenSSL BIGNUM & EVP_PKEY Heap Adjacency + Mitigation Verification
 *    Allocates a real OpenSSL BIGNUM (BN_bin2bn) whose limb buffer sits in
 *    glibc malloc, plus an EVP_PKEY (X25519) key round-tripped through
 *    padded_secret_t, comparing timing of freeing `before` next to a bare
 *    OpenSSL BIGNUM vs a padded_secret_t holding the same big-integer bytes.
 * -------------------------------------------------------------------------- */
static void run_openssl_test(int trials) {
    printf("\n[3] OpenSSL (%s) BIGNUM & EVP_PKEY Mitigation Test\n", OpenSSL_version(OPENSSL_VERSION));

    /* Part A: Verify EVP_PKEY (X25519) key material lifecycle inside padded_secret_t */
    padded_secret_t x25519_sk;
    if (padded_secret_alloc(&x25519_sk, 32u) != 0) {
        fprintf(stderr, "padded_secret_alloc failed\n");
        return;
    }
    for (size_t i = 0; i < 32u; i++) {
        x25519_sk.data[i] = (uint8_t)(0x30u + i);
    }
    EVP_PKEY *pkey = EVP_PKEY_new_raw_private_key(EVP_PKEY_X25519, NULL, x25519_sk.data, x25519_sk.len);
    if (!pkey) {
        fprintf(stderr, "EVP_PKEY_new_raw_private_key failed\n");
        padded_secret_free(&x25519_sk);
        return;
    }
    padded_secret_t exported_sk;
    if (padded_secret_alloc(&exported_sk, 32u) == 0) {
        size_t out_len = exported_sk.len;
        int ok = EVP_PKEY_get_raw_private_key(pkey, exported_sk.data, &out_len);
        int eq = (ok == 1 && out_len == 32u &&
                  padded_secret_ct_eq(x25519_sk.data, 32u, exported_sk.data, 32u) == 1);
        printf("  EVP_PKEY(X25519) padded_secret_t roundtrip: %s | guards_ok=(%d,%d) | alloc_len=%zu\n",
               eq ? "PASS" : "FAIL",
               padded_secret_verify_guards(&x25519_sk),
               padded_secret_verify_guards(&exported_sk),
               x25519_sk.alloc_len);
        padded_secret_free(&exported_sk);
    }
    EVP_PKEY_free(pkey);
    padded_secret_free(&x25519_sk);

    /* Part B: Live BIGNUM (BN_bin2bn, 4096-byte / 32768-bit test buffer) vs padded_secret_t.
     * OpenSSL's BN_bin2bn allocates the BIGNUM struct (24B) + limb array bn->d (4096B) via
     * CRYPTO_zalloc -> glibc malloc with HEAD=0. Placing a live BIGNUM right after `before`
     * tests whether freeing `before` exhibits timing sensitivity to the low limbs of `bn`. */
    uint8_t *mapped = (uint8_t *)malloc(ROOM_BYTES);
    uint8_t *bn_bytes = (uint8_t *)malloc(4096u);
    if (!mapped || !bn_bytes) {
        free(mapped);
        free(bn_bytes);
        return;
    }
    memset(mapped, 1, ROOM_BYTES);
    prime_arena();

    for (int mode = 0; mode < 2; mode++) {
        int use_padded = mode;
        const char *label = use_padded ? "OpenSSL BN bytes in PADDED" : "OpenSSL BIGNUM (BARE heap)";
        welch_stats_t st;
        memset(&st, 0, sizeof(st));
        int warmup = trials / 10;

        void *decoy_a[DECOY_CNT], *decoy_b[DECOY_CNT], *sep[DECOY_CNT];
        for (int t = 0; t < trials; t++) {
            int cls = (t & 1) ^ (int)(xorshift64() & 1u);

            /* Prepare big-endian bytes so low limbs (offset 0..32 of bn->d) carry Class 0/1 words */
            memset(bn_bytes, 0x01, 4096u);
            /* OpenSSL BN_bin2bn stores the LEAST-significant bytes at bn->d[0..3] (chunk offset 0..32) */
            for (int k = 0; k < 4; k++) {
                uint64_t w = 0;
                if (cls == 0) {
                    uintptr_t addr = ((uintptr_t)mapped + (xorshift64() % (ROOM_BYTES - 64u))) & ~(uintptr_t)15u;
                    w = (uint64_t)addr;
                }
                /* Place word in big-endian order at the tail of bn_bytes so BN_bin2bn writes it to bn->d[k] */
                size_t tail_pos = 4096u - (size_t)(k + 1) * 8u;
                for (int b = 0; b < 8; b++) {
                    bn_bytes[tail_pos + (size_t)b] = (uint8_t)((w >> (56 - 8 * b)) & 0xffu);
                }
            }

            for (size_t i = 0; i < DECOY_CNT; i++) {
                decoy_a[i] = alloc_block(BLK_LEN);
                decoy_b[i] = alloc_block(BLK_LEN);
                sep[i]     = alloc_block(BLK_LEN);
            }

            /* Pre-allocate a BIGNUM struct before `before` so BN_bin2bn(..., bn) only allocates bn->d
             * immediately after `before` in the contiguous glibc arena! */
            BIGNUM *bn = use_padded ? NULL : BN_new();
            void *before = alloc_block(BLK_LEN);
            padded_secret_t ps;
            memset(&ps, 0, sizeof(ps));

            int ok_alloc = 0;
            void *after_guard = NULL;
            if (use_padded) {
                if (padded_secret_from_bytes(&ps, bn_bytes, 4096u) == 0) {
                    after_guard = alloc_block(BLK_LEN);
                    ok_alloc = ((uintptr_t)ps.alloc_ptr == (uintptr_t)before + BLK_STEP);
                } else {
                    after_guard = alloc_block(BLK_LEN);
                }
            } else if (bn) {
                int bn_ok = (BN_bin2bn(bn_bytes, 4096, bn) != NULL);
                after_guard = alloc_block(BLK_LEN);
                /* OpenSSL BN_bin2bn(4096) allocates a 4096B limb buffer (glibc chunk stride 4112B).
                 * Checking after_guard == before + BLK_STEP + 4112 proves strict physical contiguity
                 * of [before][bn->d][after_guard] using only public OpenSSL 3.0 headers. */
                ok_alloc = bn_ok && after_guard &&
                           ((uintptr_t)after_guard == (uintptr_t)before + BLK_STEP + 4112u);
            } else {
                after_guard = alloc_block(BLK_LEN);
            }

            if (!before || !ok_alloc) {
                st.aligned_miss++;
                for (size_t i = 0; i < DECOY_CNT; i++) {
                    free(decoy_a[i]); free(decoy_b[i]); free(sep[i]);
                }
                free(before);
                if (use_padded) padded_secret_free(&ps); else BN_clear_free(bn);
                free(after_guard);
                continue;
            }
            st.aligned_ok++;

            void *batch[DECOY_CNT + 1u];
            for (size_t i = 0; i < DECOY_CNT; i++) {
                batch[i] = decoy_a[i];
                free(decoy_b[i]);
            }
            batch[DECOY_CNT] = before;
            size_t pos = (size_t)(xorshift64() % (DECOY_CNT + 1u));
            void *tmp = batch[pos]; batch[pos] = batch[DECOY_CNT]; batch[DECOY_CNT] = tmp;

            uint64_t t0 = read_ticks();
            for (size_t i = 0; i <= DECOY_CNT; i++) {
                free(batch[i]);
            }
            uint64_t dt = read_ticks() - t0;

            if (use_padded) padded_secret_free(&ps); else BN_clear_free(bn);
            free(after_guard);
            for (size_t i = 0; i < DECOY_CNT; i++) {
                free(sep[i]);
            }

            if (t >= warmup) {
                welch_record(&st, cls, dt, 100000ull);
            }
        }
        welch_print(label, &st);
    }

    free(bn_bytes);
    free(mapped);
}

/* --------------------------------------------------------------------------
 * 4. Self-Allocated Sentinel Cache-Hit Verification (BARE vs PADDED)
 *    Allocates two private anonymous mmap lines (line0, line1) belonging only
 *    to this process, calibrates L1 hit vs DRAM miss threshold, and checks
 *    whether speculative coalescing brings line0 into cache for BARE vs PADDED.
 * -------------------------------------------------------------------------- */
static void run_cache_probe(int use_padded, const char *label,
                            uint8_t *line0, uint8_t *line1,
                            int trials, uint64_t thresh) {
    prime_arena();
    void *decoy_a[CACHE_DECOYS], *decoy_b[CACHE_DECOYS], *sep[CACHE_DECOYS];
    uint64_t sum0 = 0, sum1 = 0;
    long hits0 = 0, hits1 = 0, ok = 0, valid_samples = 0;

    for (int t = 0; t < trials; t++) {
        for (size_t i = 0; i < CACHE_DECOYS; i++) {
            decoy_a[i] = alloc_block(BLK_LEN);
            decoy_b[i] = alloc_block(BLK_LEN);
            sep[i]     = alloc_block(BLK_LEN);
        }
        void *before = alloc_block(BLK_LEN);
        uint8_t *bare_buf = NULL;
        padded_secret_t ps;
        memset(&ps, 0, sizeof(ps));
        uint8_t *alloc_base = NULL;
        uint8_t *payload = NULL;

        if (use_padded) {
            if (padded_secret_alloc(&ps, 4096u) == 0) {
                alloc_base = ps.alloc_ptr;
                payload = ps.data;
            }
        } else {
            bare_buf = (uint8_t *)alloc_block(4096u);
            alloc_base = bare_buf;
            payload = bare_buf;
        }
        void *after = alloc_block(BLK_LEN);

        if (!before || !alloc_base || (uintptr_t)alloc_base != (uintptr_t)before + BLK_STEP) {
            for (size_t i = 0; i < CACHE_DECOYS; i++) {
                free(decoy_a[i]); free(decoy_b[i]); free(sep[i]);
            }
            free(before);
            if (use_padded) padded_secret_free(&ps); else free(bare_buf);
            free(after);
            continue;
        }
        ok++;

        /* Place sentinel line0 offsets matching glibc unlink_chunk field offsets
         * (fd+24, bk+16, fd_nextsize+40, bk_nextsize+32) inside payload[0..32).
         * With PADDED, payload starts at alloc_base+32 so alloc_base[0..32) holds 0x55. */
        uint64_t w[4];
        w[0] = (uint64_t)(uintptr_t)(line0 - 24);
        w[1] = (uint64_t)(uintptr_t)(line0 - 16);
        w[2] = (uint64_t)(uintptr_t)(line0 - 40);
        w[3] = (uint64_t)(uintptr_t)(line0 - 32);
        memcpy(payload, w, sizeof(w));

        for (size_t i = 0; i < CACHE_DECOYS; i++) {
            free(decoy_b[i]);
        }

        flush_cache_line(line0);
        flush_cache_line(line1);

        for (size_t i = 0; i < CACHE_DECOYS; i++) {
            free(decoy_a[i]);
        }
        free(before);

        uint64_t d0, d1;
        if (t & 1) {
            d0 = time_single_load(line0);
            d1 = time_single_load(line1);
        } else {
            d1 = time_single_load(line1);
            d0 = time_single_load(line0);
        }
        if (d0 < 2000ull && d1 < 2000ull) {
            sum0 += d0;
            sum1 += d1;
            valid_samples++;
            if (d0 <= thresh) hits0++;
            if (d1 <= thresh) hits1++;
        }

        if (use_padded) padded_secret_free(&ps); else free(bare_buf);
        free(after);
        for (size_t i = 0; i < CACHE_DECOYS; i++) {
            free(sep[i]);
        }
    }

    double avg0 = valid_samples > 0 ? (double)sum0 / (double)valid_samples : 0.0;
    double avg1 = valid_samples > 0 ? (double)sum1 / (double)valid_samples : 0.0;
    printf("  %-34s | ok=%6ld | line0(sentinel) hits=%5ld (avg %6.2f) | line1(decoy) hits=%5ld (avg %6.2f)\n",
           label, ok, hits0, avg0, hits1, avg1);
}

static void run_cache_suite(int trials) {
    printf("\n[4] Self-Allocated Sentinel Cache-Hit Verification (BARE vs PADDED)\n");
    uint8_t *buf = (uint8_t *)mmap(NULL, 1u << 20, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) {
        fprintf(stderr, "mmap failed: %s\n", strerror(errno));
        return;
    }
    memset(buf, 7, 1u << 20);
    uint8_t *line0 = buf + 0x10000u + 64u;
    uint8_t *line1 = buf + 0x50000u + 64u;

    uint64_t hit_sum = 0, miss_sum = 0;
    const int cal_n = 1000;
    for (int i = 0; i < cal_n; i++) {
        (void)*(volatile uint8_t *)line0;
        hit_sum += time_single_load(line0);
        flush_cache_line(line0);
        miss_sum += time_single_load(line0);
    }
    double hit_avg = (double)hit_sum / (double)cal_n;
    double miss_avg = (double)miss_sum / (double)cal_n;
    uint64_t thresh = (hit_sum + miss_sum) / (uint64_t)(2 * cal_n);
    printf("  Calibration: L1 hit avg = %.2f ticks | flushed miss avg = %.2f ticks | threshold <= %llu ticks\n",
           hit_avg, miss_avg, (unsigned long long)thresh);

    run_cache_probe(0, "BARE   (malloc 4096B, head=0)",  line0, line1, trials, thresh);
    run_cache_probe(1, "PADDED (padded_secret_alloc)",    line0, line1, trials, thresh);
    munmap(buf, 1u << 20);
}

static void print_environment(void) {
    printf("==================================================================================\n");
    printf("glibc free() Speculative Coalescing & padded_secret.h Mitigation Verification Kit\n");
    printf("==================================================================================\n");
#if defined(__x86_64__)
    printf("Architecture : x86_64 (timer: lfence+rdtscp, flush: clflush+mfence)\n");
#elif defined(__aarch64__)
    uint64_t freq = 0;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(freq));
    printf("Architecture : aarch64 (timer: cntvct_el0 @ %llu Hz, flush: dc civac)\n",
           (unsigned long long)freq);
    if (freq < 1000000000ull) {
        printf("WARNING      : cntfrq_el0 < 1 GHz (%.1f MHz); timing resolution is coarse.\n",
               (double)freq / 1e6);
    }
#else
    printf("Architecture : generic (clock_gettime CLOCK_MONOTONIC_RAW)\n");
#endif
#if defined(__GLIBC__)
    printf("glibc        : %s\n", gnu_get_libc_version());
#endif
    printf("OpenSSL      : %s\n", OpenSSL_version(OPENSSL_VERSION));
    const char *tunables = getenv("GLIBC_TUNABLES");
    printf("GLIBC_TUNABLES: %s\n", tunables ? tunables : "(unset; recommend glibc.malloc.tcache_count=0)");
}

int main(int argc, char **argv) {
    int timing_trials = 40000;
    int cache_trials = 10000;
    int do_timing = 1, do_openssl = 1, do_cache = 1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--smoke") == 0) {
            timing_trials = 2000;
            cache_trials = 500;
        } else if (strcmp(argv[i], "--timing-only") == 0) {
            do_timing = 1; do_openssl = 0; do_cache = 0;
        } else if (strcmp(argv[i], "--openssl-only") == 0) {
            do_timing = 0; do_openssl = 1; do_cache = 0;
        } else if (strcmp(argv[i], "--cache-only") == 0) {
            do_timing = 0; do_openssl = 0; do_cache = 1;
        } else if (strcmp(argv[i], "--trials") == 0 && i + 1 < argc) {
            timing_trials = atoi(argv[++i]);
            if (timing_trials < 100) timing_trials = 100;
            cache_trials = timing_trials / 4;
            if (cache_trials < 100) cache_trials = 100;
        } else {
            fprintf(stderr, "Usage: %s [--smoke] [--trials N] [--timing-only|--openssl-only|--cache-only]\n", argv[0]);
            return 2;
        }
    }

    print_environment();

    if (do_timing) {
        printf("\n[1] Forward-Coalescing Timing (free block BEFORE live 4096B buffer)\n");
        run_forward_timing(0, "BARE   (malloc 4096B, head=0)",  timing_trials);
        run_forward_timing(1, "PADDED (padded_secret_alloc)",    timing_trials);

        printf("\n[2] Backward-Coalescing Timing (free block AFTER live 24B secret)\n");
        run_backward_timing(0, "BARE   (malloc 24B, tail=0)",    timing_trials);
        run_backward_timing(1, "PADDED (padded_secret_alloc)",   timing_trials);
    }

    if (do_openssl) {
        run_openssl_test(timing_trials / 2);
    }

    if (do_cache) {
        run_cache_suite(cache_trials);
    }

    printf("\nDone.\n");
    return 0;
}

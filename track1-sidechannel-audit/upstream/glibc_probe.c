/* Standalone probe for glibc free() speculative coalescing leak into adjacent LIVE heap buffers
 * (reproducing the mechanism reported in anthropics/crypto-notes 000004/writeup/5-constant-time.md).
 *
 * Allocates: [before (2048B)] [live_secret (4096B)]
 * Trains the branch predictor by freeing 8 decoy blocks that DO coalesce with a free next-neighbour,
 * then times freeing the 8 decoys + `before` (shuffled) while `live_secret` is STILL LIVE.
 * Compares Class 0 (first 32B of live_secret hold mapped heap pointers, like addresses/sparse secrets)
 * vs Class 1 (first 32B hold unmapped / non-canonical / random bytes) — with HEAD=0 (bare) vs HEAD=32 (padded).
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define LEN 2048
#define STEP (LEN + 16)
#define OTHERS 8
#define ROOM (1u << 22)

static inline uint64_t ticks(void) {
#if defined(__aarch64__)
    uint64_t v;
    __asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(v) :: "memory");
    return v;
#elif defined(__x86_64__)
    unsigned aux;
    uint32_t lo, hi;
    __asm__ volatile("lfence\n\trdtscp\n\tlfence" : "=a"(lo), "=d"(hi), "=c"(aux) :: "memory");
    return ((uint64_t)hi << 32) | lo;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + ts.tv_nsec;
#endif
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ull;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

static void * volatile sink_ptr;
static void *get_blk(size_t n) {
    void *p = malloc(n);
    sink_ptr = p;
    return p;
}

static void run_experiment(size_t head_pad, const char *label, int trials) {
    uint8_t *mapped = malloc(ROOM);
    memset(mapped, 1, ROOM);

    /* Ensure contiguous arena space */
    void *guard = malloc(1 << 20);
    free(guard);

    double mean[2] = {0.0, 0.0}, m2[2] = {0.0, 0.0};
    long cnt[2] = {0, 0};
    long aligned_ok = 0, aligned_miss = 0;

    void *held_sep[OTHERS];
    void *decoy_a[OTHERS];
    void *decoy_b[OTHERS];

    for (int t = 0; t < trials; t++) {
        int cls = (t & 1) ^ (int)(xorshift64() & 1);

        /* Allocate 8 decoy (a, b) pairs separated by guard blocks so a merges with b */
        for (int i = 0; i < OTHERS; i++) {
            decoy_a[i] = get_blk(LEN);
            decoy_b[i] = get_blk(LEN);
            held_sep[i] = get_blk(LEN);
        }

        void *before = get_blk(LEN);
        uint8_t *secret = (uint8_t *)get_blk(head_pad + 4096);
        void *after_guard = get_blk(LEN);

        if ((uintptr_t)secret != (uintptr_t)before + STEP) {
            aligned_miss++;
            for (int i = 0; i < OTHERS; i++) {
                free(decoy_a[i]); free(decoy_b[i]); free(held_sep[i]);
            }
            free(before); free(secret); free(after_guard);
            continue;
        }
        aligned_ok++;

        /* Fill secret payload starting at head_pad */
        memset(secret, 0x55, head_pad + 64);
        uint64_t *w = (uint64_t *)(secret + head_pad);
        if (cls == 0) {
            /* Class 0: mapped addresses in the first 32 bytes (triggers speculative deref to valid RAM) */
            for (int k = 0; k < 4; k++) {
                uintptr_t addr = ((uintptr_t)mapped + (xorshift64() % (ROOM - 64))) & ~15ull;
                w[k] = (uint64_t)addr;
            }
        } else {
            /* Class 1: zeros (or non-canonical addresses 0x1234...) */
            for (int k = 0; k < 4; k++) {
                w[k] = 0;
            }
        }

        /* Free decoy_b[i] so freeing decoy_a[i] WILL coalesce with decoy_b[i] */
        void *batch[OTHERS + 1];
        for (int i = 0; i < OTHERS; i++) {
            batch[i] = decoy_a[i];
            free(decoy_b[i]);
        }
        batch[OTHERS] = before;
        /* Shuffle position of `before` so branch predictor is trained on coalescing */
        size_t pos = xorshift64() % (OTHERS + 1);
        void *tmp = batch[pos]; batch[pos] = batch[OTHERS]; batch[OTHERS] = tmp;

        uint64_t t0 = ticks();
        for (int i = 0; i <= OTHERS; i++) {
            free(batch[i]);
        }
        uint64_t dt = ticks() - t0;

        /* Clean up */
        free(secret);
        free(after_guard);
        for (int i = 0; i < OTHERS; i++) free(held_sep[i]);

        /* Discard extreme OS scheduling outliers (>10000 ticks) */
        if (t >= 2000 && dt < 5000) {
            cnt[cls]++;
            double d = (double)dt - mean[cls];
            mean[cls] += d / cnt[cls];
            m2[cls] += d * ((double)dt - mean[cls]);
        }
    }

    double var0 = m2[0] / (cnt[0] - 1);
    double var1 = m2[1] / (cnt[1] - 1);
    double se = sqrt(var0 / cnt[0] + var1 / cnt[1]);
    double diff = mean[0] - mean[1];
    double tstat = se > 0 ? diff / se : 0.0;

    printf("[%s] head_pad=%zu | aligned=%ld/%ld | n=(%ld,%ld) | mean=(%.3f, %.3f) ticks | diff=%+.4f | Welch t=%+.2f\n",
           label, head_pad, aligned_ok, aligned_ok + aligned_miss, cnt[0], cnt[1],
           mean[0], mean[1], diff, tstat);
    free(mapped);
}

int main(void) {
    printf("Testing glibc free() speculative coalescing into adjacent LIVE heap block...\n");
    run_experiment(0,  "BARE   (mapped vs zero)", 60000);
    run_experiment(32, "PADDED (mapped vs zero)", 60000);
    run_experiment(0,  "BARE   repeat          ", 60000);
    run_experiment(32, "PADDED repeat          ", 60000);
    return 0;
}

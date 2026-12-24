#include "padded_secret.h"

#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif

typedef struct {
    uint8_t sk[32];
    uint8_t pk[32];
    uint64_t counter;
} test_keypair_t;

#if defined(__cplusplus)
typedef struct {
    alignas(64) uint8_t key[32];
    uint64_t tag;
} overaligned_secret_t;
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
typedef struct {
    _Alignas(64) uint8_t key[32];
    uint64_t tag;
} overaligned_secret_t;
#else
typedef struct {
    uint8_t key[32] __attribute__((aligned(64)));
    uint64_t tag;
} overaligned_secret_t;
#endif

static void test_layout_and_guards(void) {
    const size_t sizes[] = {0, 1, 7, 8, 15, 16, 24, 31, 32, 33, 40, 64, 127, 4096};
    const size_t n = sizeof(sizes) / sizeof(sizes[0]);

    for (size_t idx = 0; idx < n; idx++) {
        size_t len = sizes[idx];
        padded_secret_t s;
        assert(padded_secret_alloc(&s, len) == 0);
        assert(s.len == len);
        assert((size_t)(s.data - s.alloc_ptr) >= PADDED_SECRET_HEAD_GUARD);
        assert(s.alloc_len - ((size_t)(s.data - s.alloc_ptr) + s.len) >= PADDED_SECRET_TAIL_GUARD);
        assert((s.alloc_len % 16u) == 8u);
#if defined(__GLIBC__)
        /* On 64-bit glibc, usable chunk size must equal alloc_len with zero slack so
         * the final 8 bytes of our tail guard sit directly in next_chunk->prev_size. */
        assert(malloc_usable_size(s.alloc_ptr) == s.alloc_len);
#endif
        assert(padded_secret_verify_guards(&s) == 1);

        /* Confirm payload was zero-initialized */
        for (size_t i = 0; i < len; i++) {
            assert(s.data[i] == 0u);
        }
        /* Write secret pattern */
        for (size_t i = 0; i < len; i++) {
            s.data[i] = (uint8_t)((i * 37u + 1u) & 0xffu);
        }
        assert(padded_secret_verify_guards(&s) == 1);

        /* Verify head words and final qword are non-canonical 0x5555555555555555 */
        for (size_t off = 0; off < PADDED_SECRET_HEAD_GUARD; off += 8u) {
            uint64_t w = 0;
            memcpy(&w, s.alloc_ptr + off, sizeof(w));
            assert(w == PADDED_SECRET_POISON_WORD);
            uint64_t top17 = w >> 47;
            assert(top17 != 0u && top17 != 0x1ffffu);
        }
        uint64_t last_w = 0;
        memcpy(&last_w, s.alloc_ptr + s.alloc_len - 8u, sizeof(last_w));
        assert(last_w == PADDED_SECRET_POISON_WORD);

        /* Verify volatile zeroization zeroes payload while preserving guards */
        padded_secret_volatile_zero(s.data, s.len);
        for (size_t i = 0; i < len; i++) {
            assert(s.data[i] == 0u);
        }
        assert(padded_secret_verify_guards(&s) == 1);

        padded_secret_free(&s);
        assert(s.alloc_ptr == NULL && s.data == NULL && s.len == 0u && s.alloc_len == 0u);
    }
}

static void test_ct_eq_and_from_bytes(void) {
    const uint8_t key1[32] = {
        0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80,
        0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x01,
        0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09,
        0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x11, 0x22
    };
    uint8_t key2[32];
    memcpy(key2, key1, sizeof(key1));
    key2[31] ^= 0x01u;

    padded_secret_t a, b;
    assert(padded_secret_from_bytes(&a, key1, sizeof(key1)) == 0);
    assert(padded_secret_from_bytes(&b, key1, sizeof(key1)) == 0);
    assert(padded_secret_ct_eq(a.data, a.len, b.data, b.len) == 1);
    assert(padded_secret_ct_eq(a.data, a.len, key2, sizeof(key2)) == 0);
    assert(padded_secret_ct_eq(a.data, a.len, key1, 16u) == 0);
    assert(padded_secret_ct_eq(NULL, 0u, NULL, 0u) == 1);

    /* Guard corruption detection */
    a.alloc_ptr[0] ^= 0x01u;
    assert(padded_secret_verify_guards(&a) == 0);
    a.alloc_ptr[0] ^= 0x01u;
    assert(padded_secret_verify_guards(&a) == 1);

    a.alloc_ptr[a.alloc_len - 1u] ^= 0x01u;
    assert(padded_secret_verify_guards(&a) == 0);
    a.alloc_ptr[a.alloc_len - 1u] ^= 0x01u;
    assert(padded_secret_verify_guards(&a) == 1);

    padded_secret_free(&a);
    padded_secret_free(&b);
}

static void test_typed_box_macro_and_overflow(void) {
    padded_secret_t box;
    assert(PADDED_SECRET_BOX_ALLOC(&box, test_keypair_t) == 0);
    test_keypair_t *kp = PADDED_SECRET_BOX_PTR(&box, test_keypair_t);
    memset(kp->sk, 0xaa, sizeof(kp->sk));
    memset(kp->pk, 0xbb, sizeof(kp->pk));
    kp->counter = 42u;
    assert(padded_secret_verify_guards(&box) == 1);
    padded_secret_free(&box);

    /* Over-aligned struct (64-byte alignment) — must satisfy alignof without UBSan error */
    padded_secret_t aligned_boxes[64];
    for (int i = 0; i < 64; i++) {
        assert(PADDED_SECRET_BOX_ALLOC(&aligned_boxes[i], overaligned_secret_t) == 0);
        overaligned_secret_t *os = PADDED_SECRET_BOX_PTR(&aligned_boxes[i], overaligned_secret_t);
        assert(((uintptr_t)os % PADDED_SECRET_ALIGNOF(overaligned_secret_t)) == 0u);
        memset(os->key, (int)(0x30 + (i & 0x0f)), sizeof(os->key));
        os->tag = (uint64_t)i + 1u;
        assert(padded_secret_verify_guards(&aligned_boxes[i]) == 1);
    }
    for (int i = 0; i < 64; i++) {
        padded_secret_free(&aligned_boxes[i]);
    }

    /* padded_secret_from_bytes(NULL, len > 0) must zero *out before returning -1 */
    padded_secret_t dirty;
    memset(&dirty, 0xaa, sizeof(dirty));
    assert(padded_secret_from_bytes(&dirty, NULL, 32u) == -1);
    assert(dirty.alloc_ptr == NULL && dirty.data == NULL && dirty.len == 0u && dirty.alloc_len == 0u);

    /* Overflow check in alloc_len and verify_guards wrap-around */
    assert(padded_secret_alloc_len(SIZE_MAX) == 0u);
    assert(padded_secret_alloc_len(SIZE_MAX - 10u) == 0u);
    padded_secret_t fail;
    assert(padded_secret_alloc(&fail, SIZE_MAX) == -1);

    padded_secret_t forged;
    assert(padded_secret_alloc(&forged, 32u) == 0);
    padded_secret_t bad = forged;
    bad.len = SIZE_MAX - 16u;
    assert(padded_secret_verify_guards(&bad) == 0);
    padded_secret_free(&forged);
}

static void test_mixed_allocations_and_large_mmap(void) {
    /* Direct compile-time-constant 1 MiB call (exercises GCC -O2 -fsanitize=undefined
     * object-size tracking when glibc malloc_usable_size() > req_total on mmap chunks). */
    {
        padded_secret_t big;
        assert(padded_secret_alloc(&big, 1048576u) == 0);
        assert(padded_secret_verify_guards(&big) == 1);
#if defined(__GLIBC__) && !defined(__SANITIZE_ADDRESS__)
        assert(malloc_usable_size(big.alloc_ptr) == big.alloc_len);
#endif
        padded_secret_free(&big);
    }

    /* Verify large allocations (>= 128 KiB, glibc mmap path) and mixed frees preserve guards
     * and poison the entire glibc usable tail with zero unpoisoned slack. */
    const size_t large_sizes[] = {16384u, 131072u, 262144u, 1048576u};
    for (size_t i = 0; i < sizeof(large_sizes) / sizeof(large_sizes[0]); i++) {
        padded_secret_t s;
        assert(padded_secret_alloc(&s, large_sizes[i]) == 0);
        assert(padded_secret_verify_guards(&s) == 1);
#if defined(__GLIBC__) && !defined(__SANITIZE_ADDRESS__)
        assert(malloc_usable_size(s.alloc_ptr) == s.alloc_len);
#endif
        padded_secret_free(&s);
    }

    padded_secret_t pool[256];
    memset(pool, 0, sizeof(pool));
    for (int i = 0; i < 2048; i++) {
        size_t slot = (size_t)((i * 37) % 256);
        if (i >= 256) {
            assert(padded_secret_verify_guards(&pool[slot]) == 1);
            padded_secret_free(&pool[slot]);
        }
        size_t req = (size_t)((i * 13) % 4097);
        assert(padded_secret_alloc(&pool[slot], req) == 0);
#if defined(__GLIBC__) && !defined(__SANITIZE_ADDRESS__)
        assert(malloc_usable_size(pool[slot].alloc_ptr) == pool[slot].alloc_len);
#endif
        if (req > 0u) {
            pool[slot].data[0] = (uint8_t)(i & 0xff);
            pool[slot].data[req - 1u] = (uint8_t)((i * 7) & 0xff);
        }
        assert(padded_secret_verify_guards(&pool[slot]) == 1);
    }
    for (int i = 0; i < 256; i++) {
        assert(padded_secret_verify_guards(&pool[i]) == 1);
        padded_secret_free(&pool[i]);
    }
}

int main(void) {
    test_layout_and_guards();
    test_ct_eq_and_from_bytes();
    test_typed_box_macro_and_overflow();
    test_mixed_allocations_and_large_mmap();
    printf("test_padded_secret: ALL TESTS PASSED\n");
    return 0;
}

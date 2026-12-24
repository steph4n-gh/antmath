/* Valgrind / ctgrind constant-time taint verification for padded_secret.h.
 *
 * Compiled with -O2, -O3, and -DNDEBUG -O3 on Linux x86-64 and run under:
 *   valgrind --tool=memcheck --track-origins=yes --expensive-definedness-checks=yes --error-exitcode=42
 *
 * Modes:
 *   (no args)          Run full padded_secret.h taint-tracking verification (expect exit 0)
 *   --positive-control Run intentional secret-dependent branch control (expect exit 42)
 */
#include "padded_secret.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>
#include <valgrind/valgrind.h>

/* Side-effect-safe assertion macro that remains active even under -DNDEBUG. */
#define CHECK(cond)                                                                           \
    do {                                                                                      \
        if (!(cond)) {                                                                        \
            fprintf(stderr, "CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__, #cond);        \
            exit(1);                                                                          \
        }                                                                                     \
    } while (0)

static volatile int g_sink = 0;

__attribute__((noinline))
static int positive_control_leak(const uint8_t *secret) {
    if (secret[0] == 0x55u) {
        g_sink += 1;
        return 1;
    }
    g_sink += 2;
    return 0;
}

__attribute__((noinline))
static int call_ct_eq(const void *a, size_t a_len, const void *b, size_t b_len) {
    return padded_secret_ct_eq(a, a_len, b, b_len);
}

/* Confirm Valgrind AND Memcheck V-bit tracking are genuinely active (rejects --tool=none). */
static void require_memcheck_active(void) {
    if (!RUNNING_ON_VALGRIND) {
        fprintf(stderr, "ERROR: must run under Valgrind memcheck (RUNNING_ON_VALGRIND == 0)\n");
        exit(2);
    }
    uint8_t probe = 0x5au;
    uint8_t vbits = 0x00u;
    VALGRIND_MAKE_MEM_UNDEFINED(&probe, 1u);
    unsigned rc = VALGRIND_GET_VBITS(&probe, &vbits, 1u);
    VALGRIND_MAKE_MEM_DEFINED(&probe, 1u);
    if (rc != 1u || vbits != 0xffu) {
        fprintf(stderr,
                "ERROR: Valgrind Memcheck V-bits inactive (rc=%u, vbits=0x%02x); "
                "run under --tool=memcheck, not --tool=none\n",
                rc, (unsigned)vbits);
        exit(2);
    }
}

static void run_taint_tests(void) {
    /* 1. Various sizes covering smallbin/tcache, largebin, and >=128 KiB mmap paths. */
    const size_t sizes[] = {1u, 7u, 16u, 32u, 64u, 257u, 4096u, 131072u};
    const size_t n_sizes = sizeof(sizes) / sizeof(sizes[0]);

    for (size_t s_idx = 0; s_idx < n_sizes; s_idx++) {
        size_t len = sizes[s_idx];
        uint8_t *src = (uint8_t *)malloc(len);
        uint8_t *src_copy = (uint8_t *)malloc(len);
        uint8_t *src_diff_first = (uint8_t *)malloc(len);
        uint8_t *src_diff_last = (uint8_t *)malloc(len);
        CHECK(src && src_copy && src_diff_first && src_diff_last);

        for (size_t i = 0; i < len; i++) {
            uint8_t v = (uint8_t)((i * 73u + s_idx * 19u + 0x55u) & 0xffu);
            src[i] = v;
            src_copy[i] = v;
            src_diff_first[i] = v;
            src_diff_last[i] = v;
        }
        src_diff_first[0] ^= 0x01u;
        src_diff_last[len - 1u] ^= 0x80u;

        /* Taint all secret source buffers as UNDEFINED. */
        VALGRIND_MAKE_MEM_UNDEFINED(src, len);
        VALGRIND_MAKE_MEM_UNDEFINED(src_copy, len);
        VALGRIND_MAKE_MEM_UNDEFINED(src_diff_first, len);
        VALGRIND_MAKE_MEM_UNDEFINED(src_diff_last, len);

        /* Allocate & copy tainted secrets into padded_secret_t. */
        padded_secret_t a, b, c_first, c_last;
        CHECK(padded_secret_from_bytes(&a, src, len) == 0);
        CHECK(padded_secret_from_bytes(&b, src_copy, len) == 0);
        CHECK(padded_secret_from_bytes(&c_first, src_diff_first, len) == 0);
        CHECK(padded_secret_from_bytes(&c_last, src_diff_last, len) == 0);

        /* Guards must stay DEFINED and intact even while payload is tainted. */
        CHECK(padded_secret_verify_guards(&a) == 1);
        CHECK(padded_secret_verify_guards(&b) == 1);
        CHECK(padded_secret_verify_guards(&c_first) == 1);
        CHECK(padded_secret_verify_guards(&c_last) == 1);

        /* Constant-time equality on tainted buffers (equal, diff-first, diff-last). */
        int eq_same = call_ct_eq(a.data, a.len, b.data, b.len);
        int eq_first = call_ct_eq(a.data, a.len, c_first.data, c_first.len);
        int eq_last = call_ct_eq(a.data, a.len, c_last.data, c_last.len);

        /* Declassify ONLY the scalar boolean verdict after ct_eq returns. */
        VALGRIND_MAKE_MEM_DEFINED(&eq_same, sizeof(eq_same));
        VALGRIND_MAKE_MEM_DEFINED(&eq_first, sizeof(eq_first));
        VALGRIND_MAKE_MEM_DEFINED(&eq_last, sizeof(eq_last));
        CHECK(eq_same == 1);
        CHECK(eq_first == 0);
        CHECK(eq_last == 0);

        /* Explicit volatile wipe on `a` must leave payload DEFINED and all-zero while guards hold. */
        padded_secret_volatile_zero(a.data, a.len);
        CHECK(VALGRIND_CHECK_MEM_IS_DEFINED(a.data, a.len) == 0);
        for (size_t i = 0; i < len; i++) {
            CHECK(a.data[i] == 0u);
        }
        CHECK(padded_secret_verify_guards(&a) == 1);

        /* Direct padded_secret_free on still-tainted b, c_first, c_last must wipe & free cleanly. */
        padded_secret_free(&a);
        padded_secret_free(&b);
        padded_secret_free(&c_first);
        padded_secret_free(&c_last);

        free(src);
        free(src_copy);
        free(src_diff_first);
        free(src_diff_last);
    }

    /* 2. Over-aligned (64-byte) allocation with tainted payload. */
    padded_secret_t aligned;
    CHECK(padded_secret_alloc_aligned(&aligned, 96u, 64u) == 0);
    CHECK(((uintptr_t)aligned.data % 64u) == 0u);
    memset(aligned.data, 0xa5, aligned.len);
    VALGRIND_MAKE_MEM_UNDEFINED(aligned.data, aligned.len);
    CHECK(padded_secret_verify_guards(&aligned) == 1);
    int eq_self = call_ct_eq(aligned.data, aligned.len, aligned.data, aligned.len);
    VALGRIND_MAKE_MEM_DEFINED(&eq_self, sizeof(eq_self));
    CHECK(eq_self == 1);
    padded_secret_free(&aligned);
}

int main(int argc, char **argv) {
    require_memcheck_active();

    if (argc > 1 && strcmp(argv[1], "--positive-control") == 0) {
        uint8_t secret[16];
        memset(secret, 0x55, sizeof(secret));
        VALGRIND_MAKE_MEM_UNDEFINED(secret, sizeof(secret));
        int r = positive_control_leak(secret);
        VALGRIND_MAKE_MEM_DEFINED(&r, sizeof(r));
        printf("positive-control finished (r=%d, sink=%d)\n", r, g_sink);
        return 0;
    }

    run_taint_tests();
    printf("test_padded_secret_valgrind: PASS (0 secret-dependent branches/addresses under Valgrind)\n");
    return 0;
}

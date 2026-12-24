/* padded_secret.h — Single-header C mitigation for the glibc 2.39+ free()
 * live-heap speculative coalescing side channel.
 *
 * Wraps heap-allocated secrets with:
 *   - >= 32-byte leading dead zone  (covers glibc fd, bk, fd_nextsize, bk_nextsize)
 *   - >=  8-byte trailing dead zone (covers glibc next_chunk->mchunk_prev_size)
 *   - Non-canonical 0x55 poison bytes (0x5555555555555555) in both dead zones
 *   - Under glibc (__GLIBC__), queries malloc_usable_size() and claims any excess usable
 *     chunk size via in-place realloc(raw, usable), poisoning the ENTIRE usable tail
 *     (eliminating slack from unsorted/smallbin splits and >=128 KiB mmap page rounding
 *     while remaining clean under GCC _FORTIFY_SOURCE=3 and -fsanitize=undefined)
 *   - Portable ISO C99/C11/C17/C2x/C++ aligned allocation API (padded_secret_alloc_aligned)
 *     for over-aligned structs (>16 B) using only standard malloc()/realloc()/free()
 *   - Volatile zeroization on free (keeping 0x55 guards intact through free())
 *   - Constant-time byte comparison
 *
 * License: MIT OR Apache-2.0
 */
#ifndef PADDED_SECRET_H
#define PADDED_SECRET_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define PADDED_SECRET_HEAD_GUARD  ((size_t)32u)
#define PADDED_SECRET_TAIL_GUARD  ((size_t)8u)
#define PADDED_SECRET_POISON_BYTE ((uint8_t)0x55u)
#define PADDED_SECRET_POISON_WORD ((uint64_t)0x5555555555555555ull)

typedef struct padded_secret {
    uint8_t *alloc_ptr; /* Base heap allocation returned by malloc()/realloc() */
    size_t   alloc_len; /* Total owned/poisoned usable size (>= head_guard + len + 8) */
    uint8_t *data;      /* Secret payload pointer (aligned to eff_align, >= alloc_ptr + 32) */
    size_t   len;       /* Secret payload length in bytes */
} padded_secret_t;

/* Compute requested allocation length rounded up to 64-bit glibc's 16k + 8 boundary.
 * Returns 0 on integer overflow. */
static inline size_t padded_secret_alloc_len(size_t data_len) {
    const size_t overhead = PADDED_SECRET_HEAD_GUARD + PADDED_SECRET_TAIL_GUARD;
    if (data_len > SIZE_MAX - overhead - 23u) {
        return 0u;
    }
    size_t min_total = overhead + data_len;
    size_t rounded = ((min_total + 7u) & ~(size_t)15u) + 8u;
    return rounded;
}

/* Volatile zeroization that optimizing compilers cannot elide. */
static inline void padded_secret_volatile_zero(void *ptr, size_t len) {
    volatile uint8_t *p = (volatile uint8_t *)ptr;
    for (size_t i = 0; i < len; i++) {
        p[i] = 0u;
    }
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : : "r"(ptr) : "memory");
#endif
}

/* Allocate a zero-initialized secret buffer of `len` bytes with payload aligned to
 * `align` (power of two; clamped to at least 16), surrounded by non-canonical 0x55
 * head (>= 32 B) and tail (>= 8 B) guard zones.
 * Uses only portable ISO C malloc()/realloc()/free() (compiles cleanly under strict
 * -std=c99, -std=c11, -std=c17, -std=c2x, and C++11+).
 * On glibc, claims excess malloc_usable_size(raw) via in-place realloc(raw, usable)
 * so zero unpoisoned slack remains and GCC -fsanitize=undefined / _FORTIFY_SOURCE=3
 * observe the exact claimed object size.
 * Returns 0 on success, -1 on error (always leaving *out zeroed). */
static inline int padded_secret_alloc_aligned(padded_secret_t *out, size_t len, size_t align) {
    if (!out) {
        return -1;
    }
    memset(out, 0, sizeof(*out));
    if (align == 0u || (align & (align - 1u)) != 0u) {
        return -1;
    }
    size_t eff_align = align < 16u ? 16u : align;
    /* For eff_align <= 16, standard 64-bit malloc() is already 16-byte aligned and a
     * 32-byte head guard keeps `data` 16-byte aligned with zero extra padding.
     * For over-aligned structs (> 16 B), reserve `eff_align - 1` extra bytes so we can
     * align `data` inside the single malloc() block without POSIX posix_memalign(). */
    size_t align_pad = eff_align > 16u ? (eff_align - 1u) : 0u;
    if (align_pad > SIZE_MAX - PADDED_SECRET_HEAD_GUARD - PADDED_SECRET_TAIL_GUARD - 23u) {
        return -1;
    }
    size_t overhead = PADDED_SECRET_HEAD_GUARD + align_pad + PADDED_SECRET_TAIL_GUARD;
    if (len > SIZE_MAX - overhead - 23u) {
        return -1;
    }
    size_t min_total = overhead + len;
    size_t req_total = ((min_total + 7u) & ~(size_t)15u) + 8u;

    uint8_t *raw = (uint8_t *)malloc(req_total);
    if (!raw) {
        return -1;
    }

    size_t total = req_total;
#if defined(__GLIBC__) && !defined(__SANITIZE_ADDRESS__)
    size_t usable = malloc_usable_size(raw);
    if (usable > total) {
        /* Claim the full glibc chunk usable size via realloc(raw, usable). Because
         * request2size(usable) == chunksize(raw) on glibc, this stays in place and
         * updates the C object size seen by GCC -fsanitize=undefined & _FORTIFY_SOURCE=3. */
        uint8_t *claimed = (uint8_t *)realloc(raw, usable);
        if (!claimed) {
            free(raw);
            return -1;
        }
        raw = claimed;
        total = usable;
    }
#endif

    uintptr_t base = (uintptr_t)raw;
    uintptr_t min_data = base + PADDED_SECRET_HEAD_GUARD;
    uintptr_t mask = (uintptr_t)(eff_align - 1u);
    uintptr_t aligned_data = (min_data + mask) & ~mask;
    size_t head_guard = (size_t)(aligned_data - base);
    if (head_guard > total || len > total - head_guard ||
        (total - head_guard - len) < PADDED_SECRET_TAIL_GUARD) {
        free(raw);
        return -1;
    }

    memset(raw, PADDED_SECRET_POISON_BYTE, head_guard);
    if (len > 0u) {
        memset(raw + head_guard, 0, len);
    }
    size_t tail_off = head_guard + len;
    volatile uint8_t *vtail = (volatile uint8_t *)(raw + tail_off);
    size_t tail_len = total - tail_off;
    for (size_t i = 0; i < tail_len; i++) {
        vtail[i] = PADDED_SECRET_POISON_BYTE;
    }
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : : "r"(raw) : "memory");
#endif

    out->alloc_ptr = raw;
    out->alloc_len = total;
    out->data      = raw + head_guard;
    out->len       = len;
    return 0;
}

/* Allocate a zero-initialized secret buffer of `len` bytes surrounded by
 * non-canonical 0x55 head (>=32B) and tail (>=8B) guard zones.
 * Returns 0 on success, -1 on error (always leaving *out zeroed). */
static inline int padded_secret_alloc(padded_secret_t *out, size_t len) {
    return padded_secret_alloc_aligned(out, len, 16u);
}

/* Allocate a padded secret buffer and copy `len` bytes from `src`.
 * Returns 0 on success, -1 on error (always leaving *out zeroed). */
static inline int padded_secret_from_bytes(padded_secret_t *out, const void *src, size_t len) {
    if (!out) {
        return -1;
    }
    memset(out, 0, sizeof(*out));
    if (len > 0u && !src) {
        return -1;
    }
    if (padded_secret_alloc(out, len) != 0) {
        return -1;
    }
    if (len > 0u) {
        memcpy(out->data, src, len);
    }
    return 0;
}

/* Constant-time byte slice equality. Returns 1 if equal, 0 otherwise. */
static inline int padded_secret_ct_eq(const void *a, size_t a_len,
                                      const void *b, size_t b_len) {
    if (a_len != b_len) {
        return 0;
    }
    if (a_len == 0u) {
        return 1;
    }
    if (!a || !b) {
        return 0;
    }
    const volatile uint8_t *pa = (const volatile uint8_t *)a;
    const volatile uint8_t *pb = (const volatile uint8_t *)b;
    uint8_t diff = 0u;
    for (size_t i = 0; i < a_len; i++) {
        diff |= (uint8_t)(pa[i] ^ pb[i]);
    }
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : "+r"(diff) : : "memory");
#endif
    return diff == 0u ? 1 : 0;
}

/* Verify that all head and tail guard bytes still equal 0x55.
 * Overflow-safe against corrupted lengths. Returns 1 if intact, 0 otherwise. */
static inline int padded_secret_verify_guards(const padded_secret_t *s) {
    if (!s || !s->alloc_ptr || !s->data) {
        return 0;
    }
    if (s->data < s->alloc_ptr) {
        return 0;
    }
    size_t head_len = (size_t)(s->data - s->alloc_ptr);
    if (head_len < PADDED_SECRET_HEAD_GUARD) {
        return 0;
    }
    if (head_len > s->alloc_len || s->len > s->alloc_len - head_len) {
        return 0;
    }
    size_t tail_off = head_len + s->len;
    size_t tail_len = s->alloc_len - tail_off;
    if (tail_len < PADDED_SECRET_TAIL_GUARD) {
        return 0;
    }
    const volatile uint8_t *raw = (const volatile uint8_t *)s->alloc_ptr;
    uint8_t diff = 0u;
    for (size_t i = 0; i < head_len; i++) {
        diff |= (uint8_t)(raw[i] ^ PADDED_SECRET_POISON_BYTE);
    }
    for (size_t i = 0; i < tail_len; i++) {
        diff |= (uint8_t)(raw[tail_off + i] ^ PADDED_SECRET_POISON_BYTE);
    }
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : "+r"(diff) : : "memory");
#endif
    return diff == 0u ? 1 : 0;
}

/* Volatile-zeroize secret payload (preserving 0x55 guards through free()),
 * release the underlying allocation, and clear the handle. */
static inline void padded_secret_free(padded_secret_t *s) {
    if (!s) {
        return;
    }
    if (s->alloc_ptr) {
        if (s->data && s->len > 0u) {
            padded_secret_volatile_zero(s->data, s->len);
        }
        free(s->alloc_ptr);
    }
    memset(s, 0, sizeof(*s));
}

/* Typed helper macros for struct-shaped secrets (preserving full alignment via _Alignof / alignof). */
#if defined(__cplusplus)
#define PADDED_SECRET_ALIGNOF(T) alignof(T)
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define PADDED_SECRET_ALIGNOF(T) _Alignof(T)
#else
#define PADDED_SECRET_ALIGNOF(T) __alignof__(T)
#endif

#define PADDED_SECRET_BOX_ALLOC(out_ptr, T) \
    padded_secret_alloc_aligned((out_ptr), sizeof(T), PADDED_SECRET_ALIGNOF(T))
#define PADDED_SECRET_BOX_PTR(s_ptr, T) ((T *)((s_ptr)->data))

#ifdef __cplusplus
}
#endif

#endif /* PADDED_SECRET_H */

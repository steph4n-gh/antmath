/* Direct Flush+Reload / Cache-Line probe for glibc free() speculative coalescing
 * into an adjacent LIVE heap block!
 *
 * Instead of trying to measure 1-8 cycle jitter in free() itself (hard on Apple Silicon's
 * 24 MHz cntvct_el0 timer), we flush two cache lines (LINE_NAMED, LINE_DECOY), place
 * LINE_NAMED's address into bytes [head_pad .. head_pad+32) of an adjacent LIVE malloc(4096),
 * train glibc free() to coalesce 8 decoy pairs, free `before`, and check whether LINE_NAMED
 * is now cached (DRAM miss vs L1/L2 hit) compared to LINE_DECOY!
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define LEN 2048
#define STEP (LEN + 16)
#define OTHERS 16

static inline void flush_line(void *p) {
#if defined(__aarch64__)
    __asm__ volatile("dc civac, %0\n\tdsb sy\n\tisb" :: "r"(p) : "memory");
#elif defined(__x86_64__)
    __asm__ volatile("clflush (%0)\n\tmfence" :: "r"(p) : "memory");
#endif
}

static inline uint64_t time_load(volatile uint8_t *p) {
    uint64_t t0, t1;
    uint8_t v;
#if defined(__aarch64__)
    __asm__ volatile("dsb sy\n\tisb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t0) :: "memory");
    v = *p;
    __asm__ volatile("dsb sy\n\tisb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t1) : "r"(v) : "memory");
#elif defined(__x86_64__)
    unsigned aux;
    uint32_t lo0, hi0, lo1, hi1;
    __asm__ volatile("lfence\n\trdtscp\n\tlfence" : "=a"(lo0), "=d"(hi0), "=c"(aux) :: "memory");
    v = *p;
    __asm__ volatile("lfence\n\trdtscp\n\tlfence" : "=a"(lo1), "=d"(hi1), "=c"(aux) : "r"(v) : "memory");
    t0 = ((uint64_t)hi0 << 32) | lo0;
    t1 = ((uint64_t)hi1 << 32) | lo1;
#endif
    (void)v;
    return t1 - t0;
}

static void * volatile sink;
static void *get_blk(size_t n) { void *p = malloc(n); sink = p; return p; }

static void calibrate(uint8_t *line) {
    uint64_t sum_hit = 0, sum_miss = 0;
    int N = 2000;
    for (int i = 0; i < N; i++) {
        (void)*(volatile uint8_t *)line;
        sum_hit += time_load(line);
        flush_line(line);
        sum_miss += time_load(line);
    }
    printf("Calibration: L1 hit avg = %.2f ticks, DRAM miss avg = %.2f ticks\n",
           (double)sum_hit / N, (double)sum_miss / N);
}

static void run_probe(size_t head_pad, const char *label, uint8_t *line0, uint8_t *line1, int trials, uint64_t thresh) {
    void *guard = malloc(1 << 20); free(guard);
    void *decoy_a[OTHERS], *decoy_b[OTHERS], *sep[OTHERS];
    uint64_t sum0 = 0, sum1 = 0;
    long hits0 = 0, hits1 = 0, ok = 0;

    for (int t = 0; t < trials; t++) {
        for (int i = 0; i < OTHERS; i++) {
            decoy_a[i] = get_blk(LEN);
            decoy_b[i] = get_blk(LEN);
            sep[i]     = get_blk(LEN);
        }
        void *before = get_blk(LEN);
        uint8_t *secret = (uint8_t *)get_blk(head_pad + 4096);
        void *after = get_blk(LEN);

        if ((uintptr_t)secret != (uintptr_t)before + STEP) {
            for (int i = 0; i < OTHERS; i++) { free(decoy_a[i]); free(decoy_b[i]); free(sep[i]); }
            free(before); free(secret); free(after);
            continue;
        }
        ok++;

        /* Put line0 (offset by -16/-24 to match glibc unlink_chunk FD->bk / BK->fd derefs!)
         * In glibc unlink_chunk(P): FD = P->fd (offset 0 of user data), BK = P->bk (offset 8);
         * accesses FD->bk (FD + 24) and BK->fd (BK + 16)! And for largebins: fd_nextsize/bk_nextsize (+16, +24)! */
        memset(secret, 0x41, head_pad + 64);
        uint64_t *w = (uint64_t *)(secret + head_pad);
        w[0] = (uint64_t)(uintptr_t)(line0 - 24); /* FD -> FD->bk reads line0! */
        w[1] = (uint64_t)(uintptr_t)(line0 - 16); /* BK -> BK->fd reads line0! */
        w[2] = (uint64_t)(uintptr_t)(line0 - 40); /* fd_nextsize -> +40 reads line0! */
        w[3] = (uint64_t)(uintptr_t)(line0 - 32); /* bk_nextsize -> +32 reads line0! */

        for (int i = 0; i < OTHERS; i++) free(decoy_b[i]);

        flush_line(line0);
        flush_line(line1);
        /* Train branch predictor: free all OTHERS decoys (all coalesce!), then free `before` right after! */
        for (int i = 0; i < OTHERS; i++) free(decoy_a[i]);
        free(before);

        /* Alternate which line we measure first */
        uint64_t d0, d1;
        if (t & 1) {
            d0 = time_load(line0);
            d1 = time_load(line1);
        } else {
            d1 = time_load(line1);
            d0 = time_load(line0);
        }
        if (d0 < 200 && d1 < 200) {
            sum0 += d0; sum1 += d1;
            if (d0 <= thresh) hits0++;
            if (d1 <= thresh) hits1++;
        }

        free(secret);
        free(after);
        for (int i = 0; i < OTHERS; i++) free(sep[i]);
    }
    printf("[%s] pad=%2zu | ok=%ld | line0(target) hits=%ld (avg %.3f) | line1(decoy) hits=%ld (avg %.3f)\n",
           label, head_pad, ok, hits0, (double)sum0 / ok, hits1, (double)sum1 / ok);
}

int main(void) {
    uint8_t *buf = mmap(NULL, 1 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    memset(buf, 7, 1 << 20);
    uint8_t *line0 = buf + 0x10000 + 64;
    uint8_t *line1 = buf + 0x50000 + 64;
    calibrate(line0);
    /* Threshold between hit and miss */
    uint64_t hit_t = 0, miss_t = 0;
    for (int i = 0; i < 500; i++) {
        (void)*(volatile uint8_t *)line0; hit_t += time_load(line0);
        flush_line(line0); miss_t += time_load(line0);
    }
    uint64_t thresh = (hit_t + miss_t) / 1000;
    printf("Using cache-hit threshold <= %llu ticks\n", (unsigned long long)thresh);
    run_probe(0,  "BARE   (head_pad=0) ", line0, line1, 10000, thresh);
    run_probe(32, "PADDED (head_pad=32)", line0, line1, 10000, thresh);
    run_probe(0,  "BARE   repeat       ", line0, line1, 10000, thresh);
    run_probe(32, "PADDED repeat       ", line0, line1, 10000, thresh);
    return 0;
}

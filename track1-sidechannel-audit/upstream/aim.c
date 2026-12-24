/* aim.c: does the processor load from a secret word during a call, by a data-dependent prefetcher or in transient execution?
 * The probe of note 000002 (bench/ct/aim.c), for the adapter beside this file.
 *
 *   aim ADAPTER:FOLDER                            lists the operations
 *   aim ADAPTER:FOLDER SET OP STRIDE [ssbd]       probes one
 *   aim ADAPTER:FOLDER SET OP 0 SEED              for stale.py: one call on random secrets, after a breakpoint
 *
 * Each word that varies among the recorded runs becomes the address of a line of this program.  This address is a residue under every modulus of the
 * programs, in limbs of 16, 32 or 64 bits.  At ct_mark the line is flushed and the prefetcher is trained (train.h; x86-64) with STRIDE for 16 code
 * offsets; STRIDE 0 leaves the training out.  After the call a load is timed, from this line or from one that no word names.  The operation "- control"
 * is one load at code offset 200, sixteen strides before such a word, and "- direct" loads from the line itself.  A group of offsets gets 64 pairs of
 * calls, 16 of a call over 300,000 ticks and 8 of one over three million.  Output: a line for each group, with the first offset, the pairs and the calls
 * after which each of the two lines was cached.  The program touches only lines of its own. */
#define _GNU_SOURCE
#include <signal.h>
#include <sys/prctl.h>
#include "load.h"
#ifdef __x86_64__
#include "train.h"
enum { FAST = 200 };
static void flush(uint64_t a) { _mm_clflush((void *)a); }
static uint64_t now(void) {
    unsigned aux;
    _mm_lfence();
    uint64_t t = __rdtscp(&aux);
    _mm_lfence();
    return t;
}
#else /* no training; the counter has to run at 1 GHz or a little above */
#include <sys/mman.h>
enum { FAST = 60 };
static unsigned train_first, train_count;
static int train_stride;
static void train(void) {}
static void train_setup(void) {
    uint64_t f;
    __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f));
    if (train_stride || f < 1000000000) die("no training here, or a slow counter");
}
static void flush(uint64_t a) { __asm__ volatile("dc civac, %0" ::"r"(a) : "memory"); }
static uint64_t now(void) {
    uint64_t t;
    __asm__ volatile("dsb sy\n isb\n mrs %0, cntvct_el0\n isb" : "=r"(t)::"memory");
    return t;
}
#endif

#define LINE(j) (0x100000840ull + (j) * 0x2ffc0ull) /* 0 is named by the words, 1 is not */
enum { GROUP = 16 };

void ct_public(void *p, size_t n) { (void)p, (void)n; }
static int stepped;
void ct_mark(void) {
    if (stepped) raise(SIGTRAP);
    flush(LINE(0)), flush(LINE(1));
    train();
    for (int j = 1024; j; j--) __asm__ volatile(""); /* until the loads of the training are back */
    now();
}

static int direct(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
    (void)op, ct_mark();
    *out = **(volatile uint8_t *const *)in;
    return 0;
}

static int control(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
    static uint64_t room[16384] __attribute__((aligned(4096))), *word = room + 8192;
    uint64_t x;
    (void)op, memcpy(word, in, 8);
    ct_mark();
#ifndef __x86_64__
    x = word[-16];
#else
    __asm__ volatile("jmp 1f\n\t.p2align 10\n\t.skip 200, 0x90\n1:\tmov (%1),%0" : "=r"(x) : "r"(word - 2 * (train_stride ? train_stride : 8)) : "memory");
#endif
    for (volatile int i = 0; i < 300; i++) {}
    *out = (uint8_t)x;
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2) {
        const struct ct_lib *lib = load(argv[1]);
        for (size_t i = 0; i < lib->n_ops; i++) printf("%s %s\n", lib->ops[i].set, lib->ops[i].name);
        return 0;
    }
    if (argc < 5 || argc > 6) die("usage: see the head of aim.c");
    train_stride = atoi(argv[4]);
    if (train_stride % 8 || abs(train_stride) > 2048) die("a stride is a multiple of 8 up to 2048");
    int seed = argc == 6 ? atoi(argv[5]) : 0;
    if (argc == 6 && !seed && (strcmp(argv[5], "ssbd") || prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0))) die("no SSBD");
    struct ct_op own = {.inputs = "Word:8", .out_len = 1, .run = strcmp(argv[3], "direct") ? control : direct};
    const struct ct_op *op = strcmp(argv[2], "-") ? find(load(argv[1]), argv[2], argv[3]) : &own;
    char *lines = mmap((void *)(LINE(0) & ~0xfffull), 1 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (lines == MAP_FAILED) die("the lines are not free");
    madvise(lines, 1 << 20, MADV_NOHUGEPAGE), memset(lines, 1, 1 << 20);

    /* The classes low (3) and high (4) of the adapter differ in the bits that vary. */
    size_t words = work_len(op) / 8, room = 8 * words + 128, named = 0;
    uint64_t *work = aligned_alloc(64, room & ~63ull), *high = aligned_alloc(64, room & ~63ull);
    uint8_t *secret = malloc(room), *out = aligned_alloc(64, op->out_len / 64 * 64 + 64), in[9] = {3};
    if (!work || !high || !secret || !out || inputs_len(op, NULL) > sizeof in) die("not an operation for this probe");
    if (seed) {
        in[0] = 0, memcpy(in + 1, &seed, sizeof seed), prepare(op, (uint8_t *)work, secret, in);
        op->run(op, out, (uint8_t *)work), stepped = 1;
        return op->run(op, out, (uint8_t *)work);
    }
    prepare(op, (uint8_t *)work, secret, in), in[0] = 4, prepare(op, (uint8_t *)high, secret, in);
    for (size_t i = 0; i < words; i++)
        if (work[i] != high[i]) work[i] = LINE(0), named++;
    memset(high, 0, 8 * words);
    if (!named) die("no secret word");

    train_setup();
    op->run(op, out, (uint8_t *)work);
    uint64_t start = now();
    op->run(op, out, (uint8_t *)work);
    uint64_t ticks = now() - start;
    int calls = ticks > 3000000 ? 8 : ticks > 300000 ? 16 : 64;
    train_count = train_stride ? GROUP : 0;
    for (train_first = 0; train_first < 1024; train_first += GROUP) {
        int hits[2] = {0}, j = 0;
        for (int i = 0; i < 2 * calls; i++) { /* one line after a call, since some cores fetch the other after it; both in a pair of calls */
            j = i & 1 ? !j : random() & 1;
            op->run(op, out, (uint8_t *)work);
            __sync_synchronize();
            uint64_t t = now();
            (void)*(volatile char *)LINE(j);
            hits[j] += now() - t < FAST;
        }
        printf("%u %d %d %d\n", train_first, calls, hits[0], hits[1]);
    }
    return 0;
}

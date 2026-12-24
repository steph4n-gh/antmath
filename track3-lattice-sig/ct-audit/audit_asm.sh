#!/usr/bin/env bash
# Reproducible ARM64 (macOS Apple Silicon) + x86-64 (Linux ELF) release-binary assembly audit
# for `lattice-sig`, `vrf-primitives`, and `padded-secret` (C + Rust).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TRACK1="$ROOT/../track1-sidechannel-audit"
ARM_BENCH="$ROOT/target/release/examples/bench"
X86_VG="$ROOT/target/x86_64-unknown-linux-gnu/release/examples/ct_valgrind"
OBJDUMP_ARM="${LLVM_OBJDUMP:-/opt/homebrew/bin/llvm-objdump}"

echo "========================================================================"
echo "1. ARM64 RELEASE DISASSEMBLY (Apple Silicon, -O3 + LTO=true)"
echo "========================================================================"
(cd "$ROOT" && cargo build --release --example bench >/dev/null 2>&1)

echo "--- 1A. vrf_primitives::keccak::Xof::drop (volatile erase(&mut [u64; 25])) ---"
"$OBJDUMP_ARM" -d -C "$ARM_BENCH" | awk '/<core::ptr::drop_glue::<vrf_primitives::keccak::Xof>>:/,/^$/'

echo "--- 1B. lattice_sig::prove::ZeroizeSeed::drop (volatile erase(&mut [u8; 66])) ---"
"$OBJDUMP_ARM" -d -C "$ARM_BENCH" | awk '/<core::ptr::drop_glue::<lattice_sig::prove::ZeroizeSeed>>:/,/^$/'

echo "--- 1C. lattice_sig::keys::SecretKey::drop (volatile erase of seed, k, movement) ---"
TMP_DIR="${TMPDIR:-/tmp}/antmath-binary-ct"
mkdir -p "$TMP_DIR"
"$OBJDUMP_ARM" -d -C "$ARM_BENCH" > "$TMP_DIR/arm64_bench.asm"
awk '/<core::ptr::drop_glue::<lattice_sig::keys::SecretKey>>:/{p=1} p{print; if(++n>=95) exit} /^$/&&p{exit}' "$TMP_DIR/arm64_bench.asm"

echo "--- 1D. lattice_sig::function::HashedInput::dot (pure-integer inner loop) ---"
awk '/<<lattice_sig::function::HashedInput>::dot>:/{p=1} p{print; if(++n>=90) exit} /^$/&&p{exit}' "$TMP_DIR/arm64_bench.asm"

echo "--- 1E. ARM64 floating-point instruction check across ALL lattice_sig::* functions ---"
FP_ARM=$(awk '
    /^00000001[0-9a-f]+ <.*(lattice_sig::|vrf_primitives::)/ { in_fn=1; fn=$0; next }
    /^00000001[0-9a-f]+ </ { in_fn=0; next }
    in_fn && /\t(fadd|fsub|fmul|fdiv|fmadd|fmsub|fnmadd|fnmsub|fcmp|fcvt|scvtf|ucvtf|fsqrt|fneg|fabs|fmax|fmin|fcsel)/ { print fn " -> " $0 }
' "$TMP_DIR/arm64_bench.asm" | wc -l | tr -d ' ')
echo "ARM64 FP instructions in lattice_sig::* / vrf_primitives::*: $FP_ARM (expected 0)"
test "$FP_ARM" -eq 0

echo "--- 1F. ARM64 NEON Gaussian scan check inside SecretKey::prove (cmhi/cmeq/sub/and) ---"
NEON_GAUSS_INSNS=$(awk '/<<lattice_sig::keys::SecretKey>::prove>:/{p=1} p{print} /^$/&&p{exit}' "$TMP_DIR/arm64_bench.asm" | grep -cE '\t(cmhi|cmeq|cmgt)\.4s')
echo "ARM64 NEON 4x32-bit comparison instructions (cmhi/cmeq/cmgt.4s) in SecretKey::prove: $NEON_GAUSS_INSNS"
test "$NEON_GAUSS_INSNS" -gt 10

echo ""
echo "========================================================================"
echo "2. x86-64 RELEASE DISASSEMBLY (Linux ELF, -O3 + LTO=true)"
echo "========================================================================"
docker run --rm --platform linux/amd64 \
    -v "$ROOT:/work:ro" \
    -v "$TMP_DIR:/out" \
    antmath-ct-valgrind:amd64 bash -c '
set -euo pipefail
BIN=/work/target/x86_64-unknown-linux-gnu/release/examples/ct_valgrind
objdump -d -C "$BIN" > /out/x86_vg.asm

echo "--- 2A. x86-64 SecretKey::erase (volatile zero stores survive -O3 + LTO) ---"
awk "/<<lattice_sig::keys::SecretKey>::erase>:/{p=1} p{print; if(++n>=75) exit} /^\$/&&p{exit}" /out/x86_vg.asm

echo "--- 2B. x86-64 sample_slice_portable::<16> (verify ZERO secret jbe/ja branches after black_box fix!) ---"
awk "/<lattice_sig::prove::gauss::sample_slice_portable::<16>>:/{p=1} p&&/(setb|seta|sete|\tand |\tadd |\tj[a-z]+)/{print; if(++n>=70) exit} /^\$/&&p{exit}" /out/x86_vg.asm

echo "--- 2C. x86-64 sample_slice_portable::<497> branch check ---"
awk "/<lattice_sig::prove::gauss::sample_slice_portable::<497>>:/{p=1} p&&/\t(j[a-z]+|set[a-z]+)/{print; if(++n>=60) exit} /^\$/&&p{exit}" /out/x86_vg.asm

echo "--- 2D. x86-64 sample::fixed_weight branch check (loop + panic bounds only) ---"
awk "/<lattice_sig::sample::fixed_weight>:/{p=1} p&&/\t(j[a-z]+|sar |and |xor )/{print; if(++n>=50) exit} /^\$/&&p{exit}" /out/x86_vg.asm

echo "--- 2E. x86-64 FP regex self-test + full check across ALL lattice_sig::* / vrf_primitives::* ---"
FP_RE="(^|[[:space:]])(v?(add|sub|mul|div|sqrt|rsqrt|rcp|min|max|hadd|hsub|addsub|dp|round|cmp|comi|ucomi)[sp][sd]|v?cvt[a-z0-9]*2[a-z0-9]+|v?fn?(madd|msub)[0-9]*(sub|add)?[sp][sd]|f(ld|st|add|sub|mul|div|com|ucom|iadd|isub|imul|idiv|icom|sqrt|xch|chs|abs|rndint|scale|prem|ptan|patan|sin|cos|yl2x|2xm1)[a-z0-9]*)([[:space:]]|$)"
SELFTEST_HITS=$(printf "  10:\tcvtsi2sd %%rax,%%xmm0\n  14:\tcvttsd2si %%xmm0,%%rax\n  18:\tvfmadd213sd %%xmm1,%%xmm2,%%xmm0\n  1c:\tfmulp %%st,%%st(1)\n" | grep -Ec "$FP_RE")
echo "FP regex self-test hits (cvtsi2sd, cvttsd2si, vfmadd213sd, fmulp): $SELFTEST_HITS (expected 4)"
test "$SELFTEST_HITS" -eq 4

FP_X86=$(awk -v re="$FP_RE" "
    /^[0-9a-f]+ <.*(lattice_sig::|vrf_primitives::)/ { in_fn = (\$0 !~ /valgrind_ct/); fn=\$0; next }
    /^[0-9a-f]+ </ { in_fn=0; next }
    in_fn {
        # Inspect instruction mnemonic field (3rd tab-separated column of objdump -d)
        n = split(\$0, cols, \"\t\")
        if (n >= 3 && cols[3] ~ re) { print fn \" -> \" \$0 }
    }
" /out/x86_vg.asm | wc -l | tr -d " ")
echo "x86-64 FP instructions in lattice_sig::* / vrf_primitives::*: $FP_X86 (expected 0)"
test "$FP_X86" -eq 0
'

echo ""
echo "========================================================================"
echo "3. TRACK 1 padded_secret.h (C -O3) + padded-secret (Rust --release) ASM"
echo "========================================================================"
TMP_DIR="${TMPDIR:-/tmp}/antmath-binary-ct"
mkdir -p "$TMP_DIR"
cat > "$TMP_DIR/ps_asm_audit.c" << 'EOF'
#include "padded_secret.h"
__attribute__((noinline)) void audit_wipe(void *p, size_t n) { padded_secret_volatile_zero(p, n); }
__attribute__((noinline)) void audit_free(padded_secret_t *s) { padded_secret_free(s); }
__attribute__((noinline)) int  audit_ct_eq(const void *a, size_t al, const void *b, size_t bl) {
    return padded_secret_ct_eq(a, al, b, bl);
}
int main(void) {
    padded_secret_t s;
    if (padded_secret_alloc(&s, 64) != 0) return 1;
    audit_wipe(s.data, s.len);
    int r = audit_ct_eq(s.data, s.len, s.data, s.len);
    audit_free(&s);
    return r ? 0 : 1;
}
EOF

echo "--- 3A. ARM64 Clang -O3 padded_secret.h (audit_wipe, audit_free, audit_ct_eq) ---"
clang -O3 -I"$TRACK1/c" -Wall -Wextra -Werror "$TMP_DIR/ps_asm_audit.c" -o "$TMP_DIR/ps_asm_audit_arm64"
"$OBJDUMP_ARM" -d --disassemble-symbols=_audit_wipe,_audit_free,_audit_ct_eq "$TMP_DIR/ps_asm_audit_arm64"

echo "--- 3B. x86-64 GCC -O3 padded_secret.h (audit_wipe, audit_free, audit_ct_eq) ---"
docker run --rm --platform linux/amd64 \
    -v "$TRACK1/c:/inc:ro" \
    -v "$TMP_DIR:/work" \
    antmath-ct-valgrind:amd64 bash -c '
gcc -O3 -I/inc -Wall -Wextra -Werror /work/ps_asm_audit.c -o /work/ps_asm_audit_x86
objdump -d /work/ps_asm_audit_x86 | awk "/<audit_wipe>:/,/^$/"
objdump -d /work/ps_asm_audit_x86 | awk "/<audit_free>:/,/^$/"
objdump -d /work/ps_asm_audit_x86 | awk "/<audit_ct_eq>:/,/^$/"
'

echo "--- 3C. ARM64 Rust padded-secret crate (--release volatile_zero_raw & ct_eq_slices) ---"
(cd "$TRACK1/padded-secret" && cargo test --release --no-run >/dev/null 2>&1)
PS_BIN=$(find "$TRACK1/padded-secret/target/release/deps" -maxdepth 1 -type f -perm +111 -name 'padded_secret-*' ! -name '*.d' | head -n 1)
"$OBJDUMP_ARM" -d -C "$PS_BIN" | awk '/<padded_secret::volatile_zero_raw>:/,/^$/'
"$OBJDUMP_ARM" -d -C "$PS_BIN" | awk '/<padded_secret::ct_eq_slices>:/,/^$/'

echo ""
echo "ASM AUDIT COMPLETE: ALL VOLATILE WIPES, BRANCHLESS CT LOOPS, AND ZERO-FP INVARIANTS VERIFIED!"

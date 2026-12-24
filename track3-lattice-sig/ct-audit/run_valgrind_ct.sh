#!/usr/bin/env bash
# Reproducible Valgrind / ctgrind release-binary constant-time audit for `lattice-sig`.
#
# Builds `ct_valgrind` for `x86_64-unknown-linux-gnu` in full `--release` mode (`opt-level=3`,
# `lto=true`, `codegen-units=1`) with `-C debuginfo=1`, verifies 3 mandatory positive controls
# (branch, secret index, raw non-declassified ternary) all FAIL with Valgrind exit code 42,
# then verifies all 12 constant-time suites PASS with exit code 0 and 0 Memcheck errors while
# confirming end-to-end taint propagation via `VALGRIND_GET_VBITS`.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$ROOT/target/x86_64-unknown-linux-gnu/release/examples/ct_valgrind"

if [[ "${SKIP_BUILD:-0}" != "1" ]]; then
    LINKER_BIN="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-}"
    if [[ -z "$LINKER_BIN" ]]; then
        LINKER_BIN="$(dirname "$0")/x86_64_docker_linker.sh"
    fi
    echo "Building release x86_64-unknown-linux-gnu ct_valgrind (LTO=true, opt-level=3, debuginfo=1)..."
    (
        cd "$ROOT"
        CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="$LINKER_BIN" \
        RUSTFLAGS="-C debuginfo=1" \
        cargo +1.99.0 build --release --target x86_64-unknown-linux-gnu --example ct_valgrind --features ct-valgrind
    )
fi

run_vg() {
    local mode="$1"
    if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]] && command -v valgrind >/dev/null 2>&1; then
        valgrind --tool=memcheck --track-origins=yes --expensive-definedness-checks=yes \
            --error-exitcode=42 --num-callers=8 "$BIN" "$mode"
    else
        docker run --rm --platform linux/amd64 \
            -v "$ROOT:/work:ro" \
            antmath-ct-valgrind:amd64 \
            valgrind --tool=memcheck --track-origins=yes --expensive-definedness-checks=yes \
            --error-exitcode=42 --num-callers=8 \
            /work/target/x86_64-unknown-linux-gnu/release/examples/ct_valgrind "$mode"
    fi
}

echo "========================================================================"
echo "PART 1: MANDATORY POSITIVE CONTROLS (ALL 3 MUST FAIL WITH EXIT CODE 42)"
echo "========================================================================"
for T in positive-control-branch positive-control-index positive-control-raw-ternary; do
    echo "--- Positive control: $T ---"
    set +e
    run_vg "$T" 2>&1
    RC=$?
    set -e
    echo "RESULT($T): exit_code=$RC (expected 42)"
    if [[ "$RC" -ne 42 ]]; then
        echo "FATAL: positive control $T did not exit 42!" >&2
        exit 99
    fi
done

echo ""
echo "========================================================================"
echo "PART 2: CONSTANT-TIME TAINT SUITES (ALL 12 MUST PASS WITH EXIT CODE 0)"
echo "========================================================================"
for T in vrf-primitives ct fixed-weight gauss ring evaluate-v2 evaluate-v1 prove-inner from-seed-v2 from-seed-v1 prove-v2 prove-v1; do
    echo "--- CT suite: $T ---"
    set +e
    run_vg "$T" 2>&1
    RC=$?
    set -e
    echo "RESULT($T): exit_code=$RC (expected 0)"
    if [[ "$RC" -ne 0 ]]; then
        echo "FATAL: CT suite $T FAILED under Valgrind (exit_code=$RC)!" >&2
        exit 98
    fi
done

echo ""
echo "ALL 3 POSITIVE CONTROLS CAUGHT (exit 42) AND ALL 12 CT SUITES PASSED (exit 0, 0 Valgrind errors)!"

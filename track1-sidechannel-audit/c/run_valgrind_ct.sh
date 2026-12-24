#!/usr/bin/env bash
# Reproducible Valgrind / ctgrind constant-time verification for c/padded_secret.h.
# Runs positive control (must exit 42) and full taint-tracking suite (must exit 0)
# under GCC -O2, -O3, and -DNDEBUG -O3, plus verifies `--tool=none` is rejected (exit 2),
# inside Linux x86-64 (natively or via Docker antmath-ct-valgrind:amd64).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${1:-/tmp/padded-secret-valgrind}"
mkdir -p "$OUT_DIR"

run_in_env() {
    if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]] && command -v valgrind >/dev/null 2>&1; then
        bash -c "$1"
    else
        docker run --rm --platform linux/amd64 \
            -v "$SCRIPT_DIR:/src:ro" \
            -v "$OUT_DIR:/out" \
            antmath-ct-valgrind:amd64 bash -c "$1"
    fi
}

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]] && command -v valgrind >/dev/null 2>&1; then
    SRC="$SCRIPT_DIR"
    OUT="$OUT_DIR"
else
    SRC="/src"
    OUT="/out"
fi

run_in_env "
set -euo pipefail
for SPEC in 'O2:-O2' 'O3:-O3' 'DNDEBUG_O3:-DNDEBUG -O3'; do
    TAG=\${SPEC%%:*}
    FLAGS=\${SPEC#*:}
    echo \"================ GCC \$FLAGS ================\"
    gcc \$FLAGS -g -Wall -Wextra -Werror $SRC/test_padded_secret_valgrind.c -o $OUT/test_ps_vg_\$TAG
    set +e
    valgrind --tool=memcheck --track-origins=yes --expensive-definedness-checks=yes --error-exitcode=42 $OUT/test_ps_vg_\$TAG --positive-control
    RC_POS=\$?
    set -e
    echo \"Positive control (\$FLAGS) exit code: \$RC_POS (expected 42)\"
    test \"\$RC_POS\" -eq 42

    valgrind --tool=memcheck --track-origins=yes --expensive-definedness-checks=yes --leak-check=full --error-exitcode=42 $OUT/test_ps_vg_\$TAG
    echo \"Full padded_secret.h CT suite (\$FLAGS): PASS (exit 0)\"
done

echo '================ NEGATIVE CHECK: valgrind --tool=none (MUST FAIL) ================'
set +e
valgrind --tool=none $OUT/test_ps_vg_O3
RC_NONE=\$?
set -e
echo \"valgrind --tool=none exit code: \$RC_NONE (expected non-zero 2)\"
test \"\$RC_NONE\" -ne 0
echo 'ALL padded_secret.h VALGRIND CHECKS PASSED!'
"

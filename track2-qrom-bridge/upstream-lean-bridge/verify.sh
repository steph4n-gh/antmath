#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
UPDATE_AUDIT=0
UPSTREAM_ARG=""

for arg in "$@"; do
  case "$arg" in
    --update)
      UPDATE_AUDIT=1
      ;;
    -h|--help)
      echo "Usage: $0 [--update] [/path/to/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes]"
      echo "  Default (read-only): writes audit output to a temp file and diffs against audit_output.txt."
      echo "  --update:            refreshes audit_output.txt with the verified kernel output."
      exit 0
      ;;
    *)
      UPSTREAM_ARG="$arg"
      ;;
  esac
done

UPSTREAM_DIR="${UPSTREAM_ARG:-${CRYPTO_NOTES_DIR:-/tmp/antmath-moonshots/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes}}"
EXPECTED_COMMIT="a9d52cd52f439085d5bcb306a8c318cd258878e9"
EXPECTED_THEOREMS=198

if [[ ! -f "$UPSTREAM_DIR/lakefile.toml" ]]; then
  echo "ERROR: Could not find lakefile.toml in $UPSTREAM_DIR" >&2
  echo "Usage: $0 [--update] [/path/to/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes]" >&2
  exit 1
fi

ACTUAL_COMMIT="$(git -C "$UPSTREAM_DIR" rev-parse HEAD 2>/dev/null || echo unknown)"
echo "Upstream 000017 directory: $UPSTREAM_DIR"
echo "Upstream git commit:       $ACTUAL_COMMIT (expected: $EXPECTED_COMMIT)"

mkdir -p "$UPSTREAM_DIR/lean/bridges/Bridges"
for f in OneCircuitCompiler.lean SegmentRelativeFalseAlarms.lean SegmentSolver.lean EitherKEM000103.lean EitherKEMLevel1Linear.lean EitherKEMLevel1General.lean QuantumSpongeCat1.lean SharpInterleavedComb.lean AdaptiveOrthogonalPR.lean FaestQuantumBindingHilbert.lean Audit.lean; do
  cp "$SCRIPT_DIR/Bridges/$f" "$UPSTREAM_DIR/lean/bridges/Bridges/$f"
done

cd "$UPSTREAM_DIR"
echo "Lean version: $(lean --version 2>/dev/null || lake env lean --version)"

echo "==> Building all 11 bridge modules with Lake..."
lake build \
  Bridges.OneCircuitCompiler \
  Bridges.SegmentRelativeFalseAlarms \
  Bridges.SegmentSolver \
  Bridges.EitherKEM000103 \
  Bridges.EitherKEMLevel1Linear \
  Bridges.EitherKEMLevel1General \
  Bridges.QuantumSpongeCat1 \
  Bridges.SharpInterleavedComb \
  Bridges.AdaptiveOrthogonalPR \
  Bridges.FaestQuantumBindingHilbert \
  Bridges.Audit

echo "==> Checking zero warnings/errors across all 10 proof modules..."
for m in OneCircuitCompiler SegmentRelativeFalseAlarms SegmentSolver EitherKEM000103 EitherKEMLevel1Linear EitherKEMLevel1General QuantumSpongeCat1 SharpInterleavedComb AdaptiveOrthogonalPR FaestQuantumBindingHilbert; do
  MOD_OUT="$(lake env lean --tstack=65536 "lean/bridges/Bridges/$m.lean" 2>&1)"
  if [[ -n "$MOD_OUT" ]]; then
    echo "FAIL: Non-empty compiler output for Bridges/$m.lean:" >&2
    printf '%s\n' "$MOD_OUT" >&2
    exit 1
  fi
  echo "  Bridges/$m.lean: 0 errors, 0 warnings"
done

echo "==> Running direct kernel audit (Bridges/Audit.lean)..."
TMP_AUDIT="$(mktemp "${TMPDIR:-/tmp}/upstream-lean-bridge-audit.XXXXXX")"
trap 'rm -f "$TMP_AUDIT"' EXIT

lake env lean --tstack=65536 lean/bridges/Bridges/Audit.lean > "$TMP_AUDIT" 2>&1
cat "$TMP_AUDIT"

echo "==> Checking axiom cleanliness..."
if grep -qE "sorryAx|ofReduceBool|trustCompiler|warning:|error:" "$TMP_AUDIT"; then
  echo "FAIL: Forbidden axiom, warning, or error detected in Audit.lean output!" >&2
  exit 1
fi

THEOREM_COUNT="$(python3 - "$TMP_AUDIT" "$EXPECTED_THEOREMS" <<'PY'
import re, sys

path, expected = sys.argv[1], int(sys.argv[2])
text = open(path, encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}

# Collapse wrapped lines belonging to the same `#print axioms` entry.
entries = []
for line in text.splitlines():
    if not line.strip():
        continue
    if line.startswith("'"):
        entries.append(line.strip())
    elif entries:
        entries[-1] = entries[-1] + " " + line.strip()
    else:
        sys.stderr.write(f"FAIL: Unexpected audit line: {line}\n")
        sys.exit(1)

for entry in entries:
    m0 = re.fullmatch(r"'([^']+)' does not depend on any axioms", entry)
    if m0:
        continue
    m1 = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", entry)
    if not m1:
        sys.stderr.write(f"FAIL: Unrecognized audit line: {entry}\n")
        sys.exit(1)
    axioms = [a.strip() for a in m1.group(2).split(",") if a.strip()]
    bad = [a for a in axioms if a not in allowed]
    if bad:
        sys.stderr.write(f"FAIL: Forbidden axiom(s) {bad} in {m1.group(1)}\n")
        sys.exit(1)

if len(entries) != expected:
    sys.stderr.write(f"FAIL: Expected {expected} audited theorems, found {len(entries)}\n")
    sys.exit(1)

print(len(entries))
PY
)"

if [[ "$UPDATE_AUDIT" -eq 1 ]]; then
  cp "$TMP_AUDIT" "$SCRIPT_DIR/audit_output.txt"
  echo "Updated $SCRIPT_DIR/audit_output.txt"
else
  echo "==> Comparing audit output against $SCRIPT_DIR/audit_output.txt (read-only mode)..."
  diff -u "$SCRIPT_DIR/audit_output.txt" "$TMP_AUDIT"
fi

echo "PASS: All $THEOREM_COUNT theorems verified with ONLY subsets of [propext, Classical.choice, Quot.sound], zero warnings, zero errors."

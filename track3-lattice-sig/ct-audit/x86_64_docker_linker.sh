#!/usr/bin/env bash
# Portable x86-64 Linux cross-linker wrapper using Docker `antmath-ct-valgrind:amd64`.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
RUSTUP_DIR="${RUSTUP_HOME:-$HOME/.rustup}"
TMP_LINK="/tmp/antmath-ct-link-tmp"
mkdir -p "$TMP_LINK"
exec docker run --rm --pull never --platform linux/amd64 --network none \
    --cap-drop=ALL --security-opt no-new-privileges \
    -v "$RUSTUP_DIR:$RUSTUP_DIR:ro" \
    -v "$ROOT:$ROOT" \
    -v "$TMP_LINK:$TMP_LINK" \
    -e TMPDIR="$TMP_LINK" \
    -w "$(pwd -P)" \
    --entrypoint /usr/bin/gcc antmath-ct-valgrind:amd64 "$@"

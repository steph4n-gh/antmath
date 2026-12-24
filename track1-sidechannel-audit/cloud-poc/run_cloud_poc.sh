#!/usr/bin/env bash
# Cloud / bare-metal runner for glibc_openssl_poc.c (Linux x86-64 / AArch64)
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${HERE}/results"
mkdir -p "${OUT_DIR}"

STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
ARCH="$(uname -m)"
HOST="$(hostname -s 2>/dev/null || echo host)"
LOG="${OUT_DIR}/run_${HOST}_${ARCH}_${STAMP}.txt"
BIN="${HERE}/glibc_openssl_poc"

echo "=== Building glibc_openssl_poc ==="
gcc -O2 -Wall -Wextra -Werror -I"${HERE}/../c" \
    "${HERE}/glibc_openssl_poc.c" -lcrypto -lm -o "${BIN}"

{
    echo "=== Host Hardware & OS Metadata ==="
    date -u
    uname -a
    lscpu 2>/dev/null | grep -E "Model name|Architecture|CPU\(s\)|Thread\(s\) per core|Core\(s\) per socket|Flags|Vendor" || true
    ldd --version 2>&1 | awk 'NR==1{print}'
    openssl version 2>/dev/null || echo "openssl CLI not installed (linked against libssl-dev)"
    echo ""

    echo "=== Running pinned to CPU 0 with glibc tcache disabled ==="
    if command -v taskset >/dev/null 2>&1; then
        GLIBC_TUNABLES=glibc.malloc.tcache_count=0 taskset -c 0 "${BIN}" "$@"
    else
        GLIBC_TUNABLES=glibc.malloc.tcache_count=0 "${BIN}" "$@"
    fi
} | tee "${LOG}"

echo "Saved full log to: ${LOG}"

# Cloud Hardware Verification Kit (`glibc_openssl_poc`)

Self-contained in-process verification harness for the **glibc 2.39+ `free()` speculative coalescing side channel** (Anthropic `crypto-notes` `000004/writeup/5-constant-time.md`, § *"The allocator"*) and our drop-in mitigation ([`../c/padded_secret.h`](../c/padded_secret.h)).

> **Scope:** `glibc_openssl_poc.c` touches only memory buffers allocated inside its own process. It measures Welch's $t$-statistic and self-allocated sentinel cache-line latencies comparing unmitigated `malloc` / OpenSSL `BIGNUM` heap allocations (`BARE`) against `padded_secret_alloc()` (`PADDED`: $\ge 32\text{ B}$ head guard + $\ge 8\text{ B}$ zero-slack tail guard filled with non-canonical `0x55`).

## What It Tests

1. **Forward-Coalescing Timing (`[before][live 4096B]`):** Compares `BARE` (`malloc(4096)`) vs `PADDED` (`padded_secret_alloc(&ps, 4096)`) when freeing a neighbor immediately *before* a live heap buffer after training branch prediction on 8 coalescing decoy pairs.
2. **Backward-Coalescing Timing (`[live 24B][after]`):** Compares `BARE` (`malloc(24)`) vs `PADDED` (`padded_secret_alloc(&ps, 24)`) when freeing a neighbor immediately *after* a live 24-byte secret (where `next_chunk->mchunk_prev_size` overlaps the last 8 bytes of a bare chunk vs the constant `0x55` tail guard of a padded chunk).
3. **OpenSSL `BIGNUM` & `EVP_PKEY` Test:** Verifies an `EVP_PKEY` (X25519) key lifecycle round-tripped through `padded_secret_t` (`ct_eq` + guard integrity) and compares freeing `before` adjacent to a live OpenSSL `BIGNUM` (`BN_bin2bn`, `bn->d` allocated via `CRYPTO_zalloc` -> glibc `malloc` with 0-byte head padding) vs `padded_secret_t`.
4. **Self-Allocated Sentinel Cache-Hit Probe:** Calibrates L1 hit vs flushed DRAM miss latency on private anonymous `mmap` lines (`line0`, `line1`), then compares `line0` vs `line1` hit rates for `BARE` vs `PADDED`.

## Why Native Cloud / Bare-Metal Linux Is Required for Live Hardware Proof

- **macOS Apple Silicon hosts / Docker Desktop (`linux/amd64` emulation):** Running x86-64 binaries under Rosetta/QEMU translates `rdtscp` and `clflush` in software and cannot reproduce real x86-64 speculative execution; native Apple Silicon Linux VMs also expose a 24 MHz `cntvct_el0` timer (~130 CPU cycles/tick), too coarse for 0.1–8 cycle coalescing jitter.
- **Target hardware (per `000004` `frodo_ct_RESULTS.md`, where 10 of 12 tested Intel/AMD/Arm CPUs leaked on `BARE` and 0 of 12 leaked on `PADDED`):**
  - **x86-64:** Uses `lfence; rdtscp; lfence` and `clflush; mfence` on native Intel Xeon (Sapphire/Emerald/Granite Rapids) or AMD EPYC (Zen 2/3/4/5).
  - **AArch64:** Uses `dsb sy; isb; mrs cntvct_el0; isb` (requiring a $\ge 1\text{ GHz}$ counter as on AWS Graviton 3/4 Neoverse V1/V2) and `dc civac`.

## Recommended Cloud / Bare-Metal Instances (Ubuntu 24.04 LTS, glibc 2.39)

| Provider | Instance / Server | CPU Microarchitecture | Notes |
|---|---|---|---|
| **AWS** | `c7a.metal-48xl` or `c7a.2xlarge` | AMD EPYC 9R14 (Zen 4) | Strong forward/backward coalescing signal; dedicated vCPUs with no SMT on `c7a` |
| **AWS** | `c7i.metal-24xl` or `c7i.2xlarge` | Intel Xeon 8488C (Sapphire Rapids) | Clean `rdtscp` + `clflush` signal |
| **AWS** | `c7g.metal` / `c8g.metal` (or `.2xlarge`) | Arm Neoverse V1 / V2 (Graviton 3 / 4) | 1 GHz `cntvct_el0`; up to ~8 cycles on Neoverse V1 in `000004` |
| **GCP** | `c3d-standard-4` / `c3-standard-4` | AMD EPYC Genoa (Zen 4) / Xeon Sapphire Rapids | Ubuntu 24.04 image has glibc 2.39 out of the box |
| **Hetzner** | `AX41-NVMe` / `AX52` / `CCX23` | AMD Ryzen/EPYC Zen 3/4 bare metal or dedicated vCPU | Lowest cost bare metal (~€0.08/hr cloud or monthly dedicated) |

## Quickstart on a Cloud Instance (Ubuntu 24.04)

```bash
# 1. Install build toolchain and OpenSSL headers
sudo apt-get update && sudo apt-get install -y gcc libssl-dev

# 2. (Optional, bare metal) Lock CPU frequency governor to performance for minimal noise
sudo cpupower frequency-set -g performance 2>/dev/null || true

# 3. Copy `c/padded_secret.h` and `cloud-poc/` to the host, then run:
chmod +x cloud-poc/run_cloud_poc.sh
./cloud-poc/run_cloud_poc.sh --trials 60000
```

### Interpreting Output

- **`BARE` (unmitigated):** On affected CPUs (Zen 2/3/4/5, Sapphire/Emerald/Granite Rapids, Neoverse N1/V1/V2) with `GLIBC_TUNABLES=glibc.malloc.tcache_count=0`, `BARE` forward/backward timing shows consistent statistically significant separation ($|\text{Welch } t| > 4.5$) and/or elevated `line0(sentinel)` cache hits relative to `line1(decoy)`.
- **`PADDED` (`padded_secret.h`):** Non-canonical `0x55` head ($\ge 32\text{ B}$) and zero-slack tail ($\ge 8\text{ B}$) guards isolate the secret payload from glibc's speculative `unlink_chunk` and `prev_size` dereferences, collapsing timing separation to noise ($|\text{Welch } t| < 3.0$) and equalizing `line0` / `line1` hit counts.

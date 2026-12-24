# Track 1 — x86-64 Zen 3/4/5 Crypto Audit & glibc `free()` Speculative-Coalescing Mitigation

[**39-Symbol Audit Report**](AUDIT_REPORT.md) · [**Rust `padded-secret`**](padded-secret/README.md) · [**C `padded_secret.h`**](c/padded_secret.h) · [**Cloud PoC**](cloud-poc/README.md) · [**Upstream Advisories**](advisories/UPSTREAM_DISCLOSURES.md) · [**Soundness**](../SOUNDNESS.md)

Independent static audit, drop-in Rust/C mitigations, and bare-metal verification kit built on Anthropic's `crypto-notes` [`000004`](https://github.com/anthropics/crypto-notes) (MIT / CC0 1.0).

> [!NOTE]
> **Scope & Explicit Non-Claims:**
> - **Conservative static rule ≠ proven remote exploit:** Flagging a loaded word under `000004`'s conservative rule shows the binary does not insert `lfence` or 8-byte vector reloads on stack/register reloads — it does **not** prove remote exploitability against production deployments (many hits are cold epilogue restores or public pointers; **11 of 39** symbols have 0 in-loop and 0 under-loop hits).
> - **No bare-metal Zen 3/4/5 hardware timing capture yet:** `cloud-poc/cloud_poc_bundle.tar.gz` has been smoke-tested on Ubuntu 24.04 in Docker, **not** yet executed on native bare-metal Zen 3/4/5 or Xeon silicon to capture live `BARE` vs `PADDED` timing curves.

---

## 1. 39-Symbol x86-64 Static Loaded-Word Audit

Scanned Ubuntu 24.04 LTS shipped binaries with [`tools/lint_ext.py`](tools/lint_ext.py) (`--self-test`: **69 planted / 27 clean / 0 wrong**; `0` unknown instructions across all 33 OpenSSL/libsodium/mbedTLS symbols; full results in [`AUDIT_REPORT.md`](AUDIT_REPORT.md) and [`audit_results/summary.tsv`](audit_results/summary.tsv)):

| Library (Ubuntu 24.04) | Key Findings |
| --- | --- |
| **OpenSSL 3.0.13** | `ossl_x25519` (69 listed; 15 in-loop + 15 under-loop scalar pointer spills inside the 255-step ladder); `ecp_nistz256_point_add` (99 listed; **74** secret-limb loads into `P == Q` branches at `+0x322` [37] & `point_addx+0x308` [37], plus 1 public `OPENSSL_ia32cap_P` load at `+0x11`); `BN_mod_exp_mont_consttime` (2,503 full / 998 hot-path); `ossl_ed25519_sign` (5,243) |
| **libsodium 1.0.18** | Hand-written AVX `crypto_scalarmult_curve25519_sandy2x` (26 listed, **0 in-loop, 0 jumps** — epilogue restores only) vs. C-compiled `ref10` (62 listed, **14 in-loop, 11 under-loop**) |
| **mbedTLS 2.28.8** | Architectural constant-time bugs surfaced directly — `mpi_mul_hlp+0x363` secret-limb carry branch inside `mbedtls_mpi_exp_mod` (481) / `mbedtls_ecp_mul` (2,089), plus T-table `mbedtls_internal_aes_encrypt` (88, 37 in-loop) |
| **libgcrypt 1.10.3** | `_gcry_chacha20_amd64_avx2_blocks8` (1 `leave`) vs. `_gcry_mpi_powm` (3,057) and `_gcry_ecc_eddsa_sign` (5,718) |

---

## 2. Drop-In glibc `free()` Speculative-Coalescing Mitigations

### Rust Crate — [`padded-secret/`](padded-secret/)
- Zero-dependency `PaddedSecretBuf` & `PaddedSecretBox<T>` (including zero-stack-copy `new_in_place` and spare-capacity-wiping `from_vec`).
- `≥ 32 B` head + `≥ 8 B` tail `0x55` non-canonical guard zones rounded to `16k + 8` safely within `GlobalAlloc`'s owned `alloc_len`, volatile zeroization on `Drop`, `ct_eq`, and redacted `Debug`.
- **Verified:** **10/10** release tests, Miri `drop_zeroize` `3/3`, **250/250** repeated `--test-threads=2` `drop_zeroize` runs (serialized via `TEST_LOCK`), `0` clippy/rustdoc warnings.

### Single-Header C Library — [`c/padded_secret.h`](c/padded_secret.h)
- Portable ISO C99 / C11 / C17 / C2x / C++17 aligned allocation (`padded_secret_alloc_aligned` / `PADDED_SECRET_BOX_ALLOC` using standard `malloc()` with internal alignment padding for `_Alignas(>16)`) and overflow-safe guard verification.
- Under non-ASan `__GLIBC__` builds, queries `malloc_usable_size()` and claims the full chunk via in-place `realloc(raw, usable)` so the entire usable tail is poisoned (`0` glibc slack on non-ASan builds; under `__SANITIZE_ADDRESS__`, `padded_secret.h:108` skips the realloc-to-usable path and `test_padded_secret.c:201` skips the 2,048-allocation mixed-pool usable-size check, while `test_padded_secret.c:46-49` retains the 14-size `malloc_usable_size()` assertion under `__GLIBC__`).
- **Verified:** `test_padded_secret.c` exercises **2,048 mixed allocations and 64 over-aligned checks per run** plus `≥ 128 KiB` `mmap` chunks with `0` errors across strict `-std=c99..c2x -O2 -Wall -Wextra -Werror`, UBSan, ASan+UBSan, and Ubuntu 24.04 `_FORTIFY_SOURCE=3`. Separate Valgrind `ctgrind` harness `test_padded_secret_valgrind.c` ([`c/run_valgrind_ct.sh`](c/run_valgrind_ct.sh) with `--error-exitcode=42 --leak-check=full`, summary in [`audit_results/padded_secret_valgrind.log`](audit_results/padded_secret_valgrind.log)): `PASS` at GCC `-O2`, `-O3`, and `-DNDEBUG -O3`, positive controls exit `42`, `--tool=none` negative rejection exit `2`.

### Cloud Bare-Metal PoC Bundle — [`cloud-poc/`](cloud-poc/)
- Clean cross-platform `cloud_poc_bundle.tar.gz` (zero AppleDouble/xattr entries, smoke-tested on minimal Ubuntu 24.04) ready to copy to any native Linux Xeon, AMD EPYC (Zen 2–5), or AWS Graviton 3/4 host to measure live `BARE` (`malloc`/OpenSSL `BIGNUM`) vs. `PADDED` (`padded_secret.h`) Welch-`t` and cache-hit separation.

---

## Contents

| Path | Description |
| --- | --- |
| [`AUDIT_REPORT.md`](AUDIT_REPORT.md) | Full 39-symbol analysis, offending disassembly chains, & triage caveats |
| [`audit_results/`](audit_results/) | `summary.tsv`, `summary.json`, self-test logs, Valgrind summary log, & all 39 per-symbol outputs |
| [`tools/lint_ext.py`](tools/lint_ext.py), [`tools/run_audit.py`](tools/run_audit.py) | Minimal 3-rule OpenSSL Perlasm extension to [`upstream/lint.py`](upstream/lint.py) |
| [`padded-secret/`](padded-secret/) | Zero-dependency Rust mitigation crate |
| [`c/`](c/) | `padded_secret.h`, `test_padded_secret.c`, `test_padded_secret_valgrind.c`, & `run_valgrind_ct.sh` |
| [`cloud-poc/`](cloud-poc/) | Native Linux verification harness (`glibc_openssl_poc.c`, `run_cloud_poc.sh`, `cloud_poc_bundle.tar.gz`) |
| [`advisories/UPSTREAM_DISCLOSURES.md`](advisories/UPSTREAM_DISCLOSURES.md) | Upstream issue / RFC drafts (mbedTLS, OpenSSL, RustCrypto `zeroize`/`secrecy`) |

---

## Quick Reproduction

```sh
# Rust mitigation crate (clippy, rustdoc, 10/10 release tests)
(cd padded-secret && cargo clippy --all-targets -- -D warnings && RUSTDOCFLAGS="-D warnings" cargo doc --no-deps && cargo test --release)

# Single-header C mitigation tests (UBSan + Valgrind ctgrind at -O2/-O3/-DNDEBUG -O3)
(cd c && cc -std=c17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all test_padded_secret.c -o /tmp/test_ps && /tmp/test_ps && rm -f /tmp/test_ps)
./c/run_valgrind_ct.sh

# Static linter self-test (69 planted / 27 clean / 0 wrong)
python3 tools/lint_ext.py --self-test

# Cloud bare-metal live timing verification (on Ubuntu 24.04 AWS c7a / c7i / c7g or Hetzner Zen 4)
scp cloud-poc/cloud_poc_bundle.tar.gz user@cloud-host:~
ssh user@cloud-host 'mkdir -p poc && tar xzf cloud_poc_bundle.tar.gz -C poc && sudo apt-get update && sudo apt-get install -y gcc libssl-dev && ./poc/cloud-poc/run_cloud_poc.sh --trials 60000'
```

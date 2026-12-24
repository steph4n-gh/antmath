# x86-64 Zen 3/4/5 Crypto Audit & glibc `free()` Speculative-Coalescing Mitigation

Independent static audit, drop-in Rust/C mitigations, and bare-metal verification kit built on Anthropic's `crypto-notes` [`000004`](https://github.com/anthropics/crypto-notes) (MIT / CC0 1.0).

## Headline Results

1. **A conservative loaded-word rule flagged all 39 selected x86-64 entry points** across Ubuntu 24.04 LTS's shipped **OpenSSL 3.0.13**, **libsodium 1.0.18**, **mbedTLS 2.28.8**, and **libgcrypt 1.10.3** (0 of 39 fully clean; **11 of 39 have 0 in-loop and 0 under-loop hits**; [`AUDIT_REPORT.md`](AUDIT_REPORT.md), [`audit_results/summary.tsv`](audit_results/summary.tsv)):
   - **OpenSSL 3.0.13:** `ossl_x25519` (69 listed; 15 in-loop + 15 under-loop scalar pointer spills inside the 255-step ladder), `ecp_nistz256_point_add` (99 listed; **74** secret-limb loads into `P == Q` branches at `+0x322` [37] & `point_addx+0x308` [37], plus 1 public `OPENSSL_ia32cap_P` load at `+0x11`), `BN_mod_exp_mont_consttime` (2,503 full / 998 hot-path), `ossl_ed25519_sign` (5,243).
   - **libsodium 1.0.18:** hand-written AVX `crypto_scalarmult_curve25519_sandy2x` (26 listed, **0 in-loop, 0 jumps** — epilogue restores only) vs C-compiled `ref10` (62 listed, **14 in-loop, 11 under-loop**).
   - **mbedTLS 2.28.8:** architectural constant-time bugs surfaced directly — `mpi_mul_hlp+0x363` secret-limb carry branch inside `mbedtls_mpi_exp_mod` (481) / `mbedtls_ecp_mul` (2,089), plus T-table `mbedtls_internal_aes_encrypt` (88, 37 in-loop).
   - **libgcrypt 1.10.3:** `_gcry_chacha20_amd64_avx2_blocks8` (1 `leave`) vs `_gcry_mpi_powm` (3,057) and `_gcry_ecc_eddsa_sign` (5,718).
2. **Drop-in glibc `free()` live-heap speculative-coalescing mitigations:**
   - **Rust crate** ([`padded-secret/`](padded-secret/)): zero-dependency `PaddedSecretBuf` & `PaddedSecretBox<T>` (including zero-stack-copy `new_in_place` and spare-capacity-wiping `from_vec`) with $\ge 32\text{ B}$ head + $\ge 8\text{ B}$ tail `0x55` non-canonical guard zones rounded to `16k + 8` safely within `GlobalAlloc`'s owned `alloc_len`, volatile zeroization on `Drop`, `ct_eq`, redacted `Debug` (**10/10** release tests, **250/250** repeated `--test-threads=2` `drop_zeroize` runs [serialized via `TEST_LOCK`], 0 clippy/doc warnings).
   - **Single-header C library** ([`c/padded_secret.h`](c/padded_secret.h)): portable ISO C99/C11/C17/C2x/C++ aligned allocation (`padded_secret_alloc_aligned` / `PADDED_SECRET_BOX_ALLOC` using standard `malloc()` with internal alignment padding for `_Alignas(>16)`), overflow-safe guard verification, and under non-ASan `__GLIBC__` builds queries `malloc_usable_size()` + claims the full chunk via in-place `realloc(raw, usable)` so the entire usable tail is poisoned (`test_padded_secret.c` exercises **2,048 mixed allocations and 64 over-aligned checks per run**, plus $\ge 128\text{ KiB}$ `mmap` chunks — `0` glibc slack on non-ASan builds [under `__SANITIZE_ADDRESS__`, `padded_secret.h:108` skips the realloc-to-usable path and `test_padded_secret.c:201` skips the 2,048-allocation mixed-pool usable-size check, while `test_padded_secret.c:46-49` retains the 14-size `malloc_usable_size()` assertion under `__GLIBC__`] and `0` errors across strict `-std=c99..c2x -O2 -Wall -Wextra -Werror`, UBSan, ASan, and Ubuntu 24.04 `_FORTIFY_SOURCE=3` runs; separate Valgrind `ctgrind` harness `test_padded_secret_valgrind.c` run via `c/run_valgrind_ct.sh` with `--error-exitcode=42 --leak-check=full` and verdict/exit-code summary logged in [`audit_results/padded_secret_valgrind.log`](audit_results/padded_secret_valgrind.log) at GCC `-O2`, `-O3`, and `-DNDEBUG -O3`, positive controls exit `42`, `--tool=none` negative rejection exit `2`).
3. **One-command cloud bare-metal PoC bundle ([`cloud-poc/`](cloud-poc/)):** Clean cross-platform `cloud_poc_bundle.tar.gz` (zero AppleDouble/xattr entries, smoke-tested cleanly on minimal Ubuntu 24.04) ready to copy to any native Linux Xeon, AMD EPYC (Zen 2–5), or AWS Graviton 3/4 host to capture live `BARE` (`malloc`/OpenSSL `BIGNUM`) vs `PADDED` (`padded_secret.h`) Welch-$t$ and cache-hit separation.

## Scope & Explicit Non-Claims

- **Conservative static rule ≠ proven remote exploit:** Flagging a loaded word under `000004`'s conservative rule shows that the compiled binary does not insert `lfence` or 8-byte vector reloads on stack/register reloads; it does **not** prove remote exploitability against production OpenSSL, libsodium, mbedTLS, or libgcrypt deployments (many hits are cold epilogue restores or public pointers; 11 of 39 symbols have 0 in-loop/under-loop hits).
- **No bare-metal Zen 3/4/5 hardware timing capture yet:** `cloud-poc/cloud_poc_bundle.tar.gz` has been smoke-tested on Ubuntu 24.04 in Docker, **not** yet executed on native bare-metal Zen 3/4/5 or Xeon silicon to collect live `BARE` vs `PADDED` timing curves.

## Contents

- [`AUDIT_REPORT.md`](AUDIT_REPORT.md) — full 39-symbol analysis, exact offending disassembly chains, and honest triage caveats
- [`audit_results/`](audit_results/) — machine-readable `summary.tsv`, `summary.json`, self-test logs, and all 39 raw per-symbol outputs
- [`tools/lint_ext.py`](tools/lint_ext.py) & [`tools/run_audit.py`](tools/run_audit.py) — minimal 3-rule OpenSSL Perlasm extension to [`upstream/lint.py`](upstream/lint.py) (0 unknown instructions across all 33 OpenSSL/libsodium/mbedTLS symbols)
- [`padded-secret/`](padded-secret/) — zero-dependency Rust crate (`cargo test --release`: 10/10 passed, 250/250 repeated `--test-threads=2` `drop_zeroize` runs [serialized via `TEST_LOCK`], clippy/rustdoc clean)
- [`c/padded_secret.h`](c/padded_secret.h), [`c/test_padded_secret.c`](c/test_padded_secret.c), [`c/test_padded_secret_valgrind.c`](c/test_padded_secret_valgrind.c) & [`c/run_valgrind_ct.sh`](c/run_valgrind_ct.sh) — single-header C implementation, UBSan test suite, and Valgrind `ctgrind` constant-time verification harness ([`audit_results/padded_secret_valgrind.log`](audit_results/padded_secret_valgrind.log))
- [`cloud-poc/`](cloud-poc/) — native Linux verification harness (`glibc_openssl_poc.c`, `run_cloud_poc.sh`, `cloud_poc_bundle.tar.gz`)
- [`advisories/UPSTREAM_DISCLOSURES.md`](advisories/UPSTREAM_DISCLOSURES.md) — ready-to-review upstream issue / RFC drafts (mbedTLS, OpenSSL, RustCrypto `zeroize`/`secrecy`)

## Quick Reproduction

```sh
# Rust mitigation crate (clippy, rustdoc, 10/10 release tests)
(cd padded-secret && cargo clippy --all-targets -- -D warnings && RUSTDOCFLAGS="-D warnings" cargo doc --no-deps && cargo test --release)

# Single-header C mitigation tests (UBSan + Valgrind ctgrind at -O2/-O3)
(cd c && clang -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all test_padded_secret.c -o /tmp/test_ps && /tmp/test_ps && rm -f /tmp/test_ps)
./c/run_valgrind_ct.sh

# Cloud bare-metal live timing verification (on Ubuntu 24.04 AWS c7a / c7i / c7g or Hetzner Zen 4)
scp cloud-poc/cloud_poc_bundle.tar.gz user@cloud-host:~
ssh user@cloud-host 'mkdir -p poc && tar xzf cloud_poc_bundle.tar.gz -C poc && sudo apt-get update && sudo apt-get install -y gcc libssl-dev && ./poc/cloud-poc/run_cloud_poc.sh --trials 60000'
```

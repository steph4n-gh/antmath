# Static x86-64 Zen 3/4/5 Loaded-Word Side-Channel Audit of Production Cryptographic Libraries

## 1. Executive Summary

We applied Anthropic's x86-64 static loaded-word verifier ([`upstream/lint.py`](upstream/lint.py), from `crypto-notes` `000004`) and a minimal 3-rule extension ([`tools/lint_ext.py`](tools/lint_ext.py)) across **39 real compiled x86-64 cryptographic routines** from **four production libraries** shipped in Ubuntu 24.04 (`x86_64`, `glibc 2.39`, `gcc 13.3.0`, `binutils 2.42`):

- **OpenSSL 3.0.13** (`libcrypto.a` / `libcrypto.so.3`) — 14 symbols + isolated `BN_mod_exp_mont_consttime` hot-path audit
- **libsodium 1.0.18** (`libsodium.a` / `libsodium.so.23.3.0`) — 10 symbols
- **mbedTLS 2.28.8** (`libmbedcrypto.a` / `libmbedcrypto.so.2.28.8`) — 9 symbols
- **libgcrypt 1.10.3** (`libgcrypt.a` / `libgcrypt.so.20.4.3`) — 6 symbols

### Headline Findings

1. **Upstream and extension self-tests verified 100% on `linux/amd64`:** `upstream/lint.py --self-test` passes **66 planted violations, 23 clean cases, 0 wrong answers** ([`audit_results/self_test.txt`](audit_results/self_test.txt)), and `tools/lint_ext.py --self-test` passes **69 planted violations, 27 clean cases, 0 wrong answers** (including regression cases for legacy `cvtsi2sd`/`cvtsi2ss` partial-register writes, VEX `vcvtsi2sd`, `vcvtsd2si`, `rdrand`/`rdseed`, and `repz ret`; [`audit_results/lint_ext_self_test.txt`](audit_results/lint_ext_self_test.txt)).
2. **A conservative loaded-word rule flagged all 39 selected x86-64 entry points across four Ubuntu 24.04 static-library packages (0 of 39 fully clean; 11 of 39 have 0 in-loop and 0 under-loop hits).** Not a single selected routine in Ubuntu 24.04's OpenSSL, libsodium, mbedTLS, or libgcrypt inserts `lfence` or 8-byte vector reloads (`vmovq`/`vpbroadcastq`) on scalar stack spills and callee-saved register restores.
3. **Sharp split between hand-written vectorized assembly and C-compiled ECC/BigNum code:**
   - Hand-written vectorized kernels are remarkably close to clean (11 of 39 symbols have **0 in-loop and 0 under-loop** hits): OpenSSL `aesni_encrypt` (**1** listed), `rsaz_1024_mul_avx2` (**6** epilogue restores only, 0 in loops), `aesni_ctr32_encrypt_blocks` (**4**), libgcrypt `_gcry_chacha20_amd64_avx2_blocks8` (**1** `leave`), libsodium `crypto_core_ed25519_scalar_mul` (**7**, 0 in loops), and libsodium `crypto_scalarmult_curve25519_sandy2x` (**26**, 0 in loops, 0 jumps).
   - C-compiled constant-time ladders and BigNum implementations emit massive numbers of in-loop scalar stack/pointer reloads: OpenSSL `ossl_x25519` (**69** listed, 30 in/under the 255-step Montgomery ladder), libsodium `crypto_scalarmult_curve25519_ref10` (**62** listed, 25 in/under the ladder — vs **0** in loops for `sandy2x`), OpenSSL `BN_mod_exp_mont_consttime` (**998** listed inside the isolated hot path excluding `ERR_`/`BIO_`/`CRYPTO_` helpers), and mbedTLS `mbedtls_ecp_mul` (**2,089** listed) / `mbedtls_rsa_private` (**773** listed).
4. **Architectural constant-time defects surfaced alongside microarchitectural Zen 3/4/5 reloads:**
   - **mbedTLS 2.28.8 `mpi_mul_hlp`** (called in loops by both `mbedtls_mpi_exp_mod` and `mbedtls_ecp_mul`) branches directly on the secret-limb multiplication carry (`test rcx, rcx; je +0x381` and carry-propagation loop `jne +0x368`).
   - **mbedTLS 2.28.8 `mbedtls_internal_aes_encrypt`** (non-AES-NI fallback) performs classic secret-indexed 1 KiB T-table lookups (`mov r8d, DWORD PTR [r13+r8*4]`, 64 address sinks, 37 in-loop).
   - **OpenSSL 3.0.13 `ecp_nistz256_point_add`** branches on OR'd secret Jacobian intermediate limbs (`or r12, r8; or r12, r9; ds jne +0x340`) to handle the `P == Q` point-doubling exceptional case (**74** secret-limb loads flow into `ecp_nistz256_point_add+0x322` [37] and `ecp_nistz256_point_addx+0x308` [37]; the 75th listed jump sink is the public CPU feature-flag load `OPENSSL_ia32cap_P` at `+0x5 -> +0x11`).

---

## 2. Background: The Zen 3/4/5 Loaded-Word Rule

As established in Anthropic's `crypto-notes` `000004` (`writeup/5-constant-time.md` and `reload_RESULTS.md`), AMD Zen 3 and Zen 4 (and Zen 5) exhibit timing leaks when a **scalar** load (`mov`, `pop`, `add`, `cmp`, etc.) or wide (>8-byte) vector load into a general-purpose register or CPU flags reaches a **memory address**, **branch/jump**, or **caller-visible callee-saved register** without an intervening `lfence` or 8-byte vector reload (`vmovq` / `vpbroadcastq` from a clean slot).

Crucially, **this rule applies even when the spilled stack slot holds a public pointer** (e.g., a frame pointer, loop buffer pointer, or saved `rbx`/`r12`–`r15`): on Zen 3/4, load-store-queue aliasing (4 KiB-aliased store-to-load forwarding, `alias` and `queue` modes) can transiently forward a **secret word** stored elsewhere on the stack or heap into a scalar pointer reload. When the reloaded register is immediately dereferenced as an address, the transient access can cross a cache line or trigger microarchitectural contention (observed in 19 of 185 placements on Zen 3/4 in `reload_RESULTS.md`, and eliminated completely — 0 of 730 placements — when enforcing the `lint.py` rule via 8-byte vector reloads or `lfence`).

---

## 3. Methodology & Tooling Verification

### Environment (`linux/amd64` Docker: `antmath-ct-audit:amd64`)

Recorded in [`audit_results/env_versions.txt`](audit_results/env_versions.txt):

| Component | Exact Version |
|---|---|
| OS / Arch | Ubuntu 24.04 (`x86_64`) |
| glibc | `Ubuntu GLIBC 2.39-0ubuntu8.13` |
| GCC / Binutils | `gcc 13.3.0`, `GNU objdump 2.42` |
| OpenSSL | `libssl3t64` / `libssl-dev` `3.0.13-0ubuntu3.18` |
| libsodium | `libsodium23` / `libsodium-dev` `1.0.18-1ubuntu0.24.04.1` |
| mbedTLS | `libmbedcrypto7t64` / `libmbedtls-dev` `2.28.8-1` |
| libgcrypt | `libgcrypt20` / `libgcrypt20-dev` `1.10.3-2ubuntu0.2` |

### Why Unstripped Static-Archive Linked ELFs + `tools/lint_ext.py`

1. **Stripped `.so` vs Unstripped `.a` Linked ELF:** Ubuntu's shipped `.so` files strip `.symtab`, hiding internal assembly routines (e.g., `sha256_block_data_order`, `ecp_nistz256_points_mul`, `crypto_scalarmult_curve25519_sandy2x`) and local `.text` data labels (`AES_Te`). Linking the exact shipped Ubuntu static archives (`libcrypto.a`, `libsodium.a`, `libmbedcrypto.a`, `libgcrypt.a`) via `cc -nostdlib -static -no-pie -Wl,-e,0,-z,noexecstack,--unresolved-symbols=ignore-all -Wl,--whole-archive <lib>.a -Wl,--no-whole-archive` preserves every internal routine symbol name while auditing the exact pre-compiled Ubuntu x86-64 machine code.
2. **Minimal 3-Rule Extension (`tools/lint_ext.py`, keeping `upstream/lint.py` untouched):** Running `upstream/lint.py` on OpenSSL revealed three real x86-64 instruction forms not in the original script:
   - **`repz ret` (`f3 c3`) normalization to `ret`:** OpenSSL's CRYPTOGAMS Perlasm scripts emit `repz ret` (an AMD K8/K10 branch-predictor workaround) immediately before inline `.asciz` signature strings and constant tables in `.text`. Because `upstream/lint.py` did not recognize `repz ret` as a return, it fell straight through into embedded ASCII strings (`"AES for x86_64, CRYPTOGAMS..."`), producing bogus `(bad)`, `femms`, `ins`/`outs`, and `rex.*` unknown-instruction errors. Normalizing `repz ret`/`rep ret` to `ret` eliminated every fallthrough artifact (`aesni_encrypt`: 3,494 insns / 34 unknowns -> **17 insns / 0 unknowns**).
   - **`rdrand` / `rdseed`:** Added to `FLAGS` (`COZ`) and `WHOLE` (hardware RNG instructions writing destination + flags with no memory load).
   - **`v?cvtt?[ps][sd]2si` and `v?cvtsi2[ps][sd]`:** Added to `VECTOR` (faithfully propagating taint from vector/memory sources to GPR sinks). Only 3-operand VEX `vcvtsi2[ps][sd]` and scalar-output `v?cvtt?[ps][sd]2si` are added to `VECTOR_WHOLE`; legacy 2-operand SSE `cvtsi2[ps][sd]` is intentionally kept **out** of `VECTOR_WHOLE` because it preserves the upper lanes of the destination XMM register (matching `upstream/lint.py` bit-for-bit on partial-register XMM taint tests).
3. **Verification of `tools/lint_ext.py`:**
   - `python3 upstream/lint.py --self-test` -> `lint.py: 66 planted violations, 23 clean cases, 0 wrong answers`
   - `python3 tools/lint_ext.py --self-test` -> `lint.py: 69 planted violations, 27 clean cases, 0 wrong answers`
   - Byte-for-byte output parity confirmed via `diff -u` against `upstream/lint.py` on `libsodium` (`crypto_scalarmult_curve25519_sandy2x`), `mbedtls` (`mbedtls_internal_aes_encrypt`), and legacy `cvtsi2sd`/`cvtsi2ss` taint-preservation probes.
   - All **33 symbols** across OpenSSL, libsodium, and mbedTLS completed with **`0` unknown instructions**.

---

## 4. Full Audit Results by Library and Symbol

Raw per-symbol outputs are stored in [`audit_results/`](audit_results/) (`audit_results/summary.tsv`, `audit_results/summary.json`, and `audit_results/<lib>/<symbol>.txt`).

### 4.1 OpenSSL 3.0.13 (`libcrypto.a`)

| Symbol | Insns | Listed | In Loop | Under Loop | Once | Addr Sinks | Jump Sinks | Call Sinks | Ret Sinks | Unk | Raw Log |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `aesni_encrypt` | 17 | **1** | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | [aesni_encrypt.txt](audit_results/openssl/aesni_encrypt.txt) |
| `aesni_ctr32_encrypt_blocks` | 563 | **4** | 0 | 0 | 4 | 1 | 3 | 0 | 1 | 0 | [aesni_ctr32_encrypt_blocks.txt](audit_results/openssl/aesni_ctr32_encrypt_blocks.txt) |
| `rsaz_1024_mul_avx2` | 477 | **6** | 0 | 0 | 6 | 0 | 0 | 0 | 6 | 0 | [rsaz_1024_mul_avx2.txt](audit_results/openssl/rsaz_1024_mul_avx2.txt) |
| `ecp_nistz256_mul_mont` | 313 | **7** | 0 | 0 | 7 | 0 | 1 | 0 | 6 | 0 | [ecp_nistz256_mul_mont.txt](audit_results/openssl/ecp_nistz256_mul_mont.txt) |
| `ChaCha20_ctr32` | 2,877 | **10** | 3 | 0 | 7 | 2 | 2 | 0 | 6 | 0 | [ChaCha20_ctr32.txt](audit_results/openssl/ChaCha20_ctr32.txt) |
| `sha256_block_data_order_avx2` | 1,219 | **12** | 5 | 0 | 7 | 4 | 3 | 0 | 7 | 0 | [sha256_block_data_order_avx2.txt](audit_results/openssl/sha256_block_data_order_avx2.txt) |
| `sha256_block_data_order` | 4,859 | **45** | 14 | 0 | 31 | 10 | 12 | 0 | 28 | 0 | [sha256_block_data_order.txt](audit_results/openssl/sha256_block_data_order.txt) |
| `bn_mul_mont` | 1,967 | **49** | 14 | 0 | 35 | 13 | 17 | 0 | 28 | 0 | [bn_mul_mont.txt](audit_results/openssl/bn_mul_mont.txt) |
| `ossl_x25519` | 2,312 | **69** | 15 | 15 | 39 | 49 | 23 | 2 | 20 | 0 | [ossl_x25519.txt](audit_results/openssl/ossl_x25519.txt) |
| `ecp_nistz256_point_add` | 1,680 | **99** | 0 | 0 | 99 | 0 | 75 | 0 | 24 | 0 | [ecp_nistz256_point_add.txt](audit_results/openssl/ecp_nistz256_point_add.txt) |
| `ossl_ecdsa_sign_sig` | 6,554 | **989** | 322 | 659 | 8 | 603 | 688 | 268 | 60 | 0 | [ossl_ecdsa_sign_sig.txt](audit_results/openssl/ossl_ecdsa_sign_sig.txt) |
| `ecp_nistz256_points_mul` | 13,146 | **1,689** | 441 | 1,134 | 114 | 1,058 | 1,125 | 419 | 95 | 0 | [ecp_nistz256_points_mul.txt](audit_results/openssl/ecp_nistz256_points_mul.txt) |
| `BN_mod_exp_mont_consttime` *(full)* | 23,491 | **2,503** | 582 | 1,546 | 375 | 1,779 | 1,578 | 675 | 7 | 0 | [BN_mod_exp_mont_consttime.txt](audit_results/openssl/BN_mod_exp_mont_consttime.txt) |
| `BN_mod_exp_mont_consttime` *(hot path, `--outside`)* | 13,598 | **998** | — | — | — | — | — | — | — | 0 | [BN_mod_exp_mont_consttime_hotpath.txt](audit_results/openssl/BN_mod_exp_mont_consttime_hotpath.txt) |
| `ossl_ed25519_sign` | 38,074 | **5,243** | 1,529 | 3,714 | 0 | 3,496 | 4,102 | 2,267 | 260 | 0 | [ossl_ed25519_sign.txt](audit_results/openssl/ossl_ed25519_sign.txt) |

*Note on `BN_mod_exp_mont_consttime` hot-path isolation:* Passing `--outside "ERR_|CRYPTO_|BIO_|ENGINE_|OPENSSL_sk_|BN_CTX_|bn_expand|ossl_bn_ctx|BN_MONT_CTX_set"` excludes cold allocation/error helpers while retaining the full cryptographic hot path; **998** loads remain listed across `bn_mod_exp_mont_fixed_top` (161), `bn_mul_recursive` (80), `bn_div_fixed_top` (64), `MOD_EXP_CTIME_COPY_FROM_PREBUF` (21), `bn_mul_mont_fixed_top` (19), `RSAZ_512_mod_exp` (17), `bn_mulx4x_mont` (15), and `RSAZ_1024_mod_exp_avx2` (14).

### 4.2 libsodium 1.0.18 (`libsodium.a`)

| Symbol | Insns | Listed | In Loop | Under Loop | Once | Addr Sinks | Jump Sinks | Call Sinks | Ret Sinks | Unk | Raw Log |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `crypto_core_ed25519_scalar_mul` | 1,403 | **7** | 0 | 0 | 7 | 1 | 0 | 0 | 6 | 0 | [crypto_core_ed25519_scalar_mul.txt](audit_results/libsodium/crypto_core_ed25519_scalar_mul.txt) |
| `crypto_core_hchacha20` | 170 | **8** | 1 | 0 | 7 | 1 | 1 | 0 | 6 | 0 | [crypto_core_hchacha20.txt](audit_results/libsodium/crypto_core_hchacha20.txt) |
| `crypto_scalarmult_curve25519_sandy2x_base` | 1,979 | **23** | 0 | 0 | 23 | 18 | 0 | 0 | 10 | 0 | [crypto_scalarmult_curve25519_sandy2x_base.txt](audit_results/libsodium/crypto_scalarmult_curve25519_sandy2x_base.txt) |
| `crypto_scalarmult_curve25519_sandy2x` | 2,255 | **26** | 0 | 0 | 26 | 21 | 0 | 0 | 10 | 0 | [crypto_scalarmult_curve25519_sandy2x.txt](audit_results/libsodium/crypto_scalarmult_curve25519_sandy2x.txt) |
| `crypto_onetimeauth_poly1305_donna` | 482 | **29** | 1 | 0 | 28 | 15 | 11 | 3 | 11 | 0 | [crypto_onetimeauth_poly1305_donna.txt](audit_results/libsodium/crypto_onetimeauth_poly1305_donna.txt) |
| `crypto_scalarmult_curve25519_ref10` | 1,533 | **62** | 14 | 11 | 37 | 50 | 3 | 0 | 12 | 0 | [crypto_scalarmult_curve25519_ref10.txt](audit_results/libsodium/crypto_scalarmult_curve25519_ref10.txt) |
| `crypto_aead_chacha20poly1305_ietf_encrypt` | 1,013 | **129** | 32 | 0 | 97 | 31 | 96 | 25 | 29 | 0 | [crypto_aead_chacha20poly1305_ietf_encrypt.txt](audit_results/libsodium/crypto_aead_chacha20poly1305_ietf_encrypt.txt) |
| `crypto_aead_chacha20poly1305_ietf_decrypt` | 1,161 | **141** | 32 | 0 | 109 | 35 | 99 | 32 | 23 | 0 | [crypto_aead_chacha20poly1305_ietf_decrypt.txt](audit_results/libsodium/crypto_aead_chacha20poly1305_ietf_decrypt.txt) |
| `crypto_scalarmult_curve25519_ref10_base` | 2,587 | **175** | 36 | 58 | 81 | 144 | 11 | 21 | 7 | 0 | [crypto_scalarmult_curve25519_ref10_base.txt](audit_results/libsodium/crypto_scalarmult_curve25519_ref10_base.txt) |
| `crypto_sign_ed25519_detached` | 7,879 | **397** | 70 | 68 | 259 | 241 | 180 | 70 | 22 | 0 | [crypto_sign_ed25519_detached.txt](audit_results/libsodium/crypto_sign_ed25519_detached.txt) |

### 4.3 mbedTLS 2.28.8 (`libmbedcrypto.a`)

| Symbol | Insns | Listed | In Loop | Under Loop | Once | Addr Sinks | Jump Sinks | Call Sinks | Ret Sinks | Unk | Raw Log |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `mbedtls_aesni_crypt_ecb` | 28 | **2** | 0 | 0 | 2 | 1 | 1 | 0 | 0 | 0 | [mbedtls_aesni_crypt_ecb.txt](audit_results/mbedtls/mbedtls_aesni_crypt_ecb.txt) |
| `mbedtls_poly1305_update` | 329 | **14** | 1 | 0 | 13 | 6 | 6 | 1 | 6 | 0 | [mbedtls_poly1305_update.txt](audit_results/mbedtls/mbedtls_poly1305_update.txt) |
| `mbedtls_internal_aes_encrypt` *(T-table)* | 405 | **88** | 37 | 0 | 51 | 64 | 5 | 0 | 22 | 0 | [mbedtls_internal_aes_encrypt.txt](audit_results/mbedtls/mbedtls_internal_aes_encrypt.txt) |
| `mbedtls_chacha20_crypt` | 721 | **90** | 11 | 31 | 48 | 39 | 57 | 3 | 16 | 0 | [mbedtls_chacha20_crypt.txt](audit_results/mbedtls/mbedtls_chacha20_crypt.txt) |
| `mbedtls_internal_sha256_process` | 1,036 | **93** | 67 | 0 | 26 | 10 | 4 | 1 | 79 | 0 | [mbedtls_internal_sha256_process.txt](audit_results/mbedtls/mbedtls_internal_sha256_process.txt) |
| `mbedtls_mpi_exp_mod` | 2,684 | **481** | 172 | 174 | 135 | 262 | 333 | 158 | 6 | 0 | [mbedtls_mpi_exp_mod.txt](audit_results/mbedtls/mbedtls_mpi_exp_mod.txt) |
| `mbedtls_rsa_private` | 4,480 | **773** | 287 | 318 | 168 | 434 | 561 | 324 | 9 | 0 | [mbedtls_rsa_private.txt](audit_results/mbedtls/mbedtls_rsa_private.txt) |
| `mbedtls_ecp_mul` | 16,570 | **2,089** | 430 | 1,620 | 39 | 1,642 | 1,812 | 1,363 | 13 | 0 | [mbedtls_ecp_mul.txt](audit_results/mbedtls/mbedtls_ecp_mul.txt) |
| `mbedtls_ecdsa_sign` | 17,592 | **2,253** | 445 | 1,699 | 109 | 1,766 | 1,951 | 1,477 | 1,067 | 0 | [mbedtls_ecdsa_sign.txt](audit_results/mbedtls/mbedtls_ecdsa_sign.txt) |

### 4.4 libgcrypt 1.10.3 (`libgcrypt.a`, bonus 4th library)

| Symbol | Insns | Listed | In Loop | Under Loop | Once | Addr Sinks | Jump Sinks | Call Sinks | Ret Sinks | Unk | Raw Log |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `_gcry_chacha20_amd64_avx2_blocks8` | 309 | **1** | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 0 | [_gcry_chacha20_amd64_avx2_blocks8.txt](audit_results/libgcrypt/_gcry_chacha20_amd64_avx2_blocks8.txt) |
| `_gcry_aes_aesni_encrypt` | 41 | **1** | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | [_gcry_aes_aesni_encrypt.txt](audit_results/libgcrypt/_gcry_aes_aesni_encrypt.txt) |
| `_gcry_sha256_transform_amd64_avx2` | 1,306 | **13** | 6 | 0 | 7 | 4 | 4 | 0 | 7 | 0 | [_gcry_sha256_transform_amd64_avx2.txt](audit_results/libgcrypt/_gcry_sha256_transform_amd64_avx2.txt) |
| `_gcry_aes_aesni_ctr_enc` | 502 | **14** | 8 | 0 | 6 | 0 | 12 | 0 | 2 | 0 | [_gcry_aes_aesni_ctr_enc.txt](audit_results/libgcrypt/_gcry_aes_aesni_ctr_enc.txt) |
| `_gcry_mpi_powm` | 23,664 | **3,057** | 753 | 2,186 | 118 | 1,781 | 1,916 | 1,071 | 144 | 19* | [_gcry_mpi_powm.txt](audit_results/libgcrypt/_gcry_mpi_powm.txt) |
| `_gcry_ecc_eddsa_sign` | 38,029 | **5,718** | 1,606 | 3,910 | 202 | 3,511 | 4,001 | 2,217 | 96 | 19* | [_gcry_ecc_eddsa_sign.txt](audit_results/libgcrypt/_gcry_ecc_eddsa_sign.txt) |

*\*In libgcrypt's `_gcry_mpi_powm` and `_gcry_ecc_eddsa_sign`, the 19 unknown locations are VIA PadLock's `xstore-rng` instruction and switch-table data bytes on a cold random-pool initialization path.*

---

## 5. Exact Offending Instruction Chains (Verified Disassembly)

### Chain 1 — OpenSSL `ossl_x25519`: In-Loop Scalar Spill Reloads in Secret Montgomery Ladder (**HIGH — Secret Hot Path**)

Inside the 255-iteration X25519 scalar multiplication loop (`x25519_scalar_mult`), GCC spills field-coordinate pointers to `[rbp-0x278]`..`[rbp-0x2a0]` and reloads them with plain scalar `mov` before immediately dereferencing them; every call to `x25519_fe51_sqr` and `x25519_fe64_sqr` under the loop also restores all six callee-saved registers via scalar `mov` without `lfence` or `vmovq`:

```asm
; x25519_scalar_mult (inside 255-iteration secret-scalar Montgomery ladder)
+0x246: mov    r9, QWORD PTR [rbp-0x278]   ; <-- LISTED (in a loop): scalar reload from stack spill
...
+0x26b: mov    rdx, QWORD PTR [r9]         ; <-- SINK (address): immediate dereference without lfence/vmovq

; x25519_fe51_sqr (called every ladder step; same pattern in x25519_fe64_sqr+0x17b..+0x194)
+0x1af: mov    r15, QWORD PTR [rsp+0x28]   ; <-- LISTED (under a loop): reaches address at x25519_fe51_sqr+0xf
+0x1b4: mov    r14, QWORD PTR [rsp+0x30]   ; <-- LISTED (under a loop): reaches address at x25519_fe51_mul+0x12
+0x1b9: mov    r13, QWORD PTR [rsp+0x38]   ; <-- LISTED (under a loop): reaches address at x25519_fe51_sqr+0x19c
+0x1be: mov    r12, QWORD PTR [rsp+0x40]   ; <-- LISTED (under a loop): reaches address at x25519_fe51_mul+0x12
+0x1c3: mov    rbx, QWORD PTR [rsp+0x48]   ; <-- LISTED (under a loop): reaches address at x25519_fe51_mul+0xf
+0x1c8: mov    rbp, QWORD PTR [rsp+0x50]   ; <-- LISTED (under a loop): reaches address at x25519_scalar_mult+0x44a
+0x1cd: lea    rsp, [rsp+0x58]
+0x1d2: repz ret
```

**Why this matters on Zen 3/4/5:** Even though `[rbp-0x278]` and `[rsp+0x28..0x50]` hold public pointers, these scalar reloads execute hundreds of times adjacent to secret limb stores in the same Montgomery ladder frame. Under 4 KiB store-to-load aliasing, Zen 3/4 can transiently forward a secret coordinate word into `r9` / `r15`..`rbp` and immediately issue a load from that secret word as an address.

### Chain 2 — OpenSSL `ecp_nistz256_point_add`: Secret Limb Flow into `P == Q` Branch (**Secret Hot Path**)

In NIST P-256 Jacobian point addition, **74** secret coordinate loads across `__ecp_nistz256_mul_montq`, `__ecp_nistz256_sub_fromq`, `__ecp_nistz256_mul_montx`, `__ecp_nistz256_sub_fromx`, and `ecp_nistz256_point_add` (`movdqu`, `mul`/`mulx QWORD PTR [rsi]`, `sbb`) flow directly into the `P == Q` doubling fallback branches (**37** into `ecp_nistz256_point_add+0x322` and **37** into the ADX/BMI2 variant `ecp_nistz256_point_addx+0x308`; the 75th listed jump sink is the public CPU feature-flag check `and ecx, DWORD PTR [rip+...]` at `+0x5 -> +0x11`):

```asm
; ecp_nistz256_point_add
+0x2f3: call   __ecp_nistz256_mul_montq    ; loads secret Jacobian limbs via mul [rsi] / mov [rbx+...]
+0x304: call   __ecp_nistz256_sub_fromq    ; subtracts secret limbs via sbb r12..r9, [rbx+...]
+0x309: or     r12, r13
+0x30c: or     r12, r8
+0x30f: or     r12, r9
+0x312: movq   r8, xmm2
+0x317: movq   r9, xmm3
+0x31c: or     r12, r8
+0x31f: or     r12, r9                     ; sets ZF from secret H || R limbs
+0x322: ds jne ecp_nistz256_point_add+0x340 ; <-- SINK (jump): 37 secret-limb loads here (+37 in point_addx+0x308)
...
+0x336: jmp    ecp_nistz256_point_double+0x28
```

### Chain 3 — libsodium `crypto_scalarmult_curve25519_ref10` vs `sandy2x` (**Architectural Contrast**)

In libsodium's C-compiled `ref10` ladder (`crypto_scalarmult_curve25519_ref10.part.0`), GCC emits 14 in-loop scalar stack reloads of field-element pointers on every bit of the 255-bit secret scalar:

```asm
; crypto_scalarmult_curve25519_ref10.part.0 (inside 255-step secret ladder)
+0x13b: mov    rdi, QWORD PTR [rbp-0x1b0]  ; <-- LISTED (in a loop): reloaded scalar-byte buffer ptr
+0x152: mov    r13, QWORD PTR [rbp-0x198]  ; <-- LISTED (in a loop): reaches address at fe25519_cswap+0x7
+0x15b: movzx  eax, BYTE PTR [rdi+rax*1]   ; <-- SINK (address): dereferences rdi from +0x13b
+0x15f: mov    rdi, QWORD PTR [rbp-0x188]  ; <-- LISTED (in a loop): reaches address at fe25519_cswap+0xf
```

By contrast, libsodium's hand-written AVX `crypto_scalarmult_curve25519_sandy2x` eliminates **all** in-loop pointer reloads (**0 in-loop, 0 under-loop, 0 jumps** across 2,255 instructions); its only 26 violations are one-shot epilogue callee-saved restores (`pop` / `mov r11..rbp, [rsp+...]`). Meanwhile, `crypto_scalarmult_curve25519_ref10+0xb0` (`movzx eax, BYTE PTR [r11]` -> `jne +0xdd`) is an intentional **public** all-zero/low-order input check prior to the ladder — illustrating why triage is essential.

### Chain 4 — mbedTLS 2.28.8 `mpi_mul_hlp` (inside `mbedtls_mpi_exp_mod` & `mbedtls_ecp_mul`): Secret Carry Branch (**Architectural CT Violation**)

Every RSA (`mbedtls_rsa_private` / `mbedtls_mpi_exp_mod`) and ECC (`mbedtls_ecp_mul` / `mbedtls_ecdsa_sign`) multiplication invokes `mpi_mul_hlp`, where loaded secret limbs directly drive a data-dependent carry-propagation branch and loop:

```asm
; mpi_mul_hlp (called in inner loops of mbedtls_mpi_exp_mod and mbedtls_ecp_mul)
+0x33b: mov    rax, QWORD PTR [rsi]        ; <-- LISTED (in a loop): secret MPI limb load
+0x33e: mul    rbx
...
+0x350: add    QWORD PTR [rdi], rax        ; <-- LISTED (in a loop): accumulates into destination limb
+0x353: adc    rcx, rdx                    ; carry limb c in rcx depends on secret limbs
...
+0x360: test   rcx, rcx
+0x363: je     mpi_mul_hlp+0x381           ; <-- SINK (jump): secret-dependent branch on carry != 0
+0x368: xor    eax, eax
+0x36a: add    rcx, QWORD PTR [rdi]
+0x36d: setb   al
+0x370: mov    QWORD PTR [rdi], rcx
+0x373: add    rdi, 0x8
+0x377: mov    ecx, 0x1
+0x37c: test   rax, rax
+0x37f: jne    mpi_mul_hlp+0x368           ; <-- SECRET-DEPENDENT CARRY LOOP
```

### Chain 5 — mbedTLS `mbedtls_internal_aes_encrypt` vs `mbedtls_aesni_crypt_ecb` (and OpenSSL `aesni_encrypt`)

When AES-NI is disabled/unavailable, mbedTLS's `mbedtls_internal_aes_encrypt` executes classic secret-indexed T-table lookups (**64 address sinks**, 37 in-loop):

```asm
; mbedtls_internal_aes_encrypt (software T-table AES loop)
+0x0de: mov    r8d, DWORD PTR [r13+r8*4+0x0] ; <-- LISTED (in a loop): secret state byte indexes FT0
+0x0e6: xor    r8d, DWORD PTR [r12+rcx*4]    ; <-- LISTED (in a loop): secret state byte indexes FT1
+0x0f4: xor    r8d, DWORD PTR [r11+rcx*4]    ; <-- LISTED (in a loop): secret state byte indexes FT2
+0x100: xor    r8d, DWORD PTR [r10+rcx*4]    ; <-- LISTED (in a loop): secret state byte indexes FT3
; Each loaded T-table word directly feeds the next round's table index (+0x18c, +0x19a, +0x1b4).
```

Conversely, OpenSSL `aesni_encrypt` has only **1** listed load (`+0x7: mov eax, DWORD PTR [rdx+0xf0]` -> loop branch `+0x29`), which loads the **public** round count `AES_KEY->rounds` (10/12/14). Similarly, mbedTLS `mbedtls_aesni_crypt_ecb` has only **2** listed loads (`ctx->nr` and `ctx->rk`), and libgcrypt `_gcry_chacha20_amd64_avx2_blocks8` has only **1** (`leave` restoring `rbp` at epilogue).

---

## 6. Honest Caveats & Triage Guidance

1. **Conservative hardware rule (no secret vs. public annotation):** `lint.py` / `lint_ext.py` intentionally checks the conservative microarchitectural invariant without taint labels distinguishing secret words from public metadata. Consequently:
   - **Definitely benign/public control loads** include `AES_KEY->rounds` (`aesni_encrypt+0x7`), CPU feature flag loads (`[rip+...]`), stack canary checks (`sub rax, QWORD PTR fs:0x28`), public all-zero input checks (`crypto_scalarmult_curve25519_ref10+0xb0`), and cold `ERR_`/`BIO_`/`ENGINE_` error paths.
   - **Definitely secret-handling hot paths** where Zen 3/4/5 load-store-queue aliasing or architectural data-dependent control flow applies directly include:
     - **OpenSSL:** `x25519_scalar_mult` + `x25519_fe51_sqr`/`fe64_sqr`, `ecp_nistz256_point_add` / `ecp_nistz256_points_mul`, `bn_mul_mont` / `bn_mod_exp_mont_fixed_top` / `MOD_EXP_CTIME_COPY_FROM_PREBUF`, `ossl_ed25519_sign`.
     - **libsodium:** `crypto_scalarmult_curve25519_ref10` (14 in-loop stack-pointer reloads), `crypto_sign_ed25519_detached`, `crypto_aead_chacha20poly1305_ietf_{encrypt,decrypt}`.
     - **mbedTLS:** `mbedtls_internal_aes_encrypt` (T-tables), `mpi_mul_hlp` (secret carry branch in `mbedtls_mpi_exp_mod`, `mbedtls_rsa_private`, `mbedtls_ecp_mul`, `mbedtls_ecdsa_sign`).
     - **libgcrypt:** `_gcry_mpi_powm`, `_gcry_ecc_eddsa_sign`.
2. **Static over-approximation of reachability:** Because `lint.py` follows every statically reachable branch (including cold OOM/error paths unless filtered with `--cold`/`--outside`), whole-API counts like `BN_mod_exp_mont_consttime` (2,503 full vs. 998 hot-path) include error-handling callees. We report both numbers transparently.
3. **Practical Remediations (per `000004`):**
   - For hand-written assembly (`rsaz_1024_mul_avx2`, `ecp_nistz256_mul_mont`, `crypto_scalarmult_curve25519_sandy2x`, `_gcry_chacha20_amd64_avx2_blocks8`): reload spilled pointers and callee-saved registers through 8-byte vector loads (`vmovq [rsp+...], xmm0; vmovq rax, xmm0`) or insert a single `lfence` before epilogue return — `000004` measured **0.0%–1.4%** overhead on Zen 3/4/5 for rule-compliant assembly!
   - For C/Rust-compiled crypto code: compile sensitive translation units with LLVM `-mlvi-hardening` / `-Ctarget-feature=+lvi-load-hardening,+lvi-cfi` (0.3%–6.4% cost in `reload_RESULTS.md`), eliminate architectural carry/table branches (`mpi_mul_hlp`, T-table AES), and keep sensitive inner loops in vector registers.

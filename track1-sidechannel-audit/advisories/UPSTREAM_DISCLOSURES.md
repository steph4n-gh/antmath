# Ready-to-Review Upstream Disclosure & RFC Drafts

> **Note:** These are local draft texts for review prior to any external filing. Verify against the latest upstream `main` / release branch of each project before opening an issue or RFC (our audit targeted Ubuntu 24.04 LTS shipped packages: OpenSSL 3.0.13, libsodium 1.0.18, mbedTLS 2.28.8, libgcrypt 1.10.3).

---

## Draft 1 — RustCrypto (`zeroize` / `secrecy`) RFC: Optional Guard-Padded Heap Container Mitigating glibc `free()` Speculative Coalescing

**Suggested Title:** `RFC: Optional non-canonical head/tail guard padding for heap secrets (glibc free() speculative coalescing mitigation)`

**Summary:**
Recent microarchitectural research published in Anthropic's `crypto-notes` (`000004`, § *"The allocator"*) demonstrated that glibc's `_int_free_merge_chunk` can speculatively execute `unlink_chunk` against an adjacent **live** heap allocation when freeing a neighboring chunk bypassing tcache/fastbins (observed on 10 of 12 tested Intel Xeon, AMD Zen 2–5, and Arm Neoverse CPUs):
- **Forward coalescing** (freeing the chunk *before* a live secret) speculatively loads and dereferences bytes `0..16` (`fd`, `bk`) and `16..32` (`fd_nextsize`, `bk_nextsize`) of the live secret buffer.
- **Backward coalescing** (freeing the chunk *after* a live secret) speculatively loads `next_chunk->mchunk_prev_size`, which overlaps the **final 8 bytes** of the live chunk's usable space (`16k + 8` on 64-bit glibc), subtracts it from the freed chunk address, and dereferences the result.

Standard `Zeroizing<Box<T>>` / `SecretBox<T>` wipes secrets on `Drop`, which does **not** protect a **live** heap-allocated secret while it is resident in memory.

**Proposed Opt-In Mitigation:**
Provide an opt-in heap container (`PaddedSecretBox<T>` / `PaddedSecretBuf`, zero extra dependencies) that lays out allocations as:
1. **Head guard ($\ge 32\text{ B}$):** filled with non-canonical `0x55` (`0x5555_5555_5555_5555`, non-canonical on 4- and 5-level x86-64 paging and unmapped on AArch64).
2. **Aligned secret payload ($N$ bytes):** positioned at offset $\ge \max(32, \mathrm{align\_of}::<T>())$, with `new_in_place` initialization avoiding stack copies of secrets.
3. **Tail guard ($\ge 8\text{ B}$, rounded up to `16k + 8`):** poisons the full owned tail through `alloc_len`. Because Rust's `GlobalAlloc` trait does not expose `malloc_usable_size`, `padded-secret` safely stays within its requested `alloc_len` across arbitrary custom allocators (eliminating tail slack for ordinary glibc `malloc` bin hits, while noting that glibc unsorted/smallbin chunk splits or $\ge 128\text{ KiB}$ `mmap` allocations can yield extra allocator slack beyond `alloc_len`; on C/glibc directly, `c/padded_secret.h` queries `malloc_usable_size()` and volatile-poisons the entire usable tail with zero slack).
4. **Volatile zeroization on `Drop`:** wipes only the secret payload (and full spare capacity in `from_vec`) while keeping both `0x55` guard zones intact through `dealloc`.

Reference zero-dependency implementation + `#[global_allocator]` drop-verification tests: `track1-sidechannel-audit/padded-secret/` (dual-licensed MIT OR Apache-2.0; 10/10 release tests, 250/250 multi-threaded stress passes).

---

## Draft 2 — OpenSSL Engineering Note: Zen 3/4/5 Loaded-Word Scalar Pointer Spills in `x25519_scalar_mult` & `ecp_nistz256_point_add`

**Suggested Title:** `x86-64 Zen 3/4/5 loaded-word static audit findings in ossl_x25519 and ecp_nistz256_point_add`

**Environment Audited:** Ubuntu 24.04 LTS `libcrypto.a` (`3.0.13-0ubuntu3.18`, `gcc 13.3.0`, `x86_64`).

**Findings:**
Applying Anthropic's x86-64 Zen 3/4/5 static loaded-word verifier (`crypto-notes` `000004/tools/reload/lint.py`, extended with `repz ret` normalization for CRYPTOGAMS Perlasm so `0` unknown instructions occur):
1. **`ossl_x25519` (69 listed loads; 15 in-loop, 15 under-loop):** Inside the 255-iteration Montgomery ladder (`x25519_scalar_mult`), GCC spills field-coordinate pointers to `[rbp-0x278..0x2a0]` and reloads them via plain scalar `mov` immediately before dereferencing (`+0x246 -> +0x26b`). Every call to `x25519_fe51_sqr` / `x25519_fe64_sqr` under the loop also restores all 6 callee-saved GPRs via scalar `mov` without `lfence` or 8-byte vector reload (`vmovq`), exposing pointer reloads to 4 KiB-aliased store-to-load forwarding from adjacent secret limb stores on AMD Zen 3/4/5.
2. **`ecp_nistz256_point_add` (99 listed loads; 75 jump sinks — 74 secret-limb + 1 public feature-flag):** **74** secret Jacobian coordinate loads across `__ecp_nistz256_mul_montq`/`x` and `__ecp_nistz256_sub_fromq`/`x` flow into the `P == Q` point-doubling fallback branches (**37** into `ecp_nistz256_point_add+0x322` and **37** into `ecp_nistz256_point_addx+0x308`; the 75th jump sink is the public `OPENSSL_ia32cap_P` check at `+0x5 -> +0x11`).
3. **Low-cost assembly mitigation path:** Compare hand-written vectorized kernels (`rsaz_1024_mul_avx2`: only 6 epilogue restores; `aesni_encrypt`: only 1 public round-count load). Reloading spilled pointers/callee-saved registers through 8-byte vector reloads (`vmovq`) or inserting a single `lfence` on epilogue restores costs 0.0%–1.4% on Zen 3/4/5 per `000004` `reload_RESULTS.md`, and compiling C constant-time units (`x25519_scalar_mult`) with LLVM `-mlvi-hardening` closes scalar stack spills at 0.3%–6.4% overhead.

---

## Draft 3 — mbedTLS Check Before Filing: `mpi_mul_hlp` Secret Carry Branch & Software AES T-Tables (Ubuntu 24.04 LTS `2.28.8`)

**Pre-Filing Verification Check Required:** Confirm whether the secret carry loop in `mpi_mul_hlp` (`library/bignum.c` / `bignum_core.c`) is already fixed in upstream mbedTLS `3.6 LTS` / `4.x` (`mbedtls_mpi_core_mla` constant-time path) vs only affecting Ubuntu 24.04 LTS's packaged `2.28.8-1`.

**Verified Disassembly Finding in Ubuntu 24.04 `libmbedcrypto.a` (`2.28.8-1`):**
- Inside `mpi_mul_hlp` (called in inner loops of `mbedtls_mpi_exp_mod`, `mbedtls_rsa_private`, `mbedtls_ecp_mul`, and `mbedtls_ecdsa_sign`), accumulated secret limb carries directly drive a conditional branch and variable-iteration carry-propagation loop (`+0x360: test rcx, rcx; je +0x381; ... +0x37f: jne +0x368`).
- In the non-AES-NI fallback `mbedtls_internal_aes_encrypt`, 37 in-loop loads perform secret-indexed 1 KiB T-table lookups (`mov r8d, DWORD PTR [r13+r8*4]`, 64 address sinks), unlike `mbedtls_aesni_crypt_ecb` (2 public control loads only).

**Actionable Recommendation for Ubuntu 24.04 / LTS Maintainers:** Ensure downstream distributions backport constant-time `mpi_core_mla` carry propagation (or migrate off mbedTLS 2.28 LTS, which reached EOL) and enforce AES-NI or bitsliced AES when hardware AES is unavailable.

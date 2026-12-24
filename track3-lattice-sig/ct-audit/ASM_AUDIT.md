# Compiled Release Assembly Audit (ARM64 Apple Silicon & x86-64 Linux ELF)

All disassembly inspections below were performed on **full release builds** (`opt-level = 3`, `lto = true`, `codegen-units = 1` for Rust crates; `-O3` for C `padded_secret.h`) using `llvm-objdump` (macOS ARM64) and GNU `objdump 2.42` (Linux x86-64 inside `antmath-ct-valgrind:amd64`).

---

## 1. Zero Floating-Point Invariant (`lattice-sig` & `vrf-primitives`)

| Target | Audited Binary | Scope | FP Instructions Found | Verdict |
|---|---|---|---:|---|
| **ARM64 (`aarch64-apple-darwin`)** | `target/release/examples/bench` | All `lattice_sig::*` & `vrf_primitives::*` | **0** | PASS |
| **x86-64 (`x86_64-unknown-linux-gnu`)** | `target/x86_64-unknown-linux-gnu/release/examples/ct_valgrind` | All `lattice_sig::*` & `vrf_primitives::*` | **0** | PASS |

---

## 2. Volatile Secret Erasure Survival Under `-O3` + Full LTO

### `vrf-primitives` & `lattice-sig` (ARM64 Apple Silicon, `rustc` `--release`, `lto = true`)

- **`core::ptr::drop_glue::<vrf_primitives::keccak::Xof>` (`0x100055980`):** 25 explicit `str xzr, [x0, #0x00..#0xc0]` stores wiping all 200 bytes of the Keccak-f[1600] sponge state before `ret`.
- **`<lattice_sig::keys::SecretKey>::evaluate` (`0x1000574f0`):** Inlines `HashedInput` / `Xof::drop` as 25 explicit `str xzr, [sp, #0x18..#0xd8]` stores right before returning.
- **`core::ptr::drop_glue::<lattice_sig::prove::ZeroizeSeed>` (`0x1000183b4`):** 66 explicit `strb wzr, [x0, #0x00..#0x41]` stores wiping the entire 66-byte prover coin seed.
- **`core::ptr::drop_glue::<lattice_sig::keys::SecretKey>` (`0x100000a7c`):** 32 explicit `strb wzr` stores (`seed`), volatile `str wzr` loops wiping `k`, `movement.c_ext`, `movement.z_ext`, `movement.m0_ext`, `movement.m1_ext`, and `str xzr` / `stp xzr, xzr` wiping `norm` and `decay_norm` — all executed **prior to** calling `free` (`0x100000bb8..0x100000be8`).

### `vrf-primitives` & `lattice-sig` (x86-64 Linux ELF, `rustc 1.99.0` `--release`, `lto = true`)

- **`<lattice_sig::keys::SecretKey>::erase` (`0x55a80`):** **75** explicit `movb`/`movl`/`movq $0x0, ...` volatile zero stores wiping `seed` (32 bytes), `k`, and all `movement` buffers.
- **`core::ptr::drop_glue::<lattice_sig::prove::ZeroizeBuf>` (`0x1a980`, `vrf_primitives::secret::erase_bytes`):** **17** explicit `mov $0x0` volatile stores (prefix byte loop + aligned `u64` body loop + suffix byte loop).
- **`core::ptr::drop_glue::<lattice_sig::prove::ZeroizeSeed>` (`0x1a3d0`):** **66** explicit `movb $0x0` volatile stores.
- **`core::ptr::drop_glue::<vrf_primitives::keccak::Xof>` (`0x8a3c0`):** **25** explicit `movq $0x0` volatile stores.
- **`core::ptr::drop_glue::<lattice_sig::prove::state::State>` (`0x3ada0`):** **32** explicit volatile zero stores.
- **`core::ptr::drop_glue::<lattice_sig::keys::Secrets>` (`0x53500`):** **16** explicit volatile zero stores across `s[0..7]` and `e[0..7]` loops.

### Track 1 `padded_secret.h` (C `-O3`) & `padded-secret` (Rust `--release`)

- **C ARM64 (Apple Clang `-O3`):**
  - `padded_secret_volatile_zero`: `strb wzr, [x8], #0x1; subs x1, x1, #0x1; b.ne` — volatile stores survive `-O3`.
  - `padded_secret_free`: `strb wzr, [x8, x10]; add x10, x10, #1; cmp x9, x10; b.ne` executed **before** `bl _free`, followed by `movi.2d v0, #0; stp q0, q0, [x19]` clearing the struct handle.
  - `padded_secret_ct_eq`: pure branchless `ldrb; ldrb; eor; orr; subs; b.ne; tst w8, #0xff; cset w8, eq`.
- **C x86-64 (GCC 13.3 `-O3`):**
  - `padded_secret_volatile_zero`: `movb $0x0, (%rax); add $0x2, %rax; movb $0x0, -0x1(%rax); cmp %rdx, %rax; jne` — volatile stores survive `-O3`.
  - `padded_secret_free`: full volatile `movb $0x0` loop executed **before** `call free@plt`, followed by `pxor %xmm0, %xmm0; movups %xmm0, (%rbx); movups %xmm0, 0x10(%rbx)`.
  - `padded_secret_ct_eq`: pure branchless `movzbl; movzbl; xor; or; cmp; jne; test %cl, %cl; sete %al`.
- **Rust ARM64 (`padded-secret` `--release`):**
  - `padded_secret::volatile_zero_raw` (`0x100003364`): `strb wzr, [x0]; add x0, x0, #1; subs x1, x1, #1; b.ne`.
  - `padded_secret::ct_eq_slices` (`0x100003294`): `ldrb; ldrb; eor; strb/ldrb (black_box); orr; subs; b.ne; cmp w8, #0; cset w0, eq`.

---

## 3. Constant-Time Inner Loops & Real Compiler-Bug Fix Caught Under Valgrind

- **LLVM `X86CmovConverter` secret-branch regression caught and fixed in `prove/gauss.rs` (`sample_slice_portable`):**
  - During audit hardening of `sample_slice_portable` (removing short-circuit `&&` on `x_hi[l] == 0 && x_lo[l] < tl` and hoisting `x_hi_zero`), writing `cnt[l] += x_hi_zero[l] & (((x_lo[l] as u128).wrapping_sub(tl as u128) >> 127) as i64)` with `black_box` only on `x_hi_zero[l]` caused LLVM (`rustc 1.99.0` `-O3` + LTO on x86-64) to recognize the shift as `icmp ult x_lo[l], tl` and lower `x_hi_zero[l] & lt` into **8 secret-dependent `cmp; jbe` conditional jumps** at `sample_slice_portable::<16>+0x572..0x5cc`!
  - Valgrind immediately caught **19,488** `Conditional jump or move depends on uninitialised value(s)` errors (`exit code 42`).
  - **Fix:** Guarding both `x_hi_zero[l]` AND the comparison outputs (`borrow`, `lt`) with `std::hint::black_box` forced LLVM to emit **32 branchless `setb`/`seta` instructions + `and`/`add`** with **0 secret-dependent branches** (confirmed in both `objdump` and Valgrind: **0 errors**, `exit code 0`).
- **ARM64 NEON Gaussian scan (`SecretKey::prove`):** **140** branchless `uint32x4_t` vector comparison instructions (`cmhi.4s` / `cmeq.4s` / `cmgt.4s`), 0 secret branches.
- **x86-64 `sample::fixed_weight` (`0x550f0`):** 95 instructions total, **only 2 jumps** (loop entry `je` + fixed-count loop backedge `jne`), arithmetic `sar` sign-extension mask for `Choice::negative` — zero secret-dependent branches or addresses.

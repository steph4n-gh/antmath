# `lattice-sig`

Standalone, pure-integer, constant-time post-quantum **Lattice VRF + Unique-Output Signature** workspace extracted from Anthropic's 886-byte no-SIS module-LWE VRF ([`000013`](https://github.com/anthropics/crypto-notes) `designs/d-lattice`, pinned at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`), hardened with the **Protocol v2 (`SHAKE256 + 64-byte pk_hash`)** upgrade and optimized for Apple Silicon (AArch64 NEON + ARMv8.2-A `FEAT_SHA3`) and x86-64.

- **Proof / signature size:** **886 bytes** average (852 B fixed rANS body + ~34 B clear claim; 951 B max) — **2.73× smaller** than ML-DSA-44 (2,420 B). Signatures/proofs are **randomized** per call (fresh CSPRNG input recommended per `000013` `SPEC.md §7`; fault injection is out of scope), while the verified **32-byte VRF `Output`** is **unique and deterministic** for each `(VerifyingKey, message)` pair.
- **Public key size & RAM footprint:** 323,328 bytes (315.8 KiB) serialized, ~1.42 MB parsed in RAM, cached once per verifier and indexed by its 32-byte `key_id` (`pk_hash[0..32]`).
- **Arithmetic:** 100% pure integer (zero floating-point instructions, zero external crypto dependencies).
- **Protocol compatibility (experimental, non-NIST source release):**
  - **Protocol v2 (default):** `SHAKE256` + cached 64-byte `pk_hash` in `H` (**+128.5 bits** quantum sponge indifferentiability security under `000012` / `000094`, **256-bit classical / 170.7-bit quantum** key-hash collision resistance, **21.8% fewer** Theorem 1 sponge queries, **0 extra proof bytes**).
  - **Protocol v1 (`v1` / `ProtocolVersion::V1`):** **100% byte-for-byte compatible** with Anthropic `000013` `SPEC.md` and every upstream **Category-1** test vector in `vectors.json` and `more_vectors.json` (upstream also provides Category 3 & 5 vectors, which `lattice-sig` does not implement).

---

## Workspace Layout

```text
track3-lattice-sig/
├── Cargo.toml                         # Standalone workspace (no external relative paths)
├── calc_v2.py                         # Sponge security & Theorem 1 query verifier (v1 vs v2)
├── README.md                          # Architecture, API, v2 upgrade, binary CT & WASM verification
├── BENCHMARKS.md                      # Apple M4 Pro tables, dudect |t|-stats & live WASM PQ-JWT numbers
├── ct-audit/                          # Reproducible Valgrind ctgrind scripts, ASM audit & saved logs
└── crates/
    ├── vrf-primitives/                # SHAKE128, Shake256, 8-way SHAKE, AES, Ascon, GF(2^128),
    │                                  # volatile secret erasure (incl. Drop on Xof/Stream), x86-64 MXCSR, AArch64 FEAT_SHA3
    ├── lattice-sig/                   # Core Lattice VRF + Unique-Output PQ Signature crate
    │   ├── src/
    │   │   ├── lib.rs                 # Public API (v2 default, v1 module, SigningKey/VerifyingKey, jwt)
    │   │   ├── sig.rs                 # Unique-Output PQ Signature API (SigningKey/VerifyingKey/Signature)
    │   │   ├── jwt.rs                 # Zero-dependency PQ-JWT & multi-issuer PqJwtKeyRing (strict RFC 4648/8259)
    │   │   ├── hash.rs                # ProtocolVersion::V1 (SHAKE128) & V2 (SHAKE256 + 64B pk_hash)
    │   │   ├── keys.rs                # KeyGen / Parse, cached 64B pk_hash (32B key_id), volatile Drop erasure
    │   │   ├── ring/                  # Radix-16 Shoup NTT + 8-way 27-bit split Montgomery (NEON & WASM SIMD128)
    │   │   ├── expand/                # Fused Layer 6 -> Layer 7 streaming + guard-only pass
    │   │   ├── function.rs            # Pre-extended b + 8-way batched Dot(z_j) (NEON & WASM SIMD128)
    │   │   ├── prove/                 # Tiered u32x4 Gaussian scan (NEON, WASM SIMD128 & hardened portable) + Walk
    │   │   ├── coder.rs               # 64-bit limb rANS entropy coder (public data only)
    │   │   ├── valgrind_ct.rs         # Feature-gated (`ct-valgrind`) Valgrind client-request audit harness
    │   │   └── after_drop.rs          # Linux /proc/self/mem & macOS SecretKey::drop verification helper
    │   ├── vectors/                   # Upstream 000013 vectors.json, more_vectors.json, odds.txt
    │   ├── tests/                     # Full v1 + v2 adversarial, bit-flip, domain-separation & drop_erasure tests
    │   └── examples/
    │       ├── bench.rs               # Apples-to-apples v1 opt vs v2 opt (plus recorded 000013 M4 Pro reference)
    │       ├── pq_jwt.rs              # Cached-key PQ JWT example backed by lattice_sig::jwt (886 B vs ML-DSA-44 2,420 B)
    │       ├── ct_valgrind.rs         # Release x86-64 Valgrind/ctgrind taint harness (`--features ct-valgrind`)
    │       └── ct_timing.rs           # Native dudect-style Welch's t-test timing harness (24,000 trials/exp)
    └── lattice-sig-wasm/              # Zero-dependency wasm32 cdylib (187.6 KiB portable / 234.4 KiB SIMD128) + live Node/Bun PQ-JWT & HTTP cookie-auth suites
```

---

## Quick Start

```sh
# Run the complete workspace test suite (107 tests on macOS AArch64, 108 on Linux x86-64)
cargo test --release

# Run the compact PQ JWT / bearer-token example (backed by `lattice_sig::jwt`)
cargo run --release --example pq_jwt

# Run the apples-to-apples benchmark (40+ iterations)
cargo run --release --example bench 50

# Run native dudect Welch's t-test timing verification (24,000 interleaved trials/exp)
cargo run --release --example ct_timing 24000

# Build portable (187.6 KiB) AND SIMD128 (234.4 KiB) wasm32 PQ-JWT modules and verify live in Node.js and Bun
cargo build -p lattice-sig-wasm --target wasm32-unknown-unknown --release
RUSTFLAGS="-C target-feature=+simd128" cargo build -p lattice-sig-wasm --target wasm32-unknown-unknown --release --target-dir target/wasm-simd128
node crates/lattice-sig-wasm/demo_pq_jwt.mjs
node crates/lattice-sig-wasm/demo_pq_jwt.mjs target/wasm-simd128/wasm32-unknown-unknown/release/lattice_sig_wasm.wasm
bun  crates/lattice-sig-wasm/demo_pq_jwt.mjs target/wasm-simd128/wasm32-unknown-unknown/release/lattice_sig_wasm.wasm

# Run the live localhost HTTP PQ-JWT cookie-auth & key-rotation integration test (WASM SIMD128)
node crates/lattice-sig-wasm/demo_http_cookie_auth.mjs
bun  crates/lattice-sig-wasm/demo_http_cookie_auth.mjs

# Run release x86-64 Valgrind/ctgrind binary taint verification (Docker or Linux x86-64)
./ct-audit/run_valgrind_ct.sh

# Verify the exact v1 -> v2 quantum sponge security and query counts
python3 calc_v2.py
```

### Unique-Output PQ Signature API (Protocol v2 Default)

Signatures are **randomized** (use fresh OS CSPRNG bytes for `rng`), while every valid `(VerifyingKey, msg)` verification returns the **unique, deterministic 32-byte `Output`** bound to that key and message (useful as a verifiable token nullifier / `jti` / VRF output):

```rust
use lattice_sig::{Signature, SigningKey, VerifyingKey};

let (seed, rng) = ([7u8; 32], [9u8; 32]); // Use OS CSPRNG in production

let sk = SigningKey::from_seed(&seed);
let vk = VerifyingKey::from_bytes(sk.verifying_key().as_bytes())?;
let key_id: &[u8; 32] = vk.key_id(); // 32-byte key_id prefix (pk_hash[0..32]); full vk.pk_hash() is 64 bytes

let sig_bytes = sk.sign(b"round 1", &rng)?.to_bytes(); // ~886 bytes
let sig = Signature::from_bytes(&sig_bytes)?;
let output = vk.verify(b"round 1", &sig)?;
assert_eq!(output, sk.evaluate(b"round 1"));
```

### Zero-Dependency PQ-JWT & Multi-Issuer JWKS API (`lattice_sig::jwt`)

`lattice_sig::jwt` provides a self-contained, experimental, zero-external-dependency PQ-JWT and multi-issuer cached JWKS engine (`PqJwtKeyRing`, `PqJwtClaims`, `ValidationOptions`, `issue_jwt`, `verify_jwt`) enforcing strict RFC 4648 §3.5 canonical base64url (all 65,792 canonical 1–2 byte encodings accepted, all 200,448 non-canonical trailing pad-bit variants rejected), strict RFC 8259 duplicate-key-free JSON parsing (checked after escape decoding), cryptographic signature verification before claim evaluation (`exp`, `nbf`, `iss`, `aud`), constant-time 32-byte `key_id` ring lookups, seamless key rotation/revocation, and a free deterministic 32-byte VRF `jti` output:

```rust
use lattice_sig::SigningKey;
use lattice_sig::jwt::{PqJwtClaims, PqJwtKeyRing, ValidationOptions, issue_jwt, verify_jwt};

let sk = SigningKey::from_seed(&[0x42; 32]); // Use OS CSPRNG in production
let mut ring = PqJwtKeyRing::new();
let kid = ring.insert(sk.verifying_key()); // 43-char canonical base64url kid

let claims = PqJwtClaims::new()
    .with_sub("svc-inference-01")
    .with_iss("auth.internal")
    .with_aud("api-gateway")
    .with_iat(1_798_000_000)
    .with_exp(1_798_003_600)
    .with_extra("scope", "models:invoke");

let token = issue_jwt(&sk, &claims, &[0x11; 32])?; // ~1.48 KB JWT (~886 B raw sig)
let opts = ValidationOptions::new()
    .at(1_798_000_120)
    .with_issuer("auth.internal")
    .with_audience("api-gateway")
    .require_exp();
let verified = verify_jwt(&ring, &token, &opts)?;
assert_eq!(verified.header.kid, kid);
let deterministic_jti_hex = verified.vrf_jti_hex(); // unique deterministic 32-byte VRF output
```

### VRF API (Protocol v2 Default, or `v1` for `000013` Wire Compatibility)

```rust
use lattice_sig::{Proof, PublicKey, SecretKey, v1};

// Protocol v2 (SHAKE256 + 64B pk_hash)
let sk = SecretKey::from_seed(&[7u8; 32]);
let pk = PublicKey::from_bytes(sk.public_key().as_bytes())?;
let proof = sk.prove(b"msg", &[9u8; 32])?;
assert_eq!(pk.verify(b"msg", &proof)?, sk.evaluate(b"msg"));

// Protocol v1 (byte-for-byte compatible with Anthropic 000013 SPEC.md)
let sk_v1 = v1::secret_key_from_seed(&[7u8; 32]);
let pk_v1 = v1::public_key_from_bytes(sk_v1.public_key().as_bytes())?;
let proof_v1 = sk_v1.prove(b"msg", &[9u8; 32])?;
assert_eq!(pk_v1.verify(b"msg", &proof_v1)?, sk_v1.evaluate(b"msg"));
```

---

## Protocol v2 Upgrade (`SHAKE256 + 64-byte pk_hash`)

In Anthropic's Category 1 `v1` specification (`SPEC.md`), every call to `H` uses **SHAKE128** (256-bit capacity) and absorbs the entire **323,328-byte** public key. Under Theorem 1 of note `000012` (quantum sponge indifferentiability against an ideal Keccak-f[1600] permutation, using `000013`'s `calc.py` workload convention of $2^{64}$ proofs evaluated at 32-byte inputs and mean 2.974 attempts/proof), absorbing `pk` on every oracle query inflates each proof to **83,392** sponge queries, leaving a quantum sponge distance of only **$2^{-3.89}$** after $2^{64}$ proofs.

**Protocol v2** fixes this cleanly at **0 extra proof bytes** (and **0 extra Keccak permutations** compared to a 32-byte digest):

1. **Cached 64-byte `pk_hash` (with 32-byte `key_id` prefix):** Computed once during keygen/parse and cached inside `PublicKey` / `SecretKey`:
   ```text
   pk_hash = SHAKE256("lattice-sig-v2/pk-hash" || pk_bytes)[0..64]   // 256b classical / 170.7b quantum collision resistance
   key_id  = pk_hash[0..32]                                          // compact 43-char base64url JWT `kid` (128b classical / 85.3b quantum)
   ```
   Using 64 bytes in `H_v2` gives $2^{170.7}$ quantum collision resistance (vs $2^{85.3}$ for the 32-byte `key_id` display/lookup index) while fitting in the **exact same** single 136-byte SHAKE256 rate block for short messages (`11 + 64 + 8 + 32 + 1 = 116 <= 135 B`), matching Track 2's formally verified Lean 4 sponge theorem (`< 2^-132` under `000094`).
2. **SHAKE256 everywhere (512-bit capacity, rate 136 B / 17 lanes):**
   - `XOF_v2(tag, data) = SHAKE256("LatSig-v2" || LE_1(1) || LE_1(tag) || data)`
   - `H_v2(tag, data) = XOF_v2(3, pk_hash || LE_8(|x|) || x || LE_1(tag) || data)` used for `b`, `output`, `coins`, and `challenge`.
3. **Full `pk_prefix` preserved for `A₇`:** The binding matrix `A₇` still hashes the full 311,040-byte `t₁ ‖ … ‖ t₆` prefix (`XOF_v2(2, pk_prefix)`), preserving Theorem 1 binding-by-length uniqueness identically.
4. **Clean domain separation:** `v1` and `v2` use distinct XOF domain tags (separate matrices, keys, outputs, and proofs); cross-version verification fails on all tested cross-version vectors (`src/tests/vectors.rs`).

Verified by `python3 calc_v2.py` (matching `000013/designs/d-lattice/calc.py`'s workload convention of 32-byte inputs at $2^{64}$ proofs):

| Metric (Category 1, 32 B input) | Protocol v1 (`SHAKE128 + raw pk`) | Protocol v2 (`SHAKE256 + 64 B pk_hash`) | Delta |
|---|---:|---:|---:|
| Sponge rate / capacity | 168 B / 256 b | 136 B / 512 b | +256 b capacity |
| Theorem 1 queries / proof (mean 2.97×) | 83,392 ($2^{16.35}$) | 65,225 ($2^{15.99}$) | **−21.8%** |
| Theorem 1 queries / verify | 23,805 | 15,145 | **−36.4%** |
| Quantum sponge distance at $2^{64}$ proofs | $2^{-3.89}$ | **$2^{-132.43}$** | **+128.53 bits** |
| Online cached-state Keccak perms / proof | 26,408 | 32,617 | +23.5% (+0.2–0.3 ms verify on M4 Pro) |
| Mean / max proof size | 885.74 B / 951 B | 885.74 B / 951 B | **0 B** |

> **Honest performance nuance on `v2` hashing:** In the ideal-permutation Theorem 1 model, replacing raw 323 kB `pk` with 64 B `pk_hash` cuts sponge queries by **21.8%** (83,392 → 65,225) for `prove` and **36.4%** (23,805 → 15,145) for `verify`. On a real CPU where `v1` caches the post-`pk` sponge state in RAM, `v2` runs ~23.5% more online Keccak-f[1600] permutations during `prove` because SHAKE256 has a 136-byte rate vs SHAKE128's 168-byte rate. With ARMv8.2-A `FEAT_SHA3`, that costs only **~0.2–0.3 ms** on `verify` while buying **+128.5 bits** of quantum sponge security.

---

## Performance Highlights (Apple M4 Pro, Single Core)

See [BENCHMARKS.md](BENCHMARKS.md) for freshly measured 40- and 50-iteration tables (post-hardening with automatic volatile `Drop` erasure on `SecretKey`, `Secrets`, `State`, `coin_buf`, `Xof`, and `Stream`), percentile distributions, and per-stage profiling. Note that `examples/bench.rs` compares live `v1` and `v2` runs against a **recorded** unmodified `000013` Apple M4 Pro reference baseline (`keygen` 2.22 ms, `parse` 1.58 ms, `evaluate` 0.28 ms, `prove` 93.73 ms, `verify` 19.22 ms).

---

## Binary Constant-Time, Assembly & WebAssembly Verification

1. **Valgrind / `ctgrind` Binary Taint Analysis (`ct-audit/run_valgrind_ct.sh`, `ct-audit/valgrind_ct_results.log`):**
   - Executed on the instrumented `--features ct-valgrind` **release Linux x86-64 example binary** (`ct_valgrind`, `rustc 1.99.0`, `opt-level = 3`, `lto = true`, `codegen-units = 1`, `-C debuginfo=1`) under Valgrind 3.22.0 (`--tool=memcheck --track-origins=yes --expensive-definedness-checks=yes --error-exitcode=42`).
   - **3/3 mandatory positive controls caught (`exit code 42`):** intentional secret branch (`Conditional jump or move depends on uninitialised value(s)`), secret-indexed table load (`Use of uninitialised value of size 8`), and raw non-declassified `sample::ternary` rejection (`256` errors on `byte < 255`).
   - **12/12 constant-time suites passed (`exit code 0`, `0` Memcheck errors) with silent `VALGRIND_GET_VBITS` end-to-end taint-propagation assertions:** `vrf-primitives`, `ct`, `fixed-weight`, `gauss`, `ring`, `evaluate-v2`, `evaluate-v1` (both tainted `k` alone and tainted `k + msg`), `prove-inner` (steps 1–5 with zero declassification), `from-seed-v2`, `from-seed-v1`, `prove-v2`, and `prove-v1` (with `SPEC.md §7` public boundaries only: ternary rejection bit, public key prefix before `A₇`, public claim, step 3–5 verdicts, and post-guard state in step 6).
   - **Real LLVM compiler leak caught & fixed during audit:** Hardening `prove/gauss.rs` (`sample_slice_portable`) initially lowered `x_hi_zero[l] & lt` into 8 secret-dependent `cmp; jbe` jumps via LLVM's `X86CmovConverter` (**19,488** Valgrind errors); wrapping both `x_hi_zero[l]` and the comparison outputs in `core::hint::black_box` eliminated all secret branches (`32` branchless `setb`/`seta`, **0** Valgrind errors).
2. **Compiled Release Assembly Audit (`ct-audit/ASM_AUDIT.md`):**
   - Checked **0 floating-point instructions** across audited `lattice_sig::*` and `vrf_primitives::*` symbols on **both ARM64 and x86-64**.
   - Checked volatile zero-stores survive `-O3` + full LTO on both ARM64 (`str xzr`/`strb wzr` in `Xof::drop`, `SecretKey::evaluate`, `ZeroizeSeed::drop`, `SecretKey::drop` before `free`) and x86-64 (`75` `mov $0x0` stores in `SecretKey::erase`, `66` in `ZeroizeSeed::drop`, `25` in `Xof::drop`, `17` in `ZeroizeBuf::drop`).
3. **Native `dudect` Welch's $t$-Test Timing Check (`examples/ct_timing.rs`, `ct-audit/dudect_m4pro_results.log`):**
   - 24,000 interleaved randomized trials/experiment on `SecretKey::evaluate` (Protocol v2) on Apple M4 Pro with matched 16-slot cache footprints and upper-percentile cropping (`p95..p50`, threshold $|t| < 4.5$): positive control $|t| = 111.123$, fixed vs. random key $|t| = 1.134$, fixed vs. random message $|t| = 1.546$, all-zero seed vs. random key $|t| = 1.601$.
4. **Live `wasm32-unknown-unknown` Portable & SIMD128 PQ-JWT Builds + HTTP Cookie-Auth (`crates/lattice-sig-wasm`):**
   - **Constant-time, pure-integer WebAssembly SIMD128 backend (`backend_name = "wasm-simd128"`):** accelerates `prove::gauss` (tiered `u32x4` 16-draw scan), `ring::ntt` (8-way 27-bit split Montgomery MAC with hardware `i64x2.extmul_{low,high}_i32x4_u` and shift/sub `Q_HI` reduction avoiding slow ARM64-emulated `i64x2.mul`), `function::dot_batch8` (`u64x2_extmul`), plus inline 64-bit `mulhi_i64` in `ring::field` eliminating all 128 `__multi3` software-multiply calls from the NTT on `wasm32`.
   - **WASM opcode & bit-exact parity audit (`/opt/homebrew/bin/wasm-objdump -d` + Parity Probe C):** **0 floating-point instructions** (`f32.*`/`f64.*`/`f32x4.*`/`f64x2.*`) in both portable (**192,099 B = 187.6 KiB**, `0` SIMD ops) and SIMD128 (**239,980 B = 234.4 KiB**, `7,276` SIMD ops incl. `48` `i64x2.extmul` & `124` `i32x4.lt_u`), with **3/3 pinned Protocol v2 deterministic vectors bit-exact identical** to native ARM64 across both Node.js v24.3.0 and Bun 1.3.13!
   - **Measured portable vs. `wasm-simd128` speedups (apples-to-apples 10-run deterministic bench, identical rejection counts):**
     - **Node.js v24.3.0:** `sign` **`209.77 ms -> 162.95 ms`** (**1.29×** vs optimized portable / **1.51×** vs pre-optimization 246.65 ms), `verify` **`36.92 ms -> 31.92 ms`** (**1.16×** vs optimized portable / **1.53×** vs pre-optimization 48.77 ms); randomized 10-run mean **`114.75 ms` sign / `30.98 ms` verify** (`4.40 ms` warm keygen, `2.65 ms` VK parse).
     - **Bun 1.3.13:** `sign` **`223.69 ms -> 164.11 ms`** (**1.36×** vs optimized portable / **1.67×** vs pre-optimization 274.07 ms), `verify` **`52.67 ms -> 34.00 ms`** (**1.55×** vs optimized portable / **1.40×** vs pre-optimization 47.56 ms); randomized 10-run mean **`144.46 ms` sign / `33.14 ms` verify** (`5.49 ms` warm keygen, `3.42 ms` VK parse).
   - **Live HTTP PQ-JWT Cookie-Auth Integration Test (`demo_http_cookie_auth.mjs`, `ct-audit/wasm_http_cookie_auth.log`):** zero-npm-dependency `node:http` ephemeral localhost Issuer + API Gateway backed by `wasm-simd128` verified in **both Node.js v24.3.0 and Bun 1.3.13** — issues real `1,503–1,506 B` PQ-JWTs (`Set-Cookie: session=<jwt>; HttpOnly; Secure; SameSite=Strict; Path=/` = `1,554–1,557 B`, **2,539–2,542 B headroom** under the 4,096 B browser cookie cap), verifies deterministic VRF `jti`, executes zero-downtime Key 1 -> Key 2 rotation + Key 1 revocation (`401 unknown_kid`), rejects `7/7` malformed login bodies (`400`: empty, whitespace, invalid UTF-8, bad JSON, `null`, array, duplicate key) and `16/16` adversarial requests (`401`: expired, fractional `exp`, IEEE-754-rounding fractional `exp`, underflowing scientific-notation `iat`, future `nbf`, non-numeric `nbf`, wrong `aud`, wrong `iss`, `"crit"` header, invalid UTF-8 payload, nested duplicate JSON key, lone UTF-16 surrogate, tampered payload, flipped sig bit, non-canonical base64url trailing pad bit, missing cookie), and scrubs WASM/JS keys on shutdown (**0** surviving scanned full-seed or aligned 8-byte seed slices in linear memory).
   - **Hardened WASM ABI (`crates/lattice-sig-wasm/src/lib.rs`):** strict pre-slice FFI bounds/null guards and `ptr::copy_nonoverlapping` output writes (Miri-verified against `MaybeUninit`, `0xFFFF_FFFF`, and `usize::MAX`), strictly monotonic non-aliasing handles (`1, 2, ...`, never reused after `free_sk`/`free_vk`), lock-free trap-safe `UnsafeCell` key tables on single-threaded `wasm32` plus zero-copy `rng` reference passing (Security Probe B: live OOM trap inside `sign()` -> post-trap `free_sk()` + `dealloc(rng)` succeeds without deadlock and scans the entire pre-grow linear memory [8.125 MiB = 8,519,680 B] covering the full 1 MiB shadow stack and all pre-grow heap allocations — pages subsequently added via `memory.grow()` are zero-initialized by the WASM engine — confirming **0** surviving 32-byte seed or RNG markers), and 16 KiB `scrub_stack()` after `#[inline(never)]` secret frames + `Box<SigningKey>` storage (Security Probe A: scans all 8/31/32 B seed windows plus the secret `Box` region at 8 B stride and wiped heap vectors sampled at 4 KiB stride in 64 B chunks, confirming **0** surviving scanned markers / sampled blocks across `seed`, `Movement.norm`/`decay_norm`, and `sk.k`/`Movement` vectors, with exception-safe `finally` host JS `.fill(0)` scrubbing).

---

## Test Suite & Packaging Summary

Verified with **zero clippy warnings** (`cargo clippy --workspace --all-targets -- -D warnings`, `--features ct-valgrind`, portable `--workspace --all-targets --target wasm32-unknown-unknown`, and `RUSTFLAGS="-C target-feature=+simd128" --workspace --all-targets --target wasm32-unknown-unknown`), **clean formatting** (`cargo fmt --all -- --check`), and **zero rustdoc warnings** (`RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`) on **both macOS AArch64 (`107/107` tests)** and **Linux x86-64 (`108/108` tests, incl. `mxcsr::x86::flags_are_set_and_restored` and Linux `/proc/self/mem` drop verification)**:

- **`vrf-primitives` (27 macOS / 29 Linux tests):** official NIST FIPS 202 SHAKE128 & SHAKE256 test vectors (including split absorb/squeeze across block boundaries), `keccak_f` FEAT_SHA3 vs portable bit-exact differential test, 8-way SHAKE128 & SHAKE256, AES-128/256 FIPS 197, GF(2¹²⁸) GCM, Ascon-Hash256, bounds-check panics, x86-64 MXCSR flags, and cross-platform volatile drop-zeroization (`erasure.rs`, Miri-verified).
- **`lattice-sig` unit tests (57 macOS / 56 Linux tests; +1 thread-safety Miri test under `--features ct-valgrind`):** all upstream `000013` **Category-1** `vectors.json` & `more_vectors.json` (tables, shared matrices, keygen, intermediate values, 12 proofs + 9 guard-exercising proofs, 9 edge cases), pinned deterministic `v2` vectors + `v1`/`v2` domain separation, NEON MAC vs portable differential tests (AArch64), NEON batched `Dot` vs scalar tests, tiered `u32x4` NEON Gaussian vs scalar boundary tests, `mulhi_i64` exactness tests, streaming challenge vs materialized `first_message` tests, `u64`-limb rANS round-trip/overflow tests, `jwt` exhaustive canonical/non-canonical base64url (65,792 canonical + 200,448 rejected variants), strict JSON/duplicate-key/validation tests (Miri-verified `3/3`), multi-issuer `PqJwtKeyRing` rotation/revocation tests, and drop-zeroization tests.
- **`lattice-sig` integration & doc tests (20 tests: 17 integration + 3 doctests):** every single-bit flip of body (6,816 bits) and claim for both `v2` and `v1`, every wrong proof length (0..960), malformed/hostile keys and bodies without panics, `SigningKey`/`VerifyingKey`/`Signature` API, `set_flags!()`, `drop_erasure` (`#[global_allocator]` verifying automatic `SecretKey::drop` plus zeroized `Secrets`, `ternary`, `Movement`, `State`, and 614 KB `coin_buf`), and doctests (including `lattice_sig::jwt`).
- **`lattice-sig-wasm` unit tests (3 tests; 2 FFI-boundary & monotonic-handle tests Miri-verified):** null/`usize::MAX`/`0xFFFF_FFFF` pre-slice guards (including `backend_name`), monotonic non-aliasing handle table + `i32::MAX` exhaustion, and end-to-end C/WASM ABI sign/verify/evaluate/free round-trip.
- **Packaging note:** This workspace is distributed as a standalone source release (`publish = false` on all three workspace crates: `lattice-sig`, `vrf-primitives`, and `lattice-sig-wasm`). `vrf-primitives` packages standalone (`cargo package -p vrf-primitives --allow-dirty --no-verify`), while `lattice-sig` and `lattice-sig-wasm` reference workspace siblings via path + version `0.2.0` (so `cargo package --workspace` requires publishing `vrf-primitives` / `lattice-sig` to a registry first).

---

## Honest Security Caveats

1. **Cached-key niche (323 kB serialized / ~1.42 MB parsed RAM):** At 323,328 bytes serialized (~1.42 MB parsed `VerifyingKey` in RAM), the public key only amortizes when cached by verifiers across many signatures/tokens — breaking even vs ML-DSA-44 after **158 tokens** (binary key transfer) or **210 tokens** (base64url JWKS), while saving ~2 KB per JWT (1,480 B vs 3,527 B; ~2.6 KB headroom under a 4 KB cookie limit). Do **not** use `lattice-sig` where public keys are transmitted inline per message or where verifiers cannot cache ~1.42 MB per active issuer key.
2. **Constant-time, microarchitectural, & memory-erasure caveats:** The source code follows `SPEC.md` §7 — zero secret-dependent branches, zero secret-dependent memory addresses, full CDF table scans, `vrf_primitives::set_flags!()` sets MXCSR on x86-64, and `Drop` / explicit cleanup erases `SecretKey`, `Secrets`, `State`, `Xof`, `Stream`, `ZeroizeSeed`, the 614 KB `coin_buf`, `BatchInput`, `ternary` / `Movement` temporaries, and NTT transform vectors (`v_hat`/`w_hat` in `Matrix::product` and `Matrix::sum_of_products`) via volatile writes + `compiler_fence`. The instrumented `--features ct-valgrind` release Linux x86-64 example binary (`rustc 1.99.0`, `lto = true`) was checked with Valgrind/ctgrind (`ct-audit/run_valgrind_ct.sh`, 0 errors across all 12 exercised CT suites + 3/3 positive controls caught), selected ARM64 & x86-64 release symbols were inspected in `ct-audit/ASM_AUDIT.md`, and `SecretKey::evaluate` (v2) was tested with 24,000-trial `dudect` Welch's $t$-tests on Apple M4 Pro (`|t| <= 1.601`). These are **empirical checks on the exercised paths**, not a universal proof of architectural constant-timeness across all paths or future Rust/LLVM releases — and they do **not** guarantee immunity against silicon microarchitectural side channels such as data-memory-dependent prefetchers (e.g., Apple M-series GoFetch) or DVFS frequency scaling (e.g., Hertzbleed, cf. upstream `000003/code/README.md`), compiler-spilled stack slots, intermediate `expand`/`stretch` buffers during proving, or future codegen regressions (e.g., AVX-512 masked loads); re-run `./ct-audit/run_valgrind_ct.sh` whenever changing compiler versions or flags. Also note: `sample::ternary` rejects `0xFF` bytes (~325 expected skips/keygen, independent of accepted values per `SPEC.md §7`), and `prove` / `sign` runtime leaks the attempt count and claim length (which depends on the output); compute secret outputs with `evaluate` and compare outputs in constant time.
3. **Category-1 180-bit modulus LWE reduction tightness (`000013` Theorem 4):** The Category-1 parameter set (`ranks = [3, 4, 9, 36]`, `Q = 2²⁰⁰`, `β = 34`, `G = 2¹³`) trades off concrete reduction tightness for the 886-byte proof size: at the 180-bit modulus, Theorem 4 bounds per-request simulation error by $2^{-90.07}$ (with 1,660,624 samples, 344 GB reduction storage, and a $2^{16.4}\times$ slower reduction hash, giving linear-in-cost $\approx 2^{-7.0}$ per key across the 7 MLWE instances; $2^{-99.58}$ at the 192-bit modulus). Applications requiring a tight $2^{-128}$ per-request non-lattice term should use the larger Section 9 parameter set (`ranks = [3, 4, 9, 44]`, `places = 224`, `rho = 220`, 347,904 B public key).
4. **Experimental, non-standardized, non-Lean-translated implementation:** `lattice-sig` is an experimental research implementation derived from `anthropics/crypto-notes` `000013` (not a NIST standard; use FIPS 204 ML-DSA when FIPS compliance is required). Unlike upstream `000005`, its Rust source is **not** formally translated to Lean via Aeneas; verification rests on upstream KATs, differential testing, Miri, Valgrind `ctgrind`, disassembly inspection, `dudect`, and independent code audits. Differential power analysis and fault injection are out of scope; always supply fresh OS CSPRNG randomness to `prove` / `sign`.

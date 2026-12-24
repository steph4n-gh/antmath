# `lattice-sig` Benchmarks — Apple M4 Pro

All measurements below were collected after secret-erasure hardening (automatic volatile `Drop` zeroization on `SecretKey`, `Secrets`, `State`, `Xof`, `Stream`, `ZeroizeSeed`, and the 614 KB `coin_buf`, plus `ternary` and `Movement` temporaries) on **Apple M4 Pro** (`aarch64-apple-darwin`, 128 KB L1D, 16 MB L2, `FEAT_SHA3` + NEON, single-threaded, `rustc 1.99.0`, `cargo --release` with `lto = true`, `codegen-units = 1`).

---

## 1. Before / After Summary (40-Iteration Run vs. Recorded `000013` Baseline)

Each variant executes the same loop over 40 distinct keys and inputs (`seed = [i_le, 4..32]`, `input = i.to_le_bytes()`, `rnd = [0; 32]`). Optimized `v1` produces **bit-for-bit identical** public keys, proofs (mean **885.62 B**), attempt trajectories, and outputs as the unmodified Anthropic `000013` Rust crate. Note that `examples/bench.rs` compares live `v1` and `v2` timings against a **recorded** 40-iteration Apple M4 Pro baseline measured on the unmodified `000013` crate prior to optimization and erasure hardening.

| Operation | Recorded `000013` `v1` Baseline | Hardened `v1` (bit-exact `000013`) | vs Recorded Ref | Hardened `v2` (`SHAKE256 + 64B pk_hash`) | vs Recorded Ref |
|---|---:|---:|---:|---:|---:|
| **First key + shared matrices** | 8.4 ms | **6.8 ms** | 1.24× | **7.4 ms** | 1.14× |
| **`keygen` (mean / median / least)** | 2.22 / 2.21 / 2.15 ms | 2.41 / 2.40 / 2.31 ms | 0.92×* | 2.73 / 2.68 / 2.62 ms | 0.81×* |
| **`parse` (mean / median / least)** | 1.58 / 1.56 / 1.54 ms | **1.41 / 1.39 / 1.36 ms** | **1.12×** | 1.68 / 1.67 / 1.61 ms | 0.94× |
| **`evaluate` (mean / median / least)** | 0.28 / 0.27 / 0.27 ms | **0.24 / 0.23 / 0.22 ms** | **1.17×** | **0.27 / 0.27 / 0.26 ms** | **1.03×** |
| **`prove` (mean / median / least)** | 93.73 / 67.90 / 43.99 ms | **70.41 / 61.08 / 30.67 ms** | **1.33×** | **76.15 / 61.51 / 30.75 ms** | **1.23×** |
| **`verify` (mean / median / least)** | 19.22 / 19.21 / 18.79 ms | **14.21 / 13.94 / 13.65 ms** | **1.35×** | **14.10 / 14.03 / 13.74 ms** | **1.36×** |
| **Mean proof size** | 885.62 B | **885.62 B** | exact | **885.58 B** | **0 B overhead** |

*\*`keygen` in the hardened build additionally volatile-erases `Secrets` (`s₀..s₆`, `e₁..e₇`), the 331 KB `ternary` buffer, `Movement` construction temporaries, and `Xof`/`Stream` states on drop, adding ~0.2–0.3 ms over the unhardened baseline.*

### Extended 50-Iteration Run (`cargo run --release --example bench 50`)

Because `v1` and `v2` are domain-separated, each draws an independent geometric sequence of proving attempts (mean 2.97 attempts/proof; single-attempt floor visible in `least`: 30.54 ms vs 30.96 ms):

| Variant (50 iters) | `keygen` | `parse` | `evaluate` | `prove` (mean / median / least / p99) | `verify` (mean / median / least / p99) | Mean Proof |
|---|---:|---:|---:|---:|---:|---:|
| **`v1` Hardened** | 2.42 ms | 1.40 ms | 0.24 ms | **72.33** / 60.83 / 30.54 / 243.75 ms | **14.14** / 13.97 / 13.63 / 15.37 ms | 885.56 B |
| **`v2` Hardened** | 2.95 ms | 1.75 ms | 0.29 ms | **83.34** / 71.26 / 30.96 / 232.16 ms | **15.18** / 14.38 / 13.68 / 37.07 ms | 885.54 B |

### Reference Context vs. Upstream (`000013/designs/d-lattice`)

| Implementation | Hardware | `prove` (mean) | `verify` (mean) | Proof Size |
|---|---|---:|---:|---:|
| Upstream Rust (`d-lattice/rust`, baseline) | 2.8 GHz Xeon (Cascade Lake) | 382.9 ms | 72.73 ms | 885.58 B |
| Upstream C (`vrf.c`, AVX-512) | 2.8 GHz Xeon (Cascade Lake) | 106.9 ms (`time.out`: 86.39 ms) | 20.64 ms (`time.out`: 16.59 ms) | 885.74 B |
| Upstream Rust (recorded unmodified baseline) | Apple M4 Pro | 93.73 ms | 19.22 ms | 885.62 B |
| **`lattice-sig` v1 (hardened, 40-iter)** | **Apple M4 Pro** | **70.41 ms** | **14.21 ms** | **885.62 B** |
| **`lattice-sig` v2 (`SHAKE256 + 64B pk_hash`, 40-iter)** | **Apple M4 Pro** | **76.15 ms** | **14.10 ms** | **885.58 B** |

---

## 2. Architecture & Where the Speedup Comes From

Profiling the unmodified baseline on Apple M4 Pro showed that **91%** of `verify` time and **~85%** of `prove` time lived inside Layers 3–7 matrix-vector products, NTT/INTT, `128× Dot(z_j)`, and the 38,272×497 Gaussian table scan. Key optimizations retained in `lattice-sig`:

- **Pure safe-Rust 1-lane register-blocked radix-16 Shoup NTT/INTT** (`ring::ntt`): 1.62× faster than NEON Montgomery NTT on Apple M4 Pro while minimizing `unsafe` code.
- **8-response batched 27-bit split Montgomery NEON MAC** (`vmlal_n_u32`), flat contiguous `Matrix`, fused Layer 6 → Layer 7 streaming (eliminating a 4.7 MB `Vec<Vec<Poly>>` allocation), and constant-`c` NTT bypass.
- **Pre-extended `b_ext` + 8-limb NEON `Dot(z_j)`**, streaming challenge SHAKE absorption with `FEAT_SHA3`, guard-only step-5 pass, bulk 614 KB coin squeeze with tiered `uint32x4_t` NEON Gaussian scans, pre-extended 512-coeff `Movement` slices, and `u64`-limb rANS entropy coding (public data only).

---

## 3. Cached-Key PQ JWT Example (`examples/pq_jwt.rs`)

Measured live on Apple M4 Pro (10 randomized JWTs, header + payload = 299 B, strict RFC 4648 §3.5 base64url decoder rejecting non-canonical trailing bits and `len % 4 == 1`, cached 323 kB serialized / ~1.42 MB parsed `VerifyingKey` indexed by 43-char base64url `kid` encoding the 32-byte `key_id`):

| Algorithm | Raw Signature | Base64url Signature | Full JWT Wire Size | vs ML-DSA-44 |
|---|---:|---:|---:|---:|
| **`lattice-sig` v2 (Cat 1)** | **885 B** | **1,180 B** | **1,480 B** | **2.38× smaller** |
| ML-DSA-44 (FIPS 204) | 2,420 B | 3,227 B | 3,527 B | 1.00× (ref) |
| ML-DSA-65 (FIPS 204) | 3,309 B | 4,412 B | 4,712 B | 1.34× larger |
| SLH-DSA-SHA2-128s | 7,856 B | 10,475 B | 10,775 B | 3.06× larger |

- **Live sign latency (mean, 10 runs):** 80.64 ms
- **Live verify latency (mean, 10 runs):** 13.97 ms
- **Cached-key break-even vs ML-DSA-44:** **158 tokens** (binary key transfer) / **210 tokens** (base64url JWKS); **~1.42 MB parsed RAM** per cached key (~2.6 KB headroom under a 4 KB HTTP cookie cap).

---

## 4. Sponge Indifferentiability & Permutation Audit (`calc_v2.py`)

Uses `000013/designs/d-lattice/calc.py`'s workload convention (Category 1, 32-byte inputs, $2^{64}$ proofs, mean 2.974 attempts/proof):

```text
v1 (SHAKE128 + raw 323 kB pk)
  Rate / Capacity               : 168 B (1344 b) / 256 b
  Per-call queries (2k-1)       : b=6,591, out=3,849, coins=11,165, challenge=13,365
  Verify queries (2k-1)         : 23,805
  Prove queries  (mean 2.97x)   : 83,391.8  (2^16.35)
  Q-sponge dist @ 2^64 (mean)   : 2^-3.89

v2 (SHAKE256 + 64 B pk_hash)
  Rate / Capacity               : 136 B (1088 b) / 512 b
  Per-call queries (2k-1)       : b=3,389, out=1, coins=9,037, challenge=11,755
  Verify queries (2k-1)         : 15,145
  Prove queries  (mean 2.97x)   : 65,225.0  (2^15.99)
  Q-sponge dist @ 2^64 (mean)   : 2^-132.43

UPGRADE SUMMARY (v1 -> v2):
  Quantum sponge bound (2^64 proofs): 2^-3.89 -> 2^-132.43 (+128.53 bits)
  Theorem 1 sponge queries / proof  : 83,392 -> 65,225 (-21.8%)
  Theorem 1 sponge queries / verify : 23,805 -> 15,145 (-36.4%)
  Extra proof bytes                 : 0 B (mean 885.74 B, max 951 B)
  Binding matrix A_7                : still hashes full 311,040 B pk_prefix (Theorem 1 preserved)
```

---

## 5. Native `dudect` Welch's $t$-Test Timing Results (Apple M4 Pro)

Measured with `cargo run --release --example ct_timing 24000` (saved in [`ct-audit/dudect_m4pro_results.log`](ct-audit/dudect_m4pro_results.log)): **24,000 interleaved randomized trials** per experiment on `SecretKey::evaluate` (Protocol v2), matched 16-slot pools (identical L1/L2 cache footprint for Class 0 and Class 1), with pooled upper-percentile cropping (`p95`, `p90`, `p75`, `p50`; standard `dudect` threshold $|t| < 4.5$):

| Experiment (`SecretKey::evaluate`, Protocol v2) | Trials | Raw $t$ | `p95` $t$ | `p90` $t$ | `p75` $t$ | `p50` $t$ | Max $|t|$ (`p95..p50`) | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **Positive Control** (200 vs 240 loop iters) | 4,000 | `-69.336` | `-111.123` | `-110.092` | `-110.963` | `-104.312` | **111.123** | Leak detected (PASS) |
| **Exp 1:** Fixed key vs. random keys (`32 B` msg) | 24,000 | `+0.288` | `-0.890` | `-0.867` | `+1.134` | `+0.905` | **1.134** | PASS ($< 4.5$) |
| **Exp 2:** Fixed `0x00*32` msg vs. random `32 B` msgs | 24,000 | `-1.299` | `+1.546` | `+1.149` | `+0.379` | `+0.166` | **1.546** | PASS ($< 4.5$) |
| **Exp 3:** All-zero seed key vs. random keys (`0xFF*32` msg) | 24,000 | `-0.321` | `-0.764` | `-1.601` | `-1.387` | `-0.622` | **1.601** | PASS ($< 4.5$) |

---

## 6. Live `wasm32-unknown-unknown` Portable vs. SIMD128 PQ-JWT Benchmarks (Node.js & Bun)

Zero-dependency `crates/lattice-sig-wasm` built as both **portable `wasm32`** (`192,099 B = 187.6 KiB`, `0` FP opcodes, `0` SIMD opcodes) and **`wasm-simd128`** (`RUSTFLAGS="-C target-feature=+simd128"`, `239,980 B = 234.4 KiB`, `0` FP opcodes, `7,276` SIMD128 opcodes incl. `48` hardware `i64x2.extmul_{low,high}_i32x4_u` and `124` `i32x4.lt_u` Gaussian scan ops), executed live via `crates/lattice-sig-wasm/demo_pq_jwt.mjs` on Apple M4 Pro.

Both builds pass **Security Probe A** (immediate `keygen([0x00, 0x42, ...]) -> dealloc -> free_sk` scanning all 8/31/32 B seed windows, the secret `Box` region at 8 B stride, and wiped heap vectors sampled at 4 KiB stride in 64 B chunks — 0 shadow-stack/heap residue + monotonic handles), **Security Probe B** (OOM trap inside `sign()` -> post-trap `free_sk()` + `dealloc(rng)` wipe without deadlock, scanning the entire pre-grow linear memory [8.125 MiB = 8,519,680 B] covering the full 1 MiB shadow stack and all pre-grow heap allocations; pages subsequently added via `memory.grow()` are zero-initialized by the WASM engine), and **Parity Probe C** (**3/3 pinned Protocol v2 deterministic vectors bit-exact identical** to native ARM64), plus 10 randomized PQ-JWTs per runtime with strict RFC 4648 §3.5 canonical base64url, FFI overflow guards, and exception-safe `finally` host JS `.fill(0)` scrubbing. Logs: [`ct-audit/wasm_node_results.log`](ct-audit/wasm_node_results.log), [`ct-audit/wasm_simd128_node_results.log`](ct-audit/wasm_simd128_node_results.log), [`ct-audit/wasm_bun_results.log`](ct-audit/wasm_bun_results.log), [`ct-audit/wasm_simd128_bun_results.log`](ct-audit/wasm_simd128_bun_results.log), and [`ct-audit/wasm_http_cookie_auth.log`](ct-audit/wasm_http_cookie_auth.log).

### Apples-to-Apples Deterministic 10-Run Comparison (Identical Seed + 10 Fixed RNGs => Identical Rejection Count)

| Runtime & Backend | `.wasm` Size | FP / SIMD Opcodes | Det. `sign` (10 fixed) | Det. `verify` (10 fixed) | Det. `eval` | vs. Portable (`sign` / `verify`) |
|---|---:|---:|---:|---:|---:|---:|
| **Node.js v24.3.0** — `portable` | 187.6 KiB | `0` / `0` | 209.77 ms | 36.92 ms | 0.375 ms | 1.00× / 1.00× |
| **Node.js v24.3.0** — **`wasm-simd128`** | 234.4 KiB | `0` / `7,276` | **162.95 ms** | **31.92 ms** | 0.398 ms | **1.29× / 1.16×** |
| **Bun 1.3.13** — `portable` | 187.6 KiB | `0` / `0` | 223.69 ms | 52.67 ms | 0.502 ms | 1.00× / 1.00× |
| **Bun 1.3.13** — **`wasm-simd128`** | 234.4 KiB | `0` / `7,276` | **164.11 ms** | **34.00 ms** | 0.484 ms | **1.36× / 1.55×** |

*(Note: inline 64-bit `mulhi_i64` in `ring::field` eliminates 128 `__multi3` software-multiply calls per NTT, improving portable `sign` in both runtimes [`246.65 -> 209.77 ms` in Node, `274.07 -> 223.69 ms` in Bun] and portable `verify` in Node [`48.77 -> 36.92 ms`; Bun portable `verify` measured `52.67 ms` vs `47.56 ms`]; compared against the pre-optimization portable baseline, `wasm-simd128` achieves **1.51× sign / 1.53× verify** in Node.js and **1.67× sign / 1.40× verify** in Bun.)*

### Full Randomized PQ-JWT Suite (10 CSPRNG Tokens per Runtime)

| Runtime & Backend | First Keygen (+ $A_1..A_6$) | Warm Keygen | VK Parse (323 kB) | Mean `sign` (10 runs) | Mean `verify` (10 runs) | Mean Sig / JWT | Probes A, B, C + `free_sk` Wipe |
|---|---:|---:|---:|---:|---:|---:|---|
| **Node.js v24.3.0** — `portable` | 10.89 ms | **4.02 ms** | **2.43 ms** | 294.62 ms | 37.05 ms | 885.0 B / 1,480.0 B | PASS; `1 -> 0` hits |
| **Node.js v24.3.0** — **`wasm-simd128`** | 12.16 ms | **4.40 ms** | **2.65 ms** | **114.75 ms** | **30.98 ms** | 886.0 B / 1,482.0 B | PASS; `1 -> 0` hits |
| **Bun 1.3.13** — `portable` | 24.76 ms | 5.06 ms | 3.43 ms | 171.05 ms | 42.81 ms | 885.0 B / 1,480.0 B | PASS; `1 -> 0` hits |
| **Bun 1.3.13** — **`wasm-simd128`** | 22.83 ms | 5.49 ms | 3.42 ms | **144.46 ms** | **33.14 ms** | 886.0 B / 1,482.0 B | PASS; `1 -> 0` hits |

### Live HTTP PQ-JWT Cookie-Auth Integration Test (`demo_http_cookie_auth.mjs`, `wasm-simd128`)

| Runtime | Cookie (`Set-Cookie: session=...; HttpOnly; Secure; SameSite=Strict; Path=/`) | 4 KB Cookie Headroom | Live `verify` | Rotation + 7/7 `400` + 16/16 `401` + Shutdown Scrub |
|---|---|---:|---:|---|
| **Node.js v24.3.0** | `1,557 B` (`JWT = 1,506 B`, `sig = 887 B`) | **2,539 B** | **30.7 ms** | PASS (`0` linear-memory seed residue) |
| **Bun 1.3.13** | `1,554 B` (`JWT = 1,503 B`, `sig = 885 B`) | **2,542 B** | **33.2 ms** | PASS (`0` linear-memory seed residue) |

---

## 7. Valgrind (`ctgrind`) Binary Constant-Time Verification Summary

Executed on release Linux x86-64 ELF (`rustc 1.99.0`, `opt-level = 3`, `lto = true`, `codegen-units = 1`, `-C debuginfo=1`) under Valgrind 3.22.0 (`--track-origins=yes --expensive-definedness-checks=yes --error-exitcode=42`; full log in [`ct-audit/valgrind_ct_results.log`](ct-audit/valgrind_ct_results.log)):

- **Mandatory positive controls (3/3 caught, `exit code 42`):** `positive-control-branch` (1 error), `positive-control-index` (1 error), `positive-control-raw-ternary` (256 errors).
- **Constant-time suites (12/12 passed, `exit code 0`, `0` errors, end-to-end `VALGRIND_GET_VBITS` taint propagation asserted):** `vrf-primitives`, `ct`, `fixed-weight`, `gauss`, `ring`, `evaluate-v2`, `evaluate-v1`, `prove-inner`, `from-seed-v2`, `from-seed-v1`, `prove-v2`, `prove-v1`.
- **Release assembly audit ([`ct-audit/ASM_AUDIT.md`](ct-audit/ASM_AUDIT.md)):** 0 FP instructions on both ARM64 and x86-64; volatile zero-stores verified surviving `-O3` + LTO on both architectures.

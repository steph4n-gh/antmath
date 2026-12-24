# `antmath` v0.1.0 — Formal Lean 4 QROM Bridges, NIST Round-3 Proofs & Hardened PQ Libraries

Independent cryptanalysis, **315 kernel-verified Lean 4 theorems** (0 `sorry`, 0 `native_decide`, standard axioms only), a **27-page companion paper**, **9 reproducible Python verification suites**, and hardened Rust/C/WebAssembly (`wasm-simd128`) libraries targeting [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) pinned at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

> **Audit Scope First:** Read [`SOUNDNESS.md`](SOUNDNESS.md) for the exact four-tier proof taxonomy, inherited upstream assumptions, checked-in vs. reported local logs, and explicit non-claims.

---

## Highlights

### 1. Tier 1 Upstream $\mathbb{C}$-Hilbert Lean `v4.34.1` Bridge (`198` theorems, `11` modules, `21,936` lines, 0 modified upstream files)
- **Zero-Floor Multi-Measurement `EitherKEM-1` (`1.45 MB`, −53.7% vs. `EitherKEM-3`'s `3.14 MB`):** Compiles `000021` attackers into zero-QRAM `000103` `AmplifiedSegment`, discharges `SegmentTestBudget` (`Bridges/SegmentSolver.lean`), eliminates the `1 / 2^57` additive floor in all final Level-1 conclusions (`game_can_be_staged_linear`, `W_LWE = 2^241 / 2^259`), and lifts strictly beyond `IsOneCircuit` via zero-QRAM SSA deferred-measurement purification (`IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable`, `Bridges/EitherKEMLevel1General.lean`). Tier 3 rational Lean further certifies `EitherKEM-1-Compact` (`1.40 MB`, `n = 2048, η = 2`).
- **Exact Universal Quantum-Comb Constants ($c^*_{\text{asymp}} = 1,\; c^*_{\text{global}} = 2/\sqrt{3}$):** `Bridges/SharpInterleavedComb.lean` (`39` theorems) breaks through Fidelity Telescoping's $\sqrt{2}$ Fuchs–van de Graaf barrier over every finite `AddCommGroup Y` with $\Phi_{\text{sharp}}(\alpha) = (\alpha + \sqrt{4\alpha - 3\alpha^2})/2$ ($\alpha \le 1$; $1$ for $\alpha > 1$) $\le \min(1, \frac{2}{\sqrt{3}}\sqrt{\alpha})$ for arbitrary interleaved combs ($q_{\text{rev}} = \infty$) plus an explicit matching $\mathbb{C}$-Hilbert witness (`witnessComb`) closing both constants to zero gap.
- **End-to-End $\mathbb{C}$-Hilbert FAEST' Zero-QRAM Quantum Message Binding (+16.59 / +27.05 / +37.57 bits over BHT):** `Bridges/FaestQuantumBindingHilbert.lean` (`44` theorems) upgrades unmodified `000017` `Transition.lean:108-109` from $\sqrt{8p}$ to sharp $\sqrt{6p}$ for monotone/empty-cell database properties with zero character theory, proves Theorem 6.1 directly against uniform classical random-oracle averaging `(unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))` for both fixed-schedule interleaved `TwoOracleAlgorithm` and superposition `either` queries, and proves **9 real-number `< 1/2` certificates** at $\lambda \in \{128, 192, 256\}$ ($q \le 2^{59}/2^{91}/2^{122}$; Python conservative $6m$ crossings $2^{59.25}/2^{91.05}/2^{122.90}$; external `000006` `Spec/Binding.lean:21-25`, `Spec/Scheme.lean:120-139`, `Binding/Verify.lean:15-71,114-150` correspondence).
- **`000013` Cat-1 Sponge (+128.5 bits) & Linear Adaptive `Pseudorandom`:** `Bridges/QuantumSpongeCat1.lean` (`8` theorems) + `Bridges/AdaptiveOrthogonalPR.lean` (`19` theorems on `000103` `OneWayToHiding`).

### 2. NIST PQC Round 3 Threshold Selection Signatures & Sylvanite v2 (`117` Standalone Lean `v4.37.1` Theorems, Zero Mathlib)
- **First Tight QROM Presignature Reduction ($\varepsilon_{\mathsf{pre}}$) for `000008` Threshold MQOM 3.0 & SDitH 3.0 (`track4-nist-qrom/`, `42` theorems):** Form-(T) zero-algebra XOR decoy & constructive $\mathbb{F}_2$ Form-(V) kernel decoy ($\dim\ker(M_{\mathrm{rnd}}) \ge 240$); SDitH 3.0 `2^54/2^53/2^52`, MQOM one-tree `2^53/2^53/2^52`, and all four honest `000103` regimes rescuing MQOM correlated trees (exact $2\nu = 8 \Rightarrow 64\times$ quadratic QPGOW scaling) by **+25.5 b** (Clock Detection `2^48/2^47/2^46`), **+23.4 b** (Clock Search `2^46/2^45/2^44`), and **+11.5–12.6 b** zero-QRAM (`AmplifiedSegment` `2^35/2^34/2^34` & `2^34/2^33/2^33`), plus `000094` SHAKE256 MPC stream upgrade (`30θ`, mandatory 256-bit seeds), FAEST' repeated-message fix (`2^41`), and deterministic-FAEST adaptive two-message backward-teleportation counterexample.
- **Sylvanite v2 & Counter-Domain-Separated Salting (`track2-qrom-bridge/adaptive-o2h/`, `44` Tier 2 + `31` Tier 3 theorems):** Four-fold structural obstruction against static `000103` on `000005`, hybrid-order flip lifting QROM bounds from $2^{28.9}/2^{18.6}$ to $2^{96.9}$ POPRF / $2^{86.6}$ PW at $\lambda_{\text{PRF}} = 192$ b (with unchanged `000005` server cut-and-choose and blinding-layer redesign requirements), and Counter-DS Salting (`+31.5 b` via an added public 64-bit monotonic server-side counter `ctr`).

### 3. Hardened Pure-Integer 886-Byte PQ Signatures, `wasm-simd128` PQ-JWT & Track 1 Side-Channel Mitigations
- **`track3-lattice-sig/`:** 885–888 B PQ randomized signatures (~1,480 B 4 KB cookie-compatible PQ-JWT, 2.38× smaller than ML-DSA-44's 3,527 B for cached-JWKS verifiers), zero-dep `#![deny(unsafe_code)]` `lattice_sig::jwt` + `PqJwtKeyRing`, portable (`187.6 KiB`) & `wasm-simd128` (`234.4 KiB`, 0 FP ops, 1.51×–1.67× faster) WebAssembly PQ-JWT + live HTTP cookie-auth demo, and saved Valgrind `ctgrind` / ARM64+x86-64 ASM / `dudect` artifacts (caught & fixed a real LLVM `-O3`+LTO secret branch in `prove/gauss.rs`).
- **`track1-sidechannel-audit/`:** 39-symbol x86-64 Zen 3/4/5 static loaded-word audit across OpenSSL 3.0.13, libsodium 1.0.18, mbedTLS 2.28.8, and libgcrypt 1.10.3; drop-in Rust (`padded-secret`) & ISO C99–C2x (`padded_secret.h`) glibc `free()` mitigations; and smoke-tested `cloud-poc/` bundle.

---

## Companion Paper & Checksums

- **Companion Paper:** [`track2-qrom-bridge/paper/bridging_qrom_silos.pdf`](track2-qrom-bridge/paper/bridging_qrom_silos.pdf) (27 pages; zero overfulls, zero warnings, zero errors)
- **Full Reproducibility Commands:** See [`README.md`](README.md#reproducible-verification-commands) and `.github/workflows/ci.yml`.

# antmath

**Independent cryptanalysis, 315 kernel-verified Lean 4 QROM proofs, NIST Round-3 threshold signature reductions, and hardened post-quantum libraries targeting [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes).**

[![CI](https://github.com/steph4n-gh/antmath/actions/workflows/ci.yml/badge.svg)](https://github.com/steph4n-gh/antmath/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/steph4n-gh/antmath)](https://github.com/steph4n-gh/antmath/releases/tag/v0.1.0)
[![Lean 4 Theorems](https://img.shields.io/badge/Lean%204-315%20theorems%20(0%20sorry)-2ea44f)](SOUNDNESS.md)
[![Companion Paper](https://img.shields.io/badge/Paper-27%20pages%20(PDF)-blue)](track2-qrom-bridge/paper/bridging_qrom_silos.pdf)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20Apache--2.0%20%7C%20CC0--1.0-lightgrey)](LICENSE)

[**Companion Paper (PDF)**](track2-qrom-bridge/paper/bridging_qrom_silos.pdf) · [**Soundness & Scope**](SOUNDNESS.md) · [**Headline Results**](#headline-results) · [**Tracks**](#tracks) · [**Reproduce Locally**](#reproduce-locally) · [**Citation**](#citation--license)

---

> [!IMPORTANT]
> **Read [`SOUNDNESS.md`](SOUNDNESS.md) before citing or deploying any result.** It documents the exact four-tier Lean 4 proof taxonomy, inherited upstream assumptions (`anthropics/crypto-notes` pinned at [`a9d52cd52f43`](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9)), checked-in vs. local test logs, and explicit non-claims. Every Lean theorem uses only subsets of `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 native_decide`, `0` custom axioms).

---

## Headline Results

| Target (`crypto-notes`) | Upstream Baseline | `antmath` Result | Proof & Artifact |
| --- | --- | --- | --- |
| **`000024` EitherKEM-1** | `2.1 √γ`; forced `3.14 MB` Level 3 (`+ 2⁻⁶³`) | **Zero-floor linear AES-128 at `1.45 MB` (−53.7%)**, lifted to multi-measurement attackers (`1.40 MB` Compact in Tier 3) | **96** Tier 1 Lean `v4.34.1` thms · [`upstream-lean-bridge/`](track2-qrom-bridge/upstream-lean-bridge/) |
| **Interleaved Quantum Combs** | Fidelity Telescoping `√(2α)` (`1.33×` gap) | **Exact universal constants `c*_asymp = 1` & `c*_global = 2/√3`** (`0` gap via `Φ_sharp` + explicit witness) | **39** Tier 1 Lean `v4.34.1` thms · [`SharpInterleavedComb.lean`](track2-qrom-bridge/upstream-lean-bridge/Bridges/SharpInterleavedComb.lean) |
| **`000006` FAEST' QMB** *(NIST R3)* | Generic BHT `2^(λ/3)` (`2⁴²·⁶⁷ / 2⁶⁴ / 2⁸⁵·³³`) | **Zero-QRAM `2⁵⁹·²⁵ / 2⁹¹·⁰⁵ / 2¹²²·⁹⁰` (+16.6 / +27.1 / +37.6 bits)**; `q ≤ 2⁵⁹ / 2⁹¹ / 2¹²²` in `ℝ` | **44** Tier 1 Lean `v4.34.1` thms · [`FaestQuantumBindingHilbert.lean`](track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) |
| **`000008` MQOM 3.0 & SDitH 3.0** *(NIST R3)* | Classical-only (naive AHU corr-trees `2²¹·⁸`) | **First tight QROM `ε_pre`:** SDitH `2⁵⁴`, MQOM 1-tree `2⁵³`, MQOM corr-trees **`+25.5 b`** (`2⁴⁸`) / **`+23.4 b`** (`2⁴⁶`) | **42** Track 4 Lean `v4.37.1` thms · [`track4-nist-qrom/`](track4-nist-qrom/) |
| **`000013` Lattice VRF + `000005` Sylvanite** | `SHAKE128` (`2⁻⁵·⁰⁵`); Sylvanite `2²⁸·⁹ / 2¹⁸·⁶` | **`+128.5 b` sponge** (`SHAKE256 + 64 B pk_hash`, `0 B` overhead); **Sylvanite v2 `2⁹⁶·⁹ / 2⁸⁶·⁶`**; Counter-DS Salt **`+31.5 b`** | **19** Tier 1 + **44** Tier 2 + **31** Tier 3 thms · [`track2-qrom-bridge/`](track2-qrom-bridge/) |
| **Hardened PQ-JWT & Side-Channel Audit** | `000013` C prototype; `000004` x86-64 lint | **886 B** pure-int PQ sigs (**~1,480 B** 4 KB-cookie PQ-JWT), `wasm-simd128` (`234 KiB`, `0` FP), 39-symbol audit + `padded-secret` | Rust / C / WASM · [`track3-lattice-sig/`](track3-lattice-sig/) · [`track1-sidechannel-audit/`](track1-sidechannel-audit/) |

---

## Formal Verification Inventory (`315` Lean 4 Theorems)

| Tier | Directory | Lean Version | Theorems | Zero-Axiom | Audit Log | Scope |
| --- | --- | --- | ---: | ---: | --- | --- |
| **Tier 1** | [`track2-qrom-bridge/upstream-lean-bridge/`](track2-qrom-bridge/upstream-lean-bridge/) | `v4.34.1` + Mathlib + `000017` | **198** | 0 | [`audit_output.txt`](track2-qrom-bridge/upstream-lean-bridge/audit_output.txt) | Direct `ℂ`-Hilbert proofs compiled against **unmodified** upstream `000017` (`11` modules, `21,936` lines, `0` edited tracked upstream files) |
| **Tier 2** | [`track2-qrom-bridge/adaptive-o2h/lean/`](track2-qrom-bridge/adaptive-o2h/lean/) | `v4.37.1` (zero Mathlib) | **44** | 4 | [`lean_audit.txt`](track2-qrom-bridge/adaptive-o2h/results/lean_audit.txt) | Finite-dimensional adaptive-O2H lower bounds, modular comb ingredients, Sylvanite v2 & Counter-DS certificates |
| **Tier 3** | [`track2-qrom-bridge/lean/`](track2-qrom-bridge/lean/) | `v4.37.1` (zero Mathlib) | **31** | 5 | [`lean_audit.txt`](track2-qrom-bridge/results/lean_audit.txt) | Rational reduction certificates (`EitherKEM-1-Compact` `1.40 MB`), Walk-mode obstructions, Step 7 barrier & `000005` ceilings |
| **Track 4** | [`track4-nist-qrom/lean/`](track4-nist-qrom/lean/) | `v4.37.1` (zero Mathlib) | **42** | 3 | [`lean_audit.txt`](track4-nist-qrom/results/lean_audit.txt) | Standalone FAEST' QMB `NNRat` certs, `000008` QROM decoys & 4 MQOM regimes, `000094` MPC streams, backward-teleportation kernel |
| **Total** | | | **315** | **12** | | **0 `sorry` · 0 `native_decide` · standard axioms only** |

---

## Tracks

### Track 2 — QROM Bridges, Sharp Quantum Combs & Sylvanite v2 ([`track2-qrom-bridge/`](track2-qrom-bridge/))

Companion 27-page paper ([`bridging_qrom_silos.pdf`](track2-qrom-bridge/paper/bridging_qrom_silos.pdf)), **273** Lean 4 theorems (`198` Tier 1 + `44` Tier 2 + `31` Tier 3), and 8 Python verification suites:

- **Zero-QRAM `EitherKEM-1` (`1.45 MB`, −53.7%):** Discharges `SegmentTestBudget` (`Bridges/SegmentSolver.lean`), eliminates the `1 / 2⁵⁷` additive floor in all final Level-1 conclusions (`game_can_be_staged_linear`, `W_LWE = 2²⁴¹ / 2²⁵⁹`), and lifts strictly beyond `IsOneCircuit` via zero-QRAM SSA deferred-measurement purification (`IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable`, `Bridges/EitherKEMLevel1General.lean`). Tier 3 rational Lean further certifies **`EitherKEM-1-Compact` (`1.40 MB`, `1,399,163 B`, `n = 2048, η = 2`)**.
- **Exact Universal Quantum-Comb Constants (`c*_asymp = 1`, `c*_global = 2/√3`):** [`Bridges/SharpInterleavedComb.lean`](track2-qrom-bridge/upstream-lean-bridge/Bridges/SharpInterleavedComb.lean) (`39` theorems, `4,105` lines) breaks through Fidelity Telescoping's `√2` Fuchs–van de Graaf barrier over every finite `AddCommGroup Y` (`Φ_sharp(α) = (α + √(4α - 3α²))/2` for `α ≤ 1`, `1` for `α > 1`, `≤ min(1, (2/√3)√α)` for arbitrary interleaved combs with `q_rev = ∞`) and constructs an explicit `ℂ`-Hilbert witness (`witnessComb`) matching both constants to **zero gap**.
- **`000013` Cat-1 Sponge (`+128.5 b`) & Adaptive `Pseudorandom`:** Upgrades Cat-1 `SHAKE128 + full pk` to `SHAKE256 + 64 B pk_hash` (`−21.7%` sponge blocks, `0 B` proof overhead; `Bridges/QuantumSpongeCat1.lean`) and proves `000103` linear orthogonal challenge collapse (`≤ 40 C d q / L`) + uniform single-point reprogramming bijection (`Bridges/AdaptiveOrthogonalPR.lean`).
- **`000005` Sylvanite v2 & Counter-DS Salting:** Proves four structural obstructions against static `000103` on `000005`, resolves the QROM gap via a hybrid-order flip (**`2²⁸·⁹ → 2⁹⁶·⁹` POPRF**, **`2¹⁸·⁶ → 2⁸⁶·⁶` PW** at `λ_PRF = 192 b`, `E = 2⁶³`), and shows Counter-Domain-Separated Salting gains **`+31.5 b`** (`s = 128 b` flips vacuous → non-vacuous `2⁻¹⁵·⁵⁰`; `s = 192 b` hits `2⁻⁴⁷·⁵⁰`).

<details>
<summary><strong>Detailed Tier 1 / Tier 2 theorem bounds & explicit scope caveats</strong></summary>

- **EitherKEM-1 (`96` Tier 1 theorems; `92/96` no `SegmentTestBudget`, `194/198` Tier 1 overall):** `eitherKEM1_oneCircuit_linear_quantum_security` (`≤ 2.35 γ` for `γ ≤ 1/4`, `≤ 4 γ` for all `γ` at `D ≥ 2⁴⁰`, `E.depth ≤ D`, `W_LWE = 2²⁴¹ / 2²⁵⁹`; private helper `level1_eight_linear_delta2_le` not separately listed in `Audit.lean`); `eitherKEM1_postProc_multiMeasure_linear_quantum_security` (`K ≤ 2²⁶`, `≤ 2.38 γ` / `≤ 5 γ`); `eitherKEM1_purifiable_linear_quantum_security` (`≤ 2.35 γ_p` / `≤ 4 γ_p` with `g_p ≤ D`). Excludes post-prelude classical RAM (`.load`/`.store`) and post-prelude `.ask .decaps` (sufficient construction, not impossibility).
- **EitherKEM-1-Compact (`1.40 MB`, Tier 3 rational Lean):** `1,399,163 B` (`−53,248 B` vs. `EitherKEM-1`), `n = 2048, η = 2`, supplied-count CBD(2) Chernoff `< 2⁻⁷⁴²`, `W = 2²³⁶ / 2²⁵⁴` decoupled & `2²³⁴ / 2²⁵²` joint; continuous-boundary 19-bit standard LWE (`2²³⁸ / 2²⁵⁶`) is Python-modeled.
- **Sharp Interleaved Comb (`39` Tier 1 theorems):** Defined directly in Zhandry's compressed-oracle representation (`Shared.Quantum.Compressed.Cells`) for valid distinct reveals, `L > 0`, unit state, and any PSD effect (`IsEffect`), with witness lower bound `p_real - p_ideal ≥ Φ_sharp(1/L) - 1/(L(M - 1))`.
- **Adaptive Orthogonal PR (`19` Tier 1 theorems):** Proves fixed-circuit `000103` collapse, expectation-level multi-challenge telescoping (assuming `htele`), and uniform single-point reprogramming bijection; interactive `000013` `Prove` / deterministic-real vs. cached-ideal `Challenge` (`System.lean:95-98`) / `d_alt` coupling is proved in prose. Modeled 4-term non-lattice adaptive `PR` (`2⁻⁴¹·⁵⁰ / 2⁻⁵⁷·⁰⁰ / 2⁻⁷³·⁰⁰`) excludes upstream lattice terms and `2 * rest`.
- **Sylvanite v2 & Counter-DS Salt:** Adding a public 64-bit monotonic server-side session counter `ctr` is an additional protocol requirement (`000005` has no built-in request counter); Sylvanite v2 is a QROM proof/parameter blueprint (not a drop-in patch on `000005/code`, and leaves `000005` cut-and-choose server verifiability unchanged). See [`SOUNDNESS.md`](SOUNDNESS.md).

</details>

---

### Track 4 — NIST PQC Round 3 Additional Signatures QROM ([`track4-nist-qrom/`](track4-nist-qrom/))

**44** Tier 1 `ℂ`-Hilbert Lean `v4.34.1` theorems + **42** standalone Track 4 Lean `v4.37.1` theorems + complex Hilbert-space & numerical verification suite ([`nist_r3_qrom_verify.py`](track4-nist-qrom/python/nist_r3_qrom_verify.py)) + report ([`NIST_R3_QROM_REPORT.md`](track4-nist-qrom/NIST_R3_QROM_REPORT.md)):

- **Zero-QRAM FAEST' Quantum Message Binding (`+16.59 / +27.05 / +37.57 bits` over BHT):** Proved **end-to-end over `ℂ`** against unmodified `000017` `Shared.Quantum.Compressed` in [`Bridges/FaestQuantumBindingHilbert.lean`](track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) (`2,766` lines, `44` theorems): upgrades `Transition.lean:108-109` from `√(8p)` to sharp `√(6p)` for monotone/empty-cell properties (`¬P (update D x none)`), covers both fixed-schedule interleaved `TwoOracleAlgorithm` and superposition `either` queries against true uniform classical RO averaging `(unif (X → Y)).ex`, and proves **9 real-number `< 1/2` certificates** at `λ ∈ {128, 192, 256}` (`q ≤ 2⁵⁹ / 2⁹¹ / 2¹²²`; Python conservative `6m` crossings `2⁵⁹·²⁵ / 2⁹¹·⁰⁵ / 2¹²²·⁹⁰`; simulated up to `𝔽₁₆` dim `235,824`).
- **First Tight QROM Presignature Reduction (`ε_pre`) for `000008` Threshold Selection Signatures:** Form-(T) zero-algebra XOR decoy (`MQOM / Mirath / RYDE`) and constructive `𝔽₂` Form-(V) kernel decoy (`dim ker(M_rnd) ≥ 240`, `SDitH 3.0`) give `ε_pre < 1/2` at:
  - **SDitH 3.0** (`d = 0`): **`2⁵⁴ / 2⁵³ / 2⁵²`** (fast Lean; short Python)
  - **MQOM 3.0 one-tree** (`d = 2`, 3-oracle `(g₁, g₂, H)` hybrid): **`2⁵³ / 2⁵³ / 2⁵²`** (Lean)
  - **Mirath / RYDE** (`d = 0`): **`2⁵² / 2⁵¹ / 2⁵⁰`** (Python, conservative `256 b`)
  - **MQOM 3.0 correlated-trees** (`2ν = 8 ⇒ 64×` quadratic QPGOW scaling): rescued from naive AHU collapse (`> 1` at `2²⁴ / 2²³ / 2²²`) across all four honest `000103` regimes (all Lean-certified): Clock Detection **`2⁴⁸ / 2⁴⁷ / 2⁴⁶`** (`+25.5 b`), Clock Search **`2⁴⁶ / 2⁴⁵ / 2⁴⁴`** (`+23.4 b`), zero-QRAM `AmplifiedSegment` Detection **`2³⁵ / 2³⁴ / 2³⁴`**, and Extraction **`2³⁴ / 2³³ / 2³³`**.
- **Companion `000094` / `000006` Results:** SHAKE256 MPC stream upgrade (`30θ`, joint `c = 256` vs. `c = 512`, mandatory 256-bit seeds clearing AES-CTR's `2⁴⁴ / 2³⁸` wall), FAEST' repeated-message vacuity fix (`-- → 2⁴¹` on FAEST', `2⁵¹` under `thm:secret-rho`), and the adaptive two-message deterministic-FAEST backward-teleportation counterexample (`Pr_bwd = 1.0`, err `4.44e-16`).

<details>
<summary><strong>Detailed FAEST' QMB & 000008 formalization scope</strong></summary>

- **Tier 1 `FaestQuantumBindingHilbert.lean`:** The 9 real-number `< 1/2` certificates instantiate `ext = √(2/2^λ)` and `H₀` extraction directly inside `ℝ` under each certificate's explicit structural, cardinality, and query-budget premises (`hInj`, `card(F) = card(Y₃) = 2^λ`, `card(Y₀) = 2^{2λ}`, `q ≤ 2⁵⁹ / 2⁹¹ / 2¹²²`, plus `hSplitInj` & `hPoly` for Edit C3). Compiles inside `000017` without cross-importing `000006`; the one-signature/two-message game, concrete `verify'`/`verifyBits'`, and algebraic/trace Edit C3 correspondence are verified externally against `000006/lean/Potluck/Spec/Binding.lean:21-25`, `Spec/Scheme.lean:120-139`, and `Binding/Verify.lean:15-71,114-150`.
- **Track 4 standalone `NNRat` certs (`FaestQuantumBinding.lean`):** Certify component inequalities and rational envelopes independently for `combined_qbind_lt_half` given `tail + ext ≤ B`; `nist_r3_qrom_verify.py:173-181` evaluates simplified combined totals `0.3457 / 0.4629 / 0.1421 < 1/2`.
- **`000008` Selection Signatures (`SelectionQrom.lean`):** Bounds cover `ε_pre` (keeping `2 Adv^{euf-nma-Q}` symbolic, apples-to-apples with FAEST' `ε_pre` `2⁵⁴ / 2⁵³ / 2⁵²`); Form-(T) and Form-(V) decoys are checked on locally generated random instances in `nist_r3_qrom_verify.py:1009-1111`; Clock O2H regimes inherit `000103`'s QRAM model; Regimes 1 & 3 use Decision-QPGOW, Regimes 2 & 4 quantum Search-QPGOW; `faest_secret_rho_lifts_to_2_50` certifies the single additive term `8*(2⁵⁰)²/2¹²⁸ < 2⁻²⁴`.

</details>

---

### Track 3 — 886-Byte PQ Signatures, `wasm-simd128` & PQ-JWT ([`track3-lattice-sig/`](track3-lattice-sig/))

Pure-integer constant-time Rust workspace (`vrf-primitives`, `lattice-sig`, `lattice-sig-wasm`, `publish = false` research source release) implementing `000013` Protocol v1 + upgraded **Protocol v2 (`SHAKE256 + 64 B pk_hash`)**:

- **4 KB Cookie-Compatible PQ-JWTs:** `885–888 B` randomized signatures (**`~1,480–1,484 B`** PQ-JWT, **2.38× smaller** than ML-DSA-44's `3,527 B`) with unique deterministic 32 B VRF outputs, breaking even on the cached `323 kB` (`~1.42 MB` parsed RAM) public key at 158 binary / 210 JWKS tokens.
- **Zero-Dep `#![deny(unsafe_code)]` JWT & Live Cookie-Auth:** Built-in `lattice_sig::jwt` + `PqJwtKeyRing` (RFC 8259 strict JSON, RFC 4648 canonical base64url, constant-time `kid` lookup, `u128` leeway) powering a live `node:http` PQ-JWT Cookie-Auth demo (`Set-Cookie` `1,554–1,557 B`, zero-downtime key rotation + revocation, `7/7` HTTP 400 + `16/16` HTTP 401).
- **Pure-Integer `wasm-simd128` (`234.4 KiB`, `0` FP ops):** Hardware `i64x2.extmul` & `i32x4.lt_u` acceleration (`7,276` SIMD ops, 3/3 bit-exact v2 parity) delivering **`162.95 ms` sign / `31.92 ms` verify** on Node.js 24 (`1.51× / 1.53×` faster than pre-opt) and **`164.11 ms / 34.00 ms`** on Bun 1.3 (`1.67× / 1.40×`), with monotonic trap-safe handles and `0` surviving scanned secret markers in Probes A/B & HTTP shutdown.
- **Binary CT & Memory Erasure Verification:** Valgrind `ctgrind` caught and fixed a real LLVM `-O3`+LTO secret branch in `prove/gauss.rs` (`19,488 → 0` errors across 12/12 suites + 3/3 positive controls exit `42`); `0` FP ops across audited ARM64, x86-64, & WASM symbols; Apple M4 Pro `dudect` `|t| ≤ 1.601`; automatic volatile erasure verified across all 24 keygen, 6 proving, and 4 `SecretKey::drop` heap buffers (`107/107` macOS & `108/108` Linux tests, Miri `7/7` on macOS, `0` warnings across 4 Clippy + 2 rustdoc targets).

---

### Track 1 — x86-64 Loaded-Word Static Audit & glibc `free()` Mitigations ([`track1-sidechannel-audit/`](track1-sidechannel-audit/))

- **39-Symbol Static Audit ([`AUDIT_REPORT.md`](track1-sidechannel-audit/AUDIT_REPORT.md)):** Conservative `000004` loaded-word scan across Ubuntu 24.04 OpenSSL 3.0.13, libsodium 1.0.18, mbedTLS 2.28.8, and libgcrypt 1.10.3 (11/39 have 0 in-loop/under-loop hits; surfaces mbedTLS `mpi_mul_hlp`, T-table AES, and OpenSSL `ecp_nistz256_point_add` with 74 secret-limb jump sinks). `lint_ext.py --self-test` passes **69 planted / 27 clean / 0 wrong**.
- **Drop-In Mitigations:** Zero-dep Rust [`padded-secret`](track1-sidechannel-audit/padded-secret/) (`10/10` release tests, Miri `3/3`, `250/250` repeated `--test-threads=2` runs) and strict ISO C99–C2x [`padded_secret.h`](track1-sidechannel-audit/c/padded_secret.h) (`2,048` mixed allocations + `64` over-aligned checks per run, `0` errors across UBSan / ASan+UBSan / `_FORTIFY_SOURCE=3`, Valgrind Memcheck `PASS` at `-O2`, `-O3`, `-DNDEBUG -O3`).
- **Cloud PoC & Advisories:** Smoke-tested [`cloud-poc/`](track1-sidechannel-audit/cloud-poc/) bundle (bare-metal Zen 3/4/5 timing capture not yet run) and draft advisories in [`advisories/UPSTREAM_DISCLOSURES.md`](track1-sidechannel-audit/advisories/UPSTREAM_DISCLOSURES.md).

---

## Repository Layout

```text
antmath/
├── SOUNDNESS.md                         # Four-tier proof taxonomy, inherited assumptions & non-claims
├── track2-qrom-bridge/                  # 273 Lean 4 theorems + 27-page companion PDF + 8 Python suites
│   ├── paper/bridging_qrom_silos.pdf    # Companion paper (LaTeX source alongside)
│   ├── upstream-lean-bridge/            # Tier 1: 198 Lean v4.34.1 C-Hilbert theorems (11 modules, 21,936 lines)
│   ├── adaptive-o2h/                    # Tier 2: 44 Lean v4.37.1 theorems + 6 Python suites (Sylvanite v2)
│   ├── lean/                            # Tier 3: 31 Lean v4.37.1 rational certificates (EitherKEM-1-Compact)
│   └── python/                          # Core EitherKEM & sponge Python models
├── track4-nist-qrom/                    # 42 Lean v4.37.1 theorems + Hilbert/numerical Python suite (FAEST' & 000008)
├── track3-lattice-sig/                  # 886 B PQ Lattice VRF/sig Rust workspace, wasm-simd128, PQ-JWT & CT suite
├── track1-sidechannel-audit/            # 39-symbol x86-64 audit, padded-secret (Rust + ISO C) & cloud-poc
└── .github/workflows/ci.yml             # Automated CI (Lean, Rust/WASM, C sanitizers/Valgrind, Python, Tier 1)
```

---

## Reproduce Locally

<details open>
<summary><strong>1. Standalone Lean 4.37.1 Proofs (117 theorems, zero Mathlib, ~8 s total)</strong></summary>

```sh
(cd track2-qrom-bridge/lean && lake clean && lake build && lake env lean QromBridge/Audit.lean)
(cd track2-qrom-bridge/adaptive-o2h/lean && lake clean && lake build && lake env lean AdaptiveO2H/Audit.lean)
(cd track4-nist-qrom/lean && lake clean && lake build && lake env lean NistQrom/Audit.lean)
```

</details>

<details>
<summary><strong>2. Tier 1 Upstream Lean 4.34.1 C-Hilbert Bridge (198 theorems, requires pinned crypto-notes + Mathlib cache)</strong></summary>

```sh
git clone https://github.com/anthropics/crypto-notes.git /tmp/crypto-notes
git -C /tmp/crypto-notes checkout a9d52cd52f439085d5bcb306a8c318cd258878e9
(cd /tmp/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes && lake exe cache get)

track2-qrom-bridge/upstream-lean-bridge/verify.sh \
  /tmp/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes

# Verify upstream tracked cleanliness separately
git -C /tmp/crypto-notes diff --stat
git -C /tmp/crypto-notes diff --cached --stat
```

</details>

<details>
<summary><strong>3. Python Verification Suites (9 suites) & Companion Paper PDF</strong></summary>

```sh
# Requires Python 3 + numpy, scipy, mpmath
(cd track2-qrom-bridge/python && python3 eitherkem_tight.py && python3 silo1_qrom_rescue.py)
(cd track2-qrom-bridge/adaptive-o2h/python \
  && python3 adaptive_o2h_hilbert.py \
  && python3 concrete_breakthroughs.py \
  && python3 multi_reveal_and_adaptive_pr.py \
  && python3 sylvanite_v2_blueprint.py \
  && python3 interleaved_domain_sep.py \
  && python3 sharp_comb_constant.py)

CRYPTO_NOTES_DIR=/tmp/crypto-notes python3 track4-nist-qrom/python/nist_r3_qrom_verify.py

# Recompile 27-page companion paper (requires tectonic)
(cd track2-qrom-bridge/paper && tectonic bridging_qrom_silos.tex)
```

</details>

<details>
<summary><strong>4. Track 3 Rust, WebAssembly SIMD128 & Binary CT Suite</strong></summary>

```sh
cd track3-lattice-sig
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
cargo test --workspace --release

# Build wasm-simd128 and run PQ-JWT + live HTTP Cookie-Auth demos
RUSTFLAGS="-C target-feature=+simd128" cargo build -p lattice-sig-wasm \
  --target wasm32-unknown-unknown --release --target-dir target/wasm-simd128
node crates/lattice-sig-wasm/demo_pq_jwt.mjs \
  target/wasm-simd128/wasm32-unknown-unknown/release/lattice_sig_wasm.wasm
node crates/lattice-sig-wasm/demo_http_cookie_auth.mjs \
  target/wasm-simd128/wasm32-unknown-unknown/release/lattice_sig_wasm.wasm

# Valgrind CT (Linux/Docker) and dudect timing check
./ct-audit/run_valgrind_ct.sh
cargo run --release --example ct_timing 24000
```

</details>

<details>
<summary><strong>5. Track 1 Rust <code>padded-secret</code>, ISO C Sanitizers, Valgrind & Static Linter</strong></summary>

```sh
(cd track1-sidechannel-audit/padded-secret \
  && cargo clippy --all-targets -- -D warnings \
  && RUSTDOCFLAGS="-D warnings" cargo doc --no-deps \
  && cargo test --release)

(cd track1-sidechannel-audit/c \
  && cc -std=c17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all test_padded_secret.c -o /tmp/test_ps \
  && /tmp/test_ps && rm -f /tmp/test_ps \
  && ./run_valgrind_ct.sh)

python3 track1-sidechannel-audit/tools/lint_ext.py --self-test
```

</details>

---

## Citation & License

- **Cite:** Use GitHub's *"Cite this repository"* button or [`CITATION.cff`](CITATION.cff).
- **Security:** Experimental research cryptography — see [`SECURITY.md`](SECURITY.md) and [`SOUNDNESS.md`](SOUNDNESS.md).
- **License:** Dual-licensed **MIT / CC0-1.0** for Tracks 2 & 4 (matching `anthropics/crypto-notes`) and **MIT / Apache-2.0** for Track 1 & 3 Rust/C crates. See [`LICENSE`](LICENSE) for full details and third-party attributions.

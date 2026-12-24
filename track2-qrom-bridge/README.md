# Track 2 — Bridging QROM Theory Silos in `anthropics/crypto-notes`

[**Companion Paper (PDF)**](paper/bridging_qrom_silos.pdf) · [**Tier 1 Lean Bridge (198 thms)**](upstream-lean-bridge/README.md) · [**Adaptive O2H & Sylvanite v2**](adaptive-o2h/ADAPTIVE_O2H_REPORT.md) · [**Core Technical Report**](QROM_BRIDGE_REPORT.md) · [**Soundness & Scope**](../SOUNDNESS.md)

> [!NOTE]
> Companion paper, 8 reproducible Python suites, and **273 kernel-verified Lean 4 theorems** (`198` Tier 1 Lean `v4.34.1` + `44` Tier 2 + `31` Tier 3 Lean `v4.37.1`; `0 sorry`, `0 native_decide`, standard axioms only) targeting [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (MIT / CC0 1.0).

---

## Headline Findings

| Finding | Target | Quantitative Outcome | Primary Artifact |
| --- | --- | --- | --- |
| **1. Zero-QRAM `EitherKEM-1` Bandwidth Cut** | `000024` EitherKEM | **3.14 MB → 1.45 MB (−53.7%, −1,686,473 B)** zero-floor linear AES-128 across `IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable` (`W_LWE = 2²⁴¹ / 2²⁵⁹`); **`1.40 MB` Compact** in Tier 3 (`−53,248 B`) | [`upstream-lean-bridge/`](upstream-lean-bridge/README.md) · [`EitherKEMBridge.lean`](lean/QromBridge/EitherKEMBridge.lean) |
| **2. Walk-Mode Obstructions** | `000103` Walk on `000024` | Serialized `thm:fo-walk` overflows `> 1` at L3/L5 (`2⁺¹⁸·¹⁹ / 2⁺⁶⁷·⁴⁵`), L1 `p_unif = 2⁻³²·⁶` breaks `2⁻⁹⁰ γ`, and 1-bit `DetectingCircuit` breaks `000059` `HybridArgumentFor` (`J ≥ 2`); zero-QRAM `AmplifiedSegment` stays `< 2⁻⁹⁸` | [`EitherKEMBridge.lean`](lean/QromBridge/EitherKEMBridge.lean) · [`eitherkem_tight.py`](python/eitherkem_tight.py) |
| **3. Sponge Win + Adaptive Barrier + Adaptive `PR`** | `000013` Lattice VRF + `000094` | `SHAKE256 + 64 B pk_hash`: **`+128.5 b`** (`2⁻⁵·⁰⁵ → 2⁻¹³³·⁵⁹` native; `2⁻³·⁵⁶ → 2⁻¹³²·⁰⁹` per-call `2k−1`), **`−21.7%` blocks**, `0 B` overhead; depth-2 barrier refutes static `cor:sparse` on Step 7 by `+116.3 b`; linearizes adaptive `PR` to `≤ 40 C d q / 2^(mβ)` | [`QuantumSpongeCat1.lean`](upstream-lean-bridge/Bridges/QuantumSpongeCat1.lean) · [`AdaptiveOrthogonalPR.lean`](upstream-lean-bridge/Bridges/AdaptiveOrthogonalPR.lean) |
| **4. Sharp Interleaved Quantum Combs** | `[q_E] × [L]` Adaptive Combs | Breaks `√2` Fidelity Telescoping wall via `Φ_sharp(α) ≤ (2/√3)√α` + matching `ℂ`-Hilbert witness (`witnessComb`): **exact universal constants `c*_asymp = 1` & `c*_global = 2/√3`** (`0` gap) | [`SharpInterleavedComb.lean`](upstream-lean-bridge/Bridges/SharpInterleavedComb.lean) · [`sharp_comb_constant.py`](adaptive-o2h/python/sharp_comb_constant.py) |
| **5. Sylvanite Obstructions, v2 & Counter-DS Salt** | `000005` Sylvanite (`qprf`) | Four obstructions block static `000103` under original hybrid order; hybrid-order flip reaches **`2⁹⁶·⁹` POPRF / `2⁸⁶·⁶` PW** (`λ_PRF = 192 b`); Counter-DS Salt gains **`+31.5 b`** (`s = 128 b` non-vacuous, `s = 192 b` safe) | [`ADAPTIVE_O2H_REPORT.md`](adaptive-o2h/ADAPTIVE_O2H_REPORT.md) · [`SylvaniteBridge.lean`](lean/QromBridge/SylvaniteBridge.lean) |
| **6. Tier 1 `ℂ`-Hilbert FAEST' QMB** | `000006` FAEST' *(NIST R3)* | Upgrades `Transition.lean:108-109` (`√(8p) → √(6p)` for monotone properties), proves Theorem 6.1 over `ℂ` against uniform RO averaging (`TwoOracleAlgorithm` & superposition `either`), + **9 `ℝ` `< 1/2` certs** at `q ≤ 2⁵⁹ / 2⁹¹ / 2¹²²` | [`FaestQuantumBindingHilbert.lean`](upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) |

<details>
<summary><strong>Detailed technical notes on each finding & upstream line references</strong></summary>

1. **`000024` EitherKEM:** Pairs `000021` `OneCircuitAttackers` with **zero-QRAM `000103` `AmplifiedSegment` / `TransformBySegment`** (`Statements.lean:99` for `AmplifiedSegment`, `Statements.lean:151` for `TransformBySegment`, 3 runs, outputting `E.finds μ` directly at 1 membership test to `M` per query per `000024` Step 4/6), lifting beyond `IsOneCircuit` via zero-QRAM SSA deferred-measurement purification in [`EitherKEMLevel1General.lean`](upstream-lean-bridge/Bridges/EitherKEMLevel1General.lean). `EitherKEM-1-Compact` (`n = 2048, η = 2`) trims another `53,248 B` to `1.40 MB` (`1,399,163 B`, `< 8.3%` LWE overhead, exact CBD(2) Chernoff `< 2^-742`, `W = 2^236 / 2^254` decoupled & `2^234 / 2^252` joint — certified in Tier 3 rational Lean [`EitherKEMBridge.lean`](lean/QromBridge/EitherKEMBridge.lean)); [`eitherkem_tight.py`](python/eitherkem_tight.py) further explores the continuous-boundary **19-bit** standard LWE threshold (`2^238 / 2^256`, exact `237.07 / 255.07`, Python-modeled).
2. **Walk-Mode Obstructions:** Parallel-layer `BlockSetting` avoids false-alarm overflow only with `W_b = ⌈Q/Δ⌉` sub-layer splitting (`≤ 2^-90.71`), which is unproved in `000103`, still requires QRAM, and still breaks `HybridArgumentFor`.
3. **`000013` Step 7 Barrier:** Per `000013` `params.json` and `Rows.lean:23`, Step 7's secret digits have exact length `m * bits = 136 / 200 / 264` bits (Cat-1/3/5; only static hops like Step 1's 256-bit seed admit `cor:sparse`). Because Step 7 adaptively reprograms `H(2,(pk,x,d*))` and reveals `d*`, our depth-2 quantum distinguisher achieves `Δ(r,t) = (1/2)√(1 - (1 - 2/2^r)^(2t))`, refuting static `cor:sparse` by `+116.3 b` at Cat-5 `t = 1` (`r = 264`) and `+56.0 b` at Cat-5 `W = 2^128` while `000013`'s `√(W / 2^r)` survives.
4. **`000005` Four-Fold Structural Obstruction (`P192T`, `K = 15`, `l = 2^213.017`):** (1) Legendre PRF A3 blocks coherent testing (`cor:guess = 2^28.40` POPRF, 0.50 b worse than `2^28.9`) + `lem:renyi` (TV `~ 2^-4`) blocks M-LWE-today; (2) 1-bit `DetectingCircuit` overflows (`2^+141.84`) and breaks `lem:renyi`; (3) `FindingCircuit` (`thm:find`) suffers an ideal-game Grover-hit blowup (`(12 lg n + 50)*E[findProb] >= 69.59 n^2/l` in verbatim `000103` `BlockSetting.walk` simulation, exploding to `2^+128.01` at `a = 2^165` and `2^+54.01` under `ConstantOverhead` `n = 2^128`); (4) `G_1 -> G_2` (`patched` / `Shown G s`, `PrfDefs.lean:25-51`, `PrfVeilDefs.lean:64-86`) performs interactive adaptive reprogramming of `H_2`, so even with an ideal QPRF our depth-2 attack gets `Δ = 2^-106.51` (+85.6 b over `FindingCircuit`, +96.9 b over `TransformBySegment`).
5. **Tier 1 `FaestQuantumBindingHilbert.lean`:** Directly imports unmodified `000017` `Shared.Quantum.Compressed.Collisions`, upgrading `Transition.lean:108-109` from `√(8p)` to sharp `√(6p)` for monotone/empty-cell database properties (`¬P (update D x none)`) over every finite `AddCommGroup Y` (zero character theory) and proving Theorem 6.1 against true classical uniform RO averaging `(unif (X → Y)).ex` for both fixed-schedule interleaved `TwoOracleAlgorithm` and superposition `either` queries, plus **9 real-number `< 1/2` certs** instantiating `ext = √(2/2^λ)` & `H₀` extraction directly in `ℝ` at `λ ∈ {128,192,256}` under each certificate's explicit structural, cardinality, and query-budget premises (`hInj`, `|F| = |Y₃| = 2^λ`, `|Y₀| = 2^{2λ}`, `q ≤ 2^59 / 2^91 / 2^122`, plus `hSplitInj` & `hPoly` for Edit C3; external `000006` `Binding.lean:21-25`, `Scheme.lean:120-139`, `Verify.lean:15-71,114-150` correspondence).

</details>

---

## Contents

| Component | Path | Summary |
| --- | --- | --- |
| **Companion Paper** | [`paper/bridging_qrom_silos.pdf`](paper/bridging_qrom_silos.pdf) ([`.tex`](paper/bridging_qrom_silos.tex)) | 27-page IACR ePrint / arXiv format paper (zero overfulls/warnings/errors) |
| **Core Technical Report** | [`QROM_BRIDGE_REPORT.md`](QROM_BRIDGE_REPORT.md) | Detailed derivations for EitherKEM, Walk obstructions, `000013` sponge, & Sylvanite obstructions |
| **Tier 1 Upstream Lean `v4.34.1` Bridge** | [`upstream-lean-bridge/`](upstream-lean-bridge/README.md) | **198** audited theorems, `11` modules, `21,936` lines, `0` modified tracked upstream files (`96` EitherKEM/Sponge + `39` `SharpInterleavedComb` + `19` `AdaptiveOrthogonalPR` + `44` `FaestQuantumBindingHilbert`) |
| **Tier 2 Adaptive O2H & Sylvanite v2** | [`adaptive-o2h/`](adaptive-o2h/ADAPTIVE_O2H_REPORT.md) | **44** zero-Mathlib Lean `v4.37.1` theorems + 6 Python suites (`adaptive_o2h_hilbert.py` through `sharp_comb_constant.py`) |
| **Tier 3 Rational Certificates** | [`lean/QromBridge/`](lean/QromBridge/) | **31** zero-Mathlib Lean `v4.37.1` theorems (`EitherKEMBridge`, `VrfSpongeBridge`, `SylvaniteBridge`, `RatMath`; [`results/lean_audit.txt`](results/lean_audit.txt)) |
| **Core Python Models** | [`python/`](python/) | [`eitherkem_tight.py`](python/eitherkem_tight.py) and [`silo1_qrom_rescue.py`](python/silo1_qrom_rescue.py) |

---

## Quick Reproduction

```sh
# 1. Build and axiom-audit all 75 zero-Mathlib Lean 4.37.1 theorems (31 Tier 3 + 44 Tier 2)
(cd lean && lake clean && lake build && lake env lean QromBridge/Audit.lean)
(cd adaptive-o2h/lean && lake clean && lake build && lake env lean AdaptiveO2H/Audit.lean)

# 2. Replay all 198 upstream Lean 4.34.1 C-Hilbert bridge theorems (copies 11 untracked
#    bridge files into <000017>/lean/bridges/Bridges/, builds, & diffs audit_output.txt;
#    verify pinned commit & tracked cleanliness separately via git rev-parse HEAD, git diff --stat, & git diff --cached --stat)
upstream-lean-bridge/verify.sh /path/to/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes

# 3. Re-run all 8 Python verification suites (requires Python 3 + numpy; scipy for SDP scripts)
(cd python && python3 eitherkem_tight.py && python3 silo1_qrom_rescue.py)
(cd adaptive-o2h/python \
  && python3 adaptive_o2h_hilbert.py \
  && python3 concrete_breakthroughs.py \
  && python3 multi_reveal_and_adaptive_pr.py \
  && python3 sylvanite_v2_blueprint.py \
  && python3 interleaved_domain_sep.py \
  && python3 sharp_comb_constant.py)

# 4. Recompile the 27-page LaTeX companion paper (requires tectonic)
(cd paper && tectonic bridging_qrom_silos.tex)
```

## License

Dual-licensed under **MIT** or **CC0 1.0** (matching `anthropics/crypto-notes`). See [`../LICENSE`](../LICENSE).

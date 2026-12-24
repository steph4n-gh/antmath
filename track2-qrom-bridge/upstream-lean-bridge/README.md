# Upstream Lean 4 `ℂ`-Hilbert Bridge (`Tier 1` — `198` Audited Theorems)

[**Module Layout**](#module-layout) · [**Audited Theorems (10 Sections)**](#key-proved-theorems-198-audited) · [**Scope & Boundaries**](#inherited-upstream-scope--exact-sharp-mathematical-boundary) · [**One-Command Replay**](#one-command-replay) · [**Soundness**](../../SOUNDNESS.md)

> [!IMPORTANT]
> **Kernel-verified Lean 4 (`v4.34.1`) `ℂ`-Hilbert bridge** compiled directly against unmodified [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) pinned at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (**ZERO modified tracked upstream files** — not even `lakefile.toml`; `verify.sh` copies these 11 untracked modules into `lean/bridges/Bridges/`).
>
> - **11 modules · 21,936 lines · 198 audited theorems** (`0` errors, `0` warnings, `0 sorry`, `0 Lean.ofReduceBool`, standard axioms `[propext, Classical.choice, Quot.sound]` only; see [`audit_output.txt`](audit_output.txt)).
> - **194/198** audited declarations carry **ZERO bridge boundary hypotheses** (`SegmentTestBudget` discharged; 4 retained legacy Round-1 theorems in `EitherKEM000103.lean` remain superseded).
> - **Zero additive probability floor** (`1 / 2^57` floor completely eliminated) in all final Level-1 security conclusions in `EitherKEMLevel1Linear.lean` and `EitherKEMLevel1General.lean`.

---

## Module Layout

| File | Lines | Audited | Primary Role |
| --- | ---: | ---: | --- |
| [`Bridges/OneCircuitCompiler.lean`](Bridges/OneCircuitCompiler.lean) | 1,339 | 10 | Exact compiler from `IsOneCircuit` attackers into zero-QRAM `OneWayToHiding.Attacker` (`memory = 0`, `.rename` → `Equiv.Perm Q`, exact `mean` equality, `HasQueryDepth ≤ E.depth`) |
| [`Bridges/SegmentRelativeFalseAlarms.lean`](Bridges/SegmentRelativeFalseAlarms.lean) | 2,148 | 14 | Exact `Extractor` law, Chebyshev-impulse `amplifyBody` decomposition, weighted partition `segmentExtractorOf` / `segmentExtractor`, & strictly linear-in-`Q` relative false alarms |
| [`Bridges/SegmentSolver.lean`](Bridges/SegmentSolver.lean) | 3,230 | 11 | Unconditional discharge of `SegmentTestBudget`: compiles weighted zero-QRAM `Segments` directly into `EitherKEM`'s concrete `Solver` (`runCostSeg L u ≤ 3 * runCost L u`) |
| [`Bridges/EitherKEM000103.lean`](Bridges/EitherKEM000103.lean) | 1,219 | 19 | `SegmentTestBudget`-free (`15` + `4` retained legacy Round-1) zero-QRAM linear-O2H LWE reductions connecting `000024`, `000059`, and `000103` |
| [`Bridges/EitherKEMLevel1Linear.lean`](Bridges/EitherKEMLevel1Linear.lean) | 1,518 | 18 | Zero-floor `EitherKEM-1` linear-in-`γ` quantum reduction (`game_can_be_staged_linear`, `W_LWE = 2^241 / 2^259`, `≤ 2.35 γ` for `γ ≤ 1/4`, `≤ 4 γ` for all `γ`) |
| [`Bridges/EitherKEMLevel1General.lean`](Bridges/EitherKEMLevel1General.lean) | 4,379 | 16 | Zero-QRAM SSA deferred-measurement purification (`≤ 145` arity-3 gates, 1 scratch qubit), lifting strictly across `IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable` |
| [`Bridges/QuantumSpongeCat1.lean`](Bridges/QuantumSpongeCat1.lean) | 207 | 8 | Companion `000094` `QuantumSponge` instantiation on `SHA3.shake256.mode` (`r = 1088, c = 512`) at Cat-1 `SHAKE256 + 64 B pk_hash` (`≤ 2^-133` / `2^-132`) |
| [`Bridges/SharpInterleavedComb.lean`](Bridges/SharpInterleavedComb.lean) | 4,105 | 39 | **Moonshot Σ:** Complete `ℂ`-Hilbert Sub-Normalized Projection-World Sharp Interleaved Comb Theorem (`Φ_sharp(α) ≤ (2/√3)√α`, `q_rev = ∞`) + exact witness (`c*_global = 2/√3`, `c*_asymp = 1`) |
| [`Bridges/AdaptiveOrthogonalPR.lean`](Bridges/AdaptiveOrthogonalPR.lean) | 790 | 19 | **Moonshot Σ:** End-to-end `000103` linear orthogonal challenge collapse (`≤ 40 C d q / L`, assuming `htele`) & uniform single-point reprogramming bijection |
| [`Bridges/FaestQuantumBindingHilbert.lean`](Bridges/FaestQuantumBindingHilbert.lean) | 2,766 | 44 | **Theorem 6.1:** End-to-end `ℂ`-Hilbert FAEST' Zero-QRAM Quantum Message Binding (monotone `√(6p)` upgrade over `Transition.lean:108-109`, fixed-schedule `TwoOracleAlgorithm` & superposition `either`, 9 `ℝ` `< 1/2` certs) |
| [`Bridges/Audit.lean`](Bridges/Audit.lean) | 235 | — | `#print axioms` audit covering all **198 main theorems** across all 10 proof modules |
| **Total** | **21,936** | **198** | **194/198 without `SegmentTestBudget` · 0 modified tracked upstream files** |

---

## Key Proved Theorems (198 Audited)

<details>
<summary><strong>1. Compiler & Hilbert-Space Semantics (<code>Bridges.OneCircuit</code>, 10 audited)</strong></summary>

- `compileAttacker_memory`: `(compileAttacker w wires).circuit.memory = 0` (**zero QRAM**).
- `compileAttacker_queries`, `compileAttacker_hasQueryDepth`, `usage_delta_le_depth`: exact query count, query-depth upper bound (`HasQueryDepth`, permitting empty layers per upstream `Circuits.lean`, `≤ E.depth`), plus source helper `compileAttacker_hasQueryDepth_max3` (`OneCircuitCompiler.lean:990`, not separately listed in `Audit.lean`) for `d = max 3 (usage E).Δ`.
- `compileAttacker_cost_le` / `compileAttacker_threeRuns_le`: uniform cost and `threeRuns` upper bounds independent of post-prelude classical state.
- `compileAttacker_accepts_eq_mean` & `accepts_eq_compileAttacker`: exact Hilbert-space equality between `OneWayToHiding.Attacker.accepts` on `encodeOracle O.hash` and `ShannonKEM.KEM.mean`.
- `foldl_run_eq_of_classicalStop_none` & `classicalStop_indicator_le_stopsAt`: exact classical-prelude agreement and linear classical stopping bound.

</details>

<details>
<summary><strong>2. Zero-QRAM <code>AmplifiedSegment</code> & Linear-in-<code>Q</code> Relative False-Alarms (<code>Bridges.Segments</code>, 14 audited)</strong></summary>

- `pr_extractorOutputLaw`, `watchedGoalWeight_le_four_watchedWeight`, `finish_outputs_raised_add_unflagged`, `normSq_chebState_fst_le`, `amplifyBody_diff_le`, `ex_amplify_outputs_union_le`, `sqrt_outputs_union_le`, `ex_outputs_union_le_of_sound`.
- `segmentExtractor_uses`, `segmentExtractor_gap_le`, `segmentExtractor_advantage_le`: zero-QRAM `AmplifiedSegment` (built via generalized weighted partition `segmentExtractorOf` / `greedyPartition`) with `0 < Λ = segmentLoss d hd < 25 * d^(2/3)`.
- `segmentExtractor_falseAlarms` (`13 * d * Q / Λ` for `2^14 ≤ d`) and `segmentExtractor_relative_falseAlarms` (**strictly linear-in-`Q`**: `(d + 8 * d^(1/3) + 8) * Q * p_unpred` for all `3 ≤ d`).

</details>

<details>
<summary><strong>3. Unconditional Zero-QRAM Segment Solver Compiler (<code>Bridges.SegmentSolver</code>, 11 audited)</strong></summary>

Discharges the former `SegmentTestBudget` hypothesis completely by compiling the weighted zero-QRAM `OneWayToHiding.Segments` extractor directly into `EitherKEM.IsTest (B.gates = 0)`:

- Exact concrete cost:
  - `runCostSeg L u = 3 * u.steps + 2^21 * u.N + 2^42 * u.g + 3 * L.d * u.Nd + 2^55` (`runCostSeg_le_three_runCost`: `≤ 3 * runCost L u`).
  - `weightedSegmentTrun L u J = 2^50 + (2^42 + L.d * J + (2^46 + runCostSeg L u))`.
  - For staged LWE attackers (`weightedSegmentTrun_staged_le` in `Bridges/EitherKEMLevel1Linear.lean`): `weightedSegmentTrun L u J ≤ 1562 * L.T' E.classicalCost J + 2^42 * E.gates`.
- `symSegmentProg_compile`, `symSegmentProg_cost_le`, `compileSymProg`, `compileClassicalPrelude`, `compileControlPrecompute`, `exists_segHardware`.
- `isTest_weightedSegmentSlice`: proves every slice of the weighted segment extractor is an `EitherKEM.IsTest (B.gates = 0)` of `QuantumProgram randomFunction` at cost `runCostSeg L (usage B)` (zero QRAM, zero `.sideQuery`).
- `weightedSegmentExperiment_computed_unconditional`, `weightedSegmentKeyTest_computed`, `weightedSegmentChallengeTest_computed`: direct `EitherKEM.Solver` realizations for `OneInstance`'s `keyTest` and `challengeTest`.

</details>

<details>
<summary><strong>4. <code>SegmentTestBudget</code>-Free <code>EitherKEM</code> + <code>OneInstance</code> + <code>OneWayToHiding</code> Bridge (<code>Bridges.EitherKEM000103</code>, 19 audited)</strong></summary>

15 without `SegmentTestBudget` + 4 retained legacy Round-1 `SegmentTestBudget` theorems:

- `oneCircuit_amplified_segment_verbatim`, `weighted_play_linear_o2h`, `weighted_staged_linear_advantage_bound`, `segmentCount_max3_le_queries`.
- `weightedSegmentExperiment_uniform_rarely_stops_single`, `weightedSegmentExperiment_uniform_rarely_stops`, `weightedSegment_rarely_stops`, `weightedSegment_rarely_stops_single`.
- **`lwe_component_linear_o2h_security_unconditional`** (`3 ≤ (usage B).Δ`, `J ≤ 2^20`, **NO `SegmentTestBudget`**, **NO `Prices`**, **ZERO QRAM**).
- **`lwe_component_linear_o2h_security_single_unconditional`** (`J = 1`, `2^14 ≤ (usage B).Δ`, exact `13 * Δ * Q / Λ`, **NO `SegmentTestBudget`**).
- **`lwe_component_linear_o2h_security_any_depth`** (`1 ≤ (usage B).Q`, `d = max 3 (usage B).Δ`, **NO `3 ≤ Δ` side condition**, **NO `SegmentTestBudget`**).

</details>

<details>
<summary><strong>5. End-to-End Zero-Floor <code>EitherKEM-1</code> Linear-in-<code>γ</code> Quantum Reduction (<code>Bridges.EitherKEMLevel1Linear</code>, 18 audited)</strong></summary>

- **`IsOneCircuit`-preserving staging & combiner reductions:** `exists_staged_oneCircuit`, `Hybrid.exists_program_oneCircuit`, `Hybrid.reduces_oneCircuit`, `reduces_to_shannonKEM_oneCircuit`, and `reduces_to_lwe_component_oneCircuit` (both preserve `IsOneCircuit` with exact upstream `Usage.Stages` cost bounds).
- **Zero-Floor Linear-in-`δ₂` LWE Staging (all general `L.LWEAttacker J` on listed levels with `J ≤ 2^20`):**
  - `failures_are_not_found_linear`, `reading_the_tags_linear`, `without_secret_key_linear`, `game_can_be_staged_linear`: replaces upstream `EitherKEM.LWE.game_can_be_staged`'s `√(32 Δ Q δ₂)` failure term (`2 * u.notices L.δ₂`) with the strictly linear bound **`2 * L.δ₂ * (9 * (u.N + u.Nd) + (16 + 608 * u.Δ) * u.Q)`** via upstream `Neighbors.reaches_le`.
  - `lwe_component_linear_o2h_security_any_depth_zero_floor`: replaces `8 * u.notices level1.δ₂` with a linear-in-`δ₂` term bounded by `≤ 0.001 * γ` under `FewQueries` and `T ≥ 2^60` in the private helper `level1_eight_linear_delta2_le` (`EitherKEMLevel1Linear.lean:1121`, not separately listed in `Audit.lean`).
- **Concrete Zero-Floor `EitherKEM.level1` LWE Linear Theorem (`level1_quantum_from_lwe_oneCircuit`):** For any `IsOneCircuit` attacker `E` on `EitherKEM.level1` (`D ≥ 2^40`, `E.depth ≤ D`, `γ ≤ 1/4`, `Part.lwe ∉ exposed`), under `level1.LWEIsQuantumHard W_LWE` with **`2^241 ≤ W_LWE ≤ Wmax`** (`J ≤ 1`) or **`2^259 ≤ W_LWE ≤ Wmax`** (`J ≤ 2^20`) — 16 full bits below upstream `level1.assumed` (`2^257 / 2^275`) — proves **`X.advantage exposed E.accepts ≤ 1.0 * γ`** with zero additive floor (corollary `level1_quantum_from_lwe_assumed_oneCircuit` also covers `2^257 / 2^275`).
- **Concrete `EitherKEM.level1` Decoding Linear Theorem (`level1_quantum_from_decoding_oneCircuit`):** Combines `reduces_to_shannonKEM_oneCircuit` with upstream `ShannonKEM.KEM.one_circuit_attackers` (`quantumLevel1.Assumption 40 D` for `J ≤ 1`, `quantumLevel1Short.Assumption 27 D` for `J ≤ 2^20`), proving **`X.advantage exposed E.accepts ≤ 2.35 * γ`** for `γ ≤ 1/4`.
- **Full End-to-End Zero-Floor `EitherKEM-1` Hybrid Combiner Theorem (`eitherKEM1_oneCircuit_linear_quantum_security`):** If EITHER decoding OR LWE is hard and unexposed, every `IsOneCircuit` attacker `E` (`D ≥ 2^40`, `E.depth ≤ D`) satisfies **`≤ 2.35 * γ`** for `γ ≤ 1/4` and **`≤ 4 * γ`** for all `γ` (zero floor, zero `SegmentTestBudget`, zero QRAM).

</details>

<details>
<summary><strong>6. Companion Cat-1 <code>SHAKE256 + 64 B pk_hash</code> Sponge Bridge (<code>Bridges.QuantumSpongeCat1</code>, 8 audited)</strong></summary>

Instantiates upstream `000094` (`QuantumSponge.sponge_is_indifferentiable`, `QuantumSponge.composition`, `QuantumSponge.search_games`) on `SHA3.shake256.mode` (`r = 1088, c = 512`) at Cat-1 `SHAKE256 + 64 B pk_hash` (`k = 32,887` native; conservative per-call sum `2*32,887 - 8 = 65,766` per `VrfSpongeBridge.lean:293` at `2^64` proofs), certifying distinguisher bounds `≤ 2^(-133)` / `≤ 2^(-132)` and search-game additive error `≤ 2^(-266)` / `≤ 2^(-263)`:

- `spongeCompliant_shake256`, `shake256_indifferentiable`, `fifteen_theta_cat1_native_le`, `fifteen_theta_cat1_conservative_le`, `search_error_cat1_native_le`, `search_error_cat1_conservative_le`, `cat1_shake256_pkhash_distinguisher_bound`, `cat1_shake256_pkhash_composition_and_search`.

</details>

<details>
<summary><strong>7. Zero-QRAM SSA Deferred-Measurement Purification & Multi-Measurement <code>EitherKEM-1</code> (<code>Bridges.EitherKEMLevel1General</code>, 16 audited)</strong></summary>

- **Exact Unitary Synthesis (`exists_twoLevel_decomp`, `exists_twoLevel_decomp_bits3`, `exists_compileCtrlGate3`):** Exact Givens 2-level factorization (`≤ n*(n-1)/2 + 1` factors; `≤ 29` for `8 × 8` 3-qubit gates) and controlled 3-qubit unitary compilation into `≤ 145` arity-3 gates using **one reusable clean scratch qubit**.
- **Universal Zero-QRAM SSA Purification (`purify_isPurifiable`, `purify_multiMeasurePostProc`, `purify_multiMeasureOnePhase`):** Compiles any `IsPurifiable` quantum program (`prelude.map .classical ++ body`) into a semantically identical `IsOneCircuit` program (`∀ O x, E'.accepts O x = E.accepts O x`) with **zero QRAM**. On `IsMultiMeasurePostProc E K`, adds only `+ 5*K + 3` classical cost and `+ 3*K + 2` quantum gates/depth (`+3 / +2 / +2` for `K = 0`).
- **End-to-End Zero-Floor Multi-Measurement Theorems (`W_LWE = 2^241 / 2^259`):**
  - `level1_quantum_from_lwe_multiMeasure` (`E.depth ≤ D`, `K ≤ 2^26`): `γ ≤ 1/5 → adv ≤ 1.01 * γ`.
  - `eitherKEM1_postProc_multiMeasure_linear_quantum_security` (`K ≤ 2^26`, `E.depth + 3*K + 2 ≤ D`) & `eitherKEM1_multiMeasure_linear_quantum_security` (`K = 0`, `E.depth + 2 ≤ D`): `(γ ≤ 1/5 → adv ≤ 2.38 * γ) ∧ adv ≤ 5 * γ`.
  - `eitherKEM1_purifiable_linear_quantum_security` (all `IsPurifiable` attackers with `g_p = 3*bodyCost + 145*bodyGates + 2 ≤ D` and `T_p = preludeCost + 5*bodyCost + 145*bodyGates + 3`): `(γ_p ≤ 1/4 → adv ≤ 2.35 * γ_p) ∧ adv ≤ 4 * γ_p`.
- **Formal Strict-Inclusion Witnesses:** `isOneCircuit_isMultiMeasureOnePhase`, `IsMultiMeasurePostProc.isPurifiable`, `exists_multiMeasure_not_oneCircuit`, `exists_purifiable_not_multiMeasure`, `exists_adaptive_not_multiMeasure` certify `IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable`.

</details>

<details>
<summary><strong>8. End-to-End ℂ-Hilbert Sharp Interleaved Comb & Exact Constants (<code>Bridges.SharpInterleavedComb</code>, 39 audited)</strong></summary>

- **Sharp envelope & constants:** `sharpBound_nonneg`, `sharpBound_le_one`, `sharpBound_le_two_div_sqrt_three` (`≤ min 1 ((2/√3)√α)`), `sharpBound_at_one_third` (`2/3 = (2/√3)√(1/3)`), `sharpBound_le_fidelity_telescoping`, `sharpBound_lt_fidelity_telescoping` (strict dominance on `(0, 1)`), `sharpBound_asymp_sandwich`, `sharpBound_tendsto_one`, `twoParam_le_sharpBound`.
- **Rank-2 `IsEffect` bound & compressed-oracle primitives over `ℂ`:** `posSemidef_cauchy_schwarz`, `rank2_effect_sub_le`, `expectation_effect_posSemidef_bounds`, `rank2_effect_sharpBound_of_psd_split`, `isUnitary_queryOp`, `cell_real_sub_proj_pythagoras`, `sum_normSq_realRevealCell`, `sum_normSq_projRevealCell`, `sum_normSq_realRevealCell_sub_projRevealCell_le`, `sum_normSq_idealRevealCell`, `expectedUnrevWeight_queryOp_le` (exact Loewner $O_H^\dagger \hat{N}_U O_H \preceq \hat{N}_U + P_U$ with zero growth on post-reveal queries).
- **Full interleaved comb & exact witness (`q_E = 1, q_1 = 1, q_rev = 1`, `L ≥ 2, M ≥ 2`):** `CombStep.runReal_normSq`, `CombStep.runIdeal_normSq`, `CombStep.runIdeal_emptyTrash_eq_runProj`, `CombStep.runReal_sub_runProj_normSq_le`, `CombStep.runProj_norm_drain_eq`, `CombStep.offReal_mul_L_le`, `CombStep.offProj_mul_L_le`, `CombStep.qUnrevReal_le_maxUnrevQueries`, `CombStep.qUnrevProj_le_maxUnrevQueries`, **`CombStep.sharp_interleaved_comb_effect_bound`**, **`CombStep.sharp_interleaved_comb_adv_effect_bound`** (all 3 bounds: `sharpBound α_adapt`, `sharpBound (q_pre/L)`, `min 1 ((2/√3)√(q_pre/L))`), `witnessComb_valid`, `witnessComb_maxUnrevQueries`, `isState_witnessStart`, `isEffect_witnessEffect`, `negYOp_conj_queryOp`, **`witness_exact_sharpness_lower_bound`** (`sharpBound (1/L) - 1/(L*(M-1)) ≤ p_real - p_ideal`), **`witness_certifies_global_constant`** (`c*_global = 2/√3` at `L = 3`), **`witness_certifies_asymptotic_constant`** (`c*_asymp = 1`).

</details>

<details>
<summary><strong>9. End-to-End <code>000103</code> Linear Orthogonal Challenge Collapse (<code>Bridges.AdaptiveOrthogonalPR</code>, 19 audited)</strong></summary>

- **Weight & orthogonality primitives:** `norm_sub_two_mul_sq_le`, `normSq_sub_two_smul_le`, `outcomeProb_sub_two_smul_le`, `weight_sub_two_smul_le`, `sum_normSq_orthogonal_proj_le`, `computational_challenge_partition_isOrthogonal`, `sum_outcomeProb_disjoint_le`, `sum_weight_disjoint_sets_le`, `weight_of_no_queries`, `marginallyUniform_unif`, `forward_weight_sum_le` (`≤ q/L`), `backward_weight_sum_le` (`≤ 9q/L`), `thereAndBack_weight_eq_fwd_add_bwd`.
- **Main `000103` linear collapse & uniform relabeling:** **`adaptive_orthogonal_single_challenge_000103`** (`∑ x, E_d[|p_real(x) - p_ideal(x)|] ≤ 40 * d * q / L` via `OneWayToHiding.advantage_le_weight`), `proj_gap_le_weight_000103`, **`adaptive_orthogonal_general_proj_single_challenge`** (arbitrary pairwise-orthogonal star projections via `OneWayToHiding.sqrt_potential_unwatched`), **`adaptive_orthogonal_multi_challenge_bound`** (expectation-level telescoping `≤ 40 * C * d * q / L`, assuming premise `htele` at lines `688-709`), **`single_point_reprogram_bijection_ex_eq`**, and **`single_point_reprogram_ex_eq`**.
- *(Scope note: the full interactive `000013` equivalence — `Prove`, deterministic real vs. cached ideal `Challenge` outputs per `System.lean:95-98`, `Fresh`, and `d_alt` coupling establishing `htele` — is proved in prose and exceeds what Lean formally verifies.)*

</details>

<details open>
<summary><strong>10. End-to-End ℂ-Hilbert FAEST' Zero-QRAM Quantum Message Binding (<code>Bridges.FaestQuantumBindingHilbert</code>, 44 audited)</strong></summary>

- **Sharp `√(6p)` compressed-oracle transition norm & `H₀` collision upgrade (9 audited):** `normSq_zeroMean_le`, `normSq_rowSum_add_diagSum_zeroMean_le`, `normSq_cell_transition_monotone_six_p_le`, **`norm₂_transition_monotone_six_p_le`** (upgrading upstream `000017` `Transition.lean:108-109`'s `√(8p)` to `√(6p)` for monotone/empty-cell database properties `¬P (update D x none)` — an additional premise relative to `Transition.lean:108-109` — over every finite `AddCommGroup Y` with zero character theory), `sqrt_memoryProb_compressed_monotone_le`, `sqrt_memoryProb_compressed_succ_monotone_le`, **`sqrt_memoryProb_le_choose_six_p`** (Pascal binomial amplitude induction over `ℂ`), `sum_sqrt_range_le`, and **`prob_collision_sharp_six_p_le`** (`((2/3)√(6 q^3/|Y|) + 2√(2/|Y|))^2`, beating upstream `Collisions.lean` `8(q+1)^3/|Y|` by ~3×).
- **Degree-`≤ 2` geometry & Edit C3 over any finite `[Field F]` (5 audited):** `quadAt_three_points_eq`, `card_meets_le_two`, `pr_meets_le_two_div_card`, `edit_c3_xor_distinct_poly_and_agree`, plus `[CharP F 2]` `edit_c3_char2_eq` (matching `000006/lean/Potluck/Binding/Verify.lean:64-70`).
- **End-to-end `ℂ`-Hilbert Case 2 (`H_2^3`) against classical uniform RO averaging (4 audited):** `hockey_stick_nat`, `sqrt_memoryProb_bad_le`, **`faest_h3_poly_binding_hilbert_sqrt_le`**, **`faest_h3_poly_binding_hilbert_prob_le`** (for all `1 ≤ m` and all `q₃ ≥ 0`, with exact `+ √(2/|Y|)` extraction term via upstream `Outputs.lean` `sqrt_prob_claims_le`).
- **Fixed-schedule two-oracle interleaved & superposition `either` FAEST' QMB bounds (12 audited):** `TwoOracleAlgorithm.prob_mono`, `TwoOracleAlgorithm.prob_or_le`, `TwoOracleAlgorithm.compileFixedH3_queries`, `TwoOracleAlgorithm.compileFixedH3_prob`, `TwoOracleAlgorithm.compileFixedH0_queries`, `TwoOracleAlgorithm.compileFixedH0_prob`, `faestEditC3Win_imp_faestMsgBindWin`, **`faest_prime_qmb_two_oracle_hilbert_bound`** (fixed-schedule interleaving, `:1332-1348`), **`faest_prime_edit_c3_qmb_two_oracle_hilbert_bound`**, `compileEitherLeft_queries`, `compileEitherLeft_prob`, and **`faest_prime_qmb_superposition_either_hilbert_bound`** (arbitrary quantum superposition queries to `either (standardOracle H₀) (standardOracle H₃)` with `q₀ = q₃ = A.queries`).
- **Real-number `< 1/2` certificates with `ext = √(2/2^λ)` & `H₀` extraction instantiated in `ℝ` (14 audited):** `choose_le_pow_div_fact`, `heavy_tail_real_lt_invTwoPow`, `h0_sharp_collision_lt_invTwoPow`, `sqrt_two_div_twoPow_lt_invTwoPow`, `combined_real_qmb_lt_half`, **`faest_prime_qmb_hilbert_{128,192,256}_lt_half`**, **`faest_prime_edit_c3_qmb_hilbert_{128,192,256}_lt_half`**, and **`faest_prime_qmb_superposition_either_hilbert_{128,192,256}_lt_half`** (`q ≤ 2^59 / 2^91 / 2^122`, `m = 60 / 80 / 98`, under each certificate's explicit structural, cardinality, and query-budget premises).
- *(Scope note: zero representation gap in the `ℂ`-Hilbert compressed-oracle QROM layer against unmodified `000017`, with no QRAM or circuit restriction on `TwoOracleAlgorithm` / `QueryAlgorithm`; `FaestQuantumBindingHilbert.lean` compiles inside `000017` and does not cross-import `000006`, so the one-signature/two-message game, concrete `verify'`/`verifyBits'`, and algebraic/trace instantiation of `(poly, grindOk, delta, z₀₁, z₀₂, x₃, ch₃, splitMu, vFixed, a₁, a₂)` and `(hInj, hSplitInj, hPoly)` — fixing non-`H₂⁰`/non-`H₂³` hashes and restricting `X₀` to a `[Fintype]` domain, noting `|X₀|`-independence — are verified externally against `000006/lean/Potluck/Spec/Binding.lean:21-25`, `Spec/Scheme.lean:120-139`, and `Binding/Verify.lean:15-71,114-150`.)*

</details>

---

## Inherited Upstream Scope & Exact Sharp Mathematical Boundary

- **Zero cost-model / unit-switching modifications:** All 198 theorems compile directly against unmodified tracked upstream `000017`/`000021`/`000024`/`000059`/`000094`/`000103` definitions (`git diff --stat` and `git diff --cached --stat` both empty).
- **Exact scope of our sufficient purification construction vs unrestricted upstream `000024/lean` `QuantumAttacker`:**
  - Upstream `000024/lean` (`Statements.lean`, `Scheme.lean`, `Companions/Quantum.lean`) quantifies over unrestricted `QuantumProgram`s, including programs that execute **post-measurement classical RAM accesses** (`.classical (.load ...)` / `.classical (.store ...)`) or **post-measurement classical decapsulation oracle calls** (`.classical (.ask .decaps ...)`) after quantum instructions, obtaining a `2.1 √γ` bound via forward-only watching.
  - Our zero-QRAM SSA purification (`IsPurifiable`) captures **every** other instruction of upstream `QuantumProgram` — arbitrary unrestricted classical prelude (RAM + `.hash` + `.decaps`), arbitrary intermediate `.measure`, adaptive `.gates`/`.rename`, post-measurement Boolean `.classical (.gate ...)`, post-measurement `.classical (.ask .hash ...)`, and multi-phase `.restart`s — with **zero QRAM** and **zero floor**.
  - **Why `IsPurifiableInst` excludes post-prelude RAM and `.ask .decaps` (sufficient construction, not impossibility):** Our coherent deferred-measurement compiler (`purify_isPurifiable`) uses zero QRAM and classical-only decapsulation queries, so deferring post-prelude RAM or post-prelude `.decaps` within this framework would require QRAM or a quantum-superposition decapsulation oracle; however, `IsPurifiableInst` / `purify_isPurifiable` proves **sufficiency** for `IsPurifiable`, not a general impossibility lower bound. In addition, `eitherKEM1_purifiable_linear_quantum_security` requires `g_p ≤ D` with `g_p = 3 * bodyCost + 145 * bodyGates + 2` and `T_p = preludeCost + 5 * bodyCost + 145 * bodyGates + 3`, so nontrivial `γ_p ≤ 1/4` requires `g_p ≤ 2^82` (`bodyGates ≲ 2^{74.82}`, approx. `2^{74.8}`, excluding shallow-wide adaptive attackers such as `D = 2^40, g = 2^100`), whereas `IsMultiMeasurePostProc K` preserves shallow depth (`E.depth + 3 * K + 2 ≤ D`) and adds only `+ 5 * K + 3` classical cost and `+ 3 * K + 2` gates.
- **Inherited LWE model & depth floor:** `W_LWE = 2^241` (`J ≤ 1`) / `2^259` (`J ≤ 2^20`) is 16 bits below upstream `level1.assumed` (`2^257 / 2^275`) and well below `Wmax = 2^326`, while still inheriting `000059`'s `OneInstance` cost model and upstream `000024`'s caveat that lattice-estimator formulas (`2^706` at $n \approx 3000$) cover only two known attacks. The theorems also inherit upstream `EitherKEM`'s depth floor `D ≥ 2^40`, while completely eliminating the previous `1 / 2^57` additive probability floor.

---

## One-Command Replay

Requires an upstream checkout of `anthropics/crypto-notes` at `a9d52cd52f439085d5bcb306a8c318cd258878e9` with `leanprover/lean4:v4.34.1` and Mathlib cache in `notes/000017-index-of-encryption-and-complexity-notes`.

```bash
# Verify against audit_output.txt without modifying it (copies the 11 untracked bridge files into
# <000017>/lean/bridges/Bridges/, prints the upstream commit, runs Lake, checks 0 warnings, and diffs kernel axioms;
# check pinned commit and tracked-file cleanliness separately via git rev-parse HEAD, git diff --stat, & git diff --cached --stat):
./verify.sh /path/to/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes

# Refresh audit_output.txt explicitly:
./verify.sh --update /path/to/crypto-notes/notes/000017-index-of-encryption-and-complexity-notes
```

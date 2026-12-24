import EitherKEM.LWEComponent
import OneWayToHiding.Segments.Extractor
import OneWayToHiding.Statements
import Bridges.OneCircuitCompiler
import Bridges.SegmentRelativeFalseAlarms
import Bridges.SegmentSolver

/-!
# End-to-end Lean 4 Hilbert-space bridge: `EitherKEM` (`000024`) + `OneInstance` (`000059`) + `OneWayToHiding` (`000103`)

This module bridges upstream `EitherKEM` (which uses `NeedsAStop` with a square-root loss `p + √(8 Δ p_q)`)
and upstream `OneWayToHiding` (`000103`, Corollary 13.3: `AmplifiedSegment` with **linear** loss `Λ < 25 d^(2/3)`
and **zero QRAM**):

1. **`oneCircuit_amplified_segment_verbatim`**: compiles any `IsOneCircuit` `EitherKEM.Level.LWEAttacker`
   at any post-prelude classical state `s` into a zero-QRAM `OneWayToHiding.Attacker` and directly invokes
   upstream `OneWayToHiding.amplified_segment`.
2. **`staged_linear_advantage_bound`**: replaces `EitherKEM.LWE.advantage_needs_a_stop`'s `p + √(8 Δ p_q)`
   with a **linear** bound `stopChance false + Λ * segmentStopChance` (`0 < Λ < 25 Δ^(2/3)`), handling the
   classical prelude honestly via `classicalStop` and zero-QRAM `segmentExtractor` on the quantum circuit.
3. **`segmentExperiment_uniform_rarely_stops_single` (`J = 1`) and `segmentExperiment_uniform_rarely_stops` (`J ≤ 2^20`)**:
   proves the uniform-challenge false-alarm bounds for `segmentExperiment`, using upstream
   `13 d Q / Λ` for `J = 1` (`2^14 ≤ d`) and our multi-challenge relative false-alarm theorem for general `J`.
4. **`lwe_component_linear_o2h_security` and `lwe_component_linear_o2h_security_single`**:
   wires `segmentExperiment` directly into upstream `EitherKEM.hybrid_argument` (`000059`),
   `EitherKEM.LWE.game_can_be_staged`, and `EitherKEM.LWE.rarely_stops`, eliminating the `√(8 Δ) * ω`
   square-root loss in favor of a linear `Λ * (√(...) + ω_seg)^2` bound with zero QRAM.
-/

noncomputable section
namespace Bridges.EitherKEM000103
open Classical Function Sum Matrix Shared.Quantum ShannonKEM.KEM OneWayToHiding EitherKEM EitherKEM.LWE
open Bridges.OneCircuit Bridges.Segments Bridges.SegmentSolver
open ShannonKEM (Bits)
open OneInstance (ℓB)
set_option exponentiation.threshold 400

/-! ## Direct verbatim invocation of upstream `OneWayToHiding.amplified_segment` -/

section VerbatimAmplifiedSegment
variable {L : Level} {J : ℕ}

/-- **Theorem 1 (Verbatim `OneWayToHiding.amplified_segment` on any `IsOneCircuit` `EitherKEM` `LWEAttacker`):**
Compiles `B` at any post-prelude classical wire assignment `wires` into a zero-QRAM `OneWayToHiding.Attacker` `A`
with exact query count `(usage B).Q` and query depth `(usage B).Δ ≤ B.depth`, and directly applies upstream
`OneWayToHiding.amplified_segment`. -/
theorem oneCircuit_amplified_segment_verbatim (B : L.LWEAttacker J) (h1 : B.IsOneCircuit)
    (hd : 3 ≤ (usage B).Δ) (p : Prices) (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    let w := OneCircuitWitness.ofIsOneCircuit h1
    let A := compileAttacker (I := Queries L) w wires
    A.circuit.memory = 0 ∧
    A.circuit.queries = (usage B).Q ∧
    A.circuit.HasQueryDepth (usage B).Δ ∧
    (usage B).Δ ≤ B.depth ∧
    ∃ (E : Extractor A) (Λ : ℝ),
      E.Uses p (A.threeRuns p (usage B).Δ) 0 ∧
      A.threeRuns p (usage B).Δ ≤ uniformThreeRunsBound (usage B) p (usage B).Δ ∧
      0 < Λ ∧ Λ < 25 * ((usage B).Δ : ℝ) ^ (2 / 3 : ℝ) ∧
      (2 ^ 14 ≤ (usage B).Δ → E.FalseAlarms (13 * (usage B).Δ * (usage B).Q / Λ)) ∧
      ∀ μ, advantage μ ≤ Λ * E.finds μ := by
  intro w A
  have hmem : A.circuit.memory = 0 := compileAttacker_memory (I := Queries L) w wires
  have hQ : A.circuit.queries = (usage B).Q := compileAttacker_queries (I := Queries L) w wires
  have hdepth : A.circuit.HasQueryDepth (usage B).Δ := compileAttacker_hasQueryDepth (I := Queries L) w wires
  have hΔle : (usage B).Δ ≤ B.depth := usage_delta_le_depth w (by simp)
  have h3 := compileAttacker_threeRuns_le (I := Queries L) w wires p (usage B).Δ
  obtain ⟨E, Λ, huses, hΛpos, hΛlt, hfa, hadv⟩ :=
    OneWayToHiding.amplified_segment (queryWidth (Queries L)) (answerWidth (Queries L))
      A (usage B).Δ p hdepth hd
  rw [hmem] at huses
  rw [hQ] at hfa
  exact ⟨hmem, hQ, hdepth, hΔle, E, Λ, huses, h3, hΛpos, hΛlt, hfa, hadv⟩

end VerbatimAmplifiedSegment

/-! ## The zero-QRAM segment experiment on `EitherKEM`'s LWE game -/

section SegmentExperiment
variable {L : Level} (X : L.Implementation) {J : ℕ} {B : L.LWEAttacker J}
variable (w : OneCircuitWitness B) (hd : 3 ≤ (usage B).Δ) (p : Prices)

section OneRun
variable [L.Listed] (v : Shown L J) (Γ : Pads L) (H : L.Hash) (key : Fin J → Key L.code) (x : Fin J → L.Point)

/-- One run of the zero-QRAM `segmentExtractor` after the classical prelude `w.steps`.
If the classical prelude already hits `punctures`, this returns `∅` (those stops are already accounted
for by the linear classical term `stopChance false`). Otherwise it runs `segmentExtractor` on the
compiled quantum circuit `compileAttacker w s_post.wires` and maps any found hash input back to the
set of matching challenges `c : Fin J`. -/
def segmentOneRun : Law (Set (Fin J)) :=
  let O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  let Y := punctures X v Γ x
  let x_in := input X v key
  match classicalStop O Y w.steps (.start x_in) with
  | some _ => .pure ∅
  | none =>
    let s_post := w.steps.foldl (Step.run O) (.start x_in)
    let A_s := compileAttacker (I := Queries L) w s_post.wires
    let E_s := segmentExtractor A_s (usage B).Δ p hd
    let env : Environment A_s :=
      ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L,
        encodeSet (Queries L) (Y .hash)⟩
    (extractorOutputLaw E_s env).map fun o =>
      { c : Fin J | ∃ q ∈ o, x c = (encodeQuery (Queries L)).symm q ∘ pointPlace }

/-- Helper: characterizing `∃ c, S c ∧ c ∈ stopped` for `segmentOneRun`. -/
theorem pr_segmentOneRun (S : Fin J → Prop) :
    (segmentOneRun X w hd p v Γ H key x).pr (fun stopped => ∃ c, S c ∧ c ∈ stopped) =
      let O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
      let Y := punctures X v Γ x
      let x_in := input X v key
      match classicalStop O Y w.steps (.start x_in) with
      | some _ => 0
      | none =>
        let s_post := w.steps.foldl (Step.run O) (.start x_in)
        let A_s := compileAttacker (I := Queries L) w s_post.wires
        let E_s := segmentExtractor A_s (usage B).Δ p hd
        let env : Environment A_s :=
          ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L,
            encodeSet (Queries L) (Y .hash)⟩
        E_s.outputs env { q | ∃ c, S c ∧ x c = (encodeQuery (Queries L)).symm q ∘ pointPlace } := by
  dsimp only [segmentOneRun]
  cases classicalStop (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x) w.steps
      (.start (input X v key)) with
  | some q => simp [Law.pr]
  | none =>
    rw [Law.pr_map]
    refine (Law.pr_congr _ fun o => ?_).trans (pr_extractorOutputLaw _ _ _)
    constructor
    · rintro ⟨c, hS, q, hqo, hxc⟩
      exact ⟨q, hqo, c, hS, hxc⟩
    · rintro ⟨q, hqo, c, hS, hxc⟩
      exact ⟨c, hS, q, hqo, hxc⟩

/-- **Pointwise linear O2H bound on `EitherKEM.LWE.play`:**
For fixed `(v, Γ, H, key, x, r)` with `v.pk ∘ inl = seed`, the real-vs-random acceptance gap is bounded
linearly (no square root!) by the classical prelude hit indicator plus `segmentLoss * Pr[segmentOneRun hits]`. -/
theorem play_linear_o2h {seed : Seed} (own : v.pk ∘ inl = seed)
    (r : Bool → Fin J → Bits L.CoinPosition) :
    |play X B (fromTag Γ) v (planted seed x (r true) H) key -
      play X B (fromTag Γ) v (planted seed x (r false) H) key| ≤
      (if (classicalStop (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x)
          w.steps (.start (input X v key))).isSome then (1 : ℝ) else 0) +
      segmentLoss (usage B).Δ hd *
        (segmentOneRun X w hd p v Γ H key x).pr (fun stopped => ∃ c, c ∈ stopped) := by
  set O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  set O₀ : (Queries L).Oracles :=
    twoOracles (planted seed x (r true) H) (answer X (fromTag Γ) v (planted seed x (r true) H))
  set O₁ : (Queries L).Oracles :=
    twoOracles (planted seed x (r false) H) (answer X (fromTag Γ) v (planted seed x (r false) H))
  set Y := punctures X v Γ x
  set x_in := input X v key
  have hagree₀ : ∀ k q, ¬ Y k q → O₀ k q = O k q := planted_outside X own Γ H x (r true)
  have hagree₁ : ∀ k q, ¬ Y k q → O₁ k q = O k q := planted_outside X own Γ H x (r false)
  cases hc : classicalStop O Y w.steps (.start x_in) with
  | some q =>
    have h0 : play X B (fromTag Γ) v (planted seed x (r true) H) key ∈ Set.Icc 0 1 :=
      play_mem_Icc X B ..
    have h1 : play X B (fromTag Γ) v (planted seed x (r false) H) key ∈ Set.Icc 0 1 :=
      play_mem_Icc X B ..
    have hdist : |play X B (fromTag Γ) v (planted seed x (r true) H) key -
        play X B (fromTag Γ) v (planted seed x (r false) H) key| ≤ 1 :=
      Real.dist_le_of_mem_Icc_01 h0 h1
    have hnonneg : 0 ≤ segmentLoss (usage B).Δ hd *
        (segmentOneRun X w hd p v Γ H key x).pr (fun stopped => ∃ c, c ∈ stopped) :=
      mul_nonneg (segmentLoss_pos hd).le (Law.pr_nonneg ..)
    simp only [Option.isSome_some, ite_true]
    linarith
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, zero_add]
    have hs₀ : w.steps.foldl (Step.run O₀) (.start x_in) = w.steps.foldl (Step.run O) (.start x_in) :=
      foldl_run_eq_of_classicalStop_none hagree₀ w.steps (.start x_in) hc
    have hs₁ : w.steps.foldl (Step.run O₁) (.start x_in) = w.steps.foldl (Step.run O) (.start x_in) :=
      foldl_run_eq_of_classicalStop_none hagree₁ w.steps (.start x_in) hc
    set s_post := w.steps.foldl (Step.run O) (.start x_in)
    set A_s := compileAttacker (I := Queries L) w s_post.wires
    have hacc₀ : play X B (fromTag Γ) v (planted seed x (r true) H) key =
        A_s.accepts zeros (encodeOracle (Queries L) (O₀ .hash)) (zeroSideOracle L) := by
      unfold play
      rw [accepts_eq_compileAttacker (I := Queries L) w O₀ x_in (zeroSideOracle L), hs₀]
    have hacc₁ : play X B (fromTag Γ) v (planted seed x (r false) H) key =
        A_s.accepts zeros (encodeOracle (Queries L) (O₁ .hash)) (zeroSideOracle L) := by
      unfold play
      rw [accepts_eq_compileAttacker (I := Queries L) w O₁ x_in (zeroSideOracle L), hs₁]
    let σ : Setting A_s :=
      { start := zeros
        start_isState := isState_ket _
        O := encodeOracle (Queries L) H
        side := zeroSideOracle L
        S := encodeSet (Queries L) (Y .hash)
        O₀ := encodeOracle (Queries L) (O₀ .hash)
        O₁ := encodeOracle (Queries L) (O₁ .hash)
        agree := fun z hz =>
          ⟨encodeOracle_agree_outside (Queries L) (hagree₀ .hash) z hz,
           encodeOracle_agree_outside (Queries L) (hagree₁ .hash) z hz⟩ }
    have hgap := segmentExtractor_gap_le A_s (usage B).Δ p hd
      (compileAttacker_hasQueryDepth (I := Queries L) w s_post.wires) σ
    have hpr : (segmentOneRun X w hd p v Γ H key x).pr (fun stopped => ∃ c, c ∈ stopped) =
        (segmentExtractor A_s (usage B).Δ p hd).outputs σ.toEnvironment σ.S := by
      have h1 := pr_segmentOneRun X w hd p v Γ H key x (fun _ => True)
      simp only [true_and] at h1
      rw [h1]
      change (match classicalStop O Y w.steps (.start x_in) with
        | some _ => 0
        | none => (segmentExtractor A_s (usage B).Δ p hd).outputs σ.toEnvironment σ.S) = _
      rw [hc]
    rw [hacc₀, hacc₁, hpr]
    exact hgap

end OneRun

variable [L.Listed]

/-- The segment experiment for given choices `ω : Choices L J`. -/
def Choices.segmentRun (ω : Choices L J) : L.lwe.Experiment J (Set (Fin J)) := fun Â v =>
  (unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
    segmentOneRun X w hd p (ω.shown Â v) Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey) ω.point

/-- **The zero-QRAM segment experiment** on `EitherKEM`'s LWE component. -/
def segmentExperiment (seed ζ : Seed) : L.lwe.Experiment J (Set (Fin J)) := fun Â v =>
  (choices seed ζ).bind fun ω => Choices.segmentRun X w hd p ω Â v

/-- Probability that the zero-QRAM segment extractor finds a challenge point in the honest LWE experiment. -/
def segmentStopChance (seed ζ : Seed) : ℝ :=
  (L.lwe.real (segmentExperiment X w hd p seed ζ)).pr fun stopped => ∃ c, c ∈ stopped

/-- **Theorem 2 (Linear Staged Advantage Bound — NO `√`!):**
Replaces `EitherKEM.LWE.advantage_needs_a_stop`'s `p + √(8 Δ p_q)` with the linear bound
`stopChance false + Λ * segmentStopChance`, where `0 < Λ < 25 * Δ^(2/3)` and every extractor program
uses zero QRAM (`memory = 0`). -/
theorem staged_linear_advantage_bound (seed ζ : Seed) :
    |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
      (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
      stopChance X B seed ζ false +
      segmentLoss (usage B).Δ hd * segmentStopChance X w hd p seed ζ := by
  have h1 (ω : Choices L J) (Â : L.lwe.TestMatrix) (v : Fin J → L.lwe.Challenge)
      (s : Fin J → Bits (L.SamplePosition ℓB)) (other : Fin J → Seed) :
      |ω.accepts X B Â v (fun c => ω.preKey c ⧺ ω.tag c ⧺ s c) -
        ω.accepts X B Â v (fun c => other c ⧺ ω.tag c ⧺ s c)| ≤
        (ω.run X B false Â v).pr (fun stopped => ∃ c, c ∈ stopped) +
        segmentLoss (usage B).Δ hd * (Choices.segmentRun X w hd p ω Â v).pr (fun stopped => ∃ c, c ∈ stopped) := by
    unfold Choices.accepts Choices.run Choices.segmentRun
    simp only [Law.pr_bind]
    have hinner (Γ : Pads L) (H : L.Hash) :
        |play X B (fromTag Γ) (ω.shown Â v)
            (planted ω.seed ω.point (fun c => ω.preKey c ⧺ ω.tag c ⧺ s c) (ω.hash Â Γ H))
            (keys X (ω.shown Â v) H ω.preKey) -
          play X B (fromTag Γ) (ω.shown Â v)
            (planted ω.seed ω.point (fun c => other c ⧺ ω.tag c ⧺ s c) (ω.hash Â Γ H))
            (keys X (ω.shown Â v) H ω.preKey)| ≤
          (oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey) ω.point false).pr
            (fun stopped => ∃ c, c ∈ stopped) +
          segmentLoss (usage B).Δ hd *
            (segmentOneRun X w hd p (ω.shown Â v) Γ (ω.hash Â Γ H)
              (keys X (ω.shown Â v) H ω.preKey) ω.point).pr (fun stopped => ∃ c, c ∈ stopped) := by
      have hlin := play_linear_o2h X w hd p (ω.shown Â v) Γ (ω.hash Â Γ H)
        (keys X (ω.shown Â v) H ω.preKey) ω.point (seed := ω.seed) rfl
        (fun real c => (if real then ω.preKey else other) c ⧺ ω.tag c ⧺ s c)
      simp only [ite_true, Bool.false_eq_true, ite_false] at hlin
      have hclass_le : (if (classicalStop
          (twoOracles (ω.hash Â Γ H) (answer X (fromTag Γ) (ω.shown Â v) (ω.hash Â Γ H)))
          (punctures X (ω.shown Â v) Γ ω.point) w.steps
          (.start (input X (ω.shown Â v) (keys X (ω.shown Â v) H ω.preKey)))).isSome then (1 : ℝ) else 0) ≤
          (oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey) ω.point false).pr
            (fun stopped => ∃ c, c ∈ stopped) := by
        have hpr_eq : (oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H)
            (keys X (ω.shown Â v) H ω.preKey) ω.point false).pr (fun stopped => ∃ c, c ∈ stopped) =
            stopsAt B (twoOracles (ω.hash Â Γ H) (answer X (fromTag Γ) (ω.shown Â v) (ω.hash Â Γ H)))
              (punctures X (ω.shown Â v) Γ ω.point)
              (input X (ω.shown Â v) (keys X (ω.shown Â v) H ω.preKey)) (fun _ => True) := by
          refine (Law.pr_congr _ (by simp)).trans <| (pr_oneRun (S := fun _ => True) ..).trans <|
            stopsAt_congr _ _ _ _ fun q ⟨c, here⟩ => by simp only [true_and, Counts, Bool.false_eq_true, false_imp_iff, and_true]; exact ⟨fun _ => trivial, fun _ => ⟨c, here⟩⟩
        rw [hpr_eq]
        exact classicalStop_indicator_le_stopsAt (I := Queries L) w _ _ _
      linarith
    refine ((unif (Pads L)).abs_ex_sub_le fun Γ =>
      (unif L.Hash).abs_ex_sub_le fun H => hinner Γ H).trans_eq ?_
    simp only [Law.ex_add, Law.ex_const_mul]
  have h1' (ω : Choices L J) (Â : L.lwe.TestMatrix) (v : Fin J → L.lwe.Challenge)
      (s : Fin J → Bits (L.SamplePosition ℓB)) (other : Fin J → Seed) :
      |ω.accepts X B Â v (fun c => (if True then ω.preKey else other) c ⧺ ω.tag c ⧺ s c) -
        ω.accepts X B Â v (fun c => (if false = true then ω.preKey else other) c ⧺ ω.tag c ⧺ s c)| ≤
        (ω.run X B false Â v).pr (fun stopped => ∃ c, c ∈ stopped) +
        segmentLoss (usage B).Δ hd * (Choices.segmentRun X w hd p ω Â v).pr (fun stopped => ∃ c, c ∈ stopped) := by
    simpa only [ite_true, Bool.false_eq_true, ite_false] using h1 ω Â v s other
  rw [staged_eq X B seed ζ true, staged_eq X B seed ζ false]
  unfold stopChance segmentStopChance
  rw [pr_real, pr_real]
  simp only [experiment, segmentExperiment, Law.pr_bind]
  refine ((unif L.SquareMatrix).abs_ex_sub_le fun A =>
    (L.lwe.sample.iid (Fin L.ℓA)).abs_ex_sub_le fun e =>
      (unif (Fin J → Bits (L.SamplePosition ℓB))).abs_ex_sub_le fun s =>
        (choices seed ζ).abs_ex_sub_le fun ω =>
          (unif (Fin J → Seed)).abs_ex_sub_le fun other =>
            h1' ω (extended A e) (masks (extended A e) s) s other).trans_eq ?_
  simp only [Law.ex_const, Law.ex_add, Law.ex_const_mul]

/-! ## Uniform-challenge false-alarm bounds for `segmentExperiment` -/

/-- Probability bound for a fixed hash input hitting a uniformly random challenge message `μ`. -/
private theorem pr_msg_hit_le (x : Fin J → L.Point) (c : Fin J)
    (q : OneWayToHiding.Bits (queryWidth (Queries L))) :
    (unif L.Message).pr (fun μ => x c ∘ inl ⧺ μ = (encodeQuery (Queries L)).symm q ∘ pointPlace) ≤
      1 / 2 ^ L.lwe.m := by
  refine (Law.pr_mono _ fun μ h => congrArg (· ∘ inr) h).trans ?_
  have hbits := pr_bits_eq ((encodeQuery (Queries L)).symm q ∘ pointPlace ∘ inr)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hbits
  exact hbits.le

/-- **Single-challenge (`J = 1`) exact false-alarm bound** (for all `3 ≤ d`, and `13 d Q / Λ` when `2^14 ≤ d`):
When `J = 1` and challenge `0` is uniform, `segmentOneRun` outputs `0` with probability at most
`(gain s / (4 s)) * 8 * Q / 2^m`, and when `2^14 ≤ d`, at most `(13 * d * Q / Λ) / 2^m`. -/
theorem segmentOneRun_rarely_stops_single {B : L.LWEAttacker 1} (w : OneCircuitWitness B)
    (hd : 3 ≤ (usage B).Δ) (p : Prices) (v : Shown L 1) (Γ : Pads L) (H : L.Hash)
    (key : Fin 1 → Key L.code) (x : Fin 1 → L.Point) (c : Fin 1) :
    (unif L.Message).ex (fun μ =>
      (segmentOneRun X w hd p v Γ H key (withMessage c x μ)).pr (c ∈ ·)) ≤
      Segments.gain (segmentCount (usage B).Δ hd) / (4 * segmentCount (usage B).Δ hd) *
        (8 * (usage B).Q * (1 / 2 ^ L.lwe.m)) := by
  set O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  set x_in := input X v key
  set s_post := w.steps.foldl (Step.run O) (.start x_in)
  set A_s := compileAttacker (I := Queries L) w s_post.wires
  set E_s := segmentExtractor A_s (usage B).Δ p hd
  let settingOf (μ : L.Message) : Setting A_s :=
    { start := zeros
      start_isState := isState_ket _
      O := encodeOracle (Queries L) H
      side := zeroSideOracle L
      S := encodeSet (Queries L) (punctures X v Γ (withMessage c x μ) .hash)
      O₀ := encodeOracle (Queries L) H
      O₁ := encodeOracle (Queries L) H
      agree := fun _ _ => ⟨rfl, rfl⟩ }
  let lawSet : Law (Setting A_s) := (unif L.Message).map settingOf
  have hunpred : Unpredictable lawSet (1 / 2 ^ L.lwe.m) := by
    intro q view
    simp only [lawSet, Law.pr_map]
    by_cases hview : (zeros, encodeOracle (Queries L) H, zeroSideOracle L) = view
    · have hpr_all : (unif L.Message).pr (fun μ =>
          ((settingOf μ).start, (settingOf μ).O, (settingOf μ).side) = view) = 1 := by
        simp [settingOf, hview]
      rw [hpr_all, mul_one]
      refine (Law.pr_mono _ fun μ h => ?_).trans (pr_msg_hit_le x c q)
      have hmem : q ∈ encodeSet (Queries L) (punctures X v Γ (withMessage c x μ) .hash) := h.1
      obtain ⟨c', hc'⟩ := hmem
      have hc_eq : c' = c := Subsingleton.elim c' c
      subst hc_eq
      simpa [withMessage, about] using hc'
    · have hpr0 : (unif L.Message).pr (fun μ => q ∈ (settingOf μ).S ∧
          ((settingOf μ).start, (settingOf μ).O, (settingOf μ).side) = view) = 0 :=
        Law.pr_eq_zero _ fun μ h => hview h.2
      have hpr_rhs : (unif L.Message).pr (fun μ =>
          ((settingOf μ).start, (settingOf μ).O, (settingOf μ).side) = view) = 0 :=
        Law.pr_eq_zero _ fun μ h => hview h
      rw [hpr0, hpr_rhs, mul_zero]
  have hdet := segmentExtractor_detects_le A_s (usage B).Δ p hd lawSet (1 / 2 ^ L.lwe.m) hunpred
  rw [compileAttacker_queries (I := Queries L) w s_post.wires] at hdet
  refine le_trans ?_ hdet
  simp only [Extractor.detects, lawSet, Law.ex_map]
  refine (unif L.Message).ex_mono fun μ => ?_
  have hpr := pr_segmentOneRun X w hd p v Γ H key (withMessage c x μ) (· = c)
  simp only [exists_eq_left] at hpr
  rw [hpr]
  cases classicalStop O (punctures X v Γ (withMessage c x μ)) w.steps (.start x_in) with
  | some _ => exact Extractor.outputs_nonneg Set.univ E_s (settingOf μ).toEnvironment
  | none => exact E_s.outputs_mono (settingOf μ).toEnvironment (Set.subset_univ _)

/-- **Theorem 3a (Single-challenge `J = 1` uniform false-alarm bound with exact upstream `13 d Q / Λ`):** -/
theorem segmentExperiment_uniform_rarely_stops_single {B : L.LWEAttacker 1} (w : OneCircuitWitness B)
    (hd : 3 ≤ (usage B).Δ) (hbig : 2 ^ 14 ≤ (usage B).Δ) (p : Prices) (seed ζ : Seed) (c : Fin 1) :
    (L.lwe.uniformAt (segmentExperiment X w hd p seed ζ) c).pr (c ∈ ·) ≤
      (13 * (usage B).Δ * (usage B).Q / segmentLoss (usage B).Δ hd) * (1 / 2 ^ L.lwe.m) := by
  have hΛ := segmentLoss_pos hd
  have halarms := segmentLoss_alarms hd hbig
  simp only [OneInstance.Parameters.uniformAt, OneInstance.Parameters.withChallenge,
    segmentExperiment, Law.pr_bind]
  refine Law.ex_le_const _ fun Â => ?_
  simp only [Law.ex_comm (unif L.lwe.Challenge)]
  refine Law.ex_le_const _ fun v => (ex_withMessage seed ζ c _).trans_le (Law.ex_le_const _ fun ω => ?_)
  rw [Law.ex_congr _ fun μ => (ex_unif_comp (law_add_left (encode (ω.point c ∘ inr) - encode μ)) _).symm]
  simp only [Choices.segmentRun, Law.pr_bind, shown_withMessage]
  simp only [Law.ex_comm (unif L.Message)]
  refine Law.ex_le_const _ fun u => Law.ex_le_const _ fun Γ => Law.ex_le_const _ fun H => ?_
  have h1 := segmentOneRun_rarely_stops_single X w hd p (ω.shown Â (update v c u)) Γ (ω.hash Â Γ H)
    (keys X (ω.shown Â (update v c u)) H ω.preKey) ω.point c
  refine h1.trans ?_
  rw [div_mul_eq_mul_div (13 * ((usage B).Δ : ℝ) * (usage B).Q), le_div_iff₀ hΛ]
  have hnonneg : (0 : ℝ) ≤ (usage B).Q * (1 / 2 ^ L.lwe.m) := by positivity
  have hre : Segments.gain (segmentCount (usage B).Δ hd) / (4 * segmentCount (usage B).Δ hd) *
      (8 * (usage B).Q * (1 / 2 ^ L.lwe.m)) * segmentLoss (usage B).Δ hd =
      (segmentLoss (usage B).Δ hd *
        (Segments.gain (segmentCount (usage B).Δ hd) / (4 * segmentCount (usage B).Δ hd)) * 8) *
      ((usage B).Q * (1 / 2 ^ L.lwe.m)) := by ring
  rw [hre]
  have hre2 : 13 * ((usage B).Δ : ℝ) * (usage B).Q * (1 / 2 ^ L.lwe.m) =
      (13 * (usage B).Δ) * ((usage B).Q * (1 / 2 ^ L.lwe.m)) := by ring
  rw [hre2]
  exact mul_le_mul_of_nonneg_right halarms hnonneg

omit [L.Listed] in
/-- Collision probability bound for a uniformly random challenge message hitting another challenge's point. -/
private theorem pr_collide_le (x : Fin J → L.Point) (c : Fin J) :
    (unif L.Message).pr (fun μ => ∃ c' ≠ c, x c' = x c ∘ inl ⧺ μ) ≤
      ((J - 1 : ℕ) : ℝ) * (1 / 2 ^ L.lwe.m) := by
  have hsub : (unif L.Message).pr (fun μ => ∃ c' ≠ c, x c' = x c ∘ inl ⧺ μ) ≤
      (unif L.Message).pr (fun μ => ∃ c' ∈ (Finset.univ : Finset (Fin J)).erase c, μ = x c' ∘ inr) := by
    refine Law.pr_mono _ fun μ ⟨c', hne, heq⟩ => ⟨c', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, ?_⟩
    have h2 := congrArg (· ∘ inr) heq
    simpa using h2.symm
  refine hsub.trans ?_
  refine ((unif L.Message).pr_exists_mem_le_card_mul ((Finset.univ : Finset (Fin J)).erase c)
    (p := 1 / 2 ^ L.lwe.m) fun c' _ => ?_).trans_eq ?_
  · have hbits := pr_bits_eq (x c' ∘ inr)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hbits
    exact hbits.le
  · rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]

/-- **Multi-challenge (`J ≥ 1`, all `3 ≤ d`) relative false-alarm bound for one run:**
Splits `punctures = S_c(μ) ∪ S_{≠c}` and applies `segmentExtractor_relative_falseAlarms`, plus the
message collision bound `(J - 1) / 2^m` for `S_c(μ) ∩ S_{≠c} ≠ ∅`. -/
theorem segmentOneRun_rarely_stops (v : Shown L J) (Γ : Pads L) (H : L.Hash)
    (key : Fin J → Key L.code) (x : Fin J → L.Point) (c : Fin J) :
    (unif L.Message).ex (fun μ =>
      (segmentOneRun X w hd p v Γ H key (withMessage c x μ)).pr (c ∈ ·)) ≤
      ((((usage B).Δ : ℝ) + 8 * ((usage B).Δ : ℝ) ^ (1 / 3 : ℝ) + 8) * (usage B).Q +
        ((J - 1 : ℕ) : ℝ)) * (1 / 2 ^ L.lwe.m) := by
  set O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  set x_in := input X v key
  set s_post := w.steps.foldl (Step.run O) (.start x_in)
  set A_s := compileAttacker (I := Queries L) w s_post.wires
  set E_s := segmentExtractor A_s (usage B).Δ p hd
  let S_other : Set (OneWayToHiding.Bits (queryWidth (Queries L))) :=
    { q | ∃ c' ≠ c, x c' = (encodeQuery (Queries L)).symm q ∘ pointPlace }
  let S_hidden (μ : L.Message) : Set (OneWayToHiding.Bits (queryWidth (Queries L))) :=
    { q | x c ∘ inl ⧺ μ = (encodeQuery (Queries L)).symm q ∘ pointPlace }
  let collide (μ : L.Message) : Prop := ∃ c' ≠ c, x c' = x c ∘ inl ⧺ μ
  have hunion (μ : L.Message) :
      encodeSet (Queries L) (punctures X v Γ (withMessage c x μ) .hash) = S_hidden μ ∪ S_other := by
    ext q
    simp only [encodeSet, Set.mem_ofPred_eq, punctures, about, withMessage, Set.mem_union,
      S_hidden, S_other]
    exact exists_update_iff x (fun _ y => y = (encodeQuery (Queries L)).symm q ∘ pointPlace)
  have hrel := segmentExtractor_relative_falseAlarms A_s (usage B).Δ p hd (unif L.Message)
    zeros (isState_ket _) (encodeOracle (Queries L) H) (zeroSideOracle L) S_other S_hidden
    (p_unpred := 1 / 2 ^ L.lwe.m) (by positivity) (fun q => pr_msg_hit_le x c q)
  rw [compileAttacker_queries (I := Queries L) w s_post.wires] at hrel
  have hcoll : (unif L.Message).pr collide ≤ ((J - 1 : ℕ) : ℝ) * (1 / 2 ^ L.lwe.m) :=
    pr_collide_le x c
  have hpoint (μ : L.Message) :
      (segmentOneRun X w hd p v Γ H key (withMessage c x μ)).pr (c ∈ ·) ≤
        E_s.outputs ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L,
          S_hidden μ ∪ S_other⟩ (S_hidden μ \ S_other) +
        if collide μ then 1 else 0 := by
    have hpr := pr_segmentOneRun X w hd p v Γ H key (withMessage c x μ) (· = c)
    simp only [exists_eq_left] at hpr
    rw [hpr]
    cases classicalStop O (punctures X v Γ (withMessage c x μ)) w.steps (.start x_in) with
    | some _ =>
      have hnonneg : 0 ≤ E_s.outputs ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L,
          S_hidden μ ∪ S_other⟩ (S_hidden μ \ S_other) :=
        Extractor.outputs_nonneg (S_hidden μ \ S_other) E_s _
      have hite : 0 ≤ (if collide μ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    | none =>
      have hgoal : { q | withMessage c x μ c = (encodeQuery (Queries L)).symm q ∘ pointPlace } = S_hidden μ := by
        ext q; simp [withMessage, S_hidden]
      dsimp only
      rw [hunion μ, hgoal]
      by_cases hcol : collide μ
      · rw [ite_eq_left hcol]
        have hle1 := Extractor.outputs_le_one (S_hidden μ) E_s
          ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L, S_hidden μ ∪ S_other⟩
        have hnonneg := Extractor.outputs_nonneg (S_hidden μ \ S_other) E_s
          ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L, S_hidden μ ∪ S_other⟩
        linarith
      · rw [ite_eq_right hcol, add_zero]
        have hdisj : S_hidden μ ⊆ S_hidden μ \ S_other := by
          intro q hq
          refine ⟨hq, ?_⟩
          rintro ⟨c', hne, hc'⟩
          exact hcol ⟨c', hne, hc'.trans hq.symm⟩
        exact E_s.outputs_mono _ hdisj
  have hex := ((unif L.Message).ex_mono hpoint).trans_eq (by rw [Law.ex_add, ← Law.pr_eq])
  linarith

/-- **Theorem 3b (General multi-challenge `J ≥ 1` uniform false-alarm bound for `segmentExperiment`):** -/
theorem segmentExperiment_uniform_rarely_stops (seed ζ : Seed) (c : Fin J) :
    (L.lwe.uniformAt (segmentExperiment X w hd p seed ζ) c).pr (c ∈ ·) ≤
      ((((usage B).Δ : ℝ) + 8 * ((usage B).Δ : ℝ) ^ (1 / 3 : ℝ) + 8) * (usage B).Q +
        ((J - 1 : ℕ) : ℝ)) * (1 / 2 ^ L.lwe.m) := by
  simp only [OneInstance.Parameters.uniformAt, OneInstance.Parameters.withChallenge,
    segmentExperiment, Law.pr_bind]
  refine Law.ex_le_const _ fun Â => ?_
  simp only [Law.ex_comm (unif L.lwe.Challenge)]
  refine Law.ex_le_const _ fun v => (ex_withMessage seed ζ c _).trans_le (Law.ex_le_const _ fun ω => ?_)
  rw [Law.ex_congr _ fun μ => (ex_unif_comp (law_add_left (encode (ω.point c ∘ inr) - encode μ)) _).symm]
  simp only [Choices.segmentRun, Law.pr_bind, shown_withMessage]
  simp only [Law.ex_comm (unif L.Message)]
  exact Law.ex_le_const _ fun u => Law.ex_le_const _ fun Γ => Law.ex_le_const _ fun H =>
    segmentOneRun_rarely_stops X w hd p _ Γ (ω.hash Â Γ H) _ ω.point c

/-! ## Wiring directly into upstream `EitherKEM.hybrid_argument` (`000059`) -/

/-- The part of `segmentExperiment` that runs on `Material L J` (exact analog of `EitherKEM.LWE.Choices.runOn`). -/
def Choices.segmentRunOn (ω : Choices L J) (mat : Material L J) : Law (Set (Fin J)) :=
  (unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
    segmentOneRun X w hd p ⟨mat.2.1, ω.ζ, mat.2.2⟩ Γ
      (retagged ω.seed Γ ((columnsAt ω.seed).write H mat.1))
      (keys X ⟨mat.2.1, ω.ζ, mat.2.2⟩ H ω.preKey) ω.point

/-- Minimal boundary hypothesis: the zero-QRAM 3-run `segmentRunOn` test (for fixed choices `ω` and
subset `chosen : Fin J → Prop`) is realized as an `EitherKEM.IsTest` of `QuantumProgram randomFunction`
at cost `runCostSeg` (exact analog of upstream `EitherKEM.LWE.isTest_runOn`). -/
structure SegmentTestBudget (runCostSeg : ℕ) : Prop where
  isTest : ∀ (ω : Choices L J) (chosen : Fin J → Prop),
    IsTest (B.gates = 0)
      (fun mat => (Choices.segmentRunOn X w hd p ω mat).map fun stopped =>
        @decide (∃ c, chosen c ∧ c ∈ stopped) (propDecidable _))
      runCostSeg

/-- The full solver test cost `Trun_seg` derived from `runCostSeg` (exact analog of `EitherKEM.Level.Trun`). -/
def segmentTrun (L : Level) (J runCostSeg : ℕ) : ℕ :=
  2 ^ 50 + (2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg))

theorem segmentExperiment_computed (few : J ≤ 2 ^ 20) {runCostSeg : ℕ}
    (budget : SegmentTestBudget X w hd p runCostSeg) (seed ζ : Seed) (S : Fin J → Prop) :
    Solver (B.gates = 0)
      (fun q : Syndromes L J => (segmentExperiment X w hd p seed ζ q.1 q.2).map fun stopped =>
        @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _))
      (2 ^ 46 + runCostSeg) := by
  simp only [segmentExperiment, Law.bind_map]
  refine .draw (choices seed ζ) fun ω => ?_
  have short := len_material (L := L) few
  have run := (Solver.test (budget.isTest ω S)).mono (d := 2 ^ 42 + runCostSeg) (by omega)
  refine (solver_blackBox (OneInstance.BlackBox.self.comp (hasCirc_material few ω)) run fun q => ?_).mono (by omega)
  exact congrArg (Choices.segmentRun X w hd p ω q.1 q.2).map (funext fun _ => decide_eq_decide.2 .rfl)

theorem segmentKeyTest_computed (few : J ≤ 2 ^ 20) {runCostSeg : ℕ}
    (budget : SegmentTestBudget X w hd p runCostSeg) (seed ζ : Seed) (i : Fin L.lwe.ℓA) :
    Solver (B.gates = 0)
      (L.lwe.keyTest (segmentExperiment X w hd p seed ζ) (fun stopped => ∃ c, c ∈ stopped) i)
      (2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg)) := by
  simpa only [true_and] using
    solver_keyTest (segmentExperiment_computed X w hd p few budget seed ζ (fun _ => True)) i

theorem segmentChallengeTest_computed (few : J ≤ 2 ^ 20) {runCostSeg : ℕ}
    (budget : SegmentTestBudget X w hd p runCostSeg) (seed ζ : Seed) (c : Fin J) (j : Fin ℓB) :
    Solver (B.gates = 0)
      (L.lwe.challengeTest (segmentExperiment X w hd p seed ζ) (fun stopped => c ∈ stopped) c j)
      (2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg)) := by
  simpa only [exists_eq_left] using
    solver_challengeTest (segmentExperiment_computed X w hd p few budget seed ζ (· = c)) c j

/-- **Multi-challenge (`J ≤ 2^20`) hybrid-argument bound** on `segmentStopChance`, wired directly into
upstream `EitherKEM.hybrid_argument` (`000059`). -/
theorem segment_rarely_stops (few : J ≤ 2 ^ 20) {W runCostSeg : ℕ}
    (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W))
    (budget : SegmentTestBudget X w hd p runCostSeg) (seed ζ : Seed) :
    √(segmentStopChance X w hd p seed ζ) ≤
      √(L.lwe.ρ ^ L.lwe.ℓ * J *
        (((((usage B).Δ : ℝ) + 8 * ((usage B).Δ : ℝ) ^ (1 / 3 : ℝ) + 8) * (usage B).Q +
          ((J - 1 : ℕ) : ℝ)) * (1 / 2 ^ L.lwe.m))) +
      √(L.Φ J * segmentTrun L J runCostSeg / W) :=
  hybrid_argument Level.Listed.mem positive small hard
    (T := 2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg))
    (Trun := segmentTrun L J runCostSeg)
    (segmentExperiment X w hd p seed ζ) (fun c stopped => c ∈ stopped)
    (segmentExperiment_uniform_rarely_stops X w hd p seed ζ)
    (segmentKeyTest_computed X w hd p few budget seed ζ)
    (segmentChallengeTest_computed X w hd p few budget seed ζ)
    (by unfold segmentTrun; omega)

/-- **Single-challenge (`J = 1`, `2^14 ≤ d`) hybrid-argument bound** on `segmentStopChance` using the exact
upstream `13 * d * Q / Λ` false-alarm constant. -/
theorem segment_rarely_stops_single {B : L.LWEAttacker 1} (w : OneCircuitWitness B)
    (hd : 3 ≤ (usage B).Δ) (hbig : 2 ^ 14 ≤ (usage B).Δ) (p : Prices)
    {W runCostSeg : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W))
    (budget : SegmentTestBudget X w hd p runCostSeg) (seed ζ : Seed) :
    √(segmentStopChance X w hd p seed ζ) ≤
      √(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) *
        ((13 * (usage B).Δ * (usage B).Q / segmentLoss (usage B).Δ hd) * (1 / 2 ^ L.lwe.m))) +
      √(L.Φ 1 * segmentTrun L 1 runCostSeg / W) :=
  hybrid_argument Level.Listed.mem positive small hard
    (T := 2 ^ 42 + L.d * 1 + (2 ^ 46 + runCostSeg))
    (Trun := segmentTrun L 1 runCostSeg)
    (segmentExperiment X w hd p seed ζ) (fun c stopped => c ∈ stopped)
    (segmentExperiment_uniform_rarely_stops_single X w hd hbig p seed ζ)
    (segmentKeyTest_computed X w hd p (by decide) budget seed ζ)
    (segmentChallengeTest_computed X w hd p (by decide) budget seed ζ)
    (by unfold segmentTrun; omega)

/-! ## End-to-end linear-O2H LWE component security theorems -/

/-- **Theorem 4a (End-to-End Linear-O2H LWE Component Security, general `J ≤ 2^20`):**
For any `IsOneCircuit` quantum attacker `B` on `J ≤ 2^20` challenges with query depth `d = (usage B).Δ ≥ 3`:
- Completely eliminates upstream `EitherKEM`'s `√(8 Δ) * ω` square-root loss.
- Replaces it with the **linear** zero-QRAM term `Λ * (√(ρ^ℓ J p_fa) + ω_seg)^2`, where
  `0 < Λ < 25 * Δ^(2/3)` and `ω_seg^2 = L.Φ J * segmentTrun L J runCostSeg / W`. -/
theorem lwe_component_linear_o2h_security
    (few : J ≤ 2 ^ 20) {W runCostSeg : ℕ}
    (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W))
    (budget : SegmentTestBudget X w hd p runCostSeg) :
    let u := usage B
    let Λ := segmentLoss u.Δ hd
    let ω := √(L.Φ J * L.Trun u J / W)
    let ω_seg := √(L.Φ J * segmentTrun L J runCostSeg / W)
    let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m)
    let p_fa := ((((u.Δ : ℝ) + 8 * (u.Δ : ℝ) ^ (1 / 3 : ℝ) + 8) * u.Q + ((J - 1 : ℕ) : ℝ)) *
      (1 / 2 ^ L.lwe.m))
    0 < Λ ∧ Λ < 25 * (u.Δ : ℝ) ^ (2 / 3 : ℝ) ∧
    X.lweAdvantage B ≤
      (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
      Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 +
      4 * u.notices L.δ₂ + 6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270 := by
  intro u Λ ω ω_seg α p_fa
  refine ⟨segmentLoss_pos hd, segmentLoss_lt hd, ?_⟩
  have hstaged_seed (seed ζ : Seed) :
      |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
        (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
        (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
        Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 := by
    have hlin := staged_linear_advantage_bound X w hd p seed ζ
    have hclass_sqrt := rarely_stops X B few positive small hard seed ζ false
    simp only [Usage.checked, Bool.false_eq_true, ite_false] at hclass_sqrt
    have hclass : stopChance X B seed ζ false ≤ (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 :=
      (Real.sqrt_le_iff.1 hclass_sqrt).2
    have hseg_sqrt := segment_rarely_stops X w hd p few positive small hard budget seed ζ
    have hseg : segmentStopChance X w hd p seed ζ ≤ (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 :=
      (Real.sqrt_le_iff.1 hseg_sqrt).2
    have hmul := mul_le_mul_of_nonneg_left hseg (segmentLoss_pos hd).le
    linarith
  have hstaged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    hstaged_seed seed ζ
  have h0 := game_can_be_staged X B few true
  have h1 := game_can_be_staged X B few false
  refine ((abs_sub_le ..).trans <| add_le_add h0 <| (abs_sub_le ..).trans <|
    add_le_add hstaged ((abs_sub_comm ..).trans_le h1)).trans ?_
  linarith

/-- **Theorem 4b (End-to-End Linear-O2H LWE Component Security, single challenge `J = 1`, `2^14 ≤ d`):**
Uses the exact upstream `OneWayToHiding.amplified_segment` false-alarm constant `13 * d * Q / Λ`! -/
theorem lwe_component_linear_o2h_security_single
    {B : L.LWEAttacker 1} (w : OneCircuitWitness B)
    (hd : 3 ≤ (usage B).Δ) (hbig : 2 ^ 14 ≤ (usage B).Δ) (p : Prices)
    {W runCostSeg : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W))
    (budget : SegmentTestBudget X w hd p runCostSeg) :
    let u := usage B
    let Λ := segmentLoss u.Δ hd
    let ω := √(L.Φ 1 * L.Trun u 1 / W)
    let ω_seg := √(L.Φ 1 * segmentTrun L 1 runCostSeg / W)
    let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) / 2 ^ L.lwe.m)
    let p_fa := (13 * u.Δ * u.Q / Λ) * (1 / 2 ^ L.lwe.m)
    0 < Λ ∧ Λ < 25 * (u.Δ : ℝ) ^ (2 / 3 : ℝ) ∧
    X.lweAdvantage B ≤
      (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
      Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) * p_fa) + ω_seg) ^ 2 +
      4 * u.notices L.δ₂ + 6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270 := by
  intro u Λ ω ω_seg α p_fa
  refine ⟨segmentLoss_pos hd, segmentLoss_lt hd, ?_⟩
  have hstaged_seed (seed ζ : Seed) :
      |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
        (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
        (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
        Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) * p_fa) + ω_seg) ^ 2 := by
    have hlin := staged_linear_advantage_bound X w hd p seed ζ
    have hclass_sqrt := rarely_stops X B (by decide : 1 ≤ 2 ^ 20) positive small hard seed ζ false
    simp only [Usage.checked, Bool.false_eq_true, ite_false] at hclass_sqrt
    have hclass : stopChance X B seed ζ false ≤ (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 :=
      (Real.sqrt_le_iff.1 hclass_sqrt).2
    have hseg_sqrt := segment_rarely_stops_single X w hd hbig p positive small hard budget seed ζ
    have hseg : segmentStopChance X w hd p seed ζ ≤ (√(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) * p_fa) + ω_seg) ^ 2 :=
      (Real.sqrt_le_iff.1 hseg_sqrt).2
    have hmul := mul_le_mul_of_nonneg_left hseg (segmentLoss_pos hd).le
    linarith
  have hstaged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    hstaged_seed seed ζ
  have h0 := game_can_be_staged X B (by decide : 1 ≤ 2 ^ 20) true
  have h1 := game_can_be_staged X B (by decide : 1 ≤ 2 ^ 20) false
  refine ((abs_sub_le ..).trans <| add_le_add h0 <| (abs_sub_le ..).trans <|
    add_le_add hstaged ((abs_sub_comm ..).trans_le h1)).trans ?_
  linarith

end SegmentExperiment

/-! ## Unconditional zero-QRAM weighted segment theorems (ZERO `SegmentTestBudget` hypothesis!) -/

section UnconditionalWeightedSegment
variable {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ} {B : L.LWEAttacker J}

omit [L.Listed] in
/-- For any `d ≥ 3`, `segmentCount d hd ≤ d`. -/
theorem segmentCount_le_self {d : ℕ} (hd : 3 ≤ d) : segmentCount d hd ≤ d := by
  have hle : (segmentCount d hd : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := segmentCount_le hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hpow : (d : ℝ) ^ (1 / 3 : ℝ) ≤ d := by
    calc (d : ℝ) ^ (1 / 3 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      _ = d := Real.rpow_one _
  exact_mod_cast hle.trans hpow

omit [L.Listed] in
/-- At `d = 3`, `segmentCount 3 _ = 1`. -/
theorem segmentCount_three_eq_one (hd : 3 ≤ (3 : ℕ)) : segmentCount 3 hd = 1 := by
  have hpos : 0 < segmentCount 3 hd := segmentCount_pos hd
  have hle : (segmentCount 3 hd : ℝ) ≤ (3 : ℝ) ^ (1 / 3 : ℝ) := segmentCount_le hd
  have hlt2 : segmentCount 3 hd < 2 := by
    by_contra hge
    have h2 : (2 : ℝ) ≤ segmentCount 3 hd := by exact_mod_cast Nat.not_lt.1 hge
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (h2.trans hle) 3
    have hrhs : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hrhs] at h8
    norm_num at h8
  omega

omit [L.Listed] in
/-- Whenever `1 ≤ (usage B).Q`, `segmentCount (max 3 (usage B).Δ) _ ≤ (usage B).Q` (no `3 ≤ u.Δ` needed!). -/
theorem segmentCount_max3_le_queries (hQ : 1 ≤ (usage B).Q) :
    segmentCount (max 3 (usage B).Δ) (le_max_left 3 _) ≤ (usage B).Q := by
  by_cases h3 : 3 ≤ (usage B).Δ
  · have hmax : max 3 (usage B).Δ = (usage B).Δ := max_eq_right h3
    exact (segmentCount_le_self (le_max_left 3 (usage B).Δ)).trans (hmax.le.trans (usage_bounds B).2.1)
  · have hmax : max 3 (usage B).Δ = 3 := max_eq_left (by omega)
    have h1 : segmentCount (max 3 (usage B).Δ) (le_max_left 3 _) = 1 := by
      have : ∀ (m : ℕ) (hm : 3 ≤ m), m = 3 → segmentCount m hm = 1 := by
        rintro _ hm rfl; exact segmentCount_three_eq_one hm
      exact this _ _ hmax
    omega

/-- **Pointwise linear O2H bound for the weighted zero-QRAM segment extractor** (any `d ≥ 3` covering query depth). -/
theorem weighted_play_linear_o2h (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (hdepth : ∀ wires, (compileAttacker (I := Queries L) w wires).circuit.HasQueryDepth d)
    (v : Shown L J) (Γ : Pads L) (H : L.Hash) (key : Fin J → Key L.code) (x : Fin J → L.Point)
    {seed : Seed} (own : v.pk ∘ inl = seed) (r : Bool → Fin J → Bits L.CoinPosition) :
    |play X B (fromTag Γ) v (planted seed x (r true) H) key -
      play X B (fromTag Γ) v (planted seed x (r false) H) key| ≤
      (if (classicalStop (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x)
          w.steps (.start (input X v key))).isSome then (1 : ℝ) else 0) +
      segmentLoss d hd *
        (weightedSegmentOneRun X w d hd v Γ H key x).pr (fun stopped => ∃ c, c ∈ stopped) := by
  set O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  set O₀ : (Queries L).Oracles :=
    twoOracles (planted seed x (r true) H) (answer X (fromTag Γ) v (planted seed x (r true) H))
  set O₁ : (Queries L).Oracles :=
    twoOracles (planted seed x (r false) H) (answer X (fromTag Γ) v (planted seed x (r false) H))
  set Y := punctures X v Γ x
  set x_in := input X v key
  have hagree₀ : ∀ k q, ¬ Y k q → O₀ k q = O k q := planted_outside X own Γ H x (r true)
  have hagree₁ : ∀ k q, ¬ Y k q → O₁ k q = O k q := planted_outside X own Γ H x (r false)
  cases hc : classicalStop O Y w.steps (.start x_in) with
  | some q =>
    have h0 := play_mem_Icc X B (fromTag Γ) v (planted seed x (r true) H) key
    have h1 := play_mem_Icc X B (fromTag Γ) v (planted seed x (r false) H) key
    have hdist : |play X B (fromTag Γ) v (planted seed x (r true) H) key -
        play X B (fromTag Γ) v (planted seed x (r false) H) key| ≤ 1 :=
      Real.dist_le_of_mem_Icc_01 h0 h1
    have hnonneg : 0 ≤ segmentLoss d hd *
        (weightedSegmentOneRun X w d hd v Γ H key x).pr (fun stopped => ∃ c, c ∈ stopped) :=
      mul_nonneg (segmentLoss_pos hd).le (Law.pr_nonneg ..)
    simp only [Option.isSome_some, ite_true]
    linarith
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, zero_add]
    have hs₀ := foldl_run_eq_of_classicalStop_none hagree₀ w.steps (.start x_in) hc
    have hs₁ := foldl_run_eq_of_classicalStop_none hagree₁ w.steps (.start x_in) hc
    set s_post := w.steps.foldl (Step.run O) (.start x_in)
    set A_s := compileAttacker (I := Queries L) w s_post.wires
    have hacc₀ : play X B (fromTag Γ) v (planted seed x (r true) H) key =
        A_s.accepts zeros (encodeOracle (Queries L) (O₀ .hash)) (zeroSideOracle L) := by
      unfold play
      rw [accepts_eq_compileAttacker (I := Queries L) w O₀ x_in (zeroSideOracle L), hs₀]
    have hacc₁ : play X B (fromTag Γ) v (planted seed x (r false) H) key =
        A_s.accepts zeros (encodeOracle (Queries L) (O₁ .hash)) (zeroSideOracle L) := by
      unfold play
      rw [accepts_eq_compileAttacker (I := Queries L) w O₁ x_in (zeroSideOracle L), hs₁]
    let σ : Setting A_s :=
      { start := zeros
        start_isState := isState_ket _
        O := encodeOracle (Queries L) H
        side := zeroSideOracle L
        S := encodeSet (Queries L) (Y .hash)
        O₀ := encodeOracle (Queries L) (O₀ .hash)
        O₁ := encodeOracle (Queries L) (O₁ .hash)
        agree := fun z hz =>
          ⟨encodeOracle_agree_outside (Queries L) (hagree₀ .hash) z hz,
           encodeOracle_agree_outside (Queries L) (hagree₁ .hash) z hz⟩ }
    have hgap := segmentExtractorOf_gap_le A_s d hd (compiledSegments w d hd s_post.wires)
      (compiledSegments_length w d hd s_post.wires) (compiledSegments_flatten w d hd s_post.wires)
      (hdepth s_post.wires) σ
    have hpr : (weightedSegmentOneRun X w d hd v Γ H key x).pr (fun stopped => ∃ c, c ∈ stopped) =
        (segmentExtractorOf A_s d hd (compiledSegments w d hd s_post.wires)).outputs σ.toEnvironment σ.S := by
      have h1 := pr_weightedSegmentOneRun X w d hd v Γ H key x (fun _ => True)
      simp only [true_and] at h1
      rw [h1]
      change (match classicalStop O Y w.steps (.start x_in) with
        | some _ => 0
        | none => (segmentExtractorOf A_s d hd (compiledSegments w d hd s_post.wires)).outputs
            σ.toEnvironment σ.S) = _
      rw [hc]
    rw [hacc₀, hacc₁, hpr]
    exact hgap

/-- **Staged linear advantage bound for the unconditional zero-QRAM weighted segment extractor** (NO `√`, NO `p : Prices`). -/
theorem weighted_staged_linear_advantage_bound (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (hdepth : ∀ wires, (compileAttacker (I := Queries L) w wires).circuit.HasQueryDepth d)
    (seed ζ : Seed) :
    |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
      (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
      stopChance X B seed ζ false +
      segmentLoss d hd * weightedSegmentStopChance X w d hd seed ζ := by
  have h1 (ω : Choices L J) (Â : L.lwe.TestMatrix) (v : Fin J → L.lwe.Challenge)
      (s : Fin J → Bits (L.SamplePosition ℓB)) (other : Fin J → Seed) :
      |ω.accepts X B Â v (fun c => ω.preKey c ⧺ ω.tag c ⧺ s c) -
        ω.accepts X B Â v (fun c => other c ⧺ ω.tag c ⧺ s c)| ≤
        (ω.run X B false Â v).pr (fun stopped => ∃ c, c ∈ stopped) +
        segmentLoss d hd * (Choices.weightedSegmentRun X w d hd ω Â v).pr (fun stopped => ∃ c, c ∈ stopped) := by
    unfold Choices.accepts Choices.run Choices.weightedSegmentRun
    simp only [Law.pr_bind]
    have hinner (Γ : Pads L) (H : L.Hash) :
        |play X B (fromTag Γ) (ω.shown Â v)
            (planted ω.seed ω.point (fun c => ω.preKey c ⧺ ω.tag c ⧺ s c) (ω.hash Â Γ H))
            (keys X (ω.shown Â v) H ω.preKey) -
          play X B (fromTag Γ) (ω.shown Â v)
            (planted ω.seed ω.point (fun c => other c ⧺ ω.tag c ⧺ s c) (ω.hash Â Γ H))
            (keys X (ω.shown Â v) H ω.preKey)| ≤
          (oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey) ω.point false).pr
            (fun stopped => ∃ c, c ∈ stopped) +
          segmentLoss d hd *
            (weightedSegmentOneRun X w d hd (ω.shown Â v) Γ (ω.hash Â Γ H)
              (keys X (ω.shown Â v) H ω.preKey) ω.point).pr (fun stopped => ∃ c, c ∈ stopped) := by
      have hlin := weighted_play_linear_o2h X w d hd hdepth (ω.shown Â v) Γ (ω.hash Â Γ H)
        (keys X (ω.shown Â v) H ω.preKey) ω.point (seed := ω.seed) rfl
        (fun real c => (if real then ω.preKey else other) c ⧺ ω.tag c ⧺ s c)
      simp only [ite_true, Bool.false_eq_true, ite_false] at hlin
      have hclass_le : (if (classicalStop
          (twoOracles (ω.hash Â Γ H) (answer X (fromTag Γ) (ω.shown Â v) (ω.hash Â Γ H)))
          (punctures X (ω.shown Â v) Γ ω.point) w.steps
          (.start (input X (ω.shown Â v) (keys X (ω.shown Â v) H ω.preKey)))).isSome then (1 : ℝ) else 0) ≤
          (oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey) ω.point false).pr
            (fun stopped => ∃ c, c ∈ stopped) := by
        have hpr_eq : (oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H)
            (keys X (ω.shown Â v) H ω.preKey) ω.point false).pr (fun stopped => ∃ c, c ∈ stopped) =
            stopsAt B (twoOracles (ω.hash Â Γ H) (answer X (fromTag Γ) (ω.shown Â v) (ω.hash Â Γ H)))
              (punctures X (ω.shown Â v) Γ ω.point)
              (input X (ω.shown Â v) (keys X (ω.shown Â v) H ω.preKey)) (fun _ => True) := by
          refine (Law.pr_congr _ (by simp)).trans <| (pr_oneRun (S := fun _ => True) ..).trans <|
            stopsAt_congr _ _ _ _ fun q ⟨c, here⟩ => by
              simp only [true_and, Counts, Bool.false_eq_true, false_imp_iff, and_true]
              exact ⟨fun _ => trivial, fun _ => ⟨c, here⟩⟩
        rw [hpr_eq]
        exact classicalStop_indicator_le_stopsAt (I := Queries L) w _ _ _
      linarith
    refine ((unif (Pads L)).abs_ex_sub_le fun Γ =>
      (unif L.Hash).abs_ex_sub_le fun H => hinner Γ H).trans_eq ?_
    simp only [Law.ex_add, Law.ex_const_mul]
  have h1' (ω : Choices L J) (Â : L.lwe.TestMatrix) (v : Fin J → L.lwe.Challenge)
      (s : Fin J → Bits (L.SamplePosition ℓB)) (other : Fin J → Seed) :
      |ω.accepts X B Â v (fun c => (if True then ω.preKey else other) c ⧺ ω.tag c ⧺ s c) -
        ω.accepts X B Â v (fun c => (if false = true then ω.preKey else other) c ⧺ ω.tag c ⧺ s c)| ≤
        (ω.run X B false Â v).pr (fun stopped => ∃ c, c ∈ stopped) +
        segmentLoss d hd * (Choices.weightedSegmentRun X w d hd ω Â v).pr (fun stopped => ∃ c, c ∈ stopped) := by
    simpa only [ite_true, Bool.false_eq_true, ite_false] using h1 ω Â v s other
  rw [staged_eq X B seed ζ true, staged_eq X B seed ζ false]
  unfold stopChance weightedSegmentStopChance
  rw [pr_real, pr_real]
  simp only [experiment, weightedSegmentExperiment, Law.pr_bind]
  refine ((unif L.SquareMatrix).abs_ex_sub_le fun A =>
    (L.lwe.sample.iid (Fin L.ℓA)).abs_ex_sub_le fun e =>
      (unif (Fin J → Bits (L.SamplePosition ℓB))).abs_ex_sub_le fun s =>
        (choices seed ζ).abs_ex_sub_le fun ω =>
          (unif (Fin J → Seed)).abs_ex_sub_le fun other =>
            h1' ω (extended A e) (masks (extended A e) s) s other).trans_eq ?_
  simp only [Law.ex_const, Law.ex_add, Law.ex_const_mul]

/-- Single-challenge (`J = 1`, `2^14 ≤ d`) uniform false-alarm bound for `weightedSegmentExperiment`. -/
theorem weightedSegmentExperiment_uniform_rarely_stops_single {B : L.LWEAttacker 1}
    (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) (hbig : 2 ^ 14 ≤ d) (seed ζ : Seed) (c : Fin 1) :
    (L.lwe.uniformAt (weightedSegmentExperiment X w d hd seed ζ) c).pr (c ∈ ·) ≤
      (13 * d * (usage B).Q / segmentLoss d hd) * (1 / 2 ^ L.lwe.m) := by
  have hΛ := segmentLoss_pos hd
  have halarms := segmentLoss_alarms hd hbig
  simp only [OneInstance.Parameters.uniformAt, OneInstance.Parameters.withChallenge,
    weightedSegmentExperiment, Law.pr_bind]
  refine Law.ex_le_const _ fun Â => ?_
  simp only [Law.ex_comm (unif L.lwe.Challenge)]
  refine Law.ex_le_const _ fun v => (ex_withMessage seed ζ c _).trans_le (Law.ex_le_const _ fun ω => ?_)
  rw [Law.ex_congr _ fun μ => (ex_unif_comp (law_add_left (encode (ω.point c ∘ inr) - encode μ)) _).symm]
  simp only [Choices.weightedSegmentRun, Law.pr_bind, shown_withMessage]
  simp only [Law.ex_comm (unif L.Message)]
  refine Law.ex_le_const _ fun u => Law.ex_le_const _ fun Γ => Law.ex_le_const _ fun H => ?_
  set v' := ω.shown Â (update v c u)
  set H' := ω.hash Â Γ H
  set key' := keys X v' H ω.preKey
  set O : (Queries L).Oracles := twoOracles H' (answer X (fromTag Γ) v' H')
  set x_in := input X v' key'
  set s_post := w.steps.foldl (Step.run O) (.start x_in)
  set A_s := compileAttacker (I := Queries L) w s_post.wires
  set E_s := segmentExtractorOf A_s d hd (compiledSegments w d hd s_post.wires)
  let settingOf (μ : L.Message) : Setting A_s :=
    { start := zeros
      start_isState := isState_ket _
      O := encodeOracle (Queries L) H'
      side := zeroSideOracle L
      S := encodeSet (Queries L) (punctures X v' Γ (withMessage c ω.point μ) .hash)
      O₀ := encodeOracle (Queries L) H'
      O₁ := encodeOracle (Queries L) H'
      agree := fun _ _ => ⟨rfl, rfl⟩ }
  let lawSet : Law (Setting A_s) := (unif L.Message).map settingOf
  have hunpred : Unpredictable lawSet (1 / 2 ^ L.lwe.m) := by
    intro q view
    simp only [lawSet, Law.pr_map]
    by_cases hview : (zeros, encodeOracle (Queries L) H', zeroSideOracle L) = view
    · have hpr_all : (unif L.Message).pr (fun μ =>
          ((settingOf μ).start, (settingOf μ).O, (settingOf μ).side) = view) = 1 := by
        simp [settingOf, hview]
      rw [hpr_all, mul_one]
      refine (Law.pr_mono _ fun μ h => ?_).trans (pr_msg_hit_le ω.point c q)
      have hmem : q ∈ encodeSet (Queries L) (punctures X v' Γ (withMessage c ω.point μ) .hash) := h.1
      obtain ⟨c', hc'⟩ := hmem
      have hc_eq : c' = c := Subsingleton.elim c' c
      subst hc_eq
      simpa [withMessage, about] using hc'
    · rw [Law.pr_eq_zero _ (fun μ h => hview h.2), Law.pr_eq_zero _ (fun μ h => hview h), mul_zero]
  have hdet := segmentExtractorOf_detects_le A_s d hd (compiledSegments w d hd s_post.wires)
    (compiledSegments_length w d hd s_post.wires) (compiledSegments_flatten w d hd s_post.wires)
    lawSet (1 / 2 ^ L.lwe.m) hunpred
  rw [compileAttacker_queries (I := Queries L) w s_post.wires] at hdet
  have h1 : (unif L.Message).ex (fun μ =>
      (weightedSegmentOneRun X w d hd v' Γ H' key' (withMessage c ω.point μ)).pr (c ∈ ·)) ≤
      Segments.gain (segmentCount d hd) / (4 * segmentCount d hd) *
        (8 * (usage B).Q * (1 / 2 ^ L.lwe.m)) := by
    refine le_trans ?_ hdet
    simp only [Extractor.detects, lawSet, Law.ex_map]
    refine (unif L.Message).ex_mono fun μ => ?_
    have hpr := pr_weightedSegmentOneRun X w d hd v' Γ H' key' (withMessage c ω.point μ) (· = c)
    simp only [exists_eq_left] at hpr
    rw [hpr]
    cases classicalStop O (punctures X v' Γ (withMessage c ω.point μ)) w.steps (.start x_in) with
    | some _ => exact Extractor.outputs_nonneg Set.univ E_s (settingOf μ).toEnvironment
    | none => exact E_s.outputs_mono (settingOf μ).toEnvironment (Set.subset_univ _)
  refine h1.trans ?_
  rw [div_mul_eq_mul_div (13 * (d : ℝ) * (usage B).Q), le_div_iff₀ hΛ]
  have hnonneg : (0 : ℝ) ≤ (usage B).Q * (1 / 2 ^ L.lwe.m) := by positivity
  have hre : Segments.gain (segmentCount d hd) / (4 * segmentCount d hd) *
      (8 * (usage B).Q * (1 / 2 ^ L.lwe.m)) * segmentLoss d hd =
      (segmentLoss d hd * (Segments.gain (segmentCount d hd) / (4 * segmentCount d hd)) * 8) *
      ((usage B).Q * (1 / 2 ^ L.lwe.m)) := by ring
  rw [hre, show 13 * (d : ℝ) * (usage B).Q * (1 / 2 ^ L.lwe.m) =
      (13 * d) * ((usage B).Q * (1 / 2 ^ L.lwe.m)) by ring]
  exact mul_le_mul_of_nonneg_right halarms hnonneg

/-- General multi-challenge (`J ≥ 1`, any `d ≥ 3`) linear-in-`Q` uniform false-alarm bound for `weightedSegmentExperiment`. -/
theorem weightedSegmentExperiment_uniform_rarely_stops (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (seed ζ : Seed) (c : Fin J) :
    (L.lwe.uniformAt (weightedSegmentExperiment X w d hd seed ζ) c).pr (c ∈ ·) ≤
      (((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * (usage B).Q + ((J - 1 : ℕ) : ℝ)) *
        (1 / 2 ^ L.lwe.m) := by
  simp only [OneInstance.Parameters.uniformAt, OneInstance.Parameters.withChallenge,
    weightedSegmentExperiment, Law.pr_bind]
  refine Law.ex_le_const _ fun Â => ?_
  simp only [Law.ex_comm (unif L.lwe.Challenge)]
  refine Law.ex_le_const _ fun v => (ex_withMessage seed ζ c _).trans_le (Law.ex_le_const _ fun ω => ?_)
  rw [Law.ex_congr _ fun μ => (ex_unif_comp (law_add_left (encode (ω.point c ∘ inr) - encode μ)) _).symm]
  simp only [Choices.weightedSegmentRun, Law.pr_bind, shown_withMessage]
  simp only [Law.ex_comm (unif L.Message)]
  refine Law.ex_le_const _ fun u => Law.ex_le_const _ fun Γ => Law.ex_le_const _ fun H => ?_
  set v' := ω.shown Â (update v c u)
  set H' := ω.hash Â Γ H
  set key' := keys X v' H ω.preKey
  set O : (Queries L).Oracles := twoOracles H' (answer X (fromTag Γ) v' H')
  set x_in := input X v' key'
  set s_post := w.steps.foldl (Step.run O) (.start x_in)
  set A_s := compileAttacker (I := Queries L) w s_post.wires
  set E_s := segmentExtractorOf A_s d hd (compiledSegments w d hd s_post.wires)
  let S_other : Set (OneWayToHiding.Bits (queryWidth (Queries L))) :=
    { q | ∃ c' ≠ c, ω.point c' = (encodeQuery (Queries L)).symm q ∘ pointPlace }
  let S_hidden (μ : L.Message) : Set (OneWayToHiding.Bits (queryWidth (Queries L))) :=
    { q | ω.point c ∘ inl ⧺ μ = (encodeQuery (Queries L)).symm q ∘ pointPlace }
  let collide (μ : L.Message) : Prop := ∃ c' ≠ c, ω.point c' = ω.point c ∘ inl ⧺ μ
  have hunion (μ : L.Message) :
      encodeSet (Queries L) (punctures X v' Γ (withMessage c ω.point μ) .hash) = S_hidden μ ∪ S_other := by
    ext q
    simp only [encodeSet, Set.mem_ofPred_eq, punctures, about, withMessage, Set.mem_union,
      S_hidden, S_other]
    exact exists_update_iff ω.point (fun _ y => y = (encodeQuery (Queries L)).symm q ∘ pointPlace)
  have hrel := segmentExtractorOf_relative_falseAlarms A_s d hd (compiledSegments w d hd s_post.wires)
    (compiledSegments_length w d hd s_post.wires) (compiledSegments_flatten w d hd s_post.wires)
    (unif L.Message) zeros (isState_ket _) (encodeOracle (Queries L) H') (zeroSideOracle L)
    S_other S_hidden (p_unpred := 1 / 2 ^ L.lwe.m) (by positivity) (fun q => pr_msg_hit_le ω.point c q)
  rw [compileAttacker_queries (I := Queries L) w s_post.wires] at hrel
  have hcoll : (unif L.Message).pr collide ≤ ((J - 1 : ℕ) : ℝ) * (1 / 2 ^ L.lwe.m) :=
    pr_collide_le ω.point c
  have hpoint (μ : L.Message) :
      (weightedSegmentOneRun X w d hd v' Γ H' key' (withMessage c ω.point μ)).pr (c ∈ ·) ≤
        E_s.outputs ⟨zeros, isState_ket _, encodeOracle (Queries L) H', zeroSideOracle L,
          S_hidden μ ∪ S_other⟩ (S_hidden μ \ S_other) +
        if collide μ then 1 else 0 := by
    have hpr := pr_weightedSegmentOneRun X w d hd v' Γ H' key' (withMessage c ω.point μ) (· = c)
    simp only [exists_eq_left] at hpr
    rw [hpr]
    cases classicalStop O (punctures X v' Γ (withMessage c ω.point μ)) w.steps (.start x_in) with
    | some _ =>
      have hnonneg := Extractor.outputs_nonneg (S_hidden μ \ S_other) E_s
        ⟨zeros, isState_ket _, encodeOracle (Queries L) H', zeroSideOracle L, S_hidden μ ∪ S_other⟩
      have hite : 0 ≤ (if collide μ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    | none =>
      have hgoal : { q | withMessage c ω.point μ c = (encodeQuery (Queries L)).symm q ∘ pointPlace } = S_hidden μ := by
        ext q; simp [withMessage, S_hidden]
      dsimp only
      rw [hunion μ, hgoal]
      by_cases hcol : collide μ
      · rw [ite_eq_left hcol]
        have hle1 := Extractor.outputs_le_one (S_hidden μ) E_s
          ⟨zeros, isState_ket _, encodeOracle (Queries L) H', zeroSideOracle L, S_hidden μ ∪ S_other⟩
        have hnonneg := Extractor.outputs_nonneg (S_hidden μ \ S_other) E_s
          ⟨zeros, isState_ket _, encodeOracle (Queries L) H', zeroSideOracle L, S_hidden μ ∪ S_other⟩
        linarith
      · rw [ite_eq_right hcol, add_zero]
        refine E_s.outputs_mono _ fun q hq => ⟨hq, ?_⟩
        rintro ⟨c', hne, hc'⟩
        exact hcol ⟨c', hne, hc'.trans hq.symm⟩
  have hex := ((unif L.Message).ex_mono hpoint).trans_eq (by rw [Law.ex_add, ← Law.pr_eq])
  dsimp only [E_s] at hex
  change (unif L.Message).ex (fun μ =>
    (weightedSegmentOneRun X w d hd v' Γ H' key' (withMessage c ω.point μ)).pr (c ∈ ·)) ≤ _
  linarith

/-- **Unconditional multi-challenge (`J ≤ 2^20`) hybrid-argument bound** on `weightedSegmentStopChance`
(ZERO `SegmentTestBudget` hypothesis!). -/
theorem weightedSegment_rarely_stops (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (hsQ : segmentCount d hd ≤ (usage B).Q) (few : J ≤ 2 ^ 20)
    {W : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) (seed ζ : Seed) :
    √(weightedSegmentStopChance X w d hd seed ζ) ≤
      √(L.lwe.ρ ^ L.lwe.ℓ * J *
        ((((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * (usage B).Q + ((J - 1 : ℕ) : ℝ)) *
          (1 / 2 ^ L.lwe.m))) +
      √(L.Φ J * weightedSegmentTrun L (usage B) J / W) :=
  hybrid_argument Level.Listed.mem positive small hard
    (T := 2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg L (usage B)))
    (Trun := weightedSegmentTrun L (usage B) J)
    (weightedSegmentExperiment X w d hd seed ζ) (fun c stopped => c ∈ stopped)
    (weightedSegmentExperiment_uniform_rarely_stops X w d hd seed ζ)
    (weightedSegmentKeyTest_computed X w d hd few hsQ seed ζ)
    (weightedSegmentChallengeTest_computed X w d hd few hsQ seed ζ)
    (by unfold weightedSegmentTrun; omega)

/-- **Unconditional single-challenge (`J = 1`, `2^14 ≤ d`) hybrid-argument bound** (ZERO `SegmentTestBudget`!). -/
theorem weightedSegment_rarely_stops_single {B : L.LWEAttacker 1} (w : OneCircuitWitness B)
    (d : ℕ) (hd : 3 ≤ d) (hbig : 2 ^ 14 ≤ d) (hsQ : segmentCount d hd ≤ (usage B).Q)
    {W : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) (seed ζ : Seed) :
    √(weightedSegmentStopChance X w d hd seed ζ) ≤
      √(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) *
        ((13 * d * (usage B).Q / segmentLoss d hd) * (1 / 2 ^ L.lwe.m))) +
      √(L.Φ 1 * weightedSegmentTrun L (usage B) 1 / W) :=
  hybrid_argument Level.Listed.mem positive small hard
    (T := 2 ^ 42 + L.d * 1 + (2 ^ 46 + runCostSeg L (usage B)))
    (Trun := weightedSegmentTrun L (usage B) 1)
    (weightedSegmentExperiment X w d hd seed ζ) (fun c stopped => c ∈ stopped)
    (weightedSegmentExperiment_uniform_rarely_stops_single X w d hd hbig seed ζ)
    (weightedSegmentKeyTest_computed X w d hd (by decide) hsQ seed ζ)
    (weightedSegmentChallengeTest_computed X w d hd (by decide) hsQ seed ζ)
    (by unfold weightedSegmentTrun; omega)

/-- **MAIN UNCONDITIONAL THEOREM 5a (`lwe_component_linear_o2h_security_unconditional`):**
End-to-end linear-O2H LWE component security for ANY `IsOneCircuit` quantum attacker `B` on
`J ≤ 2^20` challenges (`3 ≤ (usage B).Δ`) with **ZERO `SegmentTestBudget` hypothesis**,
**ZERO `p : Prices`**, **ZERO QRAM**, and explicit concrete solver cost `weightedSegmentTrun L (usage B) J`! -/
theorem lwe_component_linear_o2h_security_unconditional (h1 : B.IsOneCircuit)
    (hd : 3 ≤ (usage B).Δ) (few : J ≤ 2 ^ 20)
    {W : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) :
    let u := usage B
    let Λ := segmentLoss u.Δ hd
    let ω := √(L.Φ J * L.Trun u J / W)
    let ω_seg := √(L.Φ J * weightedSegmentTrun L u J / W)
    let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m)
    let p_fa := ((((u.Δ : ℝ) + 8 * (u.Δ : ℝ) ^ (1 / 3 : ℝ) + 8) * u.Q + ((J - 1 : ℕ) : ℝ)) *
      (1 / 2 ^ L.lwe.m))
    0 < Λ ∧ Λ < 25 * (u.Δ : ℝ) ^ (2 / 3 : ℝ) ∧
    X.lweAdvantage B ≤
      (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
      Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 +
      4 * u.notices L.δ₂ + 6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270 := by
  intro u Λ ω ω_seg α p_fa
  let w := OneCircuitWitness.ofIsOneCircuit h1
  have hsQ : segmentCount u.Δ hd ≤ u.Q := (segmentCount_le_self hd).trans (usage_bounds B).2.1
  refine ⟨segmentLoss_pos hd, segmentLoss_lt hd, ?_⟩
  have hstaged_seed (seed ζ : Seed) :
      |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
        (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
        (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
        Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 := by
    have hlin := weighted_staged_linear_advantage_bound X w u.Δ hd
      (fun wires => compileAttacker_hasQueryDepth (I := Queries L) w wires) seed ζ
    have hclass_sqrt := rarely_stops X B few positive small hard seed ζ false
    simp only [Usage.checked, Bool.false_eq_true, ite_false] at hclass_sqrt
    have hclass : stopChance X B seed ζ false ≤ (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 :=
      (Real.sqrt_le_iff.1 hclass_sqrt).2
    have hseg_sqrt := weightedSegment_rarely_stops X w u.Δ hd hsQ few positive small hard seed ζ
    have hseg : weightedSegmentStopChance X w u.Δ hd seed ζ ≤
        (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 :=
      (Real.sqrt_le_iff.1 hseg_sqrt).2
    have hmul := mul_le_mul_of_nonneg_left hseg (segmentLoss_pos hd).le
    linarith
  have hstaged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    hstaged_seed seed ζ
  have h0 := game_can_be_staged X B few true
  have h1' := game_can_be_staged X B few false
  refine ((abs_sub_le ..).trans <| add_le_add h0 <| (abs_sub_le ..).trans <|
    add_le_add hstaged ((abs_sub_comm ..).trans_le h1')).trans ?_
  linarith

/-- **MAIN UNCONDITIONAL THEOREM 5b (`lwe_component_linear_o2h_security_single_unconditional`):**
Single-challenge (`J = 1`, `2^14 ≤ (usage B).Δ`) unconditional linear-O2H LWE security with exact upstream
`13 * Δ * Q / Λ` false-alarm constant and **ZERO `SegmentTestBudget` hypothesis**! -/
theorem lwe_component_linear_o2h_security_single_unconditional {B : L.LWEAttacker 1}
    (h1 : B.IsOneCircuit) (hd : 3 ≤ (usage B).Δ) (hbig : 2 ^ 14 ≤ (usage B).Δ)
    {W : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) :
    let u := usage B
    let Λ := segmentLoss u.Δ hd
    let ω := √(L.Φ 1 * L.Trun u 1 / W)
    let ω_seg := √(L.Φ 1 * weightedSegmentTrun L u 1 / W)
    let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) / 2 ^ L.lwe.m)
    let p_fa := (13 * u.Δ * u.Q / Λ) * (1 / 2 ^ L.lwe.m)
    0 < Λ ∧ Λ < 25 * (u.Δ : ℝ) ^ (2 / 3 : ℝ) ∧
    X.lweAdvantage B ≤
      (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
      Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) * p_fa) + ω_seg) ^ 2 +
      4 * u.notices L.δ₂ + 6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270 := by
  intro u Λ ω ω_seg α p_fa
  let w := OneCircuitWitness.ofIsOneCircuit h1
  have hsQ : segmentCount u.Δ hd ≤ u.Q := (segmentCount_le_self hd).trans (usage_bounds B).2.1
  refine ⟨segmentLoss_pos hd, segmentLoss_lt hd, ?_⟩
  have hstaged_seed (seed ζ : Seed) :
      |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
        (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
        (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
        Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) * p_fa) + ω_seg) ^ 2 := by
    have hlin := weighted_staged_linear_advantage_bound X w u.Δ hd
      (fun wires => compileAttacker_hasQueryDepth (I := Queries L) w wires) seed ζ
    have hclass_sqrt := rarely_stops X B (by decide : 1 ≤ 2 ^ 20) positive small hard seed ζ false
    simp only [Usage.checked, Bool.false_eq_true, ite_false] at hclass_sqrt
    have hclass : stopChance X B seed ζ false ≤ (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 :=
      (Real.sqrt_le_iff.1 hclass_sqrt).2
    have hseg_sqrt := weightedSegment_rarely_stops_single X w u.Δ hd hbig hsQ positive small hard seed ζ
    have hseg : weightedSegmentStopChance X w u.Δ hd seed ζ ≤
        (√(L.lwe.ρ ^ L.lwe.ℓ * (1 : ℕ) * p_fa) + ω_seg) ^ 2 :=
      (Real.sqrt_le_iff.1 hseg_sqrt).2
    have hmul := mul_le_mul_of_nonneg_left hseg (segmentLoss_pos hd).le
    linarith
  have hstaged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    hstaged_seed seed ζ
  have h0 := game_can_be_staged X B (by decide : 1 ≤ 2 ^ 20) true
  have h1' := game_can_be_staged X B (by decide : 1 ≤ 2 ^ 20) false
  refine ((abs_sub_le ..).trans <| add_le_add h0 <| (abs_sub_le ..).trans <|
    add_le_add hstaged ((abs_sub_comm ..).trans_le h1')).trans ?_
  linarith

/-- **MAIN UNCONDITIONAL THEOREM 5c (`lwe_component_linear_o2h_security_any_depth`):**
Works for EVERY `IsOneCircuit` quantum attacker `B` with `1 ≤ (usage B).Q` (including shallow
`Δ ∈ {1, 2}`!) by padding query depth to `d := max 3 (usage B).Δ` — **ZERO `SegmentTestBudget`,
ZERO `3 ≤ u.Δ` side condition, ZERO `p : Prices`, ZERO QRAM!** -/
theorem lwe_component_linear_o2h_security_any_depth (h1 : B.IsOneCircuit)
    (hQ : 1 ≤ (usage B).Q) (few : J ≤ 2 ^ 20)
    {W : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) :
    let u := usage B
    let d := max 3 u.Δ
    let Λ := segmentLoss d (le_max_left 3 _)
    let ω := √(L.Φ J * L.Trun u J / W)
    let ω_seg := √(L.Φ J * weightedSegmentTrun L u J / W)
    let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m)
    let p_fa := ((((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * u.Q + ((J - 1 : ℕ) : ℝ)) *
      (1 / 2 ^ L.lwe.m))
    0 < Λ ∧ Λ < 25 * (d : ℝ) ^ (2 / 3 : ℝ) ∧
    X.lweAdvantage B ≤
      (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
      Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 +
      4 * u.notices L.δ₂ + 6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270 := by
  intro u d Λ ω ω_seg α p_fa
  let w := OneCircuitWitness.ofIsOneCircuit h1
  have hsQ : segmentCount d (le_max_left 3 _) ≤ u.Q := segmentCount_max3_le_queries hQ
  refine ⟨segmentLoss_pos _, segmentLoss_lt _, ?_⟩
  have hstaged_seed (seed ζ : Seed) :
      |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
        (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
        (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
        Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 := by
    have hlin := weighted_staged_linear_advantage_bound X w d (le_max_left 3 _)
      (fun wires => compileAttacker_hasQueryDepth_max3 (I := Queries L) w wires) seed ζ
    have hclass_sqrt := rarely_stops X B few positive small hard seed ζ false
    simp only [Usage.checked, Bool.false_eq_true, ite_false] at hclass_sqrt
    have hclass : stopChance X B seed ζ false ≤ (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 :=
      (Real.sqrt_le_iff.1 hclass_sqrt).2
    have hseg_sqrt := weightedSegment_rarely_stops X w d (le_max_left 3 _) hsQ few positive small hard seed ζ
    have hseg : weightedSegmentStopChance X w d (le_max_left 3 _) seed ζ ≤
        (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 :=
      (Real.sqrt_le_iff.1 hseg_sqrt).2
    have hmul := mul_le_mul_of_nonneg_left hseg (segmentLoss_pos (le_max_left 3 u.Δ)).le
    linarith
  have hstaged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    hstaged_seed seed ζ
  have h0 := game_can_be_staged X B few true
  have h1' := game_can_be_staged X B few false
  refine ((abs_sub_le ..).trans <| add_le_add h0 <| (abs_sub_le ..).trans <|
    add_le_add hstaged ((abs_sub_comm ..).trans_le h1')).trans ?_
  linarith

end UnconditionalWeightedSegment
end Bridges.EitherKEM000103

import OneWayToHiding.Segments.Extractor
import EitherKEM.Queries.Punctured

/-!
# Output laws and multi-challenge relative false alarms for `OneWayToHiding.Segments`

This module provides three foundational tools on top of upstream `OneWayToHiding` (`000103`):
1. **Output distribution (`programOutputLaw`, `extractorOutputLaw`):** lifts `OneWayToHiding.Program.outputs`
   and `OneWayToHiding.Extractor.outputs` to genuine `Law (Option (Bits a))` probability laws so they plug
   directly into `OneInstance.Parameters.Experiment` and `EitherKEM.hybrid_argument`.
2. **General test-oracle perturbation bound (`sqrt_outputs_union_le`, `ex_outputs_union_le_of_sound`):**
   for any `OneWayToHiding.Program` that is sound with respect to a fixed set `S'` (`outputs O side S' (S')ᶜ = 0`),
   adding an unpredictable hidden set `S_h` (with `Pr[x ∈ S_h] ≤ p`) causes outputs in `S_h \ S'` with
   probability at most `4 * (programTests P)^2 * p`.
3. **Canonical zero-QRAM `segmentExtractor` with multi-challenge (`J ≥ 2`) relative false alarms:**
   builds the exact `OneWayToHiding.Segments` extractor with uniform `d`-only loss `Λ < 25 * d^(2/3)` and proves:
   - `E.Uses p (A.threeRuns p d) A.circuit.memory` (so `memory = 0` when `A.circuit.memory = 0`),
   - `advantage μ ≤ Λ * E.finds μ`,
   - exact single-challenge (`J = 1`) `FalseAlarms (13 * d * Q / Λ)` when `2^14 ≤ d`,
   - **multi-challenge (`J ≥ 2`) relative false alarms (LINEAR in `Q`!):** when `S ω = S_h ω ∪ S_other`
     with `S_other` fixed and `S_hidden` unpredictable (`≤ p`) conditioned on `(start, O, side, S_other)`,
     `𝔼[E.outputs (e ω) (S_h ω \ S_other)] ≤ (d + 8 * d^(1/3) + 8) * Q * p`.
-/

noncomputable section
namespace Bridges.Segments
open Classical Function Matrix Shared.Quantum OneWayToHiding OneWayToHiding.Segments

/-! ## Lifting `OneWayToHiding.Program.outputs` and `Extractor.outputs` to `Law (Option (Bits a))` -/

section OutputLaw
variable {a b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Expectation of `f : Option (Bits a) → ℝ` over the output of `P` starting from `ψ`.
Stopping without an output (`giveUpIf` or reaching `[]`) gives `none`; `outputIf` gives `some (z ∘ register)`. -/
def programOutputsWith (O side : Oracle a b) (S : Set (Bits a)) (f : Option (Bits a) → ℝ) :
    Program a b Q → Ket (Q → Bool) → ℝ
  | [], ψ => normSq ψ * f none
  | .apply o :: P, ψ => programOutputsWith O side S f P (o.op O side *ᵥ ψ)
  | .test w :: P, ψ =>
    programOutputsWith O side S f P (onWires w (xorOracle fun x _ => decide (x ∈ S)) *ᵥ ψ)
  | .outputIf q register :: P, ψ =>
    (∑ z : Q → Bool, if z q = true then ‖ψ z‖ ^ 2 * f (some (z ∘ register)) else 0) +
      programOutputsWith O side S f P (proj (· q = false) *ᵥ ψ)
  | .giveUpIf q :: P, ψ =>
    outcomeProb ψ (· q = true) * f none +
      programOutputsWith O side S f P (proj (· q = false) *ᵥ ψ)

theorem weighs_programOutputsWith (O side : Oracle a b) (S : Set (Bits a))
    (P : Program a b Q) (ψ : Ket (Q → Bool)) :
    EitherKEM.Punctured.Weighs (normSq ψ) (fun f => programOutputsWith O side S f P ψ) := by
  induction P generalizing ψ with
  | nil => exact .single (normSq_nonneg ψ) none
  | cons i P ih =>
    cases i with
    | apply o =>
      have h := ih (o.op O side *ᵥ ψ)
      rwa [IsIsometry.normSq_mulVec (o.isUnitary_op O side)] at h
    | test w =>
      have h := ih (onWires w (xorOracle fun x _ => decide (x ∈ S)) *ᵥ ψ)
      have hnorm : normSq (onWires w (xorOracle fun x _ => decide (x ∈ S)) *ᵥ ψ) = normSq ψ := by
        rw [onWires_xorOracle_eq]
        exact IsIsometry.normSq_mulVec (isIsometry_basisMap (answer_involutive w _).injective) ψ
      rwa [hnorm] at h
    | outputIf q register =>
      have hstep : ∀ z : Q → Bool,
          EitherKEM.Punctured.Weighs (if z q = true then ‖ψ z‖ ^ 2 else 0)
            (fun f => if z q = true then ‖ψ z‖ ^ 2 * f (some (z ∘ register)) else 0) := by
        intro z
        by_cases hz : z q = true
        · simpa [hz] using EitherKEM.Punctured.Weighs.single (sq_nonneg ‖ψ z‖) (some (z ∘ register))
        · simpa [hz] using EitherKEM.Punctured.Weighs.zero
      have hnow := EitherKEM.Punctured.Weighs.sum Finset.univ hstep
      have hrest := ih (proj (· q = false) *ᵥ ψ)
      have htot := hnow.add hrest
      have hsum : (∑ z : Q → Bool, if z q = true then ‖ψ z‖ ^ 2 else 0) +
          normSq (proj (· q = false) *ᵥ ψ) = normSq ψ := by
        have hout : (∑ z : Q → Bool, if z q = true then ‖ψ z‖ ^ 2 else 0) = outcomeProb ψ (· q = true) :=
          Finset.sum_congr rfl fun z _ => by by_cases hz : z q = true <;> simp [hz]
        rw [hout, ← outcomeProb_eq_normSq]
        simpa [Bool.not_eq_true] using outcomeProb_add_not ψ (· q = true)
      rwa [hsum] at htot
    | giveUpIf q =>
      have hnow := EitherKEM.Punctured.Weighs.single (outcomeProb_nonneg ψ (· q = true)) (none : Option (Bits a))
      have hrest := ih (proj (· q = false) *ᵥ ψ)
      have htot := hnow.add hrest
      have hsum : outcomeProb ψ (· q = true) + normSq (proj (· q = false) *ᵥ ψ) = normSq ψ := by
        rw [← outcomeProb_eq_normSq]
        simpa [Bool.not_eq_true] using outcomeProb_add_not ψ (· q = true)
      rwa [hsum] at htot

theorem programOutputsWith_indicator (O side : Oracle a b) (S goal : Set (Bits a))
    (P : Program a b Q) (ψ : Ket (Q → Bool)) :
    programOutputsWith O side S (fun o => if ∃ x ∈ o, x ∈ goal then 1 else 0) P ψ =
      Program.outputs O side S goal P ψ := by
  induction P generalizing ψ with
  | nil => simp [programOutputsWith, Program.outputs]
  | cons i P ih =>
    cases i with
    | apply o => exact ih _
    | test w => exact ih _
    | outputIf q register =>
      simp only [programOutputsWith, Program.outputs, ih]
      congr 1
      unfold outcomeProb
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hq : z q = true <;> by_cases hg : z ∘ register ∈ goal <;> simp [hq, hg]
    | giveUpIf q =>
      simp only [programOutputsWith, Program.outputs, ih]
      simp

/-- The probability distribution of the output of `P` starting from a normalized state `ψ`. -/
def programOutputLaw (O side : Oracle a b) (S : Set (Bits a)) (P : Program a b Q)
    (ψ : Ket (Q → Bool)) (hψ : IsState ψ) : Law (Option (Bits a)) where
  ex f := programOutputsWith O side S f P ψ
  isAverage := by
    have h := weighs_programOutputsWith O side S P ψ
    rwa [hψ.normSq_eq] at h

theorem pr_programOutputLaw (O side : Oracle a b) (S goal : Set (Bits a)) (P : Program a b Q)
    (ψ : Ket (Q → Bool)) (hψ : IsState ψ) :
    (programOutputLaw O side S P ψ hψ).pr (fun o => ∃ x ∈ o, x ∈ goal) =
      Program.outputs O side S goal P ψ := by
  rw [Law.pr_eq]
  change programOutputsWith O side S (fun o => if ∃ x ∈ o, x ∈ goal then 1 else 0) P ψ = _
  exact programOutputsWith_indicator O side S goal P ψ

/-- The probability distribution of the output of an `Extractor A` in environment `e`. -/
def extractorOutputLaw {A : Attacker a b} (E : Extractor A) (e : Environment A) :
    Law (Option (Bits a)) :=
  E.program.bind fun P =>
    programOutputLaw e.O e.side e.S P (sideBySide e.start zeros)
      (e.start_isState.sideBySide (isState_ket _))

theorem pr_extractorOutputLaw {A : Attacker a b} (E : Extractor A) (e : Environment A)
    (goal : Set (Bits a)) :
    (extractorOutputLaw E e).pr (fun o => ∃ x ∈ o, x ∈ goal) = E.outputs e goal := by
  simp only [extractorOutputLaw, Law.pr_bind, pr_programOutputLaw, Extractor.outputs_eq]

end OutputLaw

/-! ## Watched-circuit perturbation bound (for `watch false .stop before`) -/

section WatchedPerturbation
variable {a b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Sum of probabilities that queries of `C` hit `S_h` along the `S'`-watched trajectory. -/
def watchedWeight (O side : Oracle a b) (S' S_h : Set (Bits a)) :
    Circuit a b Q → Ket (Q → Bool) → ℝ
  | [], _ => 0
  | o :: C, ψ =>
    outcomeProb ψ (o.Crucial S_h) +
      watchedWeight O side S' S_h C (o.op O side *ᵥ (1 - proj (o.Crucial S')) *ᵥ ψ)

theorem watchedWeight_nonneg (O side : Oracle a b) (S' S_h : Set (Bits a))
    (C : Circuit a b Q) (ψ : Ket (Q → Bool)) : 0 ≤ watchedWeight O side S' S_h C ψ := by
  induction C generalizing ψ with
  | nil => exact le_rfl
  | cons o C ih => exact add_nonneg (outcomeProb_nonneg ..) (ih _)

/-- Adding `S_h` to the watched set `S'` moves the watched state by at most `watchedWeight` in squared norm. -/
theorem normSq_watched_union_sub_le (O side : Oracle a b) (S_h S' : Set (Bits a))
    (C : Circuit a b Q) (φ ψ : Ket (Q → Bool)) :
    normSq (C.watched O side (S_h ∪ S') *ᵥ φ - C.watched O side S' *ᵥ ψ) ≤
      normSq (φ - ψ) + watchedWeight O side S' S_h C ψ := by
  induction C generalizing φ ψ with
  | nil => simp [Circuit.watched, watchedWeight]
  | cons o C ih =>
    simp only [Circuit.watched, ← mulVec_mulVec, watchedWeight]
    have hstep : normSq (o.op O side *ᵥ (1 - proj (o.Crucial (S_h ∪ S'))) *ᵥ φ -
        o.op O side *ᵥ (1 - proj (o.Crucial S')) *ᵥ ψ) ≤
        normSq (φ - ψ) + outcomeProb ψ (o.Crucial S_h) := by
      rw [← mulVec_sub, IsIsometry.normSq_mulVec (o.isUnitary_op O side)]
      simp only [normSq, outcomeProb, ← Finset.sum_add_distrib, one_sub_proj, Pi.sub_apply, proj_mulVec]
      refine Finset.sum_le_sum fun z _ => ?_
      have hor : o.Crucial (S_h ∪ S') z ↔ o.Crucial S_h z ∨ o.Crucial S' z := by
        cases o <;> simp [Operation.Crucial]
      by_cases hh : o.Crucial S_h z
      · have hu : o.Crucial (S_h ∪ S') z := hor.2 (.inl hh)
        simp only [hu, hh, not_true_eq_false, ite_false, ite_true, zero_sub, norm_neg]
        by_cases h' : o.Crucial S' z
        · simp only [h', not_true_eq_false, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          positivity
        · simp only [h', not_false_eq_true, ite_true]
          linarith [sq_nonneg ‖φ z - ψ z‖]
      · have heq : o.Crucial (S_h ∪ S') z ↔ o.Crucial S' z := by simp [hor, hh]
        simp only [heq, hh, ite_false, add_zero]
        by_cases h' : o.Crucial S' z <;> simp [h']
    have hih := ih (o.op O side *ᵥ (1 - proj (o.Crucial (S_h ∪ S'))) *ᵥ φ)
      (o.op O side *ᵥ (1 - proj (o.Crucial S')) *ᵥ ψ)
    linarith

theorem ex_watchedWeight_le {Ω : Type} (ν : Law Ω) (O side : Oracle a b) (S' : Set (Bits a))
    (S_h : Ω → Set (Bits a)) {p_unpred : ℝ} (hp : 0 ≤ p_unpred)
    (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_h ω) ≤ p_unpred)
    (C : Circuit a b Q) (ψ : Ket (Q → Bool)) :
    ν.ex (fun ω => watchedWeight O side S' (S_h ω) C ψ) ≤ C.queries * p_unpred * normSq ψ := by
  induction C generalizing ψ with
  | nil => simp [watchedWeight]
  | cons o C ih =>
    simp only [watchedWeight, Law.ex_add, Circuit.queries_cons, Nat.cast_add, add_mul]
    have hnow : ν.ex (fun ω => outcomeProb ψ (o.Crucial (S_h ω))) ≤ o.queries * p_unpred * normSq ψ := by
      cases o with
      | query w =>
        simp only [Operation.queries, Nat.cast_one, one_mul, outcomeProb, Law.ex_sum,
          normSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have hpr : ν.ex (fun ω => if (Operation.query w).Crucial (S_h ω) z then ‖ψ z‖ ^ 2 else 0) =
            ν.pr (fun ω => input w z ∈ S_h ω) * ‖ψ z‖ ^ 2 := by
          rw [Law.pr_eq, ← Law.ex_mul_const]
          exact ν.ex_congr fun ω => by
            by_cases h : input w z ∈ S_h ω <;> simp [Operation.Crucial, h]
        rw [hpr]
        exact mul_le_mul_of_nonneg_right (hunpred (input w z)) (sq_nonneg _)
      | _ => simp [Operation.Crucial, Operation.queries]
    have hlen : normSq (o.op O side *ᵥ (1 - proj (o.Crucial S')) *ᵥ ψ) ≤ normSq ψ := by
      rw [IsIsometry.normSq_mulVec (o.isUnitary_op O side), normSq_one_sub_proj]
      linarith [outcomeProb_nonneg ψ (o.Crucial S')]
    have hrest := (ih _).trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    linarith

end WatchedPerturbation

/-! ## General `Program` test-oracle perturbation bound -/

section ProgramPerturbation
variable {a b : ℕ} {Q : Type}

/-- Number of `.test` instructions in a `OneWayToHiding.Program`. -/
def programTests : Program a b Q → ℕ
  | [] => 0
  | .test _ :: P => programTests P + 1
  | _ :: P => programTests P

@[simp] theorem programTests_nil : programTests ([] : Program a b Q) = 0 := rfl

theorem programTests_append (P P' : Program a b Q) :
    programTests (P ++ P') = programTests P + programTests P' := by
  induction P with
  | nil => simp [programTests]
  | cons i P ih => cases i <;> (simp [programTests, ih]; try omega)

variable [Fintype Q] [DecidableEq Q]

/-- Sum of `S_h`-membership probabilities at every `.test` instruction along the `S'`-execution of `P`. -/
def testWeight (O side : Oracle a b) (S' S_h : Set (Bits a)) :
    Program a b Q → Ket (Q → Bool) → ℝ
  | [], _ => 0
  | .test w :: P, ψ =>
    outcomeProb ψ (fun z => input w z ∈ S_h) +
      testWeight O side S' S_h P ((Instruction.test w).op O side S' *ᵥ ψ)
  | i :: P, ψ => testWeight O side S' S_h P (i.op O side S' *ᵥ ψ)

theorem testWeight_nonneg (O side : Oracle a b) (S' S_h : Set (Bits a))
    (P : Program a b Q) (ψ : Ket (Q → Bool)) : 0 ≤ testWeight O side S' S_h P ψ := by
  induction P generalizing ψ with
  | nil => exact le_rfl
  | cons i P ih =>
    cases i with
    | test w => exact add_nonneg (outcomeProb_nonneg ..) (ih _)
    | _ => exact ih _

private theorem sqrt_sq_add_sq_add_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √(a ^ 2 + (b + c) ^ 2) ≤ √(a ^ 2 + b ^ 2) + c := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hble : b ≤ √(a ^ 2 + b ^ 2) :=
    (Real.sqrt_sq hb).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a)))
  have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private theorem norm₂_test_diff_le (O side : Oracle a b) (S_h S' : Set (Bits a))
    (w : Fin a ⊕ Unit ↪ Q) (ψ : Ket (Q → Bool)) :
    ‖(Instruction.test w).op O side (S_h ∪ S') *ᵥ ψ - (Instruction.test w).op O side S' *ᵥ ψ‖₂ ≤
      2 * √(outcomeProb ψ fun z => input w z ∈ S_h) := by
  set U := (Instruction.test w).op O side (S_h ∪ S')
  set V := (Instruction.test w).op O side S'
  have hU : IsUnitary U := by
    simp only [U, Instruction.op, onWires_xorOracle_eq]
    exact isIsometry_basisMap (answer_involutive w _).injective
  have hV : IsUnitary V := by
    simp only [V, Instruction.op, onWires_xorOracle_eq]
    exact isIsometry_basisMap (answer_involutive w _).injective
  have hEq : U *ᵥ ψ - V *ᵥ ψ = U *ᵥ (proj (fun z => input w z ∈ S_h) *ᵥ ψ) -
      V *ᵥ (proj (fun z => input w z ∈ S_h) *ᵥ ψ) := by
    have hsplit : ψ = proj (fun z => input w z ∈ S_h) *ᵥ ψ +
        proj (fun z => ¬ input w z ∈ S_h) *ᵥ ψ := (proj_mulVec_add_not _ ψ).symm
    have hnot : U *ᵥ (proj (fun z => ¬ input w z ∈ S_h) *ᵥ ψ) =
        V *ᵥ (proj (fun z => ¬ input w z ∈ S_h) *ᵥ ψ) := by
      simp only [U, V, Instruction.op, onWires_xorOracle_eq,
        basisMap_mulVec_of_involutive (answer_involutive w _)]
      funext z
      simp only [Function.comp_apply, proj_mulVec, input_answer]
      by_cases hz : input w z ∈ S_h
      · simp [hz]
      · simp only [hz, not_false_eq_true, ite_true]
        congr 1
        exact answer_congr w _ z (funext fun _ => by simp [hz])
    conv_lhs => rw [hsplit, mulVec_add, mulVec_add, hnot]
    abel
  rw [hEq]
  refine (norm₂_sub_le _ _).trans ?_
  rw [hU.norm₂_mulVec, hV.norm₂_mulVec, ← sqrt_outcomeProb]
  linarith

/-- **General sound-program perturbation bound:** if `P` never outputs elements of `goal` when run
with test set `S'`, then running `P` with test set `S_h ∪ S'` outputs an element of `goal` with
square-root probability at most `‖φ - ψ‖₂ + 2 * √(programTests P * testWeight O side S' S_h P ψ)`. -/
theorem sqrt_outputs_union_le (O side : Oracle a b) (S_h S' goal : Set (Bits a))
    (P : Program a b Q) (φ ψ : Ket (Q → Bool))
    (hsound : Program.outputs O side S' goal P ψ = 0) :
    √(Program.outputs O side (S_h ∪ S') goal P φ) ≤
      ‖φ - ψ‖₂ + 2 * √((programTests P : ℝ) * testWeight O side S' S_h P ψ) := by
  induction P generalizing φ ψ with
  | nil =>
    simp only [Program.outputs, Real.sqrt_zero, programTests, testWeight, Nat.cast_zero, mul_zero, add_zero]
    exact norm₂_nonneg _
  | cons i P ih =>
    cases i with
    | apply o =>
      have hU := o.isUnitary_op O side
      simp only [Program.outputs_cons, Instruction.outputs, zero_add, Instruction.op] at hsound ⊢
      have h := ih (o.op O side *ᵥ φ) (o.op O side *ᵥ ψ) hsound
      rw [← mulVec_sub, hU.norm₂_mulVec] at h
      exact h
    | giveUpIf q =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add, Instruction.op] at hsound ⊢
      have h := ih (proj (· q = false) *ᵥ φ) (proj (· q = false) *ᵥ ψ) hsound
      rw [← mulVec_sub] at h
      exact h.trans (add_le_add (norm₂_proj_mulVec_le _ _) le_rfl)
    | test w =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add] at hsound ⊢
      set U := (Instruction.test w).op O side (S_h ∪ S')
      set V := (Instruction.test w).op O side S'
      have hU : IsUnitary U := by
        simp only [U, Instruction.op, onWires_xorOracle_eq]
        exact isIsometry_basisMap (answer_involutive w _).injective
      have hih := ih (U *ᵥ φ) (V *ᵥ ψ) hsound
      have htri : ‖U *ᵥ φ - V *ᵥ ψ‖₂ ≤ ‖φ - ψ‖₂ + 2 * √(outcomeProb ψ fun z => input w z ∈ S_h) := by
        have h1 := norm₂_triangle (U *ᵥ φ) (U *ᵥ ψ) (V *ᵥ ψ)
        rw [← mulVec_sub, hU.norm₂_mulVec] at h1
        exact h1.trans (add_le_add le_rfl (norm₂_test_diff_le O side S_h S' w ψ))
      have hcs := sqrt_mul_add_sqrt_mul_le (a := 1) (b := (programTests P : ℝ))
        zero_le_one (Nat.cast_nonneg _) (outcomeProb_nonneg ψ (fun z => input w z ∈ S_h))
        (testWeight_nonneg O side S' S_h P (V *ᵥ ψ))
      rw [one_mul] at hcs
      simp only [programTests, testWeight, Nat.cast_add, Nat.cast_one]
      have hcomm : (programTests P : ℝ) + 1 = 1 + programTests P := add_comm _ _
      rw [hcomm]
      linarith
    | outputIf q register =>
      simp only [Program.outputs_cons, Instruction.outputs, Instruction.op] at hsound ⊢
      have h0_out : outcomeProb ψ (fun z => z q = true ∧ z ∘ register ∈ goal) = 0 :=
        le_antisymm (by linarith [Program.outputs_nonneg O side S' goal P (proj (· q = false) *ᵥ ψ)])
          (outcomeProb_nonneg ..)
      have h0_rest : Program.outputs O side S' goal P (proj (· q = false) *ᵥ ψ) = 0 := by linarith
      have hproj_psi : proj (fun z => z q = true ∧ z ∘ register ∈ goal) *ᵥ ψ = 0 := by
        rw [← normSq_eq_zero, ← outcomeProb_eq_normSq]
        exact h0_out
      have hout_eq : outcomeProb φ (fun z => z q = true ∧ z ∘ register ∈ goal) =
          ‖proj (fun z => z q = true ∧ z ∘ register ∈ goal) *ᵥ (φ - ψ)‖₂ ^ 2 := by
        rw [outcomeProb_eq_normSq, norm₂_sq, mulVec_sub, hproj_psi, sub_zero]
      have hih := ih (proj (· q = false) *ᵥ φ) (proj (· q = false) *ᵥ ψ) h0_rest
      rw [← mulVec_sub] at hih
      have hrest_le : Program.outputs O side (S_h ∪ S') goal P (proj (· q = false) *ᵥ φ) ≤
          (‖proj (· q = false) *ᵥ (φ - ψ)‖₂ +
            2 * √((programTests P : ℝ) * testWeight O side S' S_h P (proj (· q = false) *ᵥ ψ))) ^ 2 := by
        rw [← Real.sq_sqrt (Program.outputs_nonneg ..)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hih 2
      have hstep1 : √(outcomeProb φ (fun z => z q = true ∧ z ∘ register ∈ goal) +
          Program.outputs O side (S_h ∪ S') goal P (proj (· q = false) *ᵥ φ)) ≤
          √(‖proj (fun z => z q = true ∧ z ∘ register ∈ goal) *ᵥ (φ - ψ)‖₂ ^ 2 +
            ‖proj (· q = false) *ᵥ (φ - ψ)‖₂ ^ 2) +
            2 * √((programTests P : ℝ) * testWeight O side S' S_h P (proj (· q = false) *ᵥ ψ)) := by
        rw [hout_eq]
        exact (Real.sqrt_le_sqrt (add_le_add le_rfl hrest_le)).trans
          (sqrt_sq_add_sq_add_le (norm₂_nonneg _) (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
      have horth : ‖proj (fun z => z q = true ∧ z ∘ register ∈ goal) *ᵥ (φ - ψ)‖₂ ^ 2 +
          ‖proj (· q = false) *ᵥ (φ - ψ)‖₂ ^ 2 ≤ normSq (φ - ψ) := by
        rw [norm₂_sq, norm₂_sq, ← outcomeProb_eq_normSq, ← outcomeProb_eq_normSq]
        have hmono := outcomeProb_mono (φ - ψ) (E := fun z => z q = true ∧ z ∘ register ∈ goal)
          (F := fun z => z q = true) (fun _ h => h.1)
        have htot : outcomeProb (φ - ψ) (· q = true) + outcomeProb (φ - ψ) (· q = false) =
            normSq (φ - ψ) := by
          simpa [Bool.not_eq_true] using outcomeProb_add_not (φ - ψ) (· q = true)
        linarith
      have hsqrt_le : √(‖proj (fun z => z q = true ∧ z ∘ register ∈ goal) *ᵥ (φ - ψ)‖₂ ^ 2 +
          ‖proj (· q = false) *ᵥ (φ - ψ)‖₂ ^ 2) ≤ ‖φ - ψ‖₂ :=
        (Real.sqrt_le_sqrt horth).trans_eq (norm₂_eq_sqrt _).symm
      simp only [programTests, testWeight, Instruction.op]
      linarith

theorem ex_testWeight_le {Ω : Type} (ν : Law Ω) (O side : Oracle a b) (S' : Set (Bits a))
    (S_h : Ω → Set (Bits a)) {p_unpred : ℝ} (hp : 0 ≤ p_unpred)
    (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_h ω) ≤ p_unpred)
    (P : Program a b Q) (ψ : Ket (Q → Bool)) :
    ν.ex (fun ω => testWeight O side S' (S_h ω) P ψ) ≤ programTests P * p_unpred * normSq ψ := by
  induction P generalizing ψ with
  | nil => simp [testWeight, programTests]
  | cons i P ih =>
    have hlen (i' : OneWayToHiding.Instruction a b Q) : normSq (i'.op O side S' *ᵥ ψ) ≤ normSq ψ := by
      cases i' with
      | apply o => exact (IsIsometry.normSq_mulVec (o.isUnitary_op O side) ψ).le
      | test w =>
        simp only [Instruction.op, onWires_xorOracle_eq]
        exact (IsIsometry.normSq_mulVec (isIsometry_basisMap (answer_involutive w _).injective) ψ).le
      | outputIf q _ =>
        rw [Instruction.op, ← outcomeProb_eq_normSq]
        exact outcomeProb_le_normSq ..
      | giveUpIf q =>
        rw [Instruction.op, ← outcomeProb_eq_normSq]
        exact outcomeProb_le_normSq ..
    cases i with
    | test w =>
      simp only [testWeight, Law.ex_add, programTests, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hnow : ν.ex (fun ω => outcomeProb ψ fun z => input w z ∈ S_h ω) ≤ p_unpred * normSq ψ := by
        simp only [outcomeProb, Law.ex_sum, normSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        have hpr : ν.ex (fun ω => if input w z ∈ S_h ω then ‖ψ z‖ ^ 2 else 0) =
            ν.pr (fun ω => input w z ∈ S_h ω) * ‖ψ z‖ ^ 2 := by
          rw [Law.pr_eq, ← Law.ex_mul_const]
          exact ν.ex_congr fun ω => by by_cases h : input w z ∈ S_h ω <;> simp [h]
        rw [hpr]
        exact mul_le_mul_of_nonneg_right (hunpred (input w z)) (sq_nonneg _)
      have hrest := (ih _).trans (mul_le_mul_of_nonneg_left (hlen (.test w)) (by positivity))
      linarith
    | apply o => exact (ih _).trans (mul_le_mul_of_nonneg_left (hlen (.apply o)) (by positivity))
    | outputIf q r => exact (ih _).trans (mul_le_mul_of_nonneg_left (hlen (.outputIf q r)) (by positivity))
    | giveUpIf q => exact (ih _).trans (mul_le_mul_of_nonneg_left (hlen (.giveUpIf q)) (by positivity))

/-- Corollary: for any sound program `P` starting from `ψ` with `normSq ψ ≤ 1`,
`𝔼[P.outputs O side (S_h ω ∪ S') (S_h ω \ S') ψ] ≤ 4 * (programTests P)^2 * p_unpred`. -/
theorem ex_outputs_union_le_of_sound {Ω : Type} (ν : Law Ω) (O side : Oracle a b) (S' : Set (Bits a))
    (S_h : Ω → Set (Bits a)) {p_unpred : ℝ} (hp : 0 ≤ p_unpred)
    (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_h ω) ≤ p_unpred)
    (P : Program a b Q) (ψ : Ket (Q → Bool)) (hnorm : normSq ψ ≤ 1)
    (hsound : Program.outputs O side S' S'ᶜ P ψ = 0) :
    ν.ex (fun ω => Program.outputs O side (S_h ω ∪ S') (S_h ω \ S') P ψ) ≤
      4 * (programTests P : ℝ) ^ 2 * p_unpred := by
  have hpoint (ω : Ω) : Program.outputs O side (S_h ω ∪ S') (S_h ω \ S') P ψ ≤
      4 * (programTests P : ℝ) * testWeight O side S' (S_h ω) P ψ := by
    have hsω : Program.outputs O side S' (S_h ω \ S') P ψ = 0 :=
      le_antisymm ((Program.outputs_mono O side S' (fun _ hx => hx.2) P ψ).trans hsound.le)
        (Program.outputs_nonneg ..)
    have hsq := sqrt_outputs_union_le O side (S_h ω) S' (S_h ω \ S') P ψ ψ hsω
    rw [sub_self, norm₂_zero, zero_add] at hsq
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [Real.sq_sqrt (Program.outputs_nonneg ..), mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (testWeight_nonneg ..))] at hpow
    linarith
  calc ν.ex (fun ω => Program.outputs O side (S_h ω ∪ S') (S_h ω \ S') P ψ)
      ≤ ν.ex (fun ω => 4 * (programTests P : ℝ) * testWeight O side S' (S_h ω) P ψ) :=
        ν.ex_mono hpoint
    _ = 4 * (programTests P : ℝ) * ν.ex (fun ω => testWeight O side S' (S_h ω) P ψ) :=
        Law.ex_const_mul ..
    _ ≤ 4 * (programTests P : ℝ) * (programTests P * p_unpred * normSq ψ) :=
        mul_le_mul_of_nonneg_left (ex_testWeight_le ν O side S' S_h hp hunpred P ψ) (by positivity)
    _ ≤ 4 * (programTests P : ℝ) * (programTests P * p_unpred * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)
    _ = 4 * (programTests P : ℝ) ^ 2 * p_unpred := by ring

end ProgramPerturbation

/-! ## Counting `.test` instructions in `OneWayToHiding.Segments.amplify` -/

section AmplifyTests
variable {a b : ℕ} {A : Attacker a b} {K : Type}

theorem programTests_step (x : Operation a b A.Qubit × K) :
    programTests (Segments.step x) = x.1.queries := by
  obtain ⟨o, k⟩ := x
  cases o <;> rfl

theorem programTests_pass (F : Flagged A K) :
    programTests (Segments.pass F) = OneWayToHiding.Circuit.queries (F.map Prod.fst) := by
  induction F with
  | nil => rfl
  | cons x F ih =>
    rw [Segments.pass_cons, programTests_append, programTests_step, ih, List.map_cons,
      OneWayToHiding.Circuit.queries_cons]

variable [Fintype K] [DecidableEq K]

theorem programTests_marking (p : Option K) (k : K) (P : Program a b (A.Qubit ⊕ Wire K)) :
    programTests (Segments.marking p k P) = programTests P := by
  simp [Segments.marking, programTests_append, programTests]

theorem programTests_reflect (F : Flagged A K) (k : Option K) :
    programTests (Segments.reflect F k) = 0 := by
  induction F generalizing k with
  | nil => rfl
  | cons x F ih =>
    obtain ⟨o, j⟩ := x
    cases o <;> simp [Segments.reflect, programTests_marking, ih]

theorem programTests_report (w : Fin a ⊕ Fin b ↪ A.Qubit) (p : Option K) (k : K) :
    programTests (Segments.report w p k) = 0 := by
  simp [Segments.report, programTests]

theorem programTests_finish (F : Flagged A K) (k : Option K) :
    programTests (Segments.finish F k) = OneWayToHiding.Circuit.queries (F.map Prod.fst) := by
  induction F generalizing k with
  | nil => rfl
  | cons x F ih =>
    obtain ⟨o, j⟩ := x
    cases o with
    | query w =>
      rw [Segments.finish, programTests_append, programTests_append, programTests_marking,
        programTests_report, programTests_step, ih, List.map_cons,
        OneWayToHiding.Circuit.queries_cons, OneWayToHiding.Operation.queries]
      omega
    | gate g =>
      simp [Segments.finish, programTests_append, programTests_step, ih,
        OneWayToHiding.Circuit.queries_cons, OneWayToHiding.Operation.inv,
        OneWayToHiding.Operation.queries]
    | access m =>
      simp [Segments.finish, programTests_append, programTests_step, ih,
        OneWayToHiding.Circuit.queries_cons, OneWayToHiding.Operation.inv,
        OneWayToHiding.Operation.queries]
    | sideQuery w =>
      simp [Segments.finish, programTests_append, programTests_step, ih,
        OneWayToHiding.Circuit.queries_cons, OneWayToHiding.Operation.inv,
        OneWayToHiding.Operation.queries]

theorem programTests_amplify (j : ℕ) (F : Flagged A K) :
    programTests (Segments.amplify j F) = (j + 1) * OneWayToHiding.Circuit.queries (F.map Prod.fst) := by
  induction j generalizing F with
  | zero => simp [Segments.amplify, programTests_finish]
  | succ j ih =>
    rw [Segments.amplify, programTests_append, programTests_append, programTests_reflect,
      programTests_pass, ih, Flagged.map_fst_inv, OneWayToHiding.Circuit.queries_inv, zero_add]
    ring

/-- `watch false t C` has no `.outputIf` instructions, so its outputs vanish for EVERY `goal` (even without `S ⊆ goal`). -/
theorem watch_false_outputs_zero {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    (O side : Oracle a b) (S goal : Set (Bits a)) (t : W) (C : Circuit a b Q)
    (ψ : Ket (Q ⊕ W → Bool)) :
    (watch false t C).outputs O side S goal ψ = 0 := by
  induction C generalizing ψ with
  | nil => rfl
  | cons o C ih =>
    cases o with
    | query w =>
      simp only [watch, Bool.false_eq_true, ite_false, Program.outputs_cons, Instruction.outputs, zero_add]
      exact ih _
    | _ =>
      simp only [watch, Program.outputs_cons, Instruction.outputs, zero_add]
      exact ih _

end AmplifyTests

/-! ## Chebyshev-impulse linear-in-`Q` perturbation of `OneWayToHiding.Segments.amplify`

Instead of summing `.test` perturbations query-by-query (which yields `Q^2`), we decompose
`amplify j F = amplifyBody j F ++ finish (amplifyEnd j F) none`, track the exact Chebyshev
state `(u_k, now_k)` under the fixed background set `S'`, and show that:
1. Each of the `j` unitary iterations of `amplifyBody` injects an impulse of norm at most
   `√(watchedWeight ... u_k) + √(watchedWeight ... u_{k+1})` (via `normSq_watched_union_sub_le`,
   strictly linear in `Q_seg`!).
2. On the reference state `raised e₁ false F_end u_end 0 + withAncilla now_end 0`, `finish`
   outputs elements of `S_h \ S'` with probability exactly `watchedGoalWeight ... u_end ≤
   4 * watchedWeight ... u_end`.
3. Averaging over `j ~ passes s` and segment index `i ∈ range s` gives `(d + 8 d^(1/3) + 8) * Q * p_unpred`,
   strictly linear in `Q` with leading constant `1 * d * Q`! -/

section ChebyshevImpulse

section WatchedGoalWeight
variable {a b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Sum of probabilities that queries of `C` hit `S ∩ goal` along the `S`-watched trajectory. -/
def watchedGoalWeight (O side : Oracle a b) (S goal : Set (Bits a)) :
    Circuit a b Q → Ket (Q → Bool) → ℝ
  | [], _ => 0
  | o :: C, ψ =>
    outcomeProb ψ (o.Crucial (S ∩ goal)) +
      watchedGoalWeight O side S goal C (o.op O side *ᵥ (1 - proj (o.Crucial S)) *ᵥ ψ)

theorem watchedGoalWeight_nonneg (O side : Oracle a b) (S goal : Set (Bits a))
    (C : Circuit a b Q) (ψ : Ket (Q → Bool)) : 0 ≤ watchedGoalWeight O side S goal C ψ := by
  induction C generalizing ψ with
  | nil => exact le_rfl
  | cons o C ih => exact add_nonneg (outcomeProb_nonneg ..) (ih _)

/-- Simultaneous contraction + goal-weight bound:
`‖C.watched (S_h ∪ S') φ - C.watched S' ψ‖² + (1/2) * watchedGoalWeight (S_h ∪ S') (S_h \ S') C φ
  ≤ ‖φ - ψ‖² + 2 * watchedWeight S' S_h C ψ`. -/
theorem normSq_watched_union_sub_add_goal_le (O side : Oracle a b) (S_h S' : Set (Bits a))
    (C : Circuit a b Q) (φ ψ : Ket (Q → Bool)) :
    normSq (C.watched O side (S_h ∪ S') *ᵥ φ - C.watched O side S' *ᵥ ψ) +
      (1 / 2 : ℝ) * watchedGoalWeight O side (S_h ∪ S') (S_h \ S') C φ ≤
      normSq (φ - ψ) + 2 * watchedWeight O side S' S_h C ψ := by
  induction C generalizing φ ψ with
  | nil => simp [Circuit.watched, watchedGoalWeight, watchedWeight]
  | cons o C ih =>
    simp only [Circuit.watched, ← mulVec_mulVec, watchedGoalWeight, watchedWeight]
    have hstep : normSq (o.op O side *ᵥ (1 - proj (o.Crucial (S_h ∪ S'))) *ᵥ φ -
        o.op O side *ᵥ (1 - proj (o.Crucial S')) *ᵥ ψ) +
        (1 / 2 : ℝ) * outcomeProb φ (o.Crucial ((S_h ∪ S') ∩ (S_h \ S'))) ≤
        normSq (φ - ψ) + 2 * outcomeProb ψ (o.Crucial S_h) := by
      rw [← mulVec_sub, IsIsometry.normSq_mulVec (o.isUnitary_op O side)]
      simp only [normSq, outcomeProb, Finset.mul_sum, ← Finset.sum_add_distrib,
        one_sub_proj, Pi.sub_apply, proj_mulVec]
      refine Finset.sum_le_sum fun z _ => ?_
      have hor : o.Crucial (S_h ∪ S') z ↔ o.Crucial S_h z ∨ o.Crucial S' z := by
        cases o <;> simp [Operation.Crucial]
      have hdiff : o.Crucial ((S_h ∪ S') ∩ (S_h \ S')) z ↔ o.Crucial S_h z ∧ ¬ o.Crucial S' z := by
        cases o <;> simp only [Operation.Crucial, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] <;> tauto
      by_cases hh : o.Crucial S_h z
      · have hu : o.Crucial (S_h ∪ S') z := hor.2 (.inl hh)
        by_cases h' : o.Crucial S' z
        · have hd : ¬ o.Crucial ((S_h ∪ S') ∩ (S_h \ S')) z := by simp [hdiff, hh, h']
          simp only [hu, hh, h', hd, not_true_eq_false, ite_false, ite_true, sub_self, norm_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
          positivity
        · have hd : o.Crucial ((S_h ∪ S') ∩ (S_h \ S')) z := by simp [hdiff, hh, h']
          simp only [hu, hh, h', hd, not_true_eq_false, not_false_eq_true, ite_false, ite_true,
            zero_sub, norm_neg]
          have htri : ‖φ z‖ ≤ ‖φ z - ψ z‖ + ‖ψ z‖ := by
            have := norm_add_le (φ z - ψ z) (ψ z)
            rwa [sub_add_cancel] at this
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [sq_nonneg (‖φ z - ψ z‖ - ‖ψ z‖)]
      · have heq : o.Crucial (S_h ∪ S') z ↔ o.Crucial S' z := by simp [hor, hh]
        have hd : ¬ o.Crucial ((S_h ∪ S') ∩ (S_h \ S')) z := by simp [hdiff, hh]
        simp only [heq, hh, hd, ite_false, mul_zero, add_zero]
        by_cases h' : o.Crucial S' z <;> simp [h']
    have hih := ih (o.op O side *ᵥ (1 - proj (o.Crucial (S_h ∪ S'))) *ᵥ φ)
      (o.op O side *ᵥ (1 - proj (o.Crucial S')) *ᵥ ψ)
    linarith

/-- On identical starting states, the `S_h \ S'` goal weight under `S_h ∪ S'` is at most
`4 * watchedWeight O side S' S_h C ψ`. -/
theorem watchedGoalWeight_le_four_watchedWeight (O side : Oracle a b) (S_h S' : Set (Bits a))
    (C : Circuit a b Q) (ψ : Ket (Q → Bool)) :
    watchedGoalWeight O side (S_h ∪ S') (S_h \ S') C ψ ≤
      4 * watchedWeight O side S' S_h C ψ := by
  have h := normSq_watched_union_sub_add_goal_le O side S_h S' C ψ ψ
  simp only [sub_self, normSq_zero, zero_add] at h
  linarith [normSq_nonneg (C.watched O side (S_h ∪ S') *ᵥ ψ - C.watched O side S' *ᵥ ψ)]

/-- Adding a silent ket (whose total output probability in `Set.univ` is 0) leaves `Program.outputs` unchanged. -/
theorem outputs_add_of_outputs_univ_eq_zero (O side : Oracle a b) (S goal : Set (Bits a))
    (P : Program a b Q) (Ψ Φ : Ket (Q → Bool))
    (hΦ : P.outputs O side S Set.univ Φ = 0) :
    P.outputs O side S goal (Ψ + Φ) = P.outputs O side S goal Ψ := by
  induction P generalizing Ψ Φ with
  | nil => rfl
  | cons i P ih =>
    cases i with
    | apply o =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add, Instruction.op, mulVec_add] at hΦ ⊢
      exact ih _ _ hΦ
    | test w =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add, Instruction.op, mulVec_add] at hΦ ⊢
      exact ih _ _ hΦ
    | giveUpIf q =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add, Instruction.op, mulVec_add] at hΦ ⊢
      exact ih _ _ hΦ
    | outputIf q register =>
      simp only [Program.outputs_cons, Instruction.outputs, Instruction.op, mulVec_add] at hΦ ⊢
      have h0_out : outcomeProb Φ (fun z => z q = true ∧ z ∘ register ∈ Set.univ) = 0 :=
        le_antisymm (by linarith [Program.outputs_nonneg O side S Set.univ P (proj (· q = false) *ᵥ Φ)])
          (outcomeProb_nonneg ..)
      have h0_rest : Program.outputs O side S Set.univ P (proj (· q = false) *ᵥ Φ) = 0 := by linarith
      have hzero : ∀ z, z q = true → Φ z = 0 := by
        intro z hz
        have hterm : ‖Φ z‖ ^ 2 ≤ outcomeProb Φ (fun z' => z' q = true ∧ z' ∘ register ∈ Set.univ) := by
          unfold outcomeProb
          calc ‖Φ z‖ ^ 2
              = (if (fun z' => z' q = true ∧ z' ∘ register ∈ Set.univ) z then ‖Φ z‖ ^ 2 else 0) := by
                simp [hz]
            _ ≤ ∑ z' : Q → Bool,
                  if (fun z' => z' q = true ∧ z' ∘ register ∈ Set.univ) z' then ‖Φ z'‖ ^ 2 else 0 :=
                Finset.single_le_sum
                  (f := fun z' : Q → Bool =>
                    if (fun z' => z' q = true ∧ z' ∘ register ∈ Set.univ) z' then ‖Φ z'‖ ^ 2 else 0)
                  (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ z)
            _ = _ := Finset.sum_congr rfl fun z' _ => by
                by_cases h : z' q = true ∧ z' ∘ register ∈ Set.univ <;> simp [h]
        have hsq0 : ‖Φ z‖ ^ 2 = 0 := le_antisymm (h0_out ▸ hterm) (sq_nonneg _)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      have hout : outcomeProb (Ψ + Φ) (fun z => z q = true ∧ z ∘ register ∈ goal) =
          outcomeProb Ψ (fun z => z q = true ∧ z ∘ register ∈ goal) := by
        unfold outcomeProb
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : z q = true ∧ z ∘ register ∈ goal
        · simp [h, hzero z h.1]
        · simp [h]
      rw [hout, ih _ _ h0_rest]

theorem isUnitary_op_of_no_stop (O side : Oracle a b) (S : Set (Bits a))
    {P : Program a b Q} (ho : ∀ q r, .outputIf q r ∉ P) (hg : ∀ q, .giveUpIf q ∉ P) :
    IsUnitary (P.op O side S) := by
  induction P with
  | nil => exact isUnitary_one
  | cons i P ih =>
    rw [Program.op_cons]
    have hP : IsUnitary (Program.op O side S P) :=
      ih (fun q r h => ho q r (.tail _ h)) (fun q h => hg q (.tail _ h))
    have hi : IsUnitary (i.op O side S) := by
      cases i with
      | apply o => exact o.isUnitary_op O side
      | test w =>
        simp only [Instruction.op, onWires_xorOracle_eq]
        exact isIsometry_basisMap (answer_involutive w _).injective
      | outputIf q r => exact (ho q r (.head _)).elim
      | giveUpIf q => exact (hg q (.head _)).elim
    show (Program.op O side S P * i.op O side S)ᴴ * (Program.op O side S P * i.op O side S) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Program.op O side S P)ᴴ,
      hP, Matrix.one_mul, hi]

theorem outputs_eq_zero_of_no_outputIf (O side : Oracle a b) (S goal : Set (Bits a))
    {P : Program a b Q} (ho : ∀ q r, .outputIf q r ∉ P) (ψ : Ket (Q → Bool)) :
    P.outputs O side S goal ψ = 0 := by
  induction P generalizing ψ with
  | nil => rfl
  | cons i P ih =>
    cases i with
    | outputIf q r => exact (ho q r (.head _)).elim
    | apply o =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add]
      exact ih (fun q r h => ho q r (.tail _ h)) _
    | test w =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add]
      exact ih (fun q r h => ho q r (.tail _ h)) _
    | giveUpIf q =>
      simp only [Program.outputs_cons, Instruction.outputs, zero_add]
      exact ih (fun q r h => ho q r (.tail _ h)) _

end WatchedGoalWeight

section FinishExactOutputs
variable {a b : ℕ} {A : Attacker a b} {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
private theorem step_no_stop (x : Operation a b A.Qubit × K) :
    (∀ q r, .outputIf q r ∉ Segments.step x) ∧ (∀ q, .giveUpIf q ∉ Segments.step x) := by
  obtain ⟨o, k⟩ := x
  cases o <;> simp [Segments.step]

omit [Fintype K] [DecidableEq K] in
private theorem pass_no_stop (F : Flagged A K) :
    (∀ q r, .outputIf q r ∉ Segments.pass F) ∧ (∀ q, .giveUpIf q ∉ Segments.pass F) := by
  induction F with
  | nil => simp [Segments.pass]
  | cons x F ih =>
    rw [Segments.pass_cons]
    exact ⟨fun q r h => (List.mem_append.1 h).elim ((step_no_stop x).1 q r) (ih.1 q r),
      fun q h => (List.mem_append.1 h).elim ((step_no_stop x).2 q) (ih.2 q)⟩

private theorem normSq_passed (e : Environment A) (F : Flagged A K)
    (u : Ket (A.Qubit → Bool)) (c : Wire K → Bool) :
    normSq (Segments.passed e F u c) = normSq u := by
  rw [Segments.passed,
    IsIsometry.normSq_mulVec (isUnitary_op_of_no_stop e.O e.side e.S (pass_no_stop F).1 (pass_no_stop F).2),
    normSq_withAncilla]

private theorem finish_outputs_unflagged_univ {e : Environment A} {F : Flagged A K}
    {p : Option K} {c : Wire K → Bool} (h : Segments.Ready F p c) (v : Ket (A.Qubit → Bool)) :
    (Segments.finish F p).outputs e.O e.side e.S Set.univ (withAncilla v c) = 0 := by
  rw [(Segments.finish_unflagged (e := e) h v).outputs_eq (Set.subset_univ _),
    normSq_withAncilla, normSq_passed, sub_self]

private theorem finish_outputs_raised_true_univ {e : Environment A} {F : Flagged A K}
    {p : Option K} {c : Wire K → Bool} (h : Segments.Ready F p c) (hs : c (.seen p) = true)
    (u : Ket (A.Qubit → Bool)) :
    (Segments.finish F p).outputs e.O e.side e.S Set.univ (Segments.raised e true F u c) = 0 := by
  rw [(Segments.finish_raised (e := e) h hs u).outputs_eq (Set.subset_univ _)]
  simp only [Segments.raised, ite_true, withAncilla_zero, add_zero, normSq_passed, normSq_withAncilla, sub_self]

/-- **Exact `finish` output formula for arbitrary `goal`:**
On `raised e false F u c`, `finish F p` outputs elements of `goal` with probability
identically equal to `watchedGoalWeight e.O e.side e.S goal (F.map Prod.fst) u`. -/
theorem finish_outputs_raised {e : Environment A} {F : Flagged A K} {p : Option K} {c : Wire K → Bool}
    (h : Segments.Ready F p c) (hs : c (.seen p) = false) (u : Ket (A.Qubit → Bool))
    (goal : Set (Bits a)) :
    (Segments.finish F p).outputs e.O e.side e.S goal (Segments.raised e false F u c) =
      watchedGoalWeight e.O e.side e.S goal (F.map Prod.fst) u := by
  induction F generalizing p c u with
  | nil => simp [Segments.finish, watchedGoalWeight]
  | cons x F ih =>
    obtain ⟨o, k⟩ := x
    obtain ⟨down, low, high⟩ := h.branches
    rw [Segments.raised_cons down]
    cases o with
    | query w =>
      simp only [Segments.finish, List.map_cons, watchedGoalWeight]
      set A₁ := Segments.raised e false F (Segments.quiet e (.query w) u) c
      set A₂ := Segments.raised e true F (Segments.loud e (.query w) u) (update c (.flag k) true)
      have hs₁ : Segments.Sends e (Segments.marking p k (Segments.finish F (some k))) A₁
          (withAncilla 0 c) :=
        Segments.marking_sends low (Segments.definite_raised low.fresh false _) (Segments.definite_withAncilla ..)
          fun c' h' he => (Segments.finish_raised h' (by simp [he, hs, down]) _).congr rfl (by simp)
      have hs₂ : Segments.Sends e (Segments.marking p k (Segments.finish F (some k))) A₂
          (withAncilla (Segments.loud e (.query w) u) (update c (.flag k) true)) :=
        Segments.marking_sends high (Segments.definite_raised low.fresh true _) (Segments.definite_withAncilla ..)
          fun c' h' he => (Segments.finish_raised (seen := true) h' (by simp [he]) _).congr rfl (by simp)
      have hA₂_univ : (Segments.marking p k (Segments.finish F (some k))).outputs e.O e.side e.S Set.univ A₂ = 0 := by
        rw [hs₂.outputs_eq (Set.subset_univ _)]
        simp only [A₂, Segments.raised, ite_true, withAncilla_zero, add_zero,
          normSq_passed, normSq_withAncilla, sub_self]
      have hmark_out : (Segments.marking p k (Segments.finish F (some k))).outputs e.O e.side e.S goal (A₁ + A₂) =
          watchedGoalWeight e.O e.side e.S goal (F.map Prod.fst) (Segments.quiet e (.query w) u) := by
        rw [outputs_add_of_outputs_univ_eq_zero _ _ _ _ _ A₁ A₂ hA₂_univ]
        unfold Segments.marking
        rw [Program.outputs_append, Program.outputs_append]
        have hno_out : ∀ q r, .outputIf q r ∉
            ([Segments.logic (.seen (some k)) p k or] : Program a b (A.Qubit ⊕ Wire K)) :=
          fun q r h => by simp [Segments.logic] at h
        rw [outputs_eq_zero_of_no_outputIf e.O e.side e.S goal hno_out, zero_add,
          outputs_eq_zero_of_no_outputIf e.O e.side e.S goal hno_out, add_zero]
        have hne : Wire.seen (some k) ≠ .seen p := by simpa using low.ne.symm
        have hop1 : Program.op e.O e.side e.S
            ([Segments.logic (.seen (some k)) p k or] : Program a b (A.Qubit ⊕ Wire K)) *ᵥ A₁ =
            Segments.raised e false F (Segments.quiet e (.query w) u)
              (update c (.seen (some k)) false) := by
          rw [Program.op_cons, Program.op_nil, one_mul]
          have hg := (Segments.definite_raised (e := e) low.fresh false (Segments.quiet e (.query w) u)).gate
            (.seen (some k)) p or c (by simp) hne
          simpa [A₁, low.unseen, hs, down] using hg
        rw [hop1]
        exact ih (low.next false) (by simp) _
      have hmark_op : (Segments.marking p k (Segments.finish F (some k))).op e.O e.side e.S *ᵥ (A₁ + A₂) =
          withAncilla (Segments.loud e (.query w) u) (update c (.flag k) true) := by
        rw [mulVec_add, hs₁.op_eq, hs₂.op_eq, withAncilla_zero, zero_add]
      have hrep_out : (Segments.report w p k).outputs e.O e.side e.S goal
          (withAncilla (Segments.loud e (.query w) u) (update c (.flag k) true)) =
          outcomeProb u ((Operation.query w).Crucial (e.S ∩ goal)) := by
        unfold Segments.report
        rw [Program.outputs_append]
        have hno_stop : ∀ q r, .outputIf q r ∉
            ([Segments.logic .stop p k fun seen flag => flag && !seen] :
              Program a b (A.Qubit ⊕ Wire K)) :=
          fun q r h => by simp [Segments.logic] at h
        rw [outputs_eq_zero_of_no_outputIf e.O e.side e.S goal hno_stop, zero_add]
        have hop : Program.op e.O e.side e.S
            ([Segments.logic .stop p k fun seen flag => flag && !seen] :
              Program a b (A.Qubit ⊕ Wire K)) *ᵥ
            withAncilla (Segments.loud e (.query w) u) (update c (.flag k) true) =
            withAncilla (Segments.loud e (.query w) u) (update (update c (.flag k) true) .stop true) := by
          rw [Program.op_cons, Program.op_nil, one_mul]
          have hg := (Segments.definite_withAncilla e k (Segments.loud e (.query w) u)).gate
            .stop p (fun seen flag => flag && !seen) (update c (.flag k) true) (by simp) (by simp)
          simpa [h.stop, hs] using hg
        rw [hop, Program.outputs_cons, Program.outputs_nil, add_zero, Instruction.outputs,
          outcomeProb_withAncilla]
        have hpred : (fun z : A.Qubit → Bool =>
            Sum.elim z (update (update c (.flag k) true) .stop true) (.inr .stop) = true ∧
            Sum.elim z (update (update c (.flag k) true) .stop true) ∘ inputRegister w ∈ goal) =
            ((Operation.query w).Crucial goal) := by
          funext z
          have hcomp : Sum.elim z (update (update c (.flag k) true) .stop true) ∘ inputRegister w = input w z := by
            funext i; rfl
          simp only [Sum.elim_inr, update_self, true_and, hcomp, Operation.Crucial]
        rw [hpred, Segments.loud, outcomeProb_eq_normSq, mulVec_mulVec,
          ← Operation.op_mul_proj e.O e.side goal (.query w), ← mulVec_mulVec,
          IsIsometry.normSq_mulVec ((Operation.query w).isUnitary_op e.O e.side),
          mulVec_mulVec, proj_mul_proj, ← outcomeProb_eq_normSq]
        refine outcomeProb_congr u fun z _ => ?_
        simp [Operation.Crucial, and_comm]
      have hrep_op : (Segments.report w p k).op e.O e.side e.S *ᵥ
          withAncilla (Segments.loud e (.query w) u) (update c (.flag k) true) = 0 := by
        have hfirst : (update c (.flag k) true (.flag k) && !update c (.flag k) true (.seen p)) = true := by
          simp [hs]
        exact (Segments.report_stops (e := e) w u high.stop hfirst).op_eq
      have hstep_out : (Segments.step (.query w, k)).outputs e.O e.side e.S goal 0 = 0 :=
        outputs_eq_zero_of_no_outputIf _ _ _ _ (step_no_stop _).1 _
      rw [Program.outputs_append, Program.outputs_append, hmark_out, hmark_op, hrep_out,
        Program.op_append, ← mulVec_mulVec, hmark_op, hrep_op, hstep_out, add_zero, add_comm]
      rfl
    | gate g =>
      simp only [Segments.finish, List.map_cons, watchedGoalWeight, Operation.Crucial, outcomeProb_false,
        zero_add, Program.outputs_append, outputs_eq_zero_of_no_outputIf _ _ _ _ (step_no_stop _).1,
        add_zero]
      have hloud : Segments.loud e (.gate g) u = 0 := by simp [Segments.loud, Operation.Crucial, proj]
      rw [hloud, Segments.raised_zero, add_zero]
      exact ih low.toReady hs _
    | access m =>
      simp only [Segments.finish, List.map_cons, watchedGoalWeight, Operation.Crucial, outcomeProb_false,
        zero_add, Program.outputs_append, outputs_eq_zero_of_no_outputIf _ _ _ _ (step_no_stop _).1,
        add_zero]
      have hloud : Segments.loud e (.access m) u = 0 := by simp [Segments.loud, Operation.Crucial, proj]
      rw [hloud, Segments.raised_zero, add_zero]
      exact ih low.toReady hs _
    | sideQuery w =>
      simp only [Segments.finish, List.map_cons, watchedGoalWeight, Operation.Crucial, outcomeProb_false,
        zero_add, Program.outputs_append, outputs_eq_zero_of_no_outputIf _ _ _ _ (step_no_stop _).1,
        add_zero]
      have hloud : Segments.loud e (.sideQuery w) u = 0 := by simp [Segments.loud, Operation.Crucial, proj]
      rw [hloud, Segments.raised_zero, add_zero]
      exact ih low.toReady hs _

theorem finish_outputs_raised_add_unflagged {e : Environment A} {F : Flagged A K}
    (nodup : (F.map Prod.snd).Nodup) (u now : Ket (A.Qubit → Bool)) (goal : Set (Bits a)) :
    (Segments.finish F none).outputs e.O e.side e.S goal
        (Segments.raised e false F u (fun _ => false) + withAncilla now fun _ => false) =
      watchedGoalWeight e.O e.side e.S goal (F.map Prod.fst) u := by
  have hready : Segments.Ready F none fun _ => false := ⟨nodup, by simp, rfl⟩
  rw [outputs_add_of_outputs_univ_eq_zero _ _ _ _ _ _ _ (finish_outputs_unflagged_univ hready now)]
  exact finish_outputs_raised hready rfl u goal

end FinishExactOutputs

section ChebyshevRecurrence
variable {ι : Type} [Fintype ι]

/-- Chebyshev polynomial of the second kind evaluated at `cos θ`, defined without division by `sin θ`. -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, θ => Real.cos (k * θ) + Real.cos θ * chebU k θ

theorem sin_mul_chebU (k : ℕ) (θ : ℝ) : Real.sin θ * chebU k θ = Real.sin (k * θ) := by
  induction k with
  | zero => simp [chebU]
  | succ k ih =>
    rw [chebU, mul_add, mul_left_comm, ih, Nat.cast_succ, add_one_mul, Real.sin_add]
    ring

theorem cos_mul_chebU_sub (k : ℕ) (θ : ℝ) :
    Real.cos θ * chebU (k + 1) θ - chebU k θ = Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  cases k with
  | zero => simp [chebU]
  | succ k =>
    have hdef : chebU (k + 2) θ = Real.cos (((k + 1 : ℕ) : ℝ) * θ) + Real.cos θ * chebU (k + 1) θ := rfl
    have hcos : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ - Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      have harg : (((k + 2 : ℕ) : ℝ) * θ) = (((k + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
      rw [harg, Real.cos_add]
    rw [hdef, mul_add, ← mul_assoc, ← sq, Real.cos_sq', sub_mul, one_mul,
      sq, mul_assoc, sin_mul_chebU, hcos]
    ring

theorem abs_chebU_le (k : ℕ) (θ : ℝ) : |chebU k θ| ≤ k := by
  induction k with
  | zero => simp [chebU]
  | succ k ih =>
    rw [chebU, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hc1 : |Real.cos ((k : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one _
    have hmul : |Real.cos θ| * |chebU k θ| ≤ 1 * k :=
      mul_le_mul hc2 ih (abs_nonneg _) zero_le_one
    linarith

/-- Pure Chebyshev state recurrence matching `OneWayToHiding.Segments.amplify_sends`. -/
def chebState (Y : Op ι) : ℕ → Ket ι → Ket ι → Ket ι × Ket ι
  | 0, u, now => (u, now)
  | j + 1, u, now => chebState Yᴴ j (now + Y *ᵥ u) (Yᴴ *ᵥ (now + Y *ᵥ u) - u)

variable [DecidableEq ι]

theorem chebState_scaled {Y V U : Op ι} {θ : ι → ℝ} (h : Segments.HasAngles Y V U θ)
    (ω : Ket ι) (k j : ℕ) :
    chebState Y j (Segments.scaled V ω fun m => chebU k (θ m))
        (Segments.scaled U ω fun m => Real.cos (k * θ m)) =
      (Segments.scaled (if Even j then V else U) ω fun m => chebU (k + j) (θ m),
       Segments.scaled (if Even j then U else V) ω fun m => Real.cos ((k + j) * θ m)) := by
  induction j generalizing Y V U k with
  | zero => simp [chebState]
  | succ j ih =>
    have hu' : Segments.scaled U ω (fun m => Real.cos (k * θ m)) +
        Y *ᵥ Segments.scaled V ω (fun m => chebU k (θ m)) =
        Segments.scaled U ω (fun m => chebU (k + 1) (θ m)) := by
      rw [h.mulVec_scaled, Segments.scaled_add]
      rfl
    have hnow' : Yᴴ *ᵥ Segments.scaled U ω (fun m => chebU (k + 1) (θ m)) -
        Segments.scaled V ω (fun m => chebU k (θ m)) =
        Segments.scaled V ω (fun m => Real.cos (((k + 1 : ℕ) : ℝ) * θ m)) := by
      rw [h.adjoint.mulVec_scaled, Segments.scaled_sub]
      congr 1; funext m
      exact cos_mul_chebU_sub k (θ m)
    rw [chebState, hu', hnow']
    have hnext := ih h.adjoint (k + 1)
    rw [hnext]
    have heven : Even (j + 1) ↔ ¬ Even j := by simp [Nat.even_add_one]
    have hadd : k + 1 + j = k + (j + 1) := by omega
    by_cases hj : Even j <;> simp [hj, heven, hadd] <;>
      · congr 1; funext m; congr 1; ring

theorem normSq_chebState_fst_le {Y : Op ι} (hY : ∀ ψ, normSq (Y *ᵥ ψ) ≤ normSq ψ)
    (j : ℕ) (Φ : Ket ι) :
    normSq (chebState Y j 0 Φ).1 ≤ (j : ℝ) ^ 2 * normSq Φ := by
  obtain ⟨V, U, θ, h⟩ := Segments.exists_angles hY
  obtain ⟨ω, rfl⟩ := Segments.exists_scaled h.target Φ
  have h0u : (0 : Ket ι) = Segments.scaled V ω (fun m => chebU 0 (θ m)) := by
    simp only [chebU, Segments.scaled, Complex.ofReal_zero, zero_mul]
    exact (mulVec_zero V).symm
  have h0n : Segments.scaled U ω (fun _ => 1) = Segments.scaled U ω (fun m => Real.cos ((0 : ℕ) * θ m)) := by
    simp
  rw [h0u, h0n, chebState_scaled h ω 0 j]
  simp only [Nat.zero_add]
  have hU_even : IsUnitary (if Even j then V else U) := by
    split_ifs
    · exact h.source
    · exact h.target
  rw [Segments.normSq_scaled hU_even, Segments.normSq_scaled h.target, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_pow, one_mul]
  have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_chebU_le j (θ m)) 2
  rw [sq_abs] at habs
  exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)

end ChebyshevRecurrence

section AmplifyBodyImpulse
variable {a b : ℕ} {A : Attacker a b} {K : Type} [Fintype K] [DecidableEq K]

/-- The `j` unitary reflection-and-pass iterations of `OneWayToHiding.Segments.amplify`, before `finish`. -/
def amplifyBody : ℕ → Flagged A K → Program a b (A.Qubit ⊕ Wire K)
  | 0, _ => []
  | j + 1, F => Segments.reflect F none ++ Segments.pass F.inv ++ amplifyBody j F.inv

/-- The flagged segment passed to `finish` after `j` iterations of `amplifyBody`. -/
def amplifyEnd : ℕ → Flagged A K → Flagged A K
  | 0, F => F
  | j + 1, F => amplifyEnd j F.inv

theorem amplify_eq_body_append_finish (j : ℕ) (F : Flagged A K) :
    Segments.amplify j F = amplifyBody j F ++ Segments.finish (amplifyEnd j F) none := by
  induction j generalizing F with
  | zero => simp [Segments.amplify, amplifyBody, amplifyEnd]
  | succ j ih =>
    simp only [Segments.amplify, amplifyBody, amplifyEnd, ih, List.append_assoc]

omit [Fintype K] [DecidableEq K] in
theorem amplifyEnd_nodup (j : ℕ) {F : Flagged A K} (h : (F.map Prod.snd).Nodup) :
    ((amplifyEnd j F).map Prod.snd).Nodup := by
  induction j generalizing F with
  | zero => exact h
  | succ j ih =>
    exact ih (by rwa [Flagged.map_snd_inv, List.nodup_reverse])

omit [Fintype K] [DecidableEq K] in
theorem amplifyEnd_queries (j : ℕ) (F : Flagged A K) :
    OneWayToHiding.Circuit.queries ((amplifyEnd j F).map Prod.fst) =
      OneWayToHiding.Circuit.queries (F.map Prod.fst) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    rw [amplifyEnd, ih, Flagged.map_fst_inv, OneWayToHiding.Circuit.queries_inv]

private theorem marking_no_stop (p : Option K) (k : K) {P : Program a b (A.Qubit ⊕ Wire K)}
    (ho : ∀ q r, .outputIf q r ∉ P) (hg : ∀ q, .giveUpIf q ∉ P) :
    (∀ q r, .outputIf q r ∉ Segments.marking p k P) ∧ (∀ q, .giveUpIf q ∉ Segments.marking p k P) := by
  unfold Segments.marking
  refine ⟨fun q r h => ?_, fun q h => ?_⟩
  · simp [ho q r] at h
  · simp [hg q] at h

private theorem reflect_no_stop (F : Flagged A K) (p : Option K) :
    (∀ q r, .outputIf q r ∉ Segments.reflect F p) ∧ (∀ q, .giveUpIf q ∉ Segments.reflect F p) := by
  induction F generalizing p with
  | nil => simp [Segments.reflect]
  | cons x F ih =>
    obtain ⟨o, k⟩ := x
    cases o with
    | query w =>
      exact marking_no_stop p k (ih (some k)).1 (ih (some k)).2
    | _ => exact ih p

theorem amplifyBody_no_stop (j : ℕ) (F : Flagged A K) :
    (∀ q r, .outputIf q r ∉ amplifyBody j F) ∧ (∀ q, .giveUpIf q ∉ amplifyBody j F) := by
  induction j generalizing F with
  | zero => simp [amplifyBody]
  | succ j ih =>
    simp only [amplifyBody]
    have h1 := reflect_no_stop F none
    have h2 := pass_no_stop F.inv
    have h3 := ih F.inv
    refine ⟨fun q r h => ?_, fun q h => ?_⟩
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact h1.1 q r h
      · exact h2.1 q r h
      · exact h3.1 q r h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact h1.2 q h
      · exact h2.2 q h
      · exact h3.2 q h

/-- Sum of impulse norms injected across `j` unitary steps of `amplifyBody`. -/
def chebErr (O side : Oracle a b) (S' S_h : Set (Bits a)) :
    ℕ → Flagged A K → Ket (A.Qubit → Bool) → Ket (A.Qubit → Bool) → ℝ
  | 0, _, _, _ => 0
  | j + 1, F, u, now =>
    let Y₀ := Circuit.watched O side S' (F.map Prod.fst)
    let u' := now + Y₀ *ᵥ u
    let now' := Y₀ᴴ *ᵥ u' - u
    √(watchedWeight O side S' S_h (F.map Prod.fst) u) +
      √(watchedWeight O side S' S_h (F.inv.map Prod.fst) u') +
      chebErr O side S' S_h j F.inv u' now'

/-- Sum of squared impulse weights corresponding to `chebErr`. -/
def chebErrSum (O side : Oracle a b) (S' S_h : Set (Bits a)) :
    ℕ → Flagged A K → Ket (A.Qubit → Bool) → Ket (A.Qubit → Bool) → ℝ
  | 0, _, _, _ => 0
  | j + 1, F, u, now =>
    let Y₀ := Circuit.watched O side S' (F.map Prod.fst)
    let u' := now + Y₀ *ᵥ u
    let now' := Y₀ᴴ *ᵥ u' - u
    watchedWeight O side S' S_h (F.map Prod.fst) u +
      watchedWeight O side S' S_h (F.inv.map Prod.fst) u' +
      chebErrSum O side S' S_h j F.inv u' now'

omit [Fintype K] [DecidableEq K] in
theorem chebErrSum_nonneg (O side : Oracle a b) (S' S_h : Set (Bits a))
    (j : ℕ) (F : Flagged A K) (u now : Ket (A.Qubit → Bool)) :
    0 ≤ chebErrSum O side S' S_h j F u now := by
  induction j generalizing F u now with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [chebErrSum]
    exact add_nonneg (add_nonneg (watchedWeight_nonneg ..) (watchedWeight_nonneg ..)) (ih ..)

omit [Fintype K] [DecidableEq K] in
theorem chebErr_le_sqrt (O side : Oracle a b) (S' S_h : Set (Bits a))
    (j : ℕ) (F : Flagged A K) (u now : Ket (A.Qubit → Bool)) :
    chebErr O side S' S_h j F u now ≤ √((2 * j : ℝ) * chebErrSum O side S' S_h j F u now) := by
  induction j generalizing F u now with
  | zero => simp [chebErr, chebErrSum]
  | succ j ih =>
    dsimp only [chebErr, chebErrSum]
    set a₁ := watchedWeight O side S' S_h (F.map Prod.fst) u
    set a₂ := watchedWeight O side S' S_h (F.inv.map Prod.fst) (now + Circuit.watched O side S' (F.map Prod.fst) *ᵥ u)
    set rest := chebErrSum O side S' S_h j F.inv _ _
    have ha₁ : 0 ≤ a₁ := watchedWeight_nonneg ..
    have ha₂ : 0 ≤ a₂ := watchedWeight_nonneg ..
    have hr : 0 ≤ rest := chebErrSum_nonneg ..
    have hpair := sqrt_mul_add_sqrt_mul_le (a := 1) (b := 1) zero_le_one zero_le_one ha₁ ha₂
    simp only [one_mul, one_add_one_eq_two] at hpair
    have hcs := sqrt_mul_add_sqrt_mul_le (a := 2) (b := (2 * j : ℝ)) zero_le_two (by positivity)
      (add_nonneg ha₁ ha₂) hr
    have hcoeff : (2 : ℝ) + 2 * (j : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcoeff] at hcs
    linarith [ih F.inv (now + Circuit.watched O side S' (F.map Prod.fst) *ᵥ u)
      ((Circuit.watched O side S' (F.map Prod.fst))ᴴ *ᵥ (now + Circuit.watched O side S' (F.map Prod.fst) *ᵥ u) - u)]

/-- **Master Chebyshev-impulse bound:**
Comparing `amplifyBody j F` run under `S_h ∪ S'` against the reference state `raised e₁ u_end + withAncilla now_end`
whose coordinates `(u_end, now_end) = chebState Y₀ j u now` depend ONLY on `S'`, the `ℓ₂` error is bounded
by `chebErr` (strictly linear in `Q_seg` per step, with ZERO `Q²` and ZERO query-depth factor!). -/
theorem amplifyBody_diff_le (O side : Oracle a b) (S_h S' : Set (Bits a))
    (start : Ket (A.Qubit → Bool)) (hstart : IsState start)
    (j : ℕ) (F : Flagged A K) (nodup : (F.map Prod.snd).Nodup)
    (u now : Ket (A.Qubit → Bool)) :
    let e₁ : Environment A := ⟨start, hstart, O, side, S_h ∪ S'⟩
    let Y₀ := Circuit.watched O side S' (F.map Prod.fst)
    let st := chebState Y₀ j u now
    ‖(amplifyBody j F).op O side (S_h ∪ S') *ᵥ
        (Segments.raised e₁ false F u (fun _ => false) + withAncilla now fun _ => false) -
      (Segments.raised e₁ false (amplifyEnd j F) st.1 (fun _ => false) +
        withAncilla st.2 fun _ => false)‖₂ ≤
      chebErr O side S' S_h j F u now := by
  induction j generalizing F u now with
  | zero =>
    simp [amplifyBody, amplifyEnd, chebState, chebErr]
  | succ j ih =>
    intro e₁ Y₀ st
    set Y₁ := Circuit.watched O side (S_h ∪ S') (F.map Prod.fst)
    have hready : Segments.Ready F none fun _ => false := ⟨nodup, by simp, rfl⟩
    have hnodup_inv : (F.inv.map Prod.snd).Nodup := by
      rwa [Flagged.map_snd_inv, List.nodup_reverse]
    have hadj₁ : Circuit.watched O side (S_h ∪ S') (F.inv.map Prod.fst) = Y₁ᴴ := by
      rw [Flagged.map_fst_inv, OneWayToHiding.Circuit.watched_inv]
    have hadj₀ : Circuit.watched O side S' (F.inv.map Prod.fst) = Y₀ᴴ := by
      rw [Flagged.map_fst_inv, OneWayToHiding.Circuit.watched_inv]
    -- Exact 1-step evolution of `reflect F none ++ pass F.inv` under `e₁`.
    have hstep_sends : Segments.Sends e₁ (Segments.reflect F none ++ Segments.pass F.inv)
        (Segments.raised e₁ false F u (fun _ => false) + withAncilla now fun _ => false)
        (Segments.raised e₁ false F.inv (now + Y₁ *ᵥ u) (fun _ => false) +
          withAncilla (Y₁ᴴ *ᵥ (now + Y₁ *ᵥ u) - u) fun _ => false) := by
      refine ((Segments.reflect_raised hready rfl u).add
        (Segments.reflect_unflagged hready rfl now)).append
        (((Segments.pass_inv_sends e₁ F (-u) fun _ => false).add
          (Segments.pass_sends e₁ F.inv (now + Y₁ *ᵥ u) fun _ => false)).congr ?_ ?_)
      · simp only [Segments.raised, Bool.false_eq_true, ite_false, mulVec_neg, neg_neg,
          add_assoc, ← withAncilla_add, add_comm now, Y₁, e₁]
      · simp only [Segments.raised, Bool.false_eq_true, ite_false, hadj₁, add_assoc,
          ← withAncilla_add, sub_eq_add_neg, neg_add_cancel_left, e₁]
        exact add_comm ..
    set u₁' := now + Y₁ *ᵥ u
    set now₁' := Y₁ᴴ *ᵥ u₁' - u
    set u₀' := now + Y₀ *ᵥ u
    set now₀' := Y₀ᴴ *ᵥ u₀' - u
    set Ψ₁' := Segments.raised e₁ false F.inv u₁' (fun _ => false) + withAncilla now₁' fun _ => false
    set Ψ₀' := Segments.raised e₁ false F.inv u₀' (fun _ => false) + withAncilla now₀' fun _ => false
    set target := Segments.raised e₁ false (amplifyEnd j F.inv) st.1 (fun _ => false) +
      withAncilla st.2 fun _ => false
    have hbody_step : (amplifyBody (j + 1) F).op O side (S_h ∪ S') *ᵥ
        (Segments.raised e₁ false F u (fun _ => false) + withAncilla now fun _ => false) =
        (amplifyBody j F.inv).op O side (S_h ∪ S') *ᵥ Ψ₁' := by
      simp only [amplifyBody, Program.op_append, ← mulVec_mulVec]
      have h1 := hstep_sends.op_eq
      simp only [Program.op_append, ← mulVec_mulVec, e₁] at h1
      rw [h1]
    rw [show amplifyEnd (j + 1) F = amplifyEnd j F.inv from rfl, hbody_step]
    have hU : IsUnitary ((amplifyBody j F.inv).op O side (S_h ∪ S')) :=
      isUnitary_op_of_no_stop O side (S_h ∪ S') (amplifyBody_no_stop j F.inv).1 (amplifyBody_no_stop j F.inv).2
    have htri := norm₂_triangle
      ((amplifyBody j F.inv).op O side (S_h ∪ S') *ᵥ Ψ₁')
      ((amplifyBody j F.inv).op O side (S_h ∪ S') *ᵥ Ψ₀')
      target
    rw [← mulVec_sub, hU.norm₂_mulVec] at htri
    -- Key impulse identity: `Ψ₁' - Ψ₀' = passed e₁ F.inv (u₁' - u₀') 0 + withAncilla ((Y₁ᴴ - Y₀ᴴ) *ᵥ u₀') 0`.
    set a_vec := Y₁ *ᵥ u - Y₀ *ᵥ u
    set b_vec := Y₁ᴴ *ᵥ u₀' - Y₀ᴴ *ᵥ u₀'
    have hu_diff : u₁' - u₀' = a_vec := by simp [u₁', u₀', a_vec]
    have hnow_diff : now₁' - now₀' = Y₁ᴴ *ᵥ a_vec + b_vec := by
      simp only [now₁', now₀', a_vec, b_vec, ← hu_diff, mulVec_sub]
      abel
    have hdiff_eq : Ψ₁' - Ψ₀' =
        Segments.passed e₁ F.inv a_vec (fun _ => false) + withAncilla b_vec (fun _ => false) := by
      have hpass_sub : Segments.passed e₁ F.inv u₁' (fun _ => false) -
          Segments.passed e₁ F.inv u₀' (fun _ => false) =
          Segments.passed e₁ F.inv a_vec (fun _ => false) := by
        simp only [Segments.passed, ← mulVec_sub, ← withAncilla_sub, hu_diff]
      have h1 : Ψ₁' - Ψ₀' =
          (Segments.passed e₁ F.inv u₁' (fun _ => false) - Segments.passed e₁ F.inv u₀' (fun _ => false)) +
            withAncilla (-(Y₁ᴴ *ᵥ u₁') + Y₁ᴴ *ᵥ u₀' + (now₁' - now₀')) (fun _ => false) := by
        refine ext_elim fun z c => ?_
        simp only [Ψ₁', Ψ₀', Segments.raised, Bool.false_eq_true, ite_false, hadj₁, e₁,
          Pi.add_apply, Pi.sub_apply, Pi.neg_apply, withAncilla_elim]
        split_ifs <;> ring
      rw [h1, hpass_sub]
      congr 2
      rw [hnow_diff, ← hu_diff, mulVec_sub]
      abel
    have himpulse : ‖Ψ₁' - Ψ₀'‖₂ ≤
        √(watchedWeight O side S' S_h (F.map Prod.fst) u) +
        √(watchedWeight O side S' S_h (F.inv.map Prod.fst) u₀') := by
      rw [hdiff_eq]
      refine (norm₂_add_le _ _).trans ?_
      rw [norm₂_eq_sqrt, norm₂_eq_sqrt, normSq_passed, normSq_withAncilla]
      refine add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
      · have h := normSq_watched_union_sub_le O side S_h S' (F.map Prod.fst) u u
        simpa [sub_self, normSq_zero, a_vec, Y₁, Y₀] using h
      · have h := normSq_watched_union_sub_le O side S_h S' (F.inv.map Prod.fst) u₀' u₀'
        simpa [sub_self, normSq_zero, b_vec, hadj₁, hadj₀] using h
    have hih := ih F.inv hnodup_inv u₀' now₀'
    dsimp only at hih
    have hst_eq : chebState (Circuit.watched O side S' (F.inv.map Prod.fst)) j u₀' now₀' = st := by
      simp only [st, chebState, hadj₀, Y₀, u₀', now₀']
    rw [hst_eq] at hih
    dsimp only [chebErr]
    linarith

/-- Sum of squared norms `k^2 + (k + 1)^2` over `j` steps starting at index `k`. -/
def chebSumSq : ℕ → ℕ → ℝ
  | _, 0 => 0
  | k, j + 1 => (k : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2 + chebSumSq (k + 1) j

theorem chebSumSq_step (k j : ℕ) :
    chebSumSq k (j + 1) = chebSumSq k j + ((k + j : ℕ) : ℝ) ^ 2 + ((k + j + 1 : ℕ) : ℝ) ^ 2 := by
  induction j generalizing k with
  | zero => simp [chebSumSq]
  | succ j ih =>
    rw [chebSumSq, ih (k + 1), chebSumSq]
    have h1 : k + 1 + j = k + (j + 1) := by omega
    rw [h1]; ring

theorem three_mul_chebSumSq_zero (j : ℕ) :
    3 * chebSumSq 0 j = 2 * (j : ℝ) ^ 3 + j := by
  induction j with
  | zero => simp [chebSumSq]
  | succ j ih =>
    rw [chebSumSq_step, Nat.zero_add, mul_add, mul_add, ih]
    push_cast; ring

omit [Fintype K] [DecidableEq K] in
theorem ex_chebErrSum_scaled_le {Ω : Type} (ν : Law Ω) (O side : Oracle a b) (S' : Set (Bits a))
    (S_h : Ω → Set (Bits a)) {p_unpred : ℝ} (hp : 0 ≤ p_unpred)
    (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_h ω) ≤ p_unpred)
    {V U : Op (A.Qubit → Bool)} {θ : (A.Qubit → Bool) → ℝ} (ω_vec : Ket (A.Qubit → Bool))
    (k j : ℕ) (F : Flagged A K)
    (hang : Segments.HasAngles (Circuit.watched O side S' (F.map Prod.fst)) V U θ) :
    ν.ex (fun ω => chebErrSum O side S' (S_h ω) j F
        (Segments.scaled V ω_vec fun m => chebU k (θ m))
        (Segments.scaled U ω_vec fun m => Real.cos (k * θ m))) ≤
      chebSumSq k j * (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred *
        normSq (Segments.scaled U ω_vec fun _ => 1) := by
  induction j generalizing F V U k with
  | zero => simp [chebErrSum, chebSumSq]
  | succ j ih =>
    set Y₀ := Circuit.watched O side S' (F.map Prod.fst)
    set u := Segments.scaled V ω_vec fun m => chebU k (θ m)
    set now := Segments.scaled U ω_vec fun m => Real.cos (k * θ m)
    have hu' : now + Y₀ *ᵥ u = Segments.scaled U ω_vec fun m => chebU (k + 1) (θ m) := by
      rw [hang.mulVec_scaled, Segments.scaled_add]; rfl
    have hnow' : Y₀ᴴ *ᵥ (now + Y₀ *ᵥ u) - u =
        Segments.scaled V ω_vec fun m => Real.cos (((k + 1 : ℕ) : ℝ) * θ m) := by
      rw [hu', hang.adjoint.mulVec_scaled, Segments.scaled_sub]
      congr 1; funext m; exact cos_mul_chebU_sub k (θ m)
    have hadj : Circuit.watched O side S' (F.inv.map Prod.fst) = Y₀ᴴ := by
      rw [Flagged.map_fst_inv, OneWayToHiding.Circuit.watched_inv]
    have hnorm_u : normSq u ≤ (k : ℝ) ^ 2 * normSq (Segments.scaled U ω_vec fun _ => 1) := by
      rw [Segments.normSq_scaled hang.source, Segments.normSq_scaled hang.target, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      simp only [one_pow, one_mul]
      have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_chebU_le k (θ m)) 2
      rw [sq_abs] at habs
      exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    have hnorm_u' : normSq (now + Y₀ *ᵥ u) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * normSq (Segments.scaled U ω_vec fun _ => 1) := by
      rw [hu', Segments.normSq_scaled hang.target, Segments.normSq_scaled hang.target, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      simp only [one_pow, one_mul]
      have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_chebU_le (k + 1) (θ m)) 2
      rw [sq_abs] at habs
      exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    have hnorm_swap : normSq (Segments.scaled V ω_vec fun _ => 1) =
        normSq (Segments.scaled U ω_vec fun _ => 1) := by
      rw [Segments.normSq_scaled hang.source, Segments.normSq_scaled hang.target]
    have hq_inv : OneWayToHiding.Circuit.queries (F.inv.map Prod.fst) =
        OneWayToHiding.Circuit.queries (F.map Prod.fst) := by
      rw [Flagged.map_fst_inv, OneWayToHiding.Circuit.queries_inv]
    have h1 := (ex_watchedWeight_le ν O side S' S_h hp hunpred (F.map Prod.fst) u).trans
      (mul_le_mul_of_nonneg_left hnorm_u (by positivity))
    have h2 := (ex_watchedWeight_le ν O side S' S_h hp hunpred (F.inv.map Prod.fst) (now + Y₀ *ᵥ u)).trans
      (mul_le_mul_of_nonneg_left hnorm_u' (by positivity))
    rw [hq_inv] at h2
    have h3 := ih (k + 1) F.inv (hadj ▸ hang.adjoint)
    rw [hq_inv, hnorm_swap] at h3
    simp only [chebErrSum, chebSumSq, Law.ex_add]
    rw [← hu', ← hnow'] at h3
    linarith

omit [Fintype K] [DecidableEq K] in
theorem ex_chebErrSum_zero_le {Ω : Type} (ν : Law Ω) (O side : Oracle a b) (S' : Set (Bits a))
    (S_h : Ω → Set (Bits a)) {p_unpred : ℝ} (hp : 0 ≤ p_unpred)
    (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_h ω) ≤ p_unpred)
    (j : ℕ) (F : Flagged A K) (Φ : Ket (A.Qubit → Bool)) (hΦ : normSq Φ ≤ 1) :
    ν.ex (fun ω => chebErrSum O side S' (S_h ω) j F 0 Φ) ≤
      ((2 * (j : ℝ) ^ 3 + j) / 3) * (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred := by
  have hcontr : ∀ ψ, normSq (Circuit.watched O side S' (F.map Prod.fst) *ᵥ ψ) ≤ normSq ψ := fun ψ =>
    sub_nonneg.1 (OneWayToHiding.Circuit.caught_nonneg O side S' (F.map Prod.fst) ψ)
  obtain ⟨V, U, θ, hang⟩ := Segments.exists_angles hcontr
  obtain ⟨ω_vec, rfl⟩ := Segments.exists_scaled hang.target Φ
  have h0u : (0 : Ket (A.Qubit → Bool)) = Segments.scaled V ω_vec (fun m => chebU 0 (θ m)) := by
    simp only [chebU, Segments.scaled, Complex.ofReal_zero, zero_mul]
    exact (mulVec_zero V).symm
  have h0n : Segments.scaled U ω_vec (fun _ => 1) =
      Segments.scaled U ω_vec (fun m => Real.cos ((0 : ℕ) * θ m)) := by simp
  have hmain := ex_chebErrSum_scaled_le ν O side S' S_h hp hunpred ω_vec 0 j F hang
  rw [← h0u, ← h0n] at hmain
  have hsum : chebSumSq 0 j = (2 * (j : ℝ) ^ 3 + j) / 3 := by
    linarith [three_mul_chebSumSq_zero j]
  rw [hsum] at hmain
  have hle1 : ((2 * (j : ℝ) ^ 3 + j) / 3) *
      (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred *
      normSq (Segments.scaled U ω_vec fun _ => 1) ≤
      ((2 * (j : ℝ) ^ 3 + j) / 3) *
      (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred * 1 :=
    mul_le_mul_of_nonneg_left hΦ (by positivity)
  linarith

/-- **Linear-in-`Q_seg` relative false-alarm bound for a single `amplify j F` run:**
`𝔼[(amplify j F).outputs (S_h ∪ S') (S_h \ S') (withAncilla Φ₀ 0)] ≤
  (8 * j² + (8 * j⁴ + 4 * j²) / 3) * (F.map Prod.fst).queries * p_unpred`. -/
theorem ex_amplify_outputs_union_le {Ω : Type} (ν : Law Ω) (O side : Oracle a b) (S' : Set (Bits a))
    (S_h : Ω → Set (Bits a)) {p_unpred : ℝ} (hp : 0 ≤ p_unpred)
    (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_h ω) ≤ p_unpred)
    (start : Ket (A.Qubit → Bool)) (hstart : IsState start)
    (j : ℕ) (F : Flagged A K) (nodup : (F.map Prod.snd).Nodup)
    (Φ₀ : Ket (A.Qubit → Bool)) (hΦ₀ : normSq Φ₀ ≤ 1) :
    ν.ex (fun ω => (Segments.amplify j F).outputs O side (S_h ω ∪ S') (S_h ω \ S')
        (withAncilla Φ₀ fun _ => false)) ≤
      (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3) *
        (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred := by
  set Y₀ := Circuit.watched O side S' (F.map Prod.fst)
  set st := chebState Y₀ j 0 Φ₀
  set F_end := amplifyEnd j F
  have hnodup_end : (F_end.map Prod.snd).Nodup := amplifyEnd_nodup j nodup
  have hq_end : OneWayToHiding.Circuit.queries (F_end.map Prod.fst) =
      OneWayToHiding.Circuit.queries (F.map Prod.fst) := amplifyEnd_queries j F
  have hcontr : ∀ ψ, normSq (Y₀ *ᵥ ψ) ≤ normSq ψ := fun ψ =>
    sub_nonneg.1 (OneWayToHiding.Circuit.caught_nonneg O side S' (F.map Prod.fst) ψ)
  have hnorm_u : normSq st.1 ≤ (j : ℝ) ^ 2 := by
    have h := normSq_chebState_fst_le hcontr j Φ₀
    have h1 := mul_le_mul_of_nonneg_left hΦ₀ (sq_nonneg (j : ℝ))
    linarith
  have hpoint (ω : Ω) :
      (Segments.amplify j F).outputs O side (S_h ω ∪ S') (S_h ω \ S') (withAncilla Φ₀ fun _ => false) ≤
        8 * watchedWeight O side S' (S_h ω) (F_end.map Prod.fst) st.1 +
        2 * ((2 * (j : ℝ)) * chebErrSum O side S' (S_h ω) j F 0 Φ₀) := by
    let e₁ : Environment A := ⟨start, hstart, O, side, S_h ω ∪ S'⟩
    rw [amplify_eq_body_append_finish, Program.outputs_append,
      outputs_eq_zero_of_no_outputIf _ _ _ _ (amplifyBody_no_stop j F).1, zero_add]
    set Ξ₁ := (amplifyBody j F).op O side (S_h ω ∪ S') *ᵥ (withAncilla Φ₀ fun _ => false)
    set Ξ_ref := Segments.raised e₁ false F_end st.1 (fun _ => false) + withAncilla st.2 fun _ => false
    have hsplit : Ξ₁ = Ξ_ref - (Ξ_ref - Ξ₁) := by abel
    rw [hsplit]
    have hsub := Segments.outputs_sub_le O side (S_h ω ∪ S') (S_h ω \ S')
      (Segments.finish F_end none) Ξ_ref (Ξ_ref - Ξ₁)
    have h1 : (Segments.finish F_end none).outputs O side (S_h ω ∪ S') (S_h ω \ S') Ξ_ref ≤
        4 * watchedWeight O side S' (S_h ω) (F_end.map Prod.fst) st.1 := by
      have hexact := finish_outputs_raised_add_unflagged (e := e₁) hnodup_end st.1 st.2 (S_h ω \ S')
      exact hexact.le.trans (watchedGoalWeight_le_four_watchedWeight O side (S_h ω) S' (F_end.map Prod.fst) st.1)
    have h2 : (Segments.finish F_end none).outputs O side (S_h ω ∪ S') (S_h ω \ S') (Ξ_ref - Ξ₁) ≤
        (2 * (j : ℝ)) * chebErrSum O side S' (S_h ω) j F 0 Φ₀ := by
      refine (Program.outputs_le_normSq ..).trans ?_
      rw [normSq_sub_rev, ← norm₂_sq]
      have hdiff := amplifyBody_diff_le O side (S_h ω) S' start hstart j F nodup 0 Φ₀
      simp only [Segments.raised_zero, zero_add] at hdiff
      have hle := hdiff.trans (chebErr_le_sqrt O side S' (S_h ω) j F 0 Φ₀)
      have hpow := pow_le_pow_left₀ (norm₂_nonneg _) hle 2
      rw [Real.sq_sqrt (mul_nonneg (by positivity) (chebErrSum_nonneg ..))] at hpow
      exact hpow
    linarith
  have hex := (ν.ex_mono hpoint).trans_eq (by rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, Law.ex_const_mul])
  have hw1 := (ex_watchedWeight_le ν O side S' S_h hp hunpred (F_end.map Prod.fst) st.1).trans
    (mul_le_mul_of_nonneg_left hnorm_u (by positivity))
  rw [hq_end] at hw1
  have hw2 := ex_chebErrSum_zero_le ν O side S' S_h hp hunpred j F Φ₀ hΦ₀
  have h1 : 8 * ν.ex (fun ω => watchedWeight O side S' (S_h ω) (F_end.map Prod.fst) st.1) ≤
      8 * (j : ℝ) ^ 2 * (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred := by
    linarith
  have h2 : 2 * (2 * (j : ℝ) * ν.ex (fun ω => chebErrSum O side S' (S_h ω) j F 0 Φ₀)) ≤
      ((8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3) *
        (OneWayToHiding.Circuit.queries (F.map Prod.fst) : ℝ) * p_unpred := by
    have hmul := mul_le_mul_of_nonneg_left hw2 (show 0 ≤ 4 * (j : ℝ) by positivity)
    linarith
  linarith

end AmplifyBodyImpulse

section PassesMoments

private theorem triangle_pow4 (M : ℕ) :
    Segments.triangle M (fun j => (j : ℝ) ^ 4) =
      (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) * (2 * (M : ℝ) ^ 2 - 3) / 60 := by
  have row (M : ℕ) :
      ∑ j ∈ Finset.range (M + 1), (j : ℝ) ^ 4 =
        (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) * (3 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) / 30 := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  induction M with
  | zero => simp [Segments.triangle]
  | succ M ih => rw [Segments.triangle_succ, ih, row]; push_cast; ring

theorem ex_passes_sq (s : ℕ) :
    (Segments.passes s).ex (fun j => (j : ℝ) ^ 2) = (((s : ℝ) + 1) ^ 2 - 1) / 6 := by
  rw [Segments.ex_passes s (by simp)]
  have hq := Segments.triangle_quadratic (s + 1) 0 1
  simp only [zero_mul, zero_add, one_mul] at hq
  rw [hq]
  have hne : ((s : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

theorem ex_passes_pow4 (s : ℕ) :
    (Segments.passes s).ex (fun j => (j : ℝ) ^ 4) =
      (((s : ℝ) + 1) ^ 2 - 1) * (2 * ((s : ℝ) + 1) ^ 2 - 3) / 30 := by
  rw [Segments.ex_passes s (by simp), triangle_pow4]
  have hne : ((s : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

theorem passes_poly_le {s : ℕ} (hpos : 0 < s) :
    ((Segments.passes s).ex (fun j =>
      2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3))) / (s : ℝ) ≤
      (s : ℝ) ^ 3 + 8 * (s : ℝ) + 4 := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hpos
  have hex : (Segments.passes s).ex (fun j =>
      2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3)) =
      (56 / 3 : ℝ) * (Segments.passes s).ex (fun j => (j : ℝ) ^ 2) +
        (16 / 3 : ℝ) * (Segments.passes s).ex (fun j => (j : ℝ) ^ 4) := by
    rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
    exact Law.ex_congr _ fun j => by ring
  rw [hex, ex_passes_sq, ex_passes_pow4, div_le_iff₀ hs0]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hpos
  have ht : 0 ≤ (s : ℝ) - 1 := by linarith
  have hpoly : 45 * (s : ℝ) * ((s : ℝ) ^ 3 + 8 * (s : ℝ) + 4) -
      45 * ((56 / 3 : ℝ) * ((((s : ℝ) + 1) ^ 2 - 1) / 6) +
        (16 / 3 : ℝ) * ((((s : ℝ) + 1) ^ 2 - 1) * (2 * ((s : ℝ) + 1) ^ 2 - 3) / 30)) =
      (s : ℝ) * (29 * ((s : ℝ) - 1) ^ 3 + 23 * ((s : ℝ) - 1) ^ 2 + 123 * ((s : ℝ) - 1) + 45) := by ring
  have hpos_rhs : 0 ≤ (s : ℝ) * (29 * ((s : ℝ) - 1) ^ 3 + 23 * ((s : ℝ) - 1) ^ 2 + 123 * ((s : ℝ) - 1) + 45) :=
    mul_nonneg hs0.le (by nlinarith [pow_nonneg ht 3, sq_nonneg ((s : ℝ) - 1)])
  linarith

end PassesMoments

end ChebyshevImpulse

/-! ## Canonical zero-QRAM `segmentExtractor` with single- and multi-challenge false-alarm bounds -/

section CanonicalSegmentExtractor

/-- Canonical number of segments `s` chosen solely from query depth `d ≥ 3`. -/
def segmentCount (d : ℕ) (hd : 3 ≤ d) : ℕ := (Segments.exists_count hd).choose

/-- Canonical loss `Λ = Segments.loss d (segmentCount d hd)`, depending ONLY on `d`. -/
def segmentLoss (d : ℕ) (hd : 3 ≤ d) : ℝ := Segments.loss d (segmentCount d hd)

theorem segmentCount_pos {d : ℕ} (hd : 3 ≤ d) : 0 < segmentCount d hd :=
  (Segments.exists_count hd).choose_spec.1

theorem segmentCount_le {d : ℕ} (hd : 3 ≤ d) : (segmentCount d hd : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
  (Segments.exists_count hd).choose_spec.2.1

theorem segmentLoss_pos {d : ℕ} (hd : 3 ≤ d) : 0 < segmentLoss d hd := by
  have hpos := segmentCount_pos hd
  have hκ := Segments.gain_pos hpos
  unfold segmentLoss Segments.loss
  positivity

theorem segmentLoss_lt {d : ℕ} (hd : 3 ≤ d) : segmentLoss d hd < 25 * (d : ℝ) ^ (2 / 3 : ℝ) :=
  (Segments.exists_count hd).choose_spec.2.2.1

theorem segmentLoss_alarms {d : ℕ} (hd : 3 ≤ d) (hbig : 2 ^ 14 ≤ d) :
    segmentLoss d hd * (Segments.gain (segmentCount d hd) / (4 * segmentCount d hd)) * 8 ≤ 13 * d :=
  (Segments.exists_count hd).choose_spec.2.2.2 hbig

variable {a b : ℕ}

/-! ### Deterministic greedy partition (independent of non-cost structure) -/

/-- Greedily take a prefix whose cost reaches at least `B`. -/
def splitFirst {α : Type} (cost : α → ℕ) : ℝ → List α → List α × List α
  | _, [] => ([], [])
  | B, x :: xs =>
    if B ≤ 0 then ([], x :: xs)
    else
      let r := splitFirst cost (B - cost x) xs
      (x :: r.1, r.2)

theorem splitFirst_append {α : Type} (cost : α → ℕ) (B : ℝ) (l : List α) :
    (splitFirst cost B l).1 ++ (splitFirst cost B l).2 = l := by
  induction l generalizing B with
  | nil => rfl
  | cons x xs ih =>
    unfold splitFirst
    split_ifs
    · rfl
    · simp only [List.cons_append, ih]

theorem splitFirst_cost_le {α : Type} (cost : α → ℕ) {T₁ : ℝ}
    (one : ∀ x : α, (cost x : ℝ) ≤ T₁) (B : ℝ) (l : List α) (h : 0 ≤ B + T₁) :
    (((splitFirst cost B l).1.map cost).sum : ℝ) ≤ B + T₁ ∧
      ((splitFirst cost B l).2 = [] ∨ B ≤ (((splitFirst cost B l).1.map cost).sum : ℝ)) := by
  induction l generalizing B with
  | nil => exact ⟨by simpa [splitFirst] using h, .inl rfl⟩
  | cons x xs ih =>
    unfold splitFirst
    split_ifs with hB
    · exact ⟨by simpa using h, .inr (by simpa using hB)⟩
    · have hih := ih (B - cost x) (by linarith [one x])
      refine ⟨?_, hih.2.imp_right fun hge => ?_⟩ <;>
        (simp only [List.map_cons, List.sum_cons, Nat.cast_add]; linarith [hih.1])

theorem splitFirst_map {α β : Type} (cost : α → ℕ) (cost' : β → ℕ) (f : α → β)
    (hcost : ∀ x, cost' (f x) = cost x) (B : ℝ) (l : List α) :
    splitFirst cost' B (l.map f) = ((splitFirst cost B l).1.map f, (splitFirst cost B l).2.map f) := by
  induction l generalizing B with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, splitFirst]
    split_ifs with hB
    · rfl
    · rw [hcost x, ih (B - cost x)]
      rfl

/-- Deterministically split `l` into `s + 1` segments based solely on `cost`. -/
def greedyPartition {α : Type} (cost : α → ℕ) (B : ℝ) : ℕ → List α → List (List α)
  | 0, l => [l]
  | s + 1, l =>
    let r := splitFirst cost B l
    r.1 :: greedyPartition cost B s r.2

theorem greedyPartition_length {α : Type} (cost : α → ℕ) (B : ℝ) (s : ℕ) (l : List α) :
    (greedyPartition cost B s l).length = s + 1 := by
  induction s generalizing l with
  | zero => rfl
  | succ s ih => simp [greedyPartition, ih]

theorem greedyPartition_flatten {α : Type} (cost : α → ℕ) (B : ℝ) (s : ℕ) (l : List α) :
    (greedyPartition cost B s l).flatten = l := by
  induction s generalizing l with
  | zero => simp [greedyPartition]
  | succ s ih => simp [greedyPartition, ih, splitFirst_append]

theorem greedyPartition_cost_le {α : Type} (cost : α → ℕ) {B T₁ : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T₁) (one : ∀ x : α, (cost x : ℝ) ≤ T₁) (s : ℕ) (l : List α)
    (total : ((l.map cost).sum : ℝ) ≤ (s + 1) * B) :
    ∀ seg ∈ greedyPartition cost B s l, ((seg.map cost).sum : ℝ) ≤ B + T₁ := by
  induction s generalizing l with
  | zero =>
    intro seg hseg
    simp only [greedyPartition, List.mem_singleton] at hseg
    subst hseg
    simp only [Nat.cast_zero, zero_add, one_mul] at total
    linarith
  | succ s ih =>
    intro seg hseg
    have h1 := splitFirst_cost_le cost one B l (add_nonneg hB hT)
    simp only [greedyPartition, List.mem_cons] at hseg
    rcases hseg with rfl | hrest
    · exact h1.1
    · refine ih (splitFirst cost B l).2 ?_ seg hrest
      rcases h1.2 with hempty | hge
      · rw [hempty]; simp; positivity
      · have hsum : (((splitFirst cost B l).1.map cost).sum : ℝ) +
            (((splitFirst cost B l).2.map cost).sum : ℝ) = ((l.map cost).sum : ℝ) := by
          have := congrArg (fun u => (u.map cost).sum) (splitFirst_append cost B l)
          rw [List.map_append, List.sum_append] at this
          exact_mod_cast this
        have htot : ((l.map cost).sum : ℝ) ≤ ((s : ℝ) + 1 + 1) * B := by
          simpa [Nat.cast_add, Nat.cast_one] using total
        linarith

theorem greedyPartition_map {α β : Type} (cost : α → ℕ) (cost' : β → ℕ) (f : α → β)
    (hcost : ∀ x, cost' (f x) = cost x) (B : ℝ) (s : ℕ) (l : List α) :
    greedyPartition cost' B s (l.map f) = (greedyPartition cost B s l).map (List.map f) := by
  induction s generalizing l with
  | zero => rfl
  | succ s ih =>
    simp only [greedyPartition, splitFirst_map cost cost' f hcost, List.map_cons, ih]

/-- Canonical deterministic segment partition of `A.circuit` for depth `d ≥ 3` and prices `p`. -/
def segmentPartition (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d) :
    List (Circuit a b A.Qubit) :=
  let s := segmentCount d hd
  greedyPartition (Operation.cost (Segments.watching p))
    (A.circuit.cost (Segments.watching p) / s) (s - 1) A.circuit

theorem segmentPartition_length (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d) :
    (segmentPartition A d p hd).length = segmentCount d hd := by
  have pos := segmentCount_pos hd
  unfold segmentPartition
  rw [greedyPartition_length]
  omega

theorem segmentPartition_flatten (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d) :
    (segmentPartition A d p hd).flatten = A.circuit := by
  unfold segmentPartition
  exact greedyPartition_flatten ..

theorem segmentPartition_small (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    {C : Circuit a b A.Qubit} (hC : C ∈ segmentPartition A d p hd) :
    (C.cost (Segments.watching p) : ℝ) ≤
      A.circuit.cost (Segments.watching p) / segmentCount d hd + (p.query + p.side + p.test + 5 : ℕ) := by
  have pos := segmentCount_pos hd
  have s₀ : (0 : ℝ) < segmentCount d hd := Nat.cast_pos.2 pos
  have h := greedyPartition_cost_le (Operation.cost (Segments.watching p))
    (B := A.circuit.cost (Segments.watching p) / segmentCount d hd)
    (T₁ := (p.query + p.side + p.test + 5 : ℕ)) (by positivity) (Nat.cast_nonneg _)
    (fun o => Nat.cast_le.2 (by cases o <;> simp only [Operation.cost, Segments.watching] <;> omega))
    (segmentCount d hd - 1) A.circuit
    (by
      change ((A.circuit.cost (Segments.watching p) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_sub pos, Nat.cast_one, sub_add_cancel, mul_div_cancel₀ _ s₀.ne'])
    C hC
  exact h

/-- Explicit program for segment `(before, segment)` and `j` passes. -/
def segmentProg (A : Attacker a b) (before segment : Circuit a b A.Qubit) (j : ℕ) :
    Program a b (A.Qubit ⊕ Wire (Fin A.thereAndBack.length)) :=
  let F : Flagged A (Fin A.thereAndBack.length) :=
    segment.inv.zip ((List.finRange _).take segment.inv.length)
  watch false .stop before ++ Segments.amplify j F

/-- Prefix circuit before segment `i` in direction `reversed`. -/
def segBefore (A : Attacker a b) (segments : List (Circuit a b A.Qubit))
    (i : ℕ) (reversed : Bool) : Circuit a b A.Qubit :=
  if reversed then
    A.circuit ++ [.gate (gateOf (signFlip A.output))] ++ Circuit.inv (segments.drop (i + 1)).flatten
  else
    (segments.take i).flatten

/-- Segment `i` in direction `reversed`. -/
def segPiece (A : Attacker a b) (segments : List (Circuit a b A.Qubit))
    (i : ℕ) (reversed : Bool) : Circuit a b A.Qubit :=
  if reversed then (segments.getD i []).inv else segments.getD i []

theorem segBefore_append_segPiece_prefix (A : Attacker a b) {segments : List (Circuit a b A.Qubit)}
    (whole : segments.flatten = A.circuit) (i : ℕ) (reversed : Bool) :
    segBefore A segments i reversed ++ segPiece A segments i reversed <+: A.thereAndBack := by
  cases reversed
  · simp only [segBefore, segPiece, Bool.false_eq_true, ite_false]
    rw [Attacker.thereAndBack, ← whole, Segments.flatten_eq segments i]
    simp only [List.append_assoc, List.prefix_append_right_inj, List.prefix_append]
  · simp only [segBefore, segPiece, ite_true]
    rw [Attacker.thereAndBack, ← whole, Segments.flatten_eq segments i]
    simp only [OneWayToHiding.Circuit.inv_append, List.append_assoc, List.prefix_append_right_inj, List.prefix_append]

/-- Zero-QRAM segment extractor parameterized by ANY segment partition `segments` of `A.circuit`. -/
def segmentExtractorOf (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit)) : Extractor A where
  Ancilla := Wire (Fin A.thereAndBack.length)
  program :=
    let s := segmentCount d hd
    (unifOn (.range s) (by simpa using (segmentCount_pos hd).ne')).bind fun i =>
      (unif Bool).bind fun reversed =>
        (Segments.passes s).map fun j =>
          segmentProg A (segBefore A segments i reversed) (segPiece A segments i reversed) j

/-- **Canonical zero-QRAM segment extractor** matching `OneWayToHiding.Segments.exists_extractor`
explicitly, so we have direct access to its `watch ++ amplify` programs for multi-challenge relative false alarms. -/
def segmentExtractor (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d) : Extractor A :=
  segmentExtractorOf A d hd (segmentPartition A d p hd)

theorem segmentProg_props {A : Attacker a b} (p : Prices) {before segment : Circuit a b A.Qubit}
    (h : before ++ segment <+: A.thereAndBack) (j : ℕ) :
    (segmentProg A before segment j).cost p ≤
      2 * A.circuit.cost (Segments.watching p) + 1 + j * (segment.cost (Segments.watching p) + 1) ∧
    (segmentProg A before segment j).memory ≤ A.circuit.memory ∧
    (∀ (e : Environment A) goal, e.S ⊆ goal →
      let Y := segment.watched e.O e.side e.S
      let Φ := before.watched e.O e.side e.S *ᵥ e.start
      (segmentProg A before segment j).outputs e.O e.side e.S goal (sideBySide e.start zeros) =
        normSq Φ - normSq (Segments.unflagged Y j Φ (Y *ᵥ Φ))) ∧
    (∀ (e : Environment A),
      let F : Flagged A (Fin A.thereAndBack.length) :=
        segment.inv.zip ((List.finRange _).take segment.inv.length)
      (Segments.amplify j F).outputs e.O e.side e.S e.Sᶜ
        (withAncilla (before.watched e.O e.side e.S *ᵥ e.start) fun _ => false) = 0) := by
  obtain ⟨rest, whole⟩ := h
  have short : segment.inv.length ≤ A.thereAndBack.length := by
    simp [← whole, OneWayToHiding.Circuit.inv]; omega
  let F : Flagged A (Fin A.thereAndBack.length) :=
    segment.inv.zip ((List.finRange _).take segment.inv.length)
  have hF : F.map Prod.fst = segment.inv := List.map_fst_zip (by simp [short])
  have nodup : (F.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (by simp [short])]
    exact (List.nodup_finRange _).sublist (List.take_sublist ..)
  refine ⟨?cost, ?mem, ?out, ?sound⟩
  case cost =>
    have passes := Segments.cost_amplify p j F
    have way := Segments.cost_watching p before
    rw [hF, OneWayToHiding.Circuit.cost_inv] at passes
    rw [mul_add] at way
    have hprog : (segmentProg A before segment j).cost p =
        (watch false (Wire.stop : Wire (Fin A.thereAndBack.length)) before).cost p +
          (Segments.amplify j F).cost p :=
      Program.cost_append p _ _
    rw [hprog, cost_watch, mul_add before.queries]
    have htotal : before.cost (Segments.watching p) + segment.cost (Segments.watching p) +
        OneWayToHiding.Circuit.cost (Segments.watching p) rest = 2 * A.circuit.cost (Segments.watching p) + 1 := by
      rw [← A.cost_thereAndBack, ← whole, OneWayToHiding.Circuit.cost_append, OneWayToHiding.Circuit.cost_append]
    omega
  case mem =>
    refine Program.AccessesOf.memory_le (e := Embedding.inl) ?_
    refine Program.AccessesOf.mono (((accessesOf_watch _ _ _).mono ?_).append
      ((Segments.accessesOf_amplify j F).mono ?_)) A.access_mem_thereAndBack
    · exact fun m hm => whole ▸ by simp [hm]
    · exact fun m hm => whole ▸ by simp [(OneWayToHiding.Circuit.access_mem_inv ..).1 (hF ▸ hm)]
  case out =>
    intro e goal sub
    obtain ⟨state, silent⟩ := watch_withAncilla e.O e.side e.S false
      (t := (.stop : Wire (Fin A.thereAndBack.length))) (c := fun _ => false) rfl before e.start
    refine (Program.outputs_append _ _ _ _ _ _ (withAncilla e.start fun _ => false)).trans ?_
    rw [silent goal sub, state, Segments.outputs_amplify j nodup _ sub hF]
    exact zero_add _
  case sound =>
    intro e
    obtain ⟨Ψ, sends, -⟩ := Segments.amplify_sends (e := e) j nodup 0 (before.watched e.O e.side e.S *ᵥ e.start)
    rw [Segments.raised_zero, zero_add] at sends
    exact sends.sound

/-- **Resource bound (including zero QRAM when `A.circuit.memory = 0`).** -/
theorem segmentExtractor_uses (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d) :
    (segmentExtractor A d p hd).Uses p (A.threeRuns p d) A.circuit.memory := by
  intro P hP
  set s := segmentCount d hd
  have pos : 0 < s := segmentCount_pos hd
  have s₀ : (0 : ℝ) < s := Nat.cast_pos.2 pos
  have few := segmentCount_le hd
  obtain ⟨i, hi, hP⟩ := Law.mem_support_bind.1 hP
  have hi : i < s := Finset.mem_range.1 (support_unifOn (Finset.range s) _ ▸ hi)
  obtain ⟨reversed, -, hP⟩ := Law.mem_support_bind.1 hP
  obtain ⟨j, hj, rfl⟩ := Law.mem_support_map.1 hP
  have hpre := segBefore_append_segPiece_prefix A (segmentPartition_flatten A d p hd) i reversed
  obtain ⟨hcost, hmem, -, -⟩ := segmentProg_props p hpre j
  refine ⟨?_, hmem⟩
  have hpiece_cost : (segPiece A (segmentPartition A d p hd) i reversed).cost (Segments.watching p) =
      ((segmentPartition A d p hd).getD i []).cost (Segments.watching p) := by
    cases reversed
    · rfl
    · exact OneWayToHiding.Circuit.cost_inv (Segments.watching p) ((segmentPartition A d p hd).getD i [])
  have hi_len : i < (segmentPartition A d p hd).length := by
    rw [segmentPartition_length A d p hd]; exact hi
  have hsmall := segmentPartition_small A d p hd
    (C := (segmentPartition A d p hd).getD i []) (by simp [hi_len])
  have hjle : (j : ℝ) ≤ s := Nat.cast_le.2 (Segments.le_of_mem_passes hj)
  have h1 : ((segmentProg A (segBefore A (segmentPartition A d p hd) i reversed)
        (segPiece A (segmentPartition A d p hd) i reversed) j).cost p : ℝ) ≤
      2 * A.circuit.cost (Segments.watching p) + 1 +
      s * (A.circuit.cost (Segments.watching p) / s + (p.query + p.side + p.test + 5 : ℕ) + 1) := by
    refine (Nat.cast_le.2 hcost).trans ?_
    rw [hpiece_cost]
    push_cast at hsmall ⊢
    exact add_le_add le_rfl (mul_le_mul hjle (by linarith) (by positivity) (by positivity))
  refine h1.trans ?_
  rw [add_assoc (_ / _), mul_add, mul_div_cancel₀ _ s₀.ne', Attacker.threeRuns, Attacker.run,
    one_mul, ← Segments.cost_watching]
  have nonneg : (0 : ℝ) ≤ p.query + p.side + p.test + 6 := by positivity
  push_cast
  linarith [mul_le_mul_of_nonneg_right few nonneg, mul_nonneg s₀.le nonneg]

/-- Exact total-amplification identity for `segmentExtractorOf` whenever `e.S ⊆ goal`. -/
theorem segmentExtractorOf_outputs_eq (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit))
    (hlen : segments.length = segmentCount d hd) (hflat : segments.flatten = A.circuit)
    (e : Environment A) (goal : Set (Bits a)) (sub : e.S ⊆ goal) :
    2 * (segmentCount d hd : ℝ) * (segmentExtractorOf A d hd segments).outputs e goal =
      Segments.total (segmentCount d hd) e segments e.start
        (signFlip A.output *ᵥ Segments.through e A.circuit *ᵥ e.start) := by
  set s := segmentCount d hd
  have pos : 0 < s := segmentCount_pos hd
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  let p₀ : Prices := ⟨0, 0, 0⟩
  have hout_f (i j : ℕ) :=
    (segmentProg_props p₀ (segBefore_append_segPiece_prefix A hflat i false) j).2.2.1 e goal sub
  have hout_t (i j : ℕ) :=
    (segmentProg_props p₀ (segBefore_append_segPiece_prefix A hflat i true) j).2.2.1 e goal sub
  simp only [segBefore, segPiece, Bool.false_eq_true, ite_false] at hout_f
  simp only [segBefore, segPiece, ite_true, OneWayToHiding.Circuit.watched_append, A.watched_turn,
    ← mulVec_mulVec] at hout_t
  change 2 * (s : ℝ) * (((unifOn (.range s) (by simpa using pos.ne')).bind fun i =>
    (unif Bool).bind fun reversed =>
      (Segments.passes s).map fun j =>
        segmentProg A (segBefore A segments i reversed)
          (segPiece A segments i reversed) j).ex fun P =>
            Program.outputs e.O e.side e.S goal P (sideBySide e.start zeros)) = _
  simp only [Law.ex_bind, Law.ex_map, ex_unif_bool, ex_unifOn, Finset.card_range,
    ← Finset.sum_div, div_div]
  have hsum_eq : (∑ i ∈ Finset.range s,
      (((Segments.passes s).ex fun j => Program.outputs e.O e.side e.S goal
          (segmentProg A (segBefore A segments i false)
            (segPiece A segments i false) j) (sideBySide e.start zeros)) +
        (Segments.passes s).ex fun j => Program.outputs e.O e.side e.S goal
          (segmentProg A (segBefore A segments i true)
            (segPiece A segments i true) j) (sideBySide e.start zeros))) =
      Segments.total s e segments e.start
        (signFlip A.output *ᵥ Segments.through e A.circuit *ᵥ e.start) := by
    unfold Segments.total Segments.amplified Segments.through
    rw [hlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · exact Law.ex_congr _ fun j => hout_f i j
    · exact Law.ex_congr _ fun j => hout_t i j
  rw [hsum_eq]
  exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hs0)

/-- Exact total-amplification identity for `segmentExtractor` whenever `e.S ⊆ goal`. -/
theorem segmentExtractor_outputs_eq (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    (e : Environment A) (goal : Set (Bits a)) (sub : e.S ⊆ goal) :
    2 * (segmentCount d hd : ℝ) * (segmentExtractor A d p hd).outputs e goal =
      Segments.total (segmentCount d hd) e (segmentPartition A d p hd) e.start
        (signFlip A.output *ᵥ Segments.through e A.circuit *ᵥ e.start) :=
  segmentExtractorOf_outputs_eq A d hd (segmentPartition A d p hd)
    (segmentPartition_length A d p hd) (segmentPartition_flatten A d p hd) e goal sub

/-- **Pointwise linear O2H gap bound** for `segmentExtractorOf` with uniform `d`-only loss `segmentLoss d hd`. -/
theorem segmentExtractorOf_gap_le (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit))
    (hlen : segments.length = segmentCount d hd) (hflat : segments.flatten = A.circuit)
    (depth : A.circuit.HasQueryDepth d) (σ : Setting A) :
    σ.gap ≤ segmentLoss d hd * (segmentExtractorOf A d hd segments).outputs σ.toEnvironment σ.S := by
  have hpos := segmentCount_pos hd
  have hgap := Segments.gap_le_total segments hpos σ hflat depth
  rw [← segmentExtractorOf_outputs_eq A d hd segments hlen hflat σ.toEnvironment σ.S subset_rfl,
    hlen] at hgap
  refine hgap.trans_eq ?_
  unfold segmentLoss Segments.loss
  ring

/-- **Pointwise linear O2H gap bound** for `segmentExtractor` with uniform `d`-only loss `segmentLoss d hd`. -/
theorem segmentExtractor_gap_le (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    (depth : A.circuit.HasQueryDepth d) (σ : Setting A) :
    σ.gap ≤ segmentLoss d hd * (segmentExtractor A d p hd).outputs σ.toEnvironment σ.S :=
  segmentExtractorOf_gap_le A d hd (segmentPartition A d p hd)
    (segmentPartition_length A d p hd) (segmentPartition_flatten A d p hd) depth σ

/-- **Expectation linear O2H bound** for `segmentExtractorOf`. -/
theorem segmentExtractorOf_advantage_le (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit))
    (hlen : segments.length = segmentCount d hd) (hflat : segments.flatten = A.circuit)
    (depth : A.circuit.HasQueryDepth d) (μ : Law (Setting A)) :
    advantage μ ≤ segmentLoss d hd * (segmentExtractorOf A d hd segments).finds μ := by
  rw [Extractor.finds, ← Law.ex_const_mul]
  exact μ.ex_mono fun σ => segmentExtractorOf_gap_le A d hd segments hlen hflat depth σ

/-- **Expectation linear O2H bound** for `segmentExtractor`. -/
theorem segmentExtractor_advantage_le (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    (depth : A.circuit.HasQueryDepth d) (μ : Law (Setting A)) :
    advantage μ ≤ segmentLoss d hd * (segmentExtractor A d p hd).finds μ :=
  segmentExtractorOf_advantage_le A d hd (segmentPartition A d p hd)
    (segmentPartition_length A d p hd) (segmentPartition_flatten A d p hd) depth μ

/-- **Single-challenge (`J = 1`) false-alarm bound** for `segmentExtractorOf`, valid for all `3 ≤ d`. -/
theorem segmentExtractorOf_detects_le (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit))
    (hlen : segments.length = segmentCount d hd) (hflat : segments.flatten = A.circuit)
    (μ : Law (Setting A)) (q : ℝ) (h : Unpredictable μ q) :
    (segmentExtractorOf A d hd segments).detects μ ≤
      Segments.gain (segmentCount d hd) / (4 * segmentCount d hd) * (8 * A.circuit.queries * q) := by
  have hpos := segmentCount_pos hd
  have hs0 : (0 : ℝ) < segmentCount d hd := Nat.cast_pos.2 hpos
  have hκ : 0 < Segments.gain (segmentCount d hd) := Segments.gain_pos hpos
  have caught := h.caught_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left caught (by positivity))
  rw [← Law.ex_const_mul]
  refine μ.ex_mono fun σ => ?_
  have htot := Segments.total_le (segmentCount d hd) σ.toEnvironment segments
    σ.start (signFlip A.output *ᵥ Segments.through σ.toEnvironment A.circuit *ᵥ σ.start)
  rw [← segmentExtractorOf_outputs_eq A d hd segments hlen hflat σ.toEnvironment Set.univ (Set.subset_univ _),
    hflat, ← A.caught_thereAndBack] at htot
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Single-challenge (`J = 1`) false-alarm bound**, valid for all `3 ≤ d`. -/
theorem segmentExtractor_detects_le (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    (μ : Law (Setting A)) (q : ℝ) (h : Unpredictable μ q) :
    (segmentExtractor A d p hd).detects μ ≤
      Segments.gain (segmentCount d hd) / (4 * segmentCount d hd) * (8 * A.circuit.queries * q) :=
  segmentExtractorOf_detects_le A d hd (segmentPartition A d p hd)
    (segmentPartition_length A d p hd) (segmentPartition_flatten A d p hd) μ q h

/-- **Single-challenge (`J = 1`) exact `13 d Q / Λ` false-alarm bound** for `segmentExtractorOf` when `2^14 ≤ d`. -/
theorem segmentExtractorOf_falseAlarms (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit))
    (hlen : segments.length = segmentCount d hd) (hflat : segments.flatten = A.circuit)
    (hbig : 2 ^ 14 ≤ d) :
    (segmentExtractorOf A d hd segments).FalseAlarms (13 * d * A.circuit.queries / segmentLoss d hd) := by
  intro μ q h
  have hΛ := segmentLoss_pos hd
  have halarms := segmentLoss_alarms hd hbig
  have hdet := segmentExtractorOf_detects_le A d hd segments hlen hflat μ q h
  have caught := h.caught_le
  have nonneg := (μ.ex_nonneg _ fun σ => A.thereAndBack.caught_nonneg σ.O σ.side σ.S σ.start).trans caught
  have hQq : 0 ≤ (A.circuit.queries : ℝ) * q := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hΛ]
  have hre : segmentLoss d hd * (Segments.gain (segmentCount d hd) / (4 * segmentCount d hd) *
      (8 * (A.circuit.queries : ℝ) * q)) =
      (segmentLoss d hd * (Segments.gain (segmentCount d hd) / (4 * segmentCount d hd)) * 8) *
      ((A.circuit.queries : ℝ) * q) := by ring
  linarith [mul_le_mul_of_nonneg_left hdet hΛ.le, mul_le_mul_of_nonneg_right halarms hQq]

/-- **Single-challenge (`J = 1`) exact `13 d Q / Λ` false-alarm bound** when `2^14 ≤ d`. -/
theorem segmentExtractor_falseAlarms (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    (hbig : 2 ^ 14 ≤ d) :
    (segmentExtractor A d p hd).FalseAlarms (13 * d * A.circuit.queries / segmentLoss d hd) :=
  segmentExtractorOf_falseAlarms A d hd (segmentPartition A d p hd)
    (segmentPartition_length A d p hd) (segmentPartition_flatten A d p hd) hbig

private theorem sum_queries_getD {Q : Type} (segments : List (Circuit a b Q)) :
    (∑ i ∈ Finset.range segments.length, ((segments.getD i []).queries : ℝ)) =
      OneWayToHiding.Circuit.queries segments.flatten := by
  induction segments with
  | nil => simp
  | cons C rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.flatten_cons, OneWayToHiding.Circuit.queries_append,
      Nat.cast_add, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

/-- **Multi-challenge (`J ≥ 2`) LINEAR-IN-`Q` relative false-alarm bound for `segmentExtractorOf`:**
Holds for ANY segment partition `segments` of `A.circuit` with `segments.length = segmentCount d hd` and
`segments.flatten = A.circuit`. -/
theorem segmentExtractorOf_relative_falseAlarms (A : Attacker a b) (d : ℕ) (hd : 3 ≤ d)
    (segments : List (Circuit a b A.Qubit))
    (hlen : segments.length = segmentCount d hd) (hflat : segments.flatten = A.circuit)
    {Ω : Type} (ν : Law Ω) (start : Ket (A.Qubit → Bool)) (hstart : IsState start)
    (O side : Oracle a b) (S_other : Set (Bits a)) (S_hidden : Ω → Set (Bits a))
    {p_unpred : ℝ} (hp : 0 ≤ p_unpred) (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_hidden ω) ≤ p_unpred) :
    ν.ex (fun ω => (segmentExtractorOf A d hd segments).outputs ⟨start, hstart, O, side, S_hidden ω ∪ S_other⟩
        (S_hidden ω \ S_other)) ≤
      ((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * A.circuit.queries * p_unpred := by
  set s := segmentCount d hd
  have hpos : 0 < s := segmentCount_pos hd
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hpos
  have hfew : (s : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := segmentCount_le hd
  -- Bound a single program `segmentProg A before segment j`, LINEAR in `Q_seg`!
  have hprog (i : ℕ) (reversed : Bool) (j : ℕ) :
      ν.ex (fun ω => (segmentProg A (segBefore A segments i reversed) (segPiece A segments i reversed) j).outputs
          O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other) (sideBySide start zeros)) ≤
        4 * (A.circuit.queries : ℝ) * p_unpred +
          2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3) *
            ((segments.getD i []).queries : ℝ) * p_unpred := by
    let before := segBefore A segments i reversed
    let segment := segPiece A segments i reversed
    have hpre : before ++ segment <+: A.thereAndBack :=
      segBefore_append_segPiece_prefix A hflat i reversed
    obtain ⟨rest, hwhole⟩ := hpre
    have hshort : segment.inv.length ≤ A.thereAndBack.length := by
      have hlen_w : before.length + segment.length + rest.length = A.thereAndBack.length := by
        rw [← hwhole, List.length_append, List.length_append]
      have hinv : segment.inv.length = segment.length := by simp [OneWayToHiding.Circuit.inv]
      omega
    let F : Flagged A (Fin A.thereAndBack.length) :=
      segment.inv.zip ((List.finRange _).take segment.inv.length)
    have hF : F.map Prod.fst = segment.inv := List.map_fst_zip (by simp [hshort])
    have hnodup : (F.map Prod.snd).Nodup := by
      rw [List.map_snd_zip (by simp [hshort])]
      exact (List.nodup_finRange _).sublist (List.take_sublist ..)
    set Φ₀ : Ket (A.Qubit → Bool) := before.watched O side S_other *ᵥ start
    have hΦ₀_norm : normSq Φ₀ ≤ 1 := by
      have hnonneg := before.caught_nonneg O side S_other start
      unfold OneWayToHiding.Circuit.caught at hnonneg
      rw [hstart.normSq_eq] at hnonneg
      linarith
    have hsplit (ω : Ω) :
        (segmentProg A before segment j).outputs O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other)
          (sideBySide start zeros) ≤
        2 * (Segments.amplify j F).outputs O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other)
            (withAncilla Φ₀ fun _ => false) +
          2 * watchedWeight O side S_other (S_hidden ω) before start := by
      have hstep : (segmentProg A before segment j).outputs O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other)
          (sideBySide start zeros) =
          (Segments.amplify j F).outputs O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other)
            (withAncilla (before.watched O side (S_hidden ω ∪ S_other) *ᵥ start) fun _ => false) := by
        unfold segmentProg
        rw [Program.outputs_append, watch_false_outputs_zero, zero_add]
        have hw := (watch_withAncilla O side (S_hidden ω ∪ S_other) false
          (t := (.stop : Wire (Fin A.thereAndBack.length))) (c := fun _ => false) rfl before start).1
        rw [show sideBySide start (zeros : Ket (Wire (Fin A.thereAndBack.length) → Bool)) =
          withAncilla start (fun _ => false) from rfl, hw]
      rw [hstep]
      have hvec : withAncilla (before.watched O side (S_hidden ω ∪ S_other) *ᵥ start)
            (fun _ : Wire (Fin A.thereAndBack.length) => false) =
          withAncilla Φ₀ (fun _ => false) -
            withAncilla (Φ₀ - before.watched O side (S_hidden ω ∪ S_other) *ᵥ start) (fun _ => false) := by
        rw [← withAncilla_sub]; congr 1; abel
      rw [hvec]
      have hsub := Segments.outputs_sub_le O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other)
        (Segments.amplify j F) (withAncilla Φ₀ fun _ => false)
        (withAncilla (Φ₀ - before.watched O side (S_hidden ω ∪ S_other) *ᵥ start) fun _ => false)
      have hle2 : (Segments.amplify j F).outputs O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other)
          (withAncilla (Φ₀ - before.watched O side (S_hidden ω ∪ S_other) *ᵥ start) fun _ => false) ≤
          watchedWeight O side S_other (S_hidden ω) before start := by
        refine (Program.outputs_le_normSq ..).trans ?_
        rw [normSq_withAncilla, normSq_sub_rev]
        have hwt := normSq_watched_union_sub_le O side (S_hidden ω) S_other before start start
        simpa [sub_self, normSq_zero] using hwt
      linarith
    have hex_split := (ν.ex_mono hsplit).trans_eq (by rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul])
    have hex_amp := ex_amplify_outputs_union_le ν O side S_other S_hidden hp hunpred
      start hstart j F hnodup Φ₀ hΦ₀_norm
    have hFq : OneWayToHiding.Circuit.queries (F.map Prod.fst) = (segments.getD i []).queries := by
      rw [hF, OneWayToHiding.Circuit.queries_inv]
      cases reversed
      · rfl
      · simp [segment, segPiece]
    rw [hFq] at hex_amp
    have hex_wt := ex_watchedWeight_le ν O side S_other S_hidden hp hunpred before start
    rw [hstart.normSq_eq, mul_one] at hex_wt
    have hbefore_q : (before.queries : ℝ) ≤ 2 * A.circuit.queries := by
      have hq_w : before.queries + segment.queries + OneWayToHiding.Circuit.queries rest =
          A.thereAndBack.queries := by
        rw [← hwhole, OneWayToHiding.Circuit.queries_append, OneWayToHiding.Circuit.queries_append]
      have hle : before.queries ≤ 2 * A.circuit.queries := by
        rw [← A.queries_thereAndBack]; omega
      exact_mod_cast hle
    have hwt_bd : 2 * ((before.queries : ℝ) * p_unpred) ≤ 4 * A.circuit.queries * p_unpred := by
      have := mul_le_mul_of_nonneg_right hbefore_q hp
      linarith
    linarith
  -- Swap expectation over `ν` with the extractor's random choice of `(i, reversed, j)`.
  have hswap : ν.ex (fun ω => (segmentExtractorOf A d hd segments).outputs
      ⟨start, hstart, O, side, S_hidden ω ∪ S_other⟩ (S_hidden ω \ S_other)) =
      (unifOn (.range s) (by simpa using hpos.ne')).ex fun i =>
        (unif Bool).ex fun reversed =>
          (Segments.passes s).ex fun j =>
            ν.ex fun ω =>
              (segmentProg A (segBefore A segments i reversed) (segPiece A segments i reversed) j).outputs
                O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other) (sideBySide start zeros) := by
    simp only [segmentExtractorOf, Extractor.outputs_eq, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun i => ?_
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun reversed => ?_
    rw [Law.ex_comm]
  rw [hswap]
  set P_s : ℝ := (Segments.passes s).ex fun j =>
    2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3)
  have hinner (i : ℕ) : (unif Bool).ex (fun reversed => (Segments.passes s).ex fun j =>
      ν.ex fun ω =>
        (segmentProg A (segBefore A segments i reversed) (segPiece A segments i reversed) j).outputs
          O side (S_hidden ω ∪ S_other) (S_hidden ω \ S_other) (sideBySide start zeros)) ≤
      4 * (A.circuit.queries : ℝ) * p_unpred +
        P_s * ((segments.getD i []).queries : ℝ) * p_unpred := by
    refine Law.ex_le_const _ fun reversed => ?_
    refine (Law.ex_mono _ fun j => hprog i reversed j).trans_eq ?_
    rw [Law.ex_add, Law.ex_const]
    have hmul : (Segments.passes s).ex (fun j =>
        2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3) *
          ((segments.getD i []).queries : ℝ) * p_unpred) =
        P_s * ((segments.getD i []).queries : ℝ) * p_unpred := by
      have hrw : (fun j : ℕ =>
          2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3) *
            ((segments.getD i []).queries : ℝ) * p_unpred) =
          (fun j : ℕ =>
            2 * (8 * (j : ℝ) ^ 2 + (8 * (j : ℝ) ^ 4 + 4 * (j : ℝ) ^ 2) / 3) *
              (((segments.getD i []).queries : ℝ) * p_unpred)) := funext fun _ => by ring
      rw [hrw, Law.ex_mul_const]
      ring
    rw [hmul]
  refine (Law.ex_mono _ hinner).trans ?_
  rw [ex_unifOn, Finset.card_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hs0.ne']
  have hsum_q : ∑ i ∈ Finset.range s, P_s * ((segments.getD i []).queries : ℝ) * p_unpred =
      P_s * (A.circuit.queries : ℝ) * p_unpred := by
    have hfactor : ∑ i ∈ Finset.range s, P_s * ((segments.getD i []).queries : ℝ) * p_unpred =
        (P_s * p_unpred) * ∑ i ∈ Finset.range s, ((segments.getD i []).queries : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor]
    have hq := sum_queries_getD segments
    rw [hlen, hflat] at hq
    rw [hq]; ring
  rw [hsum_q, show P_s * (A.circuit.queries : ℝ) * p_unpred / (s : ℝ) =
      (P_s / (s : ℝ)) * ((A.circuit.queries : ℝ) * p_unpred) by ring]
  have hPs_le : P_s / (s : ℝ) ≤ (s : ℝ) ^ 3 + 8 * (s : ℝ) + 4 := passes_poly_le hpos
  have hs3_le : (s : ℝ) ^ 3 ≤ (d : ℝ) := by
    have hpow := pow_le_pow_left₀ hs0.le hfew 3
    have hcube : ((d : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
      norm_num
    linarith
  have hcoeff_le : 4 + P_s / (s : ℝ) ≤ (d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8 := by linarith
  have hQp : 0 ≤ (A.circuit.queries : ℝ) * p_unpred := mul_nonneg (Nat.cast_nonneg _) hp
  have hfinal := mul_le_mul_of_nonneg_right hcoeff_le hQp
  linarith

/-- **Multi-challenge (`J ≥ 2`) LINEAR-IN-`Q` relative false-alarm bound for `segmentExtractor`:**
When the test set is `S ω = S_hidden ω ∪ S_other` with `S_other` fixed and `S_hidden` unpredictable
(`∀ x, ν.pr (x ∈ S_hidden ·) ≤ p_unpred`), the probability that `segmentExtractor` outputs an element of
`S_hidden ω \ S_other` is at most `(d + 8 * d^(1/3) + 8) * Q * p_unpred` (strictly linear in `Q`,
leading constant `1 * d * Q`!). -/
theorem segmentExtractor_relative_falseAlarms (A : Attacker a b) (d : ℕ) (p : Prices) (hd : 3 ≤ d)
    {Ω : Type} (ν : Law Ω) (start : Ket (A.Qubit → Bool)) (hstart : IsState start)
    (O side : Oracle a b) (S_other : Set (Bits a)) (S_hidden : Ω → Set (Bits a))
    {p_unpred : ℝ} (hp : 0 ≤ p_unpred) (hunpred : ∀ x, ν.pr (fun ω => x ∈ S_hidden ω) ≤ p_unpred) :
    ν.ex (fun ω => (segmentExtractor A d p hd).outputs ⟨start, hstart, O, side, S_hidden ω ∪ S_other⟩
        (S_hidden ω \ S_other)) ≤
      ((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * A.circuit.queries * p_unpred :=
  segmentExtractorOf_relative_falseAlarms A d hd (segmentPartition A d p hd)
    (segmentPartition_length A d p hd) (segmentPartition_flatten A d p hd)
    ν start hstart O side S_other S_hidden hp hunpred

end CanonicalSegmentExtractor
end Bridges.Segments

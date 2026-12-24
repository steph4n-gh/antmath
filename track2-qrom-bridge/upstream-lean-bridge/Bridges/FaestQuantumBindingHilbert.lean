import Shared.Quantum.Compressed.Collisions
import Shared.Probability.Product

/-!
# FAEST' Zero-QRAM Quantum Message Binding (Theorem 6.1) — End-to-End `ℂ`-Hilbert Formalization

Formalizes **Theorem 6.1 (FAEST' Quantum Message Binding)** directly over `ℂ`-Hilbert
compressed-oracle query algorithms against unmodified upstream `000017`
(`Shared.Quantum.Compressed`), with zero `sorry`, zero custom axioms, and zero representation gap
in the `ℂ`-Hilbert compressed-oracle QROM layer (evaluating directly against uniform classical
random-oracle averaging `(unif (X → Y)).ex` via upstream `probAgainst_compressed` and
`sqrt_prob_claims_le`).

## Scope Note (External `000006` Correspondence)
This module compiles inside `000017` and does not cross-import `000006` (`Potluck/Spec/Scheme.lean`,
`Potluck/Binding/Verify.lean`). Instantiating the abstract Edit C3 parameters
`(poly, grindOk, delta, z₀₁, z₀₂, x₃, ch₃, splitMu, vFixed, a₁, a₂)` and hypotheses
`(hInj, hSplitInj, hPoly)` from concrete `000006` `Ctx.verifyBits'` (fixing the non-`H₂⁰`/non-`H₂³`
hashes and restricting `X₀` from `Bits` to a `[Fintype]` bounded-length domain, noting the bound is
independent of `|X₀|`) is verified externally against `000006/lean/Potluck/Binding/Verify.lean:15-71`.

## Architecture
1. **Sharp `√(6p)` Monotone Compressed-Oracle Transition Norm (`norm₂_transition_monotone_six_p_le`):**
   Upgrades upstream `Transition.lean`'s `√(8p)` bound to `√(6p)` for EVERY finite `AddCommGroup Y`
   with zero character theory, via an elementary zero-mean orthogonal projection lemma on `ℂ^{Y × Y}`
   (`normSq_rowSum_add_diagSum_zeroMean_le`), yielding sharp `√(6p)` single-step, multi-step,
   Pascal-binomial (`sqrt_memoryProb_le_choose_six_p`), and `H₀` collision
   (`prob_collision_sharp_six_p_le`) bounds.
2. **FAEST' Degree-≤ 2 Polynomial Meeting Geometry & Edit C3:**
   Over ANY finite `[Field F]`, proves 3-point determination (`quadAt_three_points_eq`),
   at-most-2 meeting count (`card_meets_le_two`, `pr_meets_le_two_div_card`), and the Edit C3
   algebraic binding lemma (`edit_c3_xor_distinct_poly_and_agree`, plus char-2 `edit_c3_char2_eq`
   matching `000006/lean/Potluck/Binding/Verify.lean:64-70`).
3. **End-to-End `ℂ`-Hilbert Case 2 (`H_2^3` Polynomial-Collision Message Binding):**
   Proves Hockey-Stick (`hockey_stick_nat`), `Bad = PolyWin ∨ Heavy m` amplitude growth
   (`sqrt_memoryProb_bad_le`), and combines with upstream `Outputs.lean` `sqrt_prob_claims_le` (`k = 2`)
   for `faest_h3_poly_binding_hilbert_sqrt_le` and `faest_h3_poly_binding_hilbert_prob_le`
   with exact `+ √(2 / |Y|)` extraction term for ALL `q₃ ≥ 0`.
4. **Full Two-Oracle FAEST' Message-Binding Game & Superposition `either` Bonus:**
   Defines `TwoOracleAlgorithm` with arbitrary interleaved schedule, proves exact fixed-oracle
   compilations (`compileFixedH0`, `compileFixedH3`), proves `faest_prime_qmb_two_oracle_hilbert_bound`
   and its Edit C3 instantiation `faest_prime_edit_c3_qmb_two_oracle_hilbert_bound` over
   `(unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))`, and proves the matching superposition-query theorem
   `faest_prime_qmb_superposition_either_hilbert_bound` on `either (standardOracle H₀) (standardOracle H₃)`.
5. **Unconditional Concrete Real-Number `< 1/2` Certificates (`λ ∈ {128, 192, 256}`):**
   Instantiates ALL THREE models (`TwoOracleAlgorithm` `FaestMsgBindWin`, `TwoOracleAlgorithm`
   `FaestEditC3Win`, and superposition `either` `QueryAlgorithm ((X₀ × Y₀) ⊕ (X₃ × Y₃)) Out`)
   directly in `ℝ` with `ext = √(2 / 2^λ)` at `λ = 128` (`≤ 2^59, m = 60`), `λ = 192`
   (`≤ 2^91, m = 80`), and `λ = 256` (`≤ 2^122, m = 98`).
-/

noncomputable section

namespace Bridges.FaestQuantumBindingHilbert

open Classical Matrix Finset Function Shared.Quantum
open scoped Kronecker

/-! ## Part 1: Sharp `√(6p)` Monotone Compressed-Oracle Transition Norm over `ℂ` -/

section SharpSixP

section ZeroMeanProjection

variable {Y : Type} [Fintype Y]

/-- Subtracting the mean of a vector on a finite nonempty domain cannot increase its squared norm. -/
theorem normSq_zeroMean_le [Nonempty Y] (a : Ket Y) :
    let μ : ℂ := (Fintype.card Y : ℂ)⁻¹ * ∑ y, a y
    normSq (fun y => a y - μ) ≤ normSq a := by
  intro μ
  have hMne : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let a0 : Ket Y := fun y => a y - μ
  let u : Ket Y := fun _ => μ
  have hsum : ∑ y : Y, a0 y = 0 := by
    simp only [a0, μ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hMne, one_mul, sub_self]
  have horth : braket a0 u = 0 := by
    simp only [braket_def, u, ← sum_mul]
    have hstar : ∑ y : Y, star (a0 y) = 0 := by
      rw [← star_sum, hsum, star_zero]
    rw [hstar, zero_mul]
  have hsplit : a = a0 + u := by
    ext y; simp [a0, u]
  have hpyth : normSq a = normSq a0 + normSq u := by
    rw [hsplit, normSq_add, horth, Complex.zero_re, mul_zero, add_zero]
  linarith [normSq_nonneg u]

/-- Elementary zero-mean orthogonal projection inequality on `ℂ^{Y × Y}` for ANY finite
`AddCommGroup Y` (zero character theory): if `α(y) = M^{-1/2} ∑_v φ(y, v)` are the row sums,
`β(y') = M^{-1/2} ∑_v φ(y' - v, v)` are the diagonal sums, and `α°, β°` are their zero-mean parts,
then `normSq α° + normSq β° ≤ normSq φ`. -/
theorem normSq_rowSum_add_diagSum_zeroMean_le [AddCommGroup Y] (φ : Ket (Y × Y)) :
    let cM : ℂ := (√(Fintype.card Y : ℝ) : ℝ)
    let α : Ket Y := fun y => cM⁻¹ * ∑ v : Y, φ (y, v)
    let β : Ket Y := fun y' => cM⁻¹ * ∑ v : Y, φ (y' - v, v)
    let μα : ℂ := (Fintype.card Y : ℂ)⁻¹ * ∑ y : Y, α y
    let μβ : ℂ := (Fintype.card Y : ℂ)⁻¹ * ∑ y' : Y, β y'
    let α0 : Ket Y := fun y => α y - μα
    let β0 : Ket Y := fun y' => β y' - μβ
    normSq α0 + normSq β0 ≤ normSq φ := by
  intro cM α β μα μβ α0 β0
  have hMpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hMne : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsMpos : (0 : ℝ) < √(Fintype.card Y : ℝ) := Real.sqrt_pos.2 hMpos
  have hcMsq : cM * cM = (Fintype.card Y : ℂ) := by
    simp only [cM, ← Complex.ofReal_mul, Real.mul_self_sqrt hMpos.le, Complex.ofReal_natCast]
  have hcMstar : star cM = cM := Complex.conj_ofReal _
  have hcMinv_normSq : ‖cM⁻¹‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsMpos.le, inv_pow,
      Real.sq_sqrt hMpos.le]
  have hsumα0 : ∑ y : Y, α0 y = 0 := by
    simp only [α0, μα, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hMne, one_mul, sub_self]
  have hsumβ0 : ∑ y' : Y, β0 y' = 0 := by
    simp only [β0, μβ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hMne, one_mul, sub_self]
  let w₁ : Ket (Y × Y) := fun p => cM⁻¹ * α0 p.1
  let w₂ : Ket (Y × Y) := fun p => cM⁻¹ * β0 (p.1 + p.2)
  have hw₁_norm : normSq w₁ = normSq α0 := by
    simp only [normSq, w₁, Fintype.sum_prod_type, norm_mul, mul_pow, hcMinv_normSq]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  have hw₂_norm : normSq w₂ = normSq β0 := by
    simp only [normSq, w₂, Fintype.sum_prod_type, norm_mul, mul_pow, hcMinv_normSq]
    rw [sum_comm]
    have hinner (v : Y) : ∑ y : Y, (Fintype.card Y : ℝ)⁻¹ * ‖β0 (y + v)‖ ^ 2 =
        (Fintype.card Y : ℝ)⁻¹ * normSq β0 := by
      rw [← mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.addRight v) fun y => ‖β0 y‖ ^ 2
    simp only [hinner, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hMpos.ne', one_mul]
    rfl
  have hw₁₂ : braket w₁ w₂ = 0 := by
    simp only [braket_def, w₁, w₂, Fintype.sum_prod_type]
    refine sum_eq_zero fun y _ => ?_
    have hfactor : ∑ v : Y, star (cM⁻¹ * α0 y) * (cM⁻¹ * β0 (y + v)) =
        (star (cM⁻¹ * α0 y) * cM⁻¹) * ∑ v : Y, β0 (y + v) := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    have hshift : ∑ v : Y, β0 (y + v) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft y) β0).trans hsumβ0
    rw [hfactor, hshift, mul_zero]
  have hw₁φ : braket w₁ φ = (normSq α0 : ℝ) := by
    rw [← braket_self α0]
    simp only [braket_def, w₁, Fintype.sum_prod_type]
    have hstep : ∑ y : Y, ∑ v : Y, star (cM⁻¹ * α0 y) * φ (y, v) = ∑ y : Y, star (α0 y) * α y := by
      refine sum_congr rfl fun y _ => ?_
      simp only [α, mul_sum, star_mul', star_inv₀, hcMstar]
      exact sum_congr rfl fun v _ => by ring
    rw [hstep]
    have hsplit : ∑ y : Y, star (α0 y) * α y =
        (∑ y : Y, star (α0 y) * α0 y) + (∑ y : Y, star (α0 y)) * μα := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      simp only [α0]; ring
    rw [hsplit, ← star_sum, hsumα0, star_zero, zero_mul, add_zero]
  have hw₂φ : braket w₂ φ = (normSq β0 : ℝ) := by
    rw [← braket_self β0]
    let e : Y × Y ≃ Y × Y :=
      { toFun := fun p => (p.1 - p.2, p.2)
        invFun := fun p => (p.1 + p.2, p.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    have hreidx : braket w₂ φ = ∑ p : Y × Y, star (w₂ (e p)) * φ (e p) :=
      (Equiv.sum_comp e fun p => star (w₂ p) * φ p).symm
    rw [hreidx]
    simp only [e, Equiv.coe_fn_mk, w₂, sub_add_cancel, Fintype.sum_prod_type]
    have hstep : ∑ y' : Y, ∑ v : Y, star (cM⁻¹ * β0 y') * φ (y' - v, v) =
        ∑ y' : Y, star (β0 y') * β y' := by
      refine sum_congr rfl fun y' _ => ?_
      simp only [β, mul_sum, star_mul', star_inv₀, hcMstar]
      exact sum_congr rfl fun v _ => by ring
    rw [hstep]
    have hsplit : ∑ y' : Y, star (β0 y') * β y' =
        (∑ y' : Y, star (β0 y') * β0 y') + (∑ y' : Y, star (β0 y')) * μβ := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun y' _ => ?_
      simp only [β0]; ring
    rw [hsplit, ← star_sum, hsumβ0, star_zero, zero_mul, add_zero]
    rfl
  have hsum_norm : normSq (w₁ + w₂) = normSq α0 + normSq β0 := by
    rw [normSq_add, hw₁_norm, hw₂_norm, hw₁₂, Complex.zero_re, mul_zero, add_zero]
  have hsum_inner : (braket φ (w₁ + w₂)).re = normSq α0 + normSq β0 := by
    rw [re_braket_comm, braket_add_left, Complex.add_re, hw₁φ, hw₂φ,
      Complex.ofReal_re, Complex.ofReal_re]
  have hrem := normSq_nonneg (φ - (w₁ + w₂))
  rw [normSq_sub, hsum_norm, hsum_inner] at hrem
  linarith

/-- Pointwise weighted Cauchy–Schwarz inequality for four complex numbers:
`‖a + b + c + d‖² ≤ 6 ‖a‖² + 3 ‖b‖² + 3 ‖c‖² + 6 ‖d‖²`. -/
lemma norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 6 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 + 6 * ‖d‖ ^ 2 := by
  have htri : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsum : (2 * ‖a‖ - ‖b‖) ^ 2 + (2 * ‖a‖ - ‖c‖) ^ 2 + (2 * ‖d‖ - ‖b‖) ^ 2 +
      (2 * ‖d‖ - ‖c‖) ^ 2 + 2 * (‖a‖ - ‖d‖) ^ 2 + 2 * (‖b‖ - ‖c‖) ^ 2 ≥ 0 := by positivity
  linarith

end ZeroMeanProjection

section SingleCellTransition

variable {Y : Type} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

omit [DecidableEq Y] [AddCommGroup Y] in
private lemma braket_uniformCell_eq (ψ : Ket (Option Y)) :
    braket (uniformCell Y) ψ = ((√(Fintype.card Y : ℝ) : ℝ) : ℂ)⁻¹ * ∑ v : Y, ψ (some v) := by
  rw [braket_uniformCell, braket_def]
  simp only [uniformKet, Complex.ofReal_inv, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    ← mul_sum]

omit [AddCommGroup Y] in
private lemma compression_mulVec_none_eq (ψ : Ket (Option Y)) :
    (compression Y *ᵥ ψ) none = ((√(Fintype.card Y : ℝ) : ℝ) : ℂ)⁻¹ * ∑ v : Y, ψ (some v) := by
  rw [compression_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_self, uniformCell_none, sub_zero,
    mul_one, sub_sub_cancel, braket_uniformCell_eq]

omit [AddCommGroup Y] in
private lemma compression_mulVec_some_eq (ψ : Ket (Option Y)) (v : Y) :
    (compression Y *ᵥ ψ) (some v) =
      ψ (some v) + ((√(Fintype.card Y : ℝ) : ℝ) : ℂ)⁻¹ *
        (ψ none - ((√(Fintype.card Y : ℝ) : ℝ) : ℂ)⁻¹ * ∑ u : Y, ψ (some u)) := by
  rw [compression_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_of_ne (Option.some_ne_none v),
    uniformCell_some, uniformKet, Complex.ofReal_inv, zero_sub, mul_neg, sub_neg_eq_add,
    braket_uniformCell_eq]
  ring

/-- Single-cell `6p` monotone transition squared-norm bound on `Y × Option Y`. -/
theorem normSq_cell_transition_monotone_six_p_le (B : Option Y → Prop) (hBnone : ¬B none)
    (f : Ket (Y × Option Y)) (hf : ∀ y v, B (some v) → f (y, some v) = 0) :
    let g : Ket (Y × Option Y) := fun p => (compression Y *ᵥ fun c => f (p.1, c)) p.2
    let h : Ket (Y × Option Y) := fun p => g (p.1 - p.2.getD 0, p.2)
    let f' : Ket (Y × Option Y) := fun p => (compression Y *ᵥ fun c => h (p.1, c)) p.2
    normSq (proj (fun p : Y × Option Y => B p.2) *ᵥ f') ≤
      6 * (unif Y).pr (fun v => B (some v)) * normSq f := by
  intro g h f'
  have hMpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hsMpos : (0 : ℝ) < √(Fintype.card Y : ℝ) := Real.sqrt_pos.2 hMpos
  let cM : ℂ := (√(Fintype.card Y : ℝ) : ℝ)
  have hcMne : cM ≠ 0 := Complex.ofReal_ne_zero.2 hsMpos.ne'
  have hcMsq : cM * cM = (Fintype.card Y : ℂ) := by
    simp only [cM, ← Complex.ofReal_mul, Real.mul_self_sqrt hMpos.le, Complex.ofReal_natCast]
  have hcM_inv_mul : cM⁻¹ * cM⁻¹ = (Fintype.card Y : ℂ)⁻¹ := by
    rw [← mul_inv, hcMsq]
  have hcMinv_normSq : ‖cM⁻¹‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsMpos.le, inv_pow,
      Real.sq_sqrt hMpos.le]
  let fNone : Ket Y := fun y => f (y, none)
  let fSome : Ket (Y × Y) := fun p => f (p.1, some p.2)
  let s : Ket Y := fun y => cM⁻¹ * ∑ u : Y, fSome (y, u)
  let r : Ket Y := fun y => cM⁻¹ * ∑ u : Y, fSome (y - u, u)
  let μNone : ℂ := (Fintype.card Y : ℂ)⁻¹ * ∑ y : Y, fNone y
  let μs : ℂ := (Fintype.card Y : ℂ)⁻¹ * ∑ y : Y, s y
  let μr : ℂ := (Fintype.card Y : ℂ)⁻¹ * ∑ y : Y, r y
  let fNone0 : Ket Y := fun y => fNone y - μNone
  let s0 : Ket Y := fun y => s y - μs
  let r0 : Ket Y := fun y => r y - μr
  have hμeq : μs = μr := by
    simp only [μs, μr, s, r, ← mul_sum]
    congr 2
    rw [sum_comm]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    exact Equiv.sum_comp (Equiv.subRight u) fun y => fSome (y, u)
  have hg_none (y : Y) : g (y, none) = s y := compression_mulVec_none_eq _
  have hg_some (y v : Y) : g (y, some v) = fSome (y, v) + cM⁻¹ * (fNone y - s y) :=
    compression_mulVec_some_eq _ v
  have hh_none (y : Y) : h (y, none) = s y := by
    simp [h, hg_none]
  have hh_some (y v : Y) : h (y, some v) = fSome (y - v, v) + cM⁻¹ * (fNone (y - v) - s (y - v)) := by
    simp [h, hg_some]
  let t : Ket Y := fun y => cM⁻¹ * ∑ u : Y, h (y, some u)
  have ht_eq (y : Y) : t y = r0 y + μNone := by
    have h1 : t y = r y + cM⁻¹ * cM⁻¹ * (∑ u : Y, fNone (y - u) - ∑ u : Y, s (y - u)) := by
      simp only [t, hh_some, sum_add_distrib, mul_add, ← mul_sum, sum_sub_distrib]
      ring
    have hshift1 : ∑ u : Y, fNone (y - u) = ∑ w : Y, fNone w :=
      Equiv.sum_comp (Equiv.subLeft y) fNone
    have hshift2 : ∑ u : Y, s (y - u) = ∑ w : Y, s w :=
      Equiv.sum_comp (Equiv.subLeft y) s
    rw [h1, hcM_inv_mul, hshift1, hshift2, mul_sub]
    change r y + (μNone - μs) = r y - μr + μNone
    rw [hμeq]; ring
  have hf'_some {y v : Y} (hv : B (some v)) :
      f' (y, some v) = cM⁻¹ * (fNone0 (y - v) + (-s0 (y - v)) + s0 y + (-r0 y)) := by
    have hstep : f' (y, some v) = h (y, some v) + cM⁻¹ * (h (y, none) - t y) :=
      compression_mulVec_some_eq _ v
    have hzero : fSome (y - v, v) = 0 := hf (y - v) v hv
    rw [hstep, hh_some, hzero, zero_add, hh_none, ht_eq]
    simp only [fNone0, s0, r0]
    ring
  have hslice_v {v : Y} (hv : B (some v)) :
      ∑ y : Y, ‖f' (y, some v)‖ ^ 2 ≤ (6 / (Fintype.card Y : ℝ)) * normSq f := by
    have hpt (y : Y) : ‖f' (y, some v)‖ ^ 2 ≤ (Fintype.card Y : ℝ)⁻¹ *
        (6 * ‖fNone0 (y - v)‖ ^ 2 + 3 * ‖s0 (y - v)‖ ^ 2 + 3 * ‖s0 y‖ ^ 2 + 6 * ‖r0 y‖ ^ 2) := by
      rw [hf'_some hv, norm_mul, mul_pow, hcMinv_normSq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [norm_neg] using
        norm_add_four_sq_le (fNone0 (y - v)) (-s0 (y - v)) (s0 y) (-r0 y)
    have hsum1 : ∑ y : Y, ‖fNone0 (y - v)‖ ^ 2 = normSq fNone0 :=
      Equiv.sum_comp (Equiv.subRight v) fun y => ‖fNone0 y‖ ^ 2
    have hsum2 : ∑ y : Y, ‖s0 (y - v)‖ ^ 2 = normSq s0 :=
      Equiv.sum_comp (Equiv.subRight v) fun y => ‖s0 y‖ ^ 2
    have hbound1 : normSq fNone0 ≤ normSq fNone := normSq_zeroMean_le fNone
    have hbound2 : normSq s0 + normSq r0 ≤ normSq fSome :=
      normSq_rowSum_add_diagSum_zeroMean_le fSome
    have hsplit_f : normSq f = normSq fNone + normSq fSome := by
      simp only [normSq, Fintype.sum_prod_type, Fintype.sum_option, sum_add_distrib, fNone, fSome]
    calc
      ∑ y : Y, ‖f' (y, some v)‖ ^ 2
          ≤ ∑ y : Y, (Fintype.card Y : ℝ)⁻¹ *
              (6 * ‖fNone0 (y - v)‖ ^ 2 + 3 * ‖s0 (y - v)‖ ^ 2 +
                3 * ‖s0 y‖ ^ 2 + 6 * ‖r0 y‖ ^ 2) := sum_le_sum fun y _ => hpt y
      _ = (Fintype.card Y : ℝ)⁻¹ *
            (6 * normSq fNone0 + 3 * normSq s0 + 3 * normSq s0 + 6 * normSq r0) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hsum1, hsum2]
          rfl
      _ ≤ (Fintype.card Y : ℝ)⁻¹ * (6 * (normSq fNone + normSq fSome)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = (6 / (Fintype.card Y : ℝ)) * normSq f := by
          rw [hsplit_f, div_eq_mul_inv]; ring
  have hlhs : normSq (proj (fun p : Y × Option Y => B p.2) *ᵥ f') =
      ∑ v ∈ univ.filter (fun v : Y => B (some v)), ∑ y : Y, ‖f' (y, some v)‖ ^ 2 := by
    rw [← outcomeProb_eq_normSq, outcomeProb_eq_sum_snd, Fintype.sum_option]
    have hnone : outcomeProb (fun y : Y => f' (y, none)) (fun _ => B none) = 0 := by
      simp [outcomeProb, hBnone]
    rw [hnone, zero_add, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : B (some v) <;> simp [outcomeProb, hv]
  rw [hlhs, pr_unif]
  calc
    ∑ v ∈ univ.filter (fun v : Y => B (some v)), ∑ y : Y, ‖f' (y, some v)‖ ^ 2
        ≤ ∑ _v ∈ univ.filter (fun v : Y => B (some v)),
            (6 / (Fintype.card Y : ℝ)) * normSq f :=
        sum_le_sum fun v hv => hslice_v (mem_filter.1 hv).2
    _ = ((univ.filter (fun v : Y => B (some v))).card : ℝ) *
          ((6 / (Fintype.card Y : ℝ)) * normSq f) := by
        rw [sum_const, nsmul_eq_mul]
    _ = 6 * (((univ.filter (fun v : Y => B (some v))).card : ℝ) / Fintype.card Y) * normSq f := by
        ring

end SingleCellTransition

section GlobalTransition

variable {X Y Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- **Sharp `√(6p)` Monotone Compressed-Oracle Transition Norm over `ℂ`:**
Upgrades `000017`'s `norm₂_transition_le` (`√(8p)`) to `√(6p)` for EVERY finite `AddCommGroup Y`
and EVERY monotone (empty-cell-safe) property `P`, with zero character theory. -/
theorem norm₂_transition_monotone_six_p_le {P : Database X Y → Prop} {p : ℝ}
    {φ : Ket ((X × Y) × Database X Y)}
    (h : ∀ z, φ z ≠ 0 → ¬P z.2 ∧ ¬P (update z.2 z.1.1 none) ∧ cellSensitivity P z.1.1 z.2 ≤ p) :
    ‖proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressedQuery X Y *ᵥ φ‖₂ ≤
      √(6 * p) * ‖φ‖₂ := by
  apply norm₂_le_sqrt_mul
  have hnorm_sum (Ψ : Ket ((X × Y) × Database X Y)) :
      ∑ x : X, ∑ D : Database X Y,
        normSq (fun q : Y × Option Y => Ψ ((x, q.1), update D x q.2)) =
        Fintype.card (Option Y) * normSq Ψ := by
    have hx (x : X) :
        ∑ D : Database X Y, normSq (fun q : Y × Option Y => Ψ ((x, q.1), update D x q.2)) =
          Fintype.card (Option Y) * ∑ y : Y, normSq (fun D : Database X Y => Ψ ((x, y), D)) := by
      simp only [normSq_eq_sum_fst]
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun y _ => sum_normSq_update x (fun D => Ψ ((x, y), D))
    simp only [hx, ← mul_sum]
    congr 1
    simp only [normSq_eq_sum_fst, Fintype.sum_prod_type]
  have hstep_sum :
      ∑ x : X, ∑ D : Database X Y,
        normSq (fun q : Y × Option Y =>
          (proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressedQuery X Y *ᵥ φ)
            ((x, q.1), update D x q.2)) ≤
      (6 * p) * ∑ x : X, ∑ D : Database X Y,
        normSq (fun q : Y × Option Y => φ ((x, q.1), update D x q.2)) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun D _ => ?_
    let f : Ket (Y × Option Y) := fun q => φ ((x, q.1), update D x q.2)
    let g : Ket (Y × Option Y) := fun q => (compression Y *ᵥ fun c => f (q.1, c)) q.2
    let hvec : Ket (Y × Option Y) := fun q => g (q.1 - q.2.getD 0, q.2)
    let f' : Ket (Y × Option Y) := fun q => (compression Y *ᵥ fun c => hvec (q.1, c)) q.2
    have hEq (q : Y × Option Y) :
        (proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressedQuery X Y *ᵥ φ)
          ((x, q.1), update D x q.2) =
        (proj (fun r : Y × Option Y => P (update D x r.2)) *ᵥ f') q := by
      have h1 (y : Y) (c : Option Y) :
          (compressQueried X Y *ᵥ φ) ((x, y), update D x c) = g (y, c) := by
        rw [compressQueried_mulVec, onCell_mulVec_update]
      have h2 (y : Y) (c : Option Y) :
          (readDatabase X Y *ᵥ compressQueried X Y *ᵥ φ) ((x, y), update D x c) = hvec (y, c) := by
        simp only [readDatabase_mulVec, update_self, h1]
        rfl
      have h3 (y : Y) (c : Option Y) :
          (compressedQuery X Y *ᵥ φ) ((x, y), update D x c) = f' (y, c) := by
        simp only [compressedQuery, ← mulVec_mulVec, compressQueried_mulVec, onCell_mulVec_update]
        exact congrFun (congrArg (compression Y *ᵥ ·) (funext fun c' => h2 y c')) c
      rw [proj_mulVec, proj_mulVec, h3]
    have hfun : (fun q : Y × Option Y =>
        (proj (fun z : (X × Y) × Database X Y => P z.2) *ᵥ compressedQuery X Y *ᵥ φ)
          ((x, q.1), update D x q.2)) =
        proj (fun r : Y × Option Y => P (update D x r.2)) *ᵥ f' := funext hEq
    rw [hfun]
    by_cases hzero : ∀ q, f q = 0
    · have hg0 : ∀ q, g q = 0 := fun q => by
        have hslice : (fun c => f (q.1, c)) = 0 := funext fun c => hzero (q.1, c)
        simp [g, hslice]
      have hh0 : ∀ q, hvec q = 0 := fun q => hg0 _
      have hf'0 : f' = 0 := funext fun q => by
        have hslice : (fun c => hvec (q.1, c)) = 0 := funext fun c => hh0 (q.1, c)
        simp [f', hslice]
      have hf0 : f = 0 := funext hzero
      change normSq (proj (fun r : Y × Option Y => P (update D x r.2)) *ᵥ f') ≤ 6 * p * normSq f
      simp [hf'0, hf0]
    · push Not at hzero
      obtain ⟨q₀, hq₀⟩ := hzero
      have hinfo := h ((x, q₀.1), update D x q₀.2) hq₀
      have hBnone : ¬P (update D x none) := by
        simpa only [update_idem] using hinfo.2.1
      have hsens : (unif Y).pr (fun v => P (update D x (some v))) ≤ p := by
        have hcs := hinfo.2.2
        rw [cellSensitivity_update, cellSensitivity_of_not hBnone] at hcs
        exact hcs
      have hsupp : ∀ y v, P (update D x (some v)) → f (y, some v) = 0 := by
        intro y v hPv
        by_contra hne
        exact (h ((x, y), update D x (some v)) hne).1 hPv
      have hcell := normSq_cell_transition_monotone_six_p_le
        (fun c => P (update D x c)) hBnone f hsupp
      exact hcell.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsens (by norm_num)) (normSq_nonneg f))
  rw [hnorm_sum, hnorm_sum] at hstep_sum
  have hcardpos : (0 : ℝ) < Fintype.card (Option Y) := Nat.cast_pos.2 Fintype.card_pos
  rw [mul_left_comm] at hstep_sum
  exact le_of_mul_le_mul_left hstep_sum hcardpos

/-- Multi-step sharp `√(6p)` database-property amplitude bound for monotone properties. -/
theorem sqrt_memoryProb_compressed_monotone_le (A : QueryAlgorithm (X × Y) Out)
    {P : Database X Y → Prop} {p : ℕ → ℝ} {q : ℕ}
    (empty : ¬P Database.empty)
    (mono : ∀ D x, ¬P D → ¬P (update D x none))
    (h : ∀ t < q, ∀ D : Database X Y, D.size ≤ t → ¬P D → ∀ x, cellSensitivity P x D ≤ p t) :
    √(A.memoryProb (compressedOracle X Y) q P) ≤ ∑ t ∈ range q, √(6 * p t) := by
  have start : outcomeProb (ket Database.empty) P = 0 := by
    rw [outcomeProb_ket, ite_eq_right empty]
  refine (A.sqrt_memoryProb_le isValid_compressedOracle compressedOracle_staysIn
    (ε := fun t => √(6 * p t)) (fun _ => Real.sqrt_nonneg _) fun t ht φ hφ => ?_).trans_eq
    (by rw [start, Real.sqrt_zero, zero_add])
  refine (norm₂_transition_monotone_six_p_le (p := p t) fun z hz => ?_).trans
    (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ φ) (Real.sqrt_nonneg _))
  obtain ⟨hP, hz⟩ := of_proj_mulVec_ne_zero hz
  exact ⟨hP, mono z.2 z.1.1 hP, h t ht _ (memoryIn_basisSpan.1 hφ z hz) hP _⟩

/-- Single-step sharp `√(6p)` `R → P` transition bound for monotone properties. -/
theorem sqrt_memoryProb_compressed_succ_monotone_le (A : QueryAlgorithm (X × Y) Out)
    {P R : Database X Y → Prop} {p : ℝ} {t : ℕ}
    (mono : ∀ D x, ¬P D → ¬P (update D x none))
    (near : ∀ D : Database X Y, D.size ≤ t → ¬P D → R D → ∀ x, cellSensitivity P x D ≤ p)
    (far : ∀ D : Database X Y, D.size ≤ t → ¬P D → ¬R D → ∀ x c, ¬P (update D x c)) :
    √(A.memoryProb (compressedOracle X Y) (t + 1) P) ≤
      √(A.memoryProb (compressedOracle X Y) t P) +
        √(6 * p) * √(A.memoryProb (compressedOracle X Y) t R) := by
  refine A.sqrt_memoryProb_succ_le isValid_compressedOracle compressedOracle_staysIn
    (Real.sqrt_nonneg _) fun φ hφ => ?_
  have part (Q : Database X Y → Prop) (r : ℝ)
      (hQ : ∀ D : Database X Y, D.size ≤ t → ¬P D → Q D → ∀ x, cellSensitivity P x D ≤ r) :=
    (norm₂_transition_monotone_six_p_le (P := P) (p := r)
      (φ := proj (fun z : (X × Y) × Database X Y => ¬P z.2) *ᵥ
        proj (fun z : (X × Y) × Database X Y => Q z.2) *ᵥ φ) fun z hz => by
        obtain ⟨hP, hz⟩ := of_proj_mulVec_ne_zero hz
        obtain ⟨hQ', hz⟩ := of_proj_mulVec_ne_zero hz
        exact ⟨hP, mono z.2 z.1.1 hP, hQ _ (memoryIn_basisSpan.1 hφ z hz) hP hQ' _⟩).trans
      (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ _) (Real.sqrt_nonneg _))
  have fromFar := part (fun D => ¬R D) 0 fun D hD hP hR x =>
    ((cellSensitivity_of_not (far D hD hP hR x _)).trans
      (Law.pr_eq_zero _ fun _ => far D hD hP hR x _)).le
  rw [mul_zero, Real.sqrt_zero, zero_mul] at fromFar
  conv_lhs =>
    rw [← proj_mulVec_add_not (fun z : (X × Y) × Database X Y => R z.2) φ,
      mulVec_add, mulVec_add, mulVec_add]
  exact ((norm₂_add_le _ _).trans (add_le_add (part R p near) fromFar)).trans_eq (add_zero _)

/-- Sharp `√(6p)` Pascal-binomial amplitude bound for monotone database counts:
`√(A.memoryProb (compressedOracle X Y) q (k ≤ count ·)) ≤ C(q, k) * √(6 * p) ^ k`. -/
theorem sqrt_memoryProb_le_choose_six_p (A : QueryAlgorithm (X × Y) Out)
    (count : Database X Y → ℕ)
    (empty : count Database.empty = 0)
    (mono : ∀ D x, count (update D x none) ≤ count D)
    (step : ∀ D x c, count (update D x c) ≤ count D + 1)
    {p : ℝ} {q : ℕ}
    (h : ∀ D : Database X Y, D.size < q → ∀ x, cellSensitivity (count D + 1 ≤ count ·) x D ≤ p)
    (k : ℕ) :
    √(A.memoryProb (compressedOracle X Y) q (k ≤ count ·)) ≤ q.choose k * √(6 * p) ^ k := by
  have base (n : ℕ) :
      √(A.memoryProb (compressedOracle X Y) n (0 ≤ count ·)) ≤ n.choose 0 * √(6 * p) ^ 0 :=
    (Real.sqrt_le_sqrt (A.memoryProb_le_one isValid_compressedOracle n _)).trans_eq (by simp)
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => exact base 0
    | succ k => rw [QueryAlgorithm.memoryProb_zero, outcomeProb_ket]; simp [empty]
  | succ q ih =>
    cases k with
    | zero => exact base _
    | succ k =>
      have ih' := ih fun D hD => h D (Nat.lt_succ_of_lt hD)
      refine (sqrt_memoryProb_compressed_succ_monotone_le A
        (P := (k + 1 ≤ count ·)) (R := (k ≤ count ·)) (p := p)
        (fun D x hP hP' => hP (hP'.trans (mono D x)))
        (fun D hD hP hR => by
          obtain rfl : count D = k := by omega
          exact h D (Nat.lt_succ_of_le hD))
        (fun D _ _ hR x c hP => hR (by have := step D x c; omega))).trans ?_
      refine (add_le_add (ih' (k + 1))
        (mul_le_mul_of_nonneg_left (ih' k) (Real.sqrt_nonneg _))).trans_eq ?_
      rw [Nat.choose_succ_succ', Nat.cast_add]; ring

/-- Elementary discrete integral bound (no calculus): `∑ t < q, √t ≤ (2 / 3) * q * √q`. -/
theorem sum_sqrt_range_le (q : ℕ) :
    ∑ t ∈ range q, √(t : ℝ) ≤ (2 / 3 : ℝ) * (q : ℝ) * √(q : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1 : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    have hsq : ((2 * (q : ℝ) + 3) * √(q : ℝ)) ^ 2 ≤ (2 * ((q : ℝ) + 1) * √((q : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hq1]
      nlinarith
    have hstep : (2 * (q : ℝ) + 3) * √(q : ℝ) ≤ 2 * ((q : ℝ) + 1) * √((q : ℝ) + 1) :=
      le_of_sq_le_sq hsq (by positivity)
    push_cast
    linarith

/-- **Sharp `√(6p)` Collision Bound over `ℂ`:**
Upgrades upstream `Collisions.lean`'s `8 (q + 1)³ / |Y|` to
`((2 / 3) * √(6 * q³ / |Y|) + 2 * √(2 / |Y|))²` (asymptotic constant `8/3` instead of `8`). -/
theorem prob_collision_sharp_six_p_le (A : QueryAlgorithm (X × Y) (X × X)) :
    (unif (X → Y)).ex (fun H => A.prob (standardOracle H) fun o => o.1 ≠ o.2 ∧ H o.1 = H o.2) ≤
      ((2 / 3 : ℝ) * √(6 * (A.queries : ℝ) ^ 3 / Fintype.card Y) +
        2 * √(2 / Fintype.card Y)) ^ 2 := by
  have value (c : Option Y) : (unif Y).pr (fun y => c = some y) ≤ 1 / Fintype.card Y :=
    (Law.pr_mono _ fun y hy => by simp [hy]).trans (pr_unif_eq (c.getD 0)).le
  have output := A.sqrt_prob_relation_le
    (fun o D => ∃ y, o.1 ≠ o.2 ∧ D o.1 = some y ∧ D o.2 = some y)
    (fun o => {o.1, o.2}) (k := 2) (p := 1 / Fintype.card Y) (fun _ => card_le_two)
    (fun o x hx D => by
      rcases mem_insert.1 hx with rfl | hx
      · rw [cellSensitivity_of_not (by simp)]
        exact (Law.pr_mono _ fun y ⟨v, ne, h₁, h₂⟩ => by
          rw [update_self] at h₁; rwa [update_of_ne ne.symm, ← h₁] at h₂).trans (value (D o.2))
      · rw [mem_singleton.1 hx, cellSensitivity_of_not (by simp)]
        exact (Law.pr_mono _ fun y ⟨v, ne, h₁, h₂⟩ => by
          rw [update_self] at h₂; rwa [update_of_ne ne, ← h₂] at h₁).trans (value (D o.1)))
    (fun o x hx D c => by
      rw [update_of_ne fun e => hx (by simp [e]), update_of_ne fun e => hx (by simp [e])])
  have hmono : ∀ (D : Database X Y) (x : X),
      ¬D.HasCollision → ¬Database.HasCollision (update D x none) := by
    intro D x hD ⟨a, b, y, ne, ha, hb⟩
    have hax : a ≠ x := by rintro rfl; simp at ha
    have hbx : b ≠ x := by rintro rfl; simp at hb
    rw [update_of_ne hax] at ha
    rw [update_of_ne hbx] at hb
    exact hD ⟨a, b, y, ne, ha, hb⟩
  have hdb_mem := sqrt_memoryProb_compressed_monotone_le A
    (P := Database.HasCollision) (p := fun t => (t : ℝ) / Fintype.card Y) (q := A.queries)
    (by simp [Database.HasCollision, Database.empty]) hmono fun _ _ _ size hD x =>
      (cellSensitivity_hasCollision_le hD x).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.2 size) (Nat.cast_nonneg _))
  have hsum_eq :
      ∑ t ∈ range A.queries, √(6 * ((t : ℝ) / Fintype.card Y)) ≤
        (2 / 3 : ℝ) * √(6 * (A.queries : ℝ) ^ 3 / Fintype.card Y) := by
    have hterm (t : ℕ) :
        √(6 * ((t : ℝ) / Fintype.card Y)) = √(6 / (Fintype.card Y : ℝ)) * √(t : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hq_nonneg : (0 : ℝ) ≤ A.queries := Nat.cast_nonneg _
    calc
      ∑ t ∈ range A.queries, √(6 * ((t : ℝ) / Fintype.card Y))
          = √(6 / (Fintype.card Y : ℝ)) * ∑ t ∈ range A.queries, √(t : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => hterm t
      _ ≤ √(6 / (Fintype.card Y : ℝ)) * ((2 / 3 : ℝ) * (A.queries : ℝ) * √(A.queries : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_range_le A.queries) (Real.sqrt_nonneg _)
      _ = (2 / 3 : ℝ) * √(6 * (A.queries : ℝ) ^ 3 / Fintype.card Y) := by
          have hq3 : (A.queries : ℝ) * √(A.queries : ℝ) = √((A.queries : ℝ) ^ 3) := by
            rw [show (A.queries : ℝ) ^ 3 = (A.queries : ℝ) ^ 2 * (A.queries : ℝ) by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_nonneg]
          rw [show √(6 / (Fintype.card Y : ℝ)) * ((2 / 3 : ℝ) * (A.queries : ℝ) * √(A.queries : ℝ)) =
            (2 / 3 : ℝ) * (√(6 / (Fintype.card Y : ℝ)) * ((A.queries : ℝ) * √(A.queries : ℝ))) by
              ring, hq3, ← Real.sqrt_mul (by positivity)]
          congr 2; ring
  have hdb := ((Real.sqrt_le_sqrt (A.databaseProb_le_memoryProb (P := Database.HasCollision)
    (R := fun o D => ∃ y, o.1 ≠ o.2 ∧ D o.1 = some y ∧ D o.2 = some y) fun o D h =>
      ⟨o.1, o.2, h⟩)).trans hdb_mem).trans hsum_eq
  have hcomb :
      √((unif (X → Y)).ex fun H => A.prob (standardOracle H)
        (fun o => ∃ y, o.1 ≠ o.2 ∧ (some ∘ H) o.1 = some y ∧ (some ∘ H) o.2 = some y)) ≤
        (2 / 3 : ℝ) * √(6 * (A.queries : ℝ) ^ 3 / Fintype.card Y) + 2 * √(2 / Fintype.card Y) := by
    have h := output.trans (add_le_add hdb le_rfl)
    simpa only [Nat.cast_ofNat, mul_one_div] using h
  have hsq := (Real.sqrt_le_iff.1 hcomb).2
  exact (Law.ex_mono _ fun H => A.prob_mono _ fun o ho =>
    ⟨H o.1, ho.1, rfl, congrArg some ho.2.symm⟩).trans hsq

end GlobalTransition

end SharpSixP

/-! ## Part 2: FAEST' Degree-≤ 2 Polynomial Meeting Geometry & Edit C3 -/

section PolyGeometry

/-- Degree-≤ 2 polynomial `(a₀, a₁, a₂)` over a field `F`, representing `a₀ + a₁ X + a₂ X²`. -/
abbrev Quad (F : Type) : Type := F × F × F

/-- Evaluation of `φ = (a₀, a₁, a₂)` at `x : F`. -/
def quadAt {F : Type} [Add F] [Mul F] (φ : Quad F) (x : F) : F :=
  φ.1 + φ.2.1 * x + φ.2.2 * (x * x)

/-- Two distinct degree-≤ 2 polynomials meet at a grind-valid challenge `y : Y`. -/
def meets {Y F : Type} [Add F] [Mul F] (grindOk : Y → Bool) (delta : Y → F)
    (φ ψ : Quad F) (y : Y) : Prop :=
  φ ≠ ψ ∧ grindOk y = true ∧ quadAt φ (delta y) = quadAt ψ (delta y)

lemma meets_symm {Y F : Type} [Add F] [Mul F] {grindOk : Y → Bool} {delta : Y → F}
    {φ ψ : Quad F} {y : Y} (h : meets grindOk delta φ ψ y) :
    meets grindOk delta ψ φ y :=
  ⟨h.1.symm, h.2.1, h.2.2.symm⟩

/-- Two degree-≤ 2 polynomials over any field `F` agreeing at three distinct points are equal. -/
theorem quadAt_three_points_eq {F : Type} [Field F] {φ ψ : Quad F} {x y z : F}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : quadAt φ x = quadAt ψ x) (hy : quadAt φ y = quadAt ψ y)
    (hz : quadAt φ z = quadAt ψ z) : φ = ψ := by
  obtain ⟨a, b, c⟩ := φ
  obtain ⟨a', b', c'⟩ := ψ
  simp only [quadAt] at hx hy hz
  have hxy : x - y ≠ 0 := sub_ne_zero.2 xy
  have hxz : x - z ≠ 0 := sub_ne_zero.2 xz
  have hyz : y - z ≠ 0 := sub_ne_zero.2 yz
  have h1 : (x - y) * ((b - b') + (c - c') * (x + y)) = 0 := by
    linear_combination hx - hy
  have h2 : (x - z) * ((b - b') + (c - c') * (x + z)) = 0 := by
    linear_combination hx - hz
  have h1' : (b - b') + (c - c') * (x + y) = 0 := (mul_eq_zero.1 h1).resolve_left hxy
  have h2' : (b - b') + (c - c') * (x + z) = 0 := (mul_eq_zero.1 h2).resolve_left hxz
  have hc0 : (c - c') * (y - z) = 0 := by linear_combination h1' - h2'
  have hc : c = c' := sub_eq_zero.1 ((mul_eq_zero.1 hc0).resolve_right hyz)
  subst hc
  have hb : b = b' := sub_eq_zero.1 (by linear_combination h1')
  subst hb
  have ha : a = a' := sub_eq_zero.1 (by linear_combination hx)
  subst ha
  rfl

/-- At most 2 grind-valid values `y : Y` cause two distinct degree-≤ 2 polynomials to meet. -/
theorem card_meets_le_two {Y F : Type} [Field F] [Fintype Y]
    (grindOk : Y → Bool) (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (φ ψ : Quad F) :
    (Finset.univ.filter fun y => meets grindOk delta φ ψ y).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩ := Finset.two_lt_card.1 hgt
  have hm₁ := (mem_filter.1 hy₁).2
  have hm₂ := (mem_filter.1 hy₂).2
  have hm₃ := (mem_filter.1 hy₃).2
  have hd12 : delta y₁ ≠ delta y₂ := fun e => h12 (hInj y₁ y₂ hm₁.2.1 hm₂.2.1 e)
  have hd13 : delta y₁ ≠ delta y₃ := fun e => h13 (hInj y₁ y₃ hm₁.2.1 hm₃.2.1 e)
  have hd23 : delta y₂ ≠ delta y₃ := fun e => h23 (hInj y₂ y₃ hm₂.2.1 hm₃.2.1 e)
  exact hm₁.1 (quadAt_three_points_eq hd12 hd13 hd23 hm₁.2.2 hm₂.2.2 hm₃.2.2)

/-- Uniform probability that `φ` and `ψ` meet at a random `y : Y` is at most `2 / |Y|`. -/
theorem pr_meets_le_two_div_card {Y F : Type} [Field F] [Fintype Y] [Nonempty Y]
    (grindOk : Y → Bool) (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (φ ψ : Quad F) :
    (unif Y).pr (meets grindOk delta φ ψ) ≤ 2 / Fintype.card Y := by
  rw [pr_unif]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast card_meets_le_two grindOk delta hInj φ ψ) (Nat.cast_nonneg _)

/-- Edit C3 quadratic polynomial determined by fixed QuickSilver verifier target `v`,
signature scalars `(a₁, a₂)`, challenge `Δ`, and message-digest halves `(μ₀, μ₁)`. -/
def editC3Poly {F : Type} [Ring F] (v a₁ a₂ Δ μ₀ μ₁ : F) : Quad F :=
  (v - (a₁ + μ₀) * Δ - (a₂ + μ₁) * (Δ * Δ), a₁ + μ₀, a₂ + μ₁)

/-- **Edit C3 Algebraic Binding Lemma:**
Over any field `F`, shifting `(a₁, a₂)` by distinct digest halves `(μ₀, μ₁) ≠ (μ₀', μ₁')`
while `a₀` is fixed by the QuickSilver verifier equation at `Δ` yields two distinct
degree-≤ 2 polynomials that evaluate to the same value `v` at `Δ`. -/
theorem edit_c3_xor_distinct_poly_and_agree {F : Type} [Field F]
    (v a₁ a₂ Δ μ₀ μ₁ μ₀' μ₁' : F) (hne : (μ₀, μ₁) ≠ (μ₀', μ₁')) :
    editC3Poly v a₁ a₂ Δ μ₀ μ₁ ≠ editC3Poly v a₁ a₂ Δ μ₀' μ₁' ∧
      quadAt (editC3Poly v a₁ a₂ Δ μ₀ μ₁) Δ = quadAt (editC3Poly v a₁ a₂ Δ μ₀' μ₁') Δ := by
  constructor
  · intro heq
    apply hne
    have h1 : a₁ + μ₀ = a₁ + μ₀' := congrArg (fun p : Quad F => p.2.1) heq
    have h2 : a₂ + μ₁ = a₂ + μ₁' := congrArg (fun p : Quad F => p.2.2) heq
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)
  · simp only [editC3Poly, quadAt]
    ring

/-- Characteristic-2 correspondence matching `000006/lean/Potluck/Binding/Verify.lean:64-70`
(implicit evaluation `quadAt (...) Δ = v` at lines 64–65; expanded char-2 sum at lines 68–70). -/
theorem edit_c3_char2_eq {F : Type} [Field F] [CharP F 2] (v a₁ a₂ Δ μ₀ μ₁ : F) :
    editC3Poly v a₁ a₂ Δ μ₀ μ₁ =
      (v + (a₁ + μ₀) * Δ + (a₂ + μ₁) * (Δ * Δ), a₁ + μ₀, a₂ + μ₁) := by
  have hneg (x : F) : -x = x := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hadd : x + x = 0 := by
      calc x + x = (2 : F) * x := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left hadd).symm
  simp only [editC3Poly, sub_eq_add_neg, hneg]

end PolyGeometry

/-! ## Part 3: End-to-End `ℂ`-Hilbert Case 2 (`H_2^3` Polynomial-Collision Message Binding) -/

section Case2PolyBinding

variable {X Y F Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Field F] [Fintype F]

/-- Number of entries `x` in database `D` whose polynomial `poly x` meets `φ` at `D x`. -/
def meetsCount (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (φ : Quad F) (D : Database X Y) : ℕ :=
  (Finset.univ.filter fun x : X => ∃ y, D x = some y ∧ meets grindOk delta φ (poly x) y).card

/-- Some polynomial `φ : Quad F` already has at least `m` meeting entries in `D`. -/
def Heavy (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (m : ℕ) (D : Database X Y) : Prop :=
  ∃ φ : Quad F, m ≤ meetsCount poly grindOk delta φ D

/-- Database `D` contains two distinct entries with the same output `y` whose polynomials meet at `y`. -/
def PolyWin (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F) (D : Database X Y) : Prop :=
  ∃ x₁ x₂ y, x₁ ≠ x₂ ∧ D x₁ = some y ∧ D x₂ = some y ∧
    meets grindOk delta (poly x₁) (poly x₂) y

/-- Combined Case-2 bad database predicate: either a polynomial-collision witness or an `m`-heavy
polynomial exists in `D`. -/
def Bad (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (m : ℕ) (D : Database X Y) : Prop :=
  PolyWin poly grindOk delta D ∨ Heavy poly grindOk delta m D

/-- Hockey-Stick binomial identity: for `1 ≤ m`, `∑ t < q, C(t, m - 1) = C(q, m)`. -/
theorem hockey_stick_nat (q m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ range q, t.choose (m - 1) = q.choose m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    exact (sqrt_add_le_add_sqrt ha0 hs0).trans
      (add_le_add le_rfl (ih fun i hi => hf i (mem_insert_of_mem hi)))

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype F] in
private lemma meetsCount_empty (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (φ : Quad F) : meetsCount poly grindOk delta φ (Database.empty : Database X Y) = 0 := by
  simp [meetsCount, Database.empty]

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype F] in
private lemma meetsCount_update_none_le (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (φ : Quad F) (D : Database X Y) (x : X) :
    meetsCount poly grindOk delta φ (update D x none) ≤ meetsCount poly grindOk delta φ D := by
  refine card_le_card fun z hz => ?_
  rw [mem_filter] at hz ⊢
  refine ⟨mem_univ z, ?_⟩
  obtain ⟨y, hy, hmeet⟩ := hz.2
  have hzx : z ≠ x := by rintro rfl; simp at hy
  rw [update_of_ne hzx] at hy
  exact ⟨y, hy, hmeet⟩

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype F] in
private lemma meetsCount_update_le_succ (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (φ : Quad F) (D : Database X Y) (x : X) (c : Option Y) :
    meetsCount poly grindOk delta φ (update D x c) ≤ meetsCount poly grindOk delta φ D + 1 := by
  refine (card_le_card fun z hz => ?_).trans (card_insert_le x _)
  by_cases hzx : z = x
  · simp [hzx]
  · rw [mem_insert]
    right
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ z, ?_⟩
    obtain ⟨y, hy, hmeet⟩ := hz.2
    rw [update_of_ne hzx] at hy
    exact ⟨y, hy, hmeet⟩

omit [DecidableEq Y] [Fintype F] in
private lemma cellSensitivity_meetsCount_le (poly : X → Quad F) (grindOk : Y → Bool)
    (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (φ : Quad F) (D : Database X Y) (x : X) :
    cellSensitivity (meetsCount poly grindOk delta φ D + 1 ≤ meetsCount poly grindOk delta φ ·) x D ≤
      2 / Fintype.card Y := by
  have hnot_none : ¬(meetsCount poly grindOk delta φ D + 1 ≤
      meetsCount poly grindOk delta φ (update D x none)) := by
    have := meetsCount_update_none_le poly grindOk delta φ D x
    omega
  rw [cellSensitivity_of_not hnot_none]
  refine (Law.pr_mono _ fun y hy => ?_).trans
    (pr_meets_le_two_div_card grindOk delta hInj φ (poly x))
  by_contra hnotmeet
  have hsub : (Finset.univ.filter fun z : X =>
      ∃ v, update D x (some y) z = some v ∧ meets grindOk delta φ (poly z) v) ⊆
      (Finset.univ.filter fun z : X =>
      ∃ v, D z = some v ∧ meets grindOk delta φ (poly z) v) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    refine ⟨mem_univ z, ?_⟩
    obtain ⟨v, hv, hm⟩ := hz.2
    by_cases hzx : z = x
    · subst hzx
      rw [update_self] at hv
      cases hv
      exact (hnotmeet hm).elim
    · rw [update_of_ne hzx] at hv
      exact ⟨v, hv, hm⟩
  have hle : meetsCount poly grindOk delta φ (update D x (some y)) ≤
      meetsCount poly grindOk delta φ D := card_le_card hsub
  omega

omit [Fintype X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype F] in
private lemma polyWin_monotone (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (D : Database X Y) (x : X) (hD : ¬PolyWin poly grindOk delta D) :
    ¬PolyWin poly grindOk delta (update D x none) := by
  rintro ⟨x₁, x₂, y, hne, h1, h2, hmeet⟩
  have hx1 : x₁ ≠ x := by rintro rfl; simp at h1
  have hx2 : x₂ ≠ x := by rintro rfl; simp at h2
  rw [update_of_ne hx1] at h1
  rw [update_of_ne hx2] at h2
  exact hD ⟨x₁, x₂, y, hne, h1, h2, hmeet⟩

omit [Fintype F] in
private lemma cellSensitivity_polyWin_of_not_bad_le (poly : X → Quad F) (grindOk : Y → Bool)
    (delta : Y → F) {m : ℕ} (hm : 1 ≤ m) {D : Database X Y}
    (hD : ¬Bad poly grindOk delta m D) (x : X) :
    cellSensitivity (PolyWin poly grindOk delta) x D ≤ (m - 1 : ℝ) / Fintype.card Y := by
  have hnotWin : ¬PolyWin poly grindOk delta D := fun h => hD (.inl h)
  have hnotHeavy : ¬Heavy poly grindOk delta m D := fun h => hD (.inr h)
  have hcount : meetsCount poly grindOk delta (poly x) D ≤ m - 1 := by
    have hlt : meetsCount poly grindOk delta (poly x) D < m :=
      Nat.lt_of_not_ge fun hge => hnotHeavy ⟨poly x, hge⟩
    omega
  rw [cellSensitivity_of_not (polyWin_monotone poly grindOk delta D x hnotWin)]
  let S : Finset X :=
    Finset.univ.filter fun z : X => ∃ v, D z = some v ∧ meets grindOk delta (poly x) (poly z) v
  have hS_card : S.card ≤ m - 1 := hcount
  let vals : Finset Y := S.image fun z => (D z).getD 0
  have hvals_card : vals.card ≤ m - 1 := card_image_le.trans hS_card
  have hmem : ∀ y, PolyWin poly grindOk delta (update D x (some y)) → y ∈ vals := by
    rintro y ⟨a, b, v, hab, ha, hb, hmeet⟩
    by_cases hax : a = x
    · subst hax
      rw [update_self] at ha
      obtain rfl : y = v := Option.some.inj ha
      rw [update_of_ne hab.symm] at hb
      refine mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ b, ⟨y, hb, hmeet⟩⟩, ?_⟩
      simp [hb]
    · rw [update_of_ne hax] at ha
      by_cases hbx : b = x
      · subst hbx
        rw [update_self] at hb
        obtain rfl : y = v := Option.some.inj hb
        refine mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ a, ⟨y, ha, meets_symm hmeet⟩⟩, ?_⟩
        simp [ha]
      · rw [update_of_ne hbx] at hb
        exact (hnotWin ⟨a, b, v, hab, ha, hb, hmeet⟩).elim
  calc
    (unif Y).pr (fun y => PolyWin poly grindOk delta (update D x (some y)))
        ≤ (unif Y).pr (· ∈ vals) := Law.pr_mono _ hmem
    _ = (vals.card : ℝ) / Fintype.card Y := pr_unif_mem vals
    _ ≤ (m - 1 : ℝ) / Fintype.card Y := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hnat : (vals.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.2 hvals_card
        rwa [Nat.cast_sub hm, Nat.cast_one] at hnat

private lemma outcomeProb_exists_le_sum {ι α : Type} [Fintype ι] [Fintype α]
    (Ψ : Ket ι) (E : α → ι → Prop) :
    outcomeProb Ψ (fun i => ∃ a : α, E a i) ≤ ∑ a : α, outcomeProb Ψ (E a) := by
  simp only [outcomeProb]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases h : ∃ a : α, E a i
  · obtain ⟨a₀, ha₀⟩ := h
    rw [ite_eq_left ⟨a₀, ha₀⟩]
    have hsingle : (if E a₀ i then ‖Ψ i‖ ^ 2 else 0) ≤ ∑ a : α, if E a i then ‖Ψ i‖ ^ 2 else 0 :=
      single_le_sum (f := fun a => if E a i then ‖Ψ i‖ ^ 2 else 0)
        (fun a _ => by split_ifs <;> positivity) (mem_univ a₀)
    simpa [ha₀] using hsingle
  · rw [ite_eq_right h]
    exact sum_nonneg fun a _ => by split_ifs <;> positivity

/-- Single-step amplitude growth of `Bad = PolyWin ∨ Heavy m` under the compressed oracle. -/
private lemma sqrt_memoryProb_bad_succ_le (A : QueryAlgorithm (X × Y) Out)
    (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    √(A.memoryProb (compressedOracle X Y) (t + 1) (Bad poly grindOk delta m)) ≤
      √(A.memoryProb (compressedOracle X Y) t (Bad poly grindOk delta m)) +
        √(6 * (m - 1 : ℝ) / Fintype.card Y) +
        (Fintype.card F : ℝ) ^ 3 * (t.choose (m - 1) : ℝ) * √(12 / Fintype.card Y) ^ m := by
  let S := compressedOracle X Y
  let Ψ := A.jointState S t
  let U := compressedQuery X Y
  let Φ := onOuter (W := A.Work) U *ᵥ proj (fun z : ((X × Y) × A.Work) × Database X Y =>
    ¬Bad poly grindOk delta m z.2) *ᵥ Ψ
  have hΨ_state : IsState Ψ := A.jointState_isState isValid_compressedOracle t
  have hstep_split :
      √(A.memoryProb S (t + 1) (Bad poly grindOk delta m)) ≤
        √(A.memoryProb S t (Bad poly grindOk delta m)) +
          ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
            Bad poly grindOk delta m z.2) *ᵥ Φ‖₂ := by
    simp only [QueryAlgorithm.memoryProb]
    rw [QueryAlgorithm.jointState_succ, (A.step_isUnitary t).outcomeProb_snd]
    simp only [sqrt_outcomeProb]
    conv_lhs =>
      rw [← proj_mulVec_add_not (fun z => Bad poly grindOk delta m z.2) (A.jointState S t),
        mulVec_add, mulVec_add]
    refine (norm₂_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm₂_proj_mulVec_le _ _).trans (isUnitary_compressedQuery.onOuter.norm₂_mulVec _).le
  have hbad_split :
      ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
        Bad poly grindOk delta m z.2) *ᵥ Φ‖₂ ≤
        ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
          PolyWin poly grindOk delta z.2) *ᵥ Φ‖₂ +
        ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
          Heavy poly grindOk delta m z.2) *ᵥ Φ‖₂ := by
    rw [← sqrt_outcomeProb, ← sqrt_outcomeProb, ← sqrt_outcomeProb]
    exact (Real.sqrt_le_sqrt (outcomeProb_or_le Φ _ _)).trans
      (sqrt_add_le_add_sqrt (outcomeProb_nonneg _ _) (outcomeProb_nonneg _ _))
  have hpoly_part :
      ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
        PolyWin poly grindOk delta z.2) *ᵥ Φ‖₂ ≤
        √(6 * (m - 1 : ℝ) / Fintype.card Y) := by
    have hws :
        ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
          PolyWin poly grindOk delta z.2) *ᵥ Φ‖₂ ≤
          √(6 * ((m - 1 : ℝ) / Fintype.card Y)) * ‖Ψ‖₂ := by
      refine norm₂_le_of_workSlice (Real.sqrt_nonneg _) fun w => ?_
      simp only [Φ, workSlice_proj, workSlice_onOuter]
      refine (norm₂_transition_monotone_six_p_le (p := (m - 1 : ℝ) / Fintype.card Y)
        fun z hz => ?_).trans
        (mul_le_mul_of_nonneg_left (norm₂_proj_mulVec_le _ _) (Real.sqrt_nonneg _))
      obtain ⟨hnotBad, -⟩ := of_proj_mulVec_ne_zero hz
      have hnotWin : ¬PolyWin poly grindOk delta z.2 := fun h => hnotBad (.inl h)
      exact ⟨hnotWin, polyWin_monotone poly grindOk delta z.2 z.1.1 hnotWin,
        cellSensitivity_polyWin_of_not_bad_le poly grindOk delta hm hnotBad z.1.1⟩
    rw [hΨ_state.norm₂_eq, mul_one, ← mul_div_assoc] at hws
    exact hws
  have hheavy_part :
      ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
        Heavy poly grindOk delta m z.2) *ᵥ Φ‖₂ ≤
        (Fintype.card F : ℝ) ^ 3 * (t.choose (m - 1) : ℝ) * √(12 / Fintype.card Y) ^ m := by
    have hunion :
        ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
          Heavy poly grindOk delta m z.2) *ᵥ Φ‖₂ ≤
          ∑ φ : Quad F,
            ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
              m ≤ meetsCount poly grindOk delta φ z.2) *ᵥ Φ‖₂ := by
      rw [← sqrt_outcomeProb]
      have hle := outcomeProb_exists_le_sum Φ
        (fun (φ : Quad F) (z : ((X × Y) × A.Work) × Database X Y) =>
          m ≤ meetsCount poly grindOk delta φ z.2)
      refine (Real.sqrt_le_sqrt hle).trans ?_
      refine (sqrt_sum_le_sum_sqrt univ _ fun _ _ => outcomeProb_nonneg _ _).trans_eq ?_
      exact sum_congr rfl fun φ _ => sqrt_outcomeProb _ _
    have hper_poly (φ : Quad F) :
        ‖proj (fun z : ((X × Y) × A.Work) × Database X Y =>
          m ≤ meetsCount poly grindOk delta φ z.2) *ᵥ Φ‖₂ ≤
          (t.choose (m - 1) : ℝ) * √(12 / Fintype.card Y) ^ m := by
      let C := meetsCount poly grindOk delta φ
      let R : Database X Y → Prop := fun D => m - 1 ≤ C D
      have h12 : (6 : ℝ) * (2 / Fintype.card Y) = 12 / Fintype.card Y := by ring
      have hws_bound :
          ‖proj (fun z : ((X × Y) × A.Work) × Database X Y => m ≤ C z.2) *ᵥ Φ‖₂ ≤
            √(12 / Fintype.card Y) *
              ‖proj (fun z : ((X × Y) × A.Work) × Database X Y => R z.2) *ᵥ Ψ‖₂ := by
        refine norm₂_le_of_workSlice (Real.sqrt_nonneg _) fun w => ?_
        simp only [Φ, workSlice_proj, workSlice_onOuter]
        let χ : Ket ((X × Y) × Database X Y) :=
          proj (fun z : (X × Y) × Database X Y => ¬Bad poly grindOk delta m z.2) *ᵥ
            workSlice w Ψ
        have hsplit : χ =
            proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ χ +
            proj (fun z : (X × Y) × Database X Y => ¬R z.2) *ᵥ χ :=
          (proj_mulVec_add_not (fun z : (X × Y) × Database X Y => R z.2) χ).symm
        have hnear :
            ‖proj (fun z : (X × Y) × Database X Y => m ≤ C z.2) *ᵥ U *ᵥ
              proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ χ‖₂ ≤
              √(12 / Fintype.card Y) *
                ‖proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ workSlice w Ψ‖₂ := by
          have htrans := norm₂_transition_monotone_six_p_le
            (P := fun D => m ≤ C D) (p := 2 / Fintype.card Y)
            (φ := proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ χ) fun z hz => by
              obtain ⟨hRz, hχz⟩ := of_proj_mulVec_ne_zero hz
              obtain ⟨hnotBad, -⟩ := of_proj_mulVec_ne_zero hχz
              have hlt : C z.2 < m := Nat.lt_of_not_ge fun hge => hnotBad (.inr ⟨φ, hge⟩)
              have heq : C z.2 + 1 = m := by omega
              refine ⟨Nat.not_le_of_lt hlt, ?_, ?_⟩
              · intro hle
                have := meetsCount_update_none_le poly grindOk delta φ z.2 z.1.1
                dsimp only [C] at hlt hle
                omega
              · rw [← heq]
                exact cellSensitivity_meetsCount_le poly grindOk delta hInj φ z.2 z.1.1
          rw [h12] at htrans
          refine htrans.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
          have hcomm : proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ χ =
              proj (fun z : (X × Y) × Database X Y => ¬Bad poly grindOk delta m z.2) *ᵥ
                proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ workSlice w Ψ := by
            simp only [χ, mulVec_mulVec, proj_mul_proj]
            congr 2; ext z; exact and_comm
          rw [hcomm]
          exact norm₂_proj_mulVec_le _ _
        have hfar :
            ‖proj (fun z : (X × Y) × Database X Y => m ≤ C z.2) *ᵥ U *ᵥ
              proj (fun z : (X × Y) × Database X Y => ¬R z.2) *ᵥ χ‖₂ ≤ 0 := by
          have htrans := norm₂_transition_monotone_six_p_le
            (P := fun D => m ≤ C D) (p := 0)
            (φ := proj (fun z : (X × Y) × Database X Y => ¬R z.2) *ᵥ χ) fun z hz => by
              obtain ⟨hnotR, -⟩ := of_proj_mulVec_ne_zero hz
              have hlt : C z.2 < m - 1 := Nat.lt_of_not_ge hnotR
              have hnone : ¬(m ≤ C (update z.2 z.1.1 none)) := by
                have := meetsCount_update_none_le poly grindOk delta φ z.2 z.1.1
                dsimp only [C] at hlt ⊢
                omega
              refine ⟨by omega, hnone, ?_⟩
              rw [cellSensitivity_of_not hnone]
              exact (Law.pr_eq_zero _ fun y hy => by
                have := meetsCount_update_le_succ poly grindOk delta φ z.2 z.1.1 (some y)
                dsimp only [C] at hlt hy
                omega).le
          simpa using htrans
        calc
          ‖proj (fun z : (X × Y) × Database X Y => m ≤ C z.2) *ᵥ U *ᵥ χ‖₂
              = ‖proj (fun z : (X × Y) × Database X Y => m ≤ C z.2) *ᵥ U *ᵥ
                  (proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ χ +
                   proj (fun z : (X × Y) × Database X Y => ¬R z.2) *ᵥ χ)‖₂ := by
                rw [← hsplit]
          _ ≤ ‖proj (fun z : (X × Y) × Database X Y => m ≤ C z.2) *ᵥ U *ᵥ
                  proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ χ‖₂ +
              ‖proj (fun z : (X × Y) × Database X Y => m ≤ C z.2) *ᵥ U *ᵥ
                  proj (fun z : (X × Y) × Database X Y => ¬R z.2) *ᵥ χ‖₂ := by
                rw [mulVec_add, mulVec_add]; exact norm₂_add_le _ _
          _ ≤ √(12 / Fintype.card Y) *
                ‖proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ workSlice w Ψ‖₂ + 0 :=
                add_le_add hnear hfar
          _ = √(12 / Fintype.card Y) *
                ‖proj (fun z : (X × Y) × Database X Y => R z.2) *ᵥ workSlice w Ψ‖₂ := add_zero _
      have hchoose := sqrt_memoryProb_le_choose_six_p A C
        (meetsCount_empty poly grindOk delta φ)
        (meetsCount_update_none_le poly grindOk delta φ)
        (meetsCount_update_le_succ poly grindOk delta φ)
        (p := 2 / Fintype.card Y) (q := t)
        (fun D _ x => cellSensitivity_meetsCount_le poly grindOk delta hInj φ D x) (m - 1)
      rw [h12] at hchoose
      have hnormR : ‖proj (fun z : ((X × Y) × A.Work) × Database X Y => R z.2) *ᵥ Ψ‖₂ =
          √(A.memoryProb S t (m - 1 ≤ C ·)) := (sqrt_outcomeProb Ψ _).symm
      rw [hnormR] at hws_bound
      refine hws_bound.trans ?_
      refine (mul_le_mul_of_nonneg_left hchoose (Real.sqrt_nonneg _)).trans_eq ?_
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [← mul_assoc, mul_comm (√(12 / (Fintype.card Y : ℝ))), mul_assoc, ← pow_succ', hm_eq]
    refine hunion.trans ((sum_le_sum fun φ _ => hper_poly φ).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod]
    push_cast; ring
  linarith

/-- **Case 2 Database-Bad Amplitude Bound (`Bad = PolyWin ∨ Heavy m`):**
For every `A : QueryAlgorithm (X × Y) Out` and `1 ≤ m`,
`√(A.memoryProb (compressedOracle X Y) A.queries (Bad ... m)) ≤ q * √(6(m-1)/|Y|) + |F|³ * C(q, m) * √(12/|Y|)^m`. -/
theorem sqrt_memoryProb_bad_le (A : QueryAlgorithm (X × Y) Out)
    (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    {m : ℕ} (hm : 1 ≤ m) :
    √(A.memoryProb (compressedOracle X Y) A.queries (Bad poly grindOk delta m)) ≤
      (A.queries : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y) +
        (Fintype.card F : ℝ) ^ 3 * (A.queries.choose m : ℝ) *
          √(12 / Fintype.card Y) ^ m := by
  have hgen (q : ℕ) :
      √(A.memoryProb (compressedOracle X Y) q (Bad poly grindOk delta m)) ≤
        (q : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y) +
          (Fintype.card F : ℝ) ^ 3 * (∑ t ∈ range q, (t.choose (m - 1) : ℝ)) *
            √(12 / Fintype.card Y) ^ m := by
    induction q with
    | zero =>
      have hempty : ¬Bad poly grindOk delta m (Database.empty : Database X Y) := by
        rintro (⟨_, _, _, _, h1, _, _⟩ | ⟨φ, hφ⟩)
        · simp [Database.empty] at h1
        · rw [meetsCount_empty] at hφ; omega
      rw [QueryAlgorithm.memoryProb_zero, outcomeProb_ket, ite_eq_right hempty]
      simp
    | succ q ih =>
      have hsucc := sqrt_memoryProb_bad_succ_le A poly grindOk delta hInj hm q
      rw [sum_range_succ, Nat.cast_succ]
      linarith
  have hhs : ∑ t ∈ range A.queries, (t.choose (m - 1) : ℝ) = (A.queries.choose m : ℝ) := by
    rw [← Nat.cast_sum, hockey_stick_nat A.queries m hm]
  simpa only [hhs] using hgen A.queries

/-- Case-2 winning event: the output names two distinct `H₃` inputs `x₁ o ≠ x₂ o` and a challenge
`y o` such that `H (x₁ o) = y o`, `H (x₂ o) = y o`, and `poly (x₁ o)` meets `poly (x₂ o)` at `y o`. -/
def PolyBindWin (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (x₁ x₂ : Out → X) (y : Out → Y) (H : X → Y) (o : Out) : Prop :=
  x₁ o ≠ x₂ o ∧ H (x₁ o) = y o ∧ H (x₂ o) = y o ∧
    meets grindOk delta (poly (x₁ o)) (poly (x₂ o)) (y o)

/-- The 2-entry claim database `{x₁ o ↦ y o, x₂ o ↦ y o}` extracted from output `o`. -/
def polyBindClaims (x₁ x₂ : Out → X) (y : Out → Y) (o : Out) : Database X Y :=
  update (update Database.empty (x₁ o) (some (y o))) (x₂ o) (some (y o))

/-- **End-to-End `ℂ`-Hilbert Case 2 (`H_2^3` Polynomial-Collision Message Binding) — Amplitude Form:**
Combines `sqrt_memoryProb_bad_le` with upstream `Outputs.lean` `sqrt_prob_claims_le` (`k = 2`),
yielding the exact `+ √(2 / |Y|)` extraction term for ALL `q₃ ≥ 0`. -/
theorem faest_h3_poly_binding_hilbert_sqrt_le (A : QueryAlgorithm (X × Y) Out)
    (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (x₁ x₂ : Out → X) (y : Out → Y) {m : ℕ} (hm : 1 ≤ m) :
    √((unif (X → Y)).ex fun H =>
        A.prob (standardOracle H) (PolyBindWin poly grindOk delta x₁ x₂ y H)) ≤
      (A.queries : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y) +
        (Fintype.card F : ℝ) ^ 3 * (A.queries.choose m : ℝ) * √(12 / Fintype.card Y) ^ m +
        √(2 / Fintype.card Y) := by
  let E : Out → Prop := fun o => x₁ o ≠ x₂ o ∧ meets grindOk delta (poly (x₁ o)) (poly (x₂ o)) (y o)
  let claims := polyBindClaims x₁ x₂ y
  have hclaims_size (o : Out) (_ : E o) : (claims o).size ≤ 2 := by
    have h1 := Database.size_update_le
      (update (Database.empty : Database X Y) (x₁ o) (some (y o))) (x₂ o) (some (y o))
    have h2 := Database.size_update_le (Database.empty : Database X Y) (x₁ o) (some (y o))
    rw [Database.size_empty] at h2
    dsimp only [claims, polyBindClaims]
    omega
  have hwin_imp (H : X → Y) (o : Out)
      (ho : PolyBindWin poly grindOk delta x₁ x₂ y H o) :
      E o ∧ ∀ x v, claims o x = some v → H x = v := by
    refine ⟨⟨ho.1, ho.2.2.2⟩, fun x v hv => ?_⟩
    simp only [claims, polyBindClaims] at hv
    by_cases h2 : x = x₂ o
    · subst h2
      rw [update_self] at hv
      exact ho.2.2.1.trans (Option.some.inj hv)
    · rw [update_of_ne h2] at hv
      by_cases h1 : x = x₁ o
      · subst h1
        rw [update_self] at hv
        exact ho.2.1.trans (Option.some.inj hv)
      · rw [update_of_ne h1] at hv
        simp [Database.empty] at hv
  have hdb_imp (o : Out) (D : Database X Y)
      (h : E o ∧ ∀ x v, claims o x = some v → D x = some v) :
      Bad poly grindOk delta m D := by
    left
    refine ⟨x₁ o, x₂ o, y o, h.1.1, ?_, ?_, h.1.2⟩
    · refine h.2 (x₁ o) (y o) ?_
      simp [claims, polyBindClaims, update_of_ne h.1.1]
    · refine h.2 (x₂ o) (y o) ?_
      simp [claims, polyBindClaims]
  have hex_mono :
      ((unif (X → Y)).ex fun H =>
        A.prob (standardOracle H) (PolyBindWin poly grindOk delta x₁ x₂ y H)) ≤
      ((unif (X → Y)).ex fun H =>
        A.prob (standardOracle H) fun o => E o ∧ ∀ x v, claims o x = some v → H x = v) :=
    Law.ex_mono _ fun H => A.prob_mono _ fun o ho => hwin_imp H o ho
  have hclaims := A.sqrt_prob_claims_le claims E (k := 2) hclaims_size
  have hdb := Real.sqrt_le_sqrt (A.databaseProb_le_memoryProb hdb_imp)
  have hbad := sqrt_memoryProb_bad_le A poly grindOk delta hInj hm
  have hcomb := (Real.sqrt_le_sqrt hex_mono).trans
    (hclaims.trans (add_le_add (hdb.trans hbad) le_rfl))
  simpa only [Nat.cast_ofNat] using hcomb

/-- **End-to-End `ℂ`-Hilbert Case 2 (`H_2^3` Polynomial-Collision Message Binding) — Probability Form.** -/
theorem faest_h3_poly_binding_hilbert_prob_le (A : QueryAlgorithm (X × Y) Out)
    (poly : X → Quad F) (grindOk : Y → Bool) (delta : Y → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (x₁ x₂ : Out → X) (y : Out → Y) {m : ℕ} (hm : 1 ≤ m) :
    (unif (X → Y)).ex (fun H =>
        A.prob (standardOracle H) (PolyBindWin poly grindOk delta x₁ x₂ y H)) ≤
      ((A.queries : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y) +
        (Fintype.card F : ℝ) ^ 3 * (A.queries.choose m : ℝ) * √(12 / Fintype.card Y) ^ m +
        √(2 / Fintype.card Y)) ^ 2 :=
  (Real.sqrt_le_iff.1 (faest_h3_poly_binding_hilbert_sqrt_le A poly grindOk delta hInj x₁ x₂ y hm)).2

end Case2PolyBinding

/-! ## Part 4: Full Two-Oracle FAEST' Message-Binding Game & Superposition `either` Bonus -/

section InterleavedCompiler

variable {Q W Out : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]

private structure CompiledPrefix (Q W : Type) [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W] where
  queries : ℕ
  start : Ket (Q × W)
  start_isState : IsState start
  step : ℕ → Op (Q × W)
  step_isUnitary : ∀ t, IsUnitary (step t)

private def compilePrefix
    (isFixed : ℕ → Bool) (fixedOp queryStep : ℕ → Op (Q × W))
    (hFixed : ∀ s, IsUnitary (fixedOp s)) (hQuery : ∀ s, IsUnitary (queryStep s))
    (init : Ket (Q × W)) (hInit : IsState init) : ℕ → CompiledPrefix Q W
  | 0 =>
    { queries := 0
      start := init
      start_isState := hInit
      step := fun _ => 1
      step_isUnitary := fun _ => isUnitary_one }
  | n + 1 =>
    let prev := compilePrefix isFixed fixedOp queryStep hFixed hQuery init hInit n
    if isFixed n then
      match prev.queries with
      | 0 =>
        { queries := 0
          start := fixedOp n *ᵥ prev.start
          start_isState := (hFixed n).isState_mulVec prev.start_isState
          step := prev.step
          step_isUnitary := prev.step_isUnitary }
      | k + 1 =>
        { queries := k + 1
          start := prev.start
          start_isState := prev.start_isState
          step := update prev.step k (fixedOp n * prev.step k)
          step_isUnitary := fun t => by
            by_cases ht : t = k
            · rw [ht, update_self]; exact (hFixed n).mul (prev.step_isUnitary k)
            · rw [update_of_ne ht]; exact prev.step_isUnitary t }
    else
      { queries := prev.queries + 1
        start := prev.start
        start_isState := prev.start_isState
        step := update prev.step prev.queries (queryStep n)
        step_isUnitary := fun t => by
          by_cases ht : t = prev.queries
          · rw [ht, update_self]; exact hQuery n
          · rw [update_of_ne ht]; exact prev.step_isUnitary t }

private lemma compilePrefix_queries
    (isFixed : ℕ → Bool) (fixedOp queryStep : ℕ → Op (Q × W))
    (hFixed : ∀ s, IsUnitary (fixedOp s)) (hQuery : ∀ s, IsUnitary (queryStep s))
    (init : Ket (Q × W)) (hInit : IsState init) (n : ℕ) :
    (compilePrefix isFixed fixedOp queryStep hFixed hQuery init hInit n).queries =
      ((range n).filter fun s => isFixed s = false).card := by
  induction n with
  | zero => simp [compilePrefix]
  | succ n ih =>
    simp only [compilePrefix, range_add_one, filter_insert]
    cases hf : isFixed n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotmem : n ∉ (range n).filter (fun s => isFixed s = false) := by
        simp
      rw [card_insert_of_notMem hnotmem, ih]
    · simp only [↓reduceIte, Bool.true_eq_false]
      cases hq : (compilePrefix isFixed fixedOp queryStep hFixed hQuery init hInit n).queries <;>
        simpa [hq] using ih

private lemma compilePrefix_state
    (isFixed : ℕ → Bool) (fixedOp queryStep : ℕ → Op (Q × W))
    (hFixed : ∀ s, IsUnitary (fixedOp s)) (hQuery : ∀ s, IsUnitary (queryStep s))
    (init : Ket (Q × W)) (hInit : IsState init) (O : Op Q) (n : ℕ) :
    let P := compilePrefix isFixed fixedOp queryStep hFixed hQuery init hInit n
    evolve (fun s => P.step s * O ⊗ₖ (1 : Op W)) P.queries *ᵥ P.start =
      evolve (fun s => if isFixed s then fixedOp s else queryStep s * O ⊗ₖ (1 : Op W)) n *ᵥ init := by
  induction n with
  | zero => simp [compilePrefix]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [evolve_succ_mulVec, ← ih]
    set prev := compilePrefix isFixed fixedOp queryStep hFixed hQuery init hInit n
    simp only [compilePrefix]
    cases hf : isFixed n
    · simp only [Bool.false_eq_true, ↓reduceIte, evolve_succ_mulVec, update_self]
      have hcongr :
          evolve (fun s => update prev.step prev.queries (queryStep n) s * O ⊗ₖ (1 : Op W))
            prev.queries =
          evolve (fun s => prev.step s * O ⊗ₖ (1 : Op W)) prev.queries :=
        evolve_congr fun s hs => by rw [update_of_ne (Nat.ne_of_lt hs)]
      rw [hcongr, ← mulVec_mulVec]
    · simp only [↓reduceIte]
      cases hq : prev.queries with
      | zero =>
        simp only [evolve_zero, one_mulVec]
        rfl
      | succ k =>
        simp only [evolve_succ_mulVec, update_self]
        have hcongr :
            evolve (fun s => update prev.step k (fixedOp n * prev.step k) s * O ⊗ₖ (1 : Op W)) k =
            evolve (fun s => prev.step s * O ⊗ₖ (1 : Op W)) k :=
          evolve_congr fun s hs => by rw [update_of_ne (Nat.ne_of_lt hs)]
        rw [hcongr, Matrix.mul_assoc, ← mulVec_mulVec]

end InterleavedCompiler

section TwoOracleGame

variable {X₀ Y₀ X₃ Y₃ F Out : Type}
  [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀] [AddCommGroup Y₀]
  [Fintype X₃] [DecidableEq X₃] [Fintype Y₃] [DecidableEq Y₃] [AddCommGroup Y₃]

/-- Quantum adversary interacting with two independent oracles `H₀ : X₀ → Y₀` and `H₃ : X₃ → Y₃`
according to an arbitrary fixed interleaved schedule (`false` queries `H₀`, `true` queries `H₃`). -/
structure TwoOracleAlgorithm
    (X₀ Y₀ X₃ Y₃ Out : Type)
    [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀]
    [Fintype X₃] [DecidableEq X₃] [Fintype Y₃] [DecidableEq Y₃] : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  steps : ℕ
  /-- `false` queries `H₀`, `true` queries `H₃`. -/
  schedule : Fin steps → Bool
  start : Ket ((X₀ × Y₀) × (X₃ × Y₃) × Work)
  start_isState : IsState start
  step : Fin steps → Op ((X₀ × Y₀) × (X₃ × Y₃) × Work)
  step_isUnitary : ∀ i, IsUnitary (step i)
  output : (X₀ × Y₀) × (X₃ × Y₃) × Work → Out

attribute [instance] TwoOracleAlgorithm.fintype TwoOracleAlgorithm.decidableEq

namespace TwoOracleAlgorithm

/-- Number of `H₀` queries made by `A`. -/
def q₀ (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) : ℕ :=
  (Finset.univ.filter fun i : Fin A.steps => A.schedule i = false).card

/-- Number of `H₃` queries made by `A`. -/
def q₃ (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) : ℕ :=
  (Finset.univ.filter fun i : Fin A.steps => A.schedule i = true).card

/-- Single step operator at index `s` with oracles `(H₀, H₃)`. -/
def stepOp (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) (s : ℕ) :
    Op ((X₀ × Y₀) × (X₃ × Y₃) × A.Work) :=
  if h : s < A.steps then
    A.step ⟨s, h⟩ *
      if A.schedule ⟨s, h⟩ then
        (1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work))
      else
        standardOracle H₀ ⊗ₖ (1 : Op ((X₃ × Y₃) × A.Work))
  else 1

/-- Final joint state after all `A.steps` interleaved oracle calls. -/
def finalState (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) :
    Ket ((X₀ × Y₀) × (X₃ × Y₃) × A.Work) :=
  evolve (A.stepOp H₀ H₃) A.steps *ᵥ A.start

/-- Output event probability with oracles `(H₀, H₃)`. -/
def prob (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃)
    (E : Out → Prop) : ℝ :=
  outcomeProb (A.finalState H₀ H₃) fun z => E (A.output z)

theorem prob_mono (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃)
    {E E' : Out → Prop} (h : ∀ o, E o → E' o) :
    A.prob H₀ H₃ E ≤ A.prob H₀ H₃ E' :=
  outcomeProb_mono _ fun _ => h _

theorem prob_or_le (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃)
    (E E' : Out → Prop) :
    A.prob H₀ H₃ (fun o => E o ∨ E' o) ≤ A.prob H₀ H₃ E + A.prob H₀ H₃ E' :=
  outcomeProb_or_le _ _ _

/-- Fix `H₃` and compile `A` into a single-oracle `QueryAlgorithm (X₀ × Y₀) Out` with `queries = A.q₀`. -/
@[reducible] def compileFixedH3 (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₃ : X₃ → Y₃) :
    QueryAlgorithm (X₀ × Y₀) Out :=
  let isFixed : ℕ → Bool := fun s => if h : s < A.steps then A.schedule ⟨s, h⟩ else true
  let fixedOp : ℕ → Op ((X₀ × Y₀) × (X₃ × Y₃) × A.Work) := fun s =>
    if h : s < A.steps then
      A.step ⟨s, h⟩ * ((1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work)))
    else 1
  let queryStep : ℕ → Op ((X₀ × Y₀) × (X₃ × Y₃) × A.Work) := fun s =>
    if h : s < A.steps then A.step ⟨s, h⟩ else 1
  let hFixed : ∀ s, IsUnitary (fixedOp s) := fun s => by
    dsimp only [fixedOp]
    split_ifs with h
    · exact (A.step_isUnitary ⟨s, h⟩).mul
        (isUnitary_one.kronecker ((isUnitary_standardOracle H₃).kronecker isUnitary_one))
    · exact isUnitary_one
  let hQuery : ∀ s, IsUnitary (queryStep s) := fun s => by
    dsimp only [queryStep]
    split_ifs with h
    · exact A.step_isUnitary ⟨s, h⟩
    · exact isUnitary_one
  let P := compilePrefix isFixed fixedOp queryStep hFixed hQuery A.start A.start_isState A.steps
  { Work := (X₃ × Y₃) × A.Work
    queries := P.queries
    start := P.start
    start_isState := P.start_isState
    step := P.step
    step_isUnitary := P.step_isUnitary
    output := A.output }

omit [AddCommGroup Y₀] in
theorem compileFixedH3_queries (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₃ : X₃ → Y₃) :
    (A.compileFixedH3 H₃).queries = A.q₀ := by
  dsimp only [compileFixedH3]
  rw [compilePrefix_queries, q₀]
  refine (card_bij (fun s hs => ⟨s, mem_range.1 (mem_filter.1 hs).1⟩)
    (fun s hs => ?_) (fun s₁ _ s₂ _ h => congrArg Fin.val h) (fun i hi => ?_))
  · rw [mem_filter] at hs ⊢
    have hlt : s < A.steps := mem_range.1 hs.1
    exact ⟨mem_univ _, by simpa [hlt] using hs.2⟩
  · rw [mem_filter] at hi
    exact ⟨i.1, mem_filter.2 ⟨mem_range.2 i.2, by simpa [i.2] using hi.2⟩, rfl⟩

theorem compileFixedH3_prob (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) (E : Out → Prop) :
    (A.compileFixedH3 H₃).prob (standardOracle H₀) E = A.prob H₀ H₃ E := by
  have hstate : (A.compileFixedH3 H₃).state (standardOracle H₀) (A.compileFixedH3 H₃).queries =
      A.finalState H₀ H₃ := by
    dsimp only [compileFixedH3, QueryAlgorithm.state, finalState]
    rw [compilePrefix_state]
    congr 1
    refine evolve_congr fun s hs => ?_
    simp only [stepOp, hs, ↓reduceDIte]
    cases A.schedule ⟨s, hs⟩ <;> simp
  simp only [QueryAlgorithm.prob, prob, hstate]

private def swapRegEquiv (Q₀ Q₃ W : Type) : (Q₀ × Q₃ × W) ≃ (Q₃ × Q₀ × W) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma basisMap_swapReg_conj_oracle3 {Q₀ Q₃ W : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₃] [DecidableEq Q₃] [Fintype W] [DecidableEq W]
    (O₃ : Op Q₃) :
    basisMap (swapRegEquiv Q₀ Q₃ W) * ((1 : Op Q₀) ⊗ₖ (O₃ ⊗ₖ (1 : Op W))) *
      (basisMap (swapRegEquiv Q₀ Q₃ W))ᴴ =
    O₃ ⊗ₖ (1 : Op (Q₀ × W)) := by
  refine ext_ket fun ⟨q₃, q₀, w⟩ => ?_
  ext ⟨q₃', q₀', w'⟩
  rw [conjTranspose_basisMap]
  simp only [← mulVec_mulVec, basisMap_mulVec_ket, swapRegEquiv, Equiv.coe_fn_symm_mk]
  rw [basisMap_equiv_mulVec, Function.comp_apply]
  simp only [Equiv.coe_fn_symm_mk, kronecker_one_mulVec, one_kronecker_mulVec]
  by_cases hq0 : q₀' = q₀ <;> by_cases hw : w' = w <;>
    simp [ket_def, hq0, hw]

/-- Fix `H₀` and compile `A` into a single-oracle `QueryAlgorithm (X₃ × Y₃) Out` with `queries = A.q₃`. -/
@[reducible] def compileFixedH0 (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) :
    QueryAlgorithm (X₃ × Y₃) Out :=
  let e := swapRegEquiv (X₀ × Y₀) (X₃ × Y₃) A.Work
  let Smat : Matrix ((X₃ × Y₃) × (X₀ × Y₀) × A.Work) ((X₀ × Y₀) × (X₃ × Y₃) × A.Work) ℂ :=
    basisMap e
  have hS : IsIsometry Smat := isIsometry_basisMap e.injective
  have hS_inv : Smat * Smatᴴ = 1 := by
    rw [conjTranspose_basisMap, basisMap_mul_basisMap]
    simpa only [Equiv.self_comp_symm] using (basisMap_id (ι := (X₃ × Y₃) × (X₀ × Y₀) × A.Work))
  let conjU (U : Op ((X₀ × Y₀) × (X₃ × Y₃) × A.Work)) : Op ((X₃ × Y₃) × (X₀ × Y₀) × A.Work) :=
    Smat * U * Smatᴴ
  have hconjU {U : Op ((X₀ × Y₀) × (X₃ × Y₃) × A.Work)} (hU : IsUnitary U) :
      IsUnitary (conjU U) := by
    dsimp only [conjU]
    rw [IsUnitary, IsIsometry, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    calc
      Smat * (Uᴴ * Smatᴴ) * (Smat * U * Smatᴴ)
          = Smat * Uᴴ * (Smatᴴ * Smat) * U * Smatᴴ := by simp only [Matrix.mul_assoc]
      _ = Smat * (Uᴴ * U) * Smatᴴ := by
          rw [hS.conjTranspose_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Smat * Smatᴴ := by rw [hU.conjTranspose_mul, Matrix.mul_one]
      _ = 1 := hS_inv
  let isFixed : ℕ → Bool := fun s => if h : s < A.steps then !A.schedule ⟨s, h⟩ else true
  let fixedOp : ℕ → Op ((X₃ × Y₃) × (X₀ × Y₀) × A.Work) := fun s =>
    if h : s < A.steps then
      conjU (A.step ⟨s, h⟩ * (standardOracle H₀ ⊗ₖ (1 : Op ((X₃ × Y₃) × A.Work))))
    else 1
  let queryStep : ℕ → Op ((X₃ × Y₃) × (X₀ × Y₀) × A.Work) := fun s =>
    if h : s < A.steps then conjU (A.step ⟨s, h⟩) else 1
  let hFixed : ∀ s, IsUnitary (fixedOp s) := fun s => by
    dsimp only [fixedOp]
    split_ifs with h
    · exact hconjU ((A.step_isUnitary ⟨s, h⟩).mul
        ((isUnitary_standardOracle H₀).kronecker isUnitary_one))
    · exact isUnitary_one
  let hQuery : ∀ s, IsUnitary (queryStep s) := fun s => by
    dsimp only [queryStep]
    split_ifs with h
    · exact hconjU (A.step_isUnitary ⟨s, h⟩)
    · exact isUnitary_one
  let P := compilePrefix isFixed fixedOp queryStep hFixed hQuery
    (Smat *ᵥ A.start) (hS.isState_mulVec A.start_isState) A.steps
  { Work := (X₀ × Y₀) × A.Work
    queries := P.queries
    start := P.start
    start_isState := P.start_isState
    step := P.step
    step_isUnitary := P.step_isUnitary
    output := A.output ∘ e.symm }

omit [AddCommGroup Y₃] in
theorem compileFixedH0_queries (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out) (H₀ : X₀ → Y₀) :
    (A.compileFixedH0 H₀).queries = A.q₃ := by
  dsimp only [compileFixedH0]
  rw [compilePrefix_queries, q₃]
  refine (card_bij (fun s hs => ⟨s, mem_range.1 (mem_filter.1 hs).1⟩)
    (fun s hs => ?_) (fun s₁ _ s₂ _ h => congrArg Fin.val h) (fun i hi => ?_))
  · rw [mem_filter] at hs ⊢
    have hlt : s < A.steps := mem_range.1 hs.1
    exact ⟨mem_univ _, by simpa [hlt] using hs.2⟩
  · rw [mem_filter] at hi
    exact ⟨i.1, mem_filter.2 ⟨mem_range.2 i.2, by simpa [i.2] using hi.2⟩, rfl⟩

theorem compileFixedH0_prob (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) (E : Out → Prop) :
    (A.compileFixedH0 H₀).prob (standardOracle H₃) E = A.prob H₀ H₃ E := by
  let e := swapRegEquiv (X₀ × Y₀) (X₃ × Y₃) A.Work
  let Smat : Matrix ((X₃ × Y₃) × (X₀ × Y₀) × A.Work) ((X₀ × Y₀) × (X₃ × Y₃) × A.Work) ℂ :=
    basisMap e
  have hS : IsIsometry Smat := isIsometry_basisMap e.injective
  have hevolve (n : ℕ) (hn : n ≤ A.steps) :
      evolve (fun s =>
        if (if h : s < A.steps then !A.schedule ⟨s, h⟩ else true) then
          (if h : s < A.steps then
            Smat * (A.step ⟨s, h⟩ * (standardOracle H₀ ⊗ₖ (1 : Op ((X₃ × Y₃) × A.Work)))) * Smatᴴ
          else 1)
        else
          (if h : s < A.steps then Smat * A.step ⟨s, h⟩ * Smatᴴ else 1) *
            (standardOracle H₃ ⊗ₖ (1 : Op ((X₀ × Y₀) × A.Work)))) n *ᵥ (Smat *ᵥ A.start) =
      Smat *ᵥ (evolve (A.stepOp H₀ H₃) n *ᵥ A.start) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < A.steps := Nat.lt_of_succ_le hn
      rw [evolve_succ_mulVec, evolve_succ_mulVec, ih (Nat.le_of_lt hn')]
      generalize evolve (A.stepOp H₀ H₃) n *ᵥ A.start = ψ
      simp only [hn', ↓reduceDIte, stepOp]
      cases hsch : A.schedule ⟨n, hn'⟩
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        rw [mulVec_mulVec, mulVec_mulVec]
        congr 1
        calc
          Smat * (A.step ⟨n, hn'⟩ * (standardOracle H₀ ⊗ₖ 1)) * Smatᴴ * Smat
              = Smat * (A.step ⟨n, hn'⟩ * (standardOracle H₀ ⊗ₖ 1)) * (Smatᴴ * Smat) := by
                simp only [Matrix.mul_assoc]
          _ = Smat * (A.step ⟨n, hn'⟩ * (standardOracle H₀ ⊗ₖ 1)) := by
                rw [hS.conjTranspose_mul, Matrix.mul_one]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [mulVec_mulVec, mulVec_mulVec]
        congr 1
        rw [← basisMap_swapReg_conj_oracle3 (Q₀ := X₀ × Y₀) (W := A.Work) (standardOracle H₃)]
        change Smat * A.step ⟨n, hn'⟩ * Smatᴴ *
          (Smat * ((1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work))) * Smatᴴ) * Smat =
          Smat * (A.step ⟨n, hn'⟩ * ((1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work))))
        calc
          Smat * A.step ⟨n, hn'⟩ * Smatᴴ *
              (Smat * ((1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work))) * Smatᴴ) *
              Smat
              = Smat * A.step ⟨n, hn'⟩ * (Smatᴴ * Smat) *
                  ((1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work))) *
                  (Smatᴴ * Smat) := by simp only [Matrix.mul_assoc]
          _ = Smat * (A.step ⟨n, hn'⟩ *
                ((1 : Op (X₀ × Y₀)) ⊗ₖ (standardOracle H₃ ⊗ₖ (1 : Op A.Work)))) := by
              rw [hS.conjTranspose_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
  have hstate : (A.compileFixedH0 H₀).state (standardOracle H₃) (A.compileFixedH0 H₀).queries =
      Smat *ᵥ A.finalState H₀ H₃ := by
    dsimp only [compileFixedH0, QueryAlgorithm.state, finalState]
    rw [compilePrefix_state]
    exact hevolve A.steps le_rfl
  rw [QueryAlgorithm.prob, prob, hstate]
  dsimp only [compileFixedH0]
  rw [show Smat *ᵥ A.finalState H₀ H₃ = A.finalState H₀ H₃ ∘ e.symm from
    basisMap_equiv_mulVec e (A.finalState H₀ H₃)]
  exact outcomeProb_comp_equiv (A.finalState H₀ H₃) (fun z => E (A.output z)) e.symm

end TwoOracleAlgorithm

/-- Full FAEST' Message-Binding winning event: either Case 1 (`H₀` collision on distinct inputs
`z₀₁ o ≠ z₀₂ o`) or Case 2 (`H₃` polynomial collision `PolyBindWin`, where the `H₃` query inputs
`x₃₁ H₀ o, x₃₂ H₀ o` may depend arbitrarily on `H₀`). -/
def FaestMsgBindWin [Field F]
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) (o : Out) : Prop :=
  (z₀₁ o ≠ z₀₂ o ∧ H₀ (z₀₁ o) = H₀ (z₀₂ o)) ∨
    PolyBindWin poly grindOk delta (x₃₁ H₀) (x₃₂ H₀) ch₃ H₃ o

/-- Concrete FAEST' Edit C3 message-binding winning event: two distinct `H₀` inputs `z₀₁ o ≠ z₀₂ o`
whose `H₃` evaluations (derived via `x₃ o (H₀ (z₀ᵢ o))`) both equal the grind-valid challenge `ch₃ o`. -/
def FaestEditC3Win (grindOk : Y₃ → Bool)
    (z₀₁ z₀₂ : Out → X₀) (x₃ : Out → Y₀ → X₃) (ch₃ : Out → Y₃)
    (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) (o : Out) : Prop :=
  z₀₁ o ≠ z₀₂ o ∧ grindOk (ch₃ o) = true ∧
    H₃ (x₃ o (H₀ (z₀₁ o))) = ch₃ o ∧ H₃ (x₃ o (H₀ (z₀₂ o))) = ch₃ o

omit [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [AddCommGroup Y₀]
  [Fintype X₃] [DecidableEq X₃] [Fintype Y₃] [DecidableEq Y₃] [AddCommGroup Y₃] in
/-- Edit C3 reduction: whenever `splitMu` is injective and `poly (x₃ o μ)` matches `editC3Poly`,
every `FaestEditC3Win` implies `FaestMsgBindWin` (either an `H₀` collision or an `H₃` polynomial
collision). -/
theorem faestEditC3Win_imp_faestMsgBindWin [Field F]
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (z₀₁ z₀₂ : Out → X₀) (x₃ : Out → Y₀ → X₃) (ch₃ : Out → Y₃)
    (splitMu : Y₀ → F × F) (hSplitInj : Function.Injective splitMu)
    (vFixed a₁ a₂ : Out → F)
    (hPoly : ∀ o μ, poly (x₃ o μ) =
      editC3Poly (vFixed o) (a₁ o) (a₂ o) (delta (ch₃ o)) (splitMu μ).1 (splitMu μ).2)
    (H₀ : X₀ → Y₀) (H₃ : X₃ → Y₃) (o : Out)
    (hWin : FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ H₀ H₃ o) :
    FaestMsgBindWin poly grindOk delta z₀₁ z₀₂
      (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ H₀ H₃ o := by
  by_cases hμ : H₀ (z₀₁ o) = H₀ (z₀₂ o)
  · exact .inl ⟨hWin.1, hμ⟩
  · right
    have hsplit_ne : splitMu (H₀ (z₀₁ o)) ≠ splitMu (H₀ (z₀₂ o)) := fun e => hμ (hSplitInj e)
    have hc3 := edit_c3_xor_distinct_poly_and_agree (vFixed o) (a₁ o) (a₂ o) (delta (ch₃ o))
      (splitMu (H₀ (z₀₁ o))).1 (splitMu (H₀ (z₀₁ o))).2
      (splitMu (H₀ (z₀₂ o))).1 (splitMu (H₀ (z₀₂ o))).2 hsplit_ne
    rw [← hPoly o (H₀ (z₀₁ o)), ← hPoly o (H₀ (z₀₂ o))] at hc3
    have hxne : x₃ o (H₀ (z₀₁ o)) ≠ x₃ o (H₀ (z₀₂ o)) := fun e => hc3.1 (congrArg poly e)
    exact ⟨hxne, hWin.2.2.1, hWin.2.2.2, hc3.1, hWin.2.1, hc3.2⟩

/-- **Theorem 6.1 (Full Two-Oracle `ℂ`-Hilbert FAEST' Message-Binding Bound):**
Over independent uniform random oracles `(H₀, H₃) ~ (unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))`,
every interleaved `TwoOracleAlgorithm` making `q₀` queries to `H₀` and `q₃` queries to `H₃`
satisfies the sharp `√(6p)` two-oracle quantum message-binding bound for every `1 ≤ m`. -/
theorem faest_prime_qmb_two_oracle_hilbert_bound [Field F] [Fintype F]
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    {m : ℕ} (hm : 1 ≤ m) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) ≤
      ((2 / 3 : ℝ) * √(6 * (A.q₀ : ℝ) ^ 3 / Fintype.card Y₀) + 2 * √(2 / Fintype.card Y₀)) ^ 2 +
      ((A.q₃ : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y₃) +
        (Fintype.card F : ℝ) ^ 3 * (A.q₃.choose m : ℝ) * √(12 / Fintype.card Y₃) ^ m +
        √(2 / Fintype.card Y₃)) ^ 2 := by
  have hunion :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2
          (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) ≤
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (fun o => z₀₁ o ≠ z₀₂ o ∧ p.1 (z₀₁ o) = p.1 (z₀₂ o))) +
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (PolyBindWin poly grindOk delta (x₃₁ p.1) (x₃₂ p.1) ch₃ p.2)) := by
    rw [← Law.ex_add]
    exact Law.ex_mono _ fun p => A.prob_or_le p.1 p.2 _ _
  have hcase1 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (fun o => z₀₁ o ≠ z₀₂ o ∧ p.1 (z₀₁ o) = p.1 (z₀₂ o))) ≤
      ((2 / 3 : ℝ) * √(6 * (A.q₀ : ℝ) ^ 3 / Fintype.card Y₀) + 2 * √(2 / Fintype.card Y₀)) ^ 2 := by
    rw [Law.ex_prod']
    refine Law.ex_le_const _ fun H₃ => ?_
    let B : QueryAlgorithm (X₀ × Y₀) (X₀ × X₀) :=
      { Work := (A.compileFixedH3 H₃).Work
        queries := (A.compileFixedH3 H₃).queries
        start := (A.compileFixedH3 H₃).start
        start_isState := (A.compileFixedH3 H₃).start_isState
        step := (A.compileFixedH3 H₃).step
        step_isUnitary := (A.compileFixedH3 H₃).step_isUnitary
        output := fun z => (z₀₁ ((A.compileFixedH3 H₃).output z),
          z₀₂ ((A.compileFixedH3 H₃).output z)) }
    have hBq : B.queries = A.q₀ := A.compileFixedH3_queries H₃
    have hBprob (H₀ : X₀ → Y₀) :
        A.prob H₀ H₃ (fun o => z₀₁ o ≠ z₀₂ o ∧ H₀ (z₀₁ o) = H₀ (z₀₂ o)) =
          B.prob (standardOracle H₀) (fun p => p.1 ≠ p.2 ∧ H₀ p.1 = H₀ p.2) := by
      rw [← A.compileFixedH3_prob H₀ H₃]
      rfl
    simp only [hBprob]
    simpa only [hBq] using prob_collision_sharp_six_p_le B
  have hcase2 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (PolyBindWin poly grindOk delta (x₃₁ p.1) (x₃₂ p.1) ch₃ p.2)) ≤
      ((A.q₃ : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y₃) +
        (Fintype.card F : ℝ) ^ 3 * (A.q₃.choose m : ℝ) * √(12 / Fintype.card Y₃) ^ m +
        √(2 / Fintype.card Y₃)) ^ 2 := by
    rw [Law.ex_prod]
    refine Law.ex_le_const _ fun H₀ => ?_
    have hprob (H₃ : X₃ → Y₃) :
        A.prob H₀ H₃ (PolyBindWin poly grindOk delta (x₃₁ H₀) (x₃₂ H₀) ch₃ H₃) =
          (A.compileFixedH0 H₀).prob (standardOracle H₃)
            (PolyBindWin poly grindOk delta (x₃₁ H₀) (x₃₂ H₀) ch₃ H₃) :=
      (A.compileFixedH0_prob H₀ H₃ _).symm
    simp only [hprob]
    rw [← A.compileFixedH0_queries H₀]
    exact faest_h3_poly_binding_hilbert_prob_le (A.compileFixedH0 H₀) poly grindOk delta hInj
      (x₃₁ H₀) (x₃₂ H₀) ch₃ hm
  exact hunion.trans (add_le_add hcase1 hcase2)

/-- Concrete Edit C3 instantiation of `faest_prime_qmb_two_oracle_hilbert_bound`. -/
theorem faest_prime_edit_c3_qmb_two_oracle_hilbert_bound [Field F] [Fintype F]
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃ : Out → Y₀ → X₃) (ch₃ : Out → Y₃)
    (splitMu : Y₀ → F × F) (hSplitInj : Function.Injective splitMu)
    (vFixed a₁ a₂ : Out → F)
    (hPoly : ∀ o μ, poly (x₃ o μ) =
      editC3Poly (vFixed o) (a₁ o) (a₂ o) (delta (ch₃ o)) (splitMu μ).1 (splitMu μ).2)
    {m : ℕ} (hm : 1 ≤ m) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) ≤
      ((2 / 3 : ℝ) * √(6 * (A.q₀ : ℝ) ^ 3 / Fintype.card Y₀) + 2 * √(2 / Fintype.card Y₀)) ^ 2 +
      ((A.q₃ : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y₃) +
        (Fintype.card F : ℝ) ^ 3 * (A.q₃.choose m : ℝ) * √(12 / Fintype.card Y₃) ^ m +
        √(2 / Fintype.card Y₃)) ^ 2 := by
  have h1 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) ≤
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂
          (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ p.1 p.2)) :=
    Law.ex_mono _ fun p => A.prob_mono p.1 p.2 fun o ho =>
      faestEditC3Win_imp_faestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃ ch₃
        splitMu hSplitInj vFixed a₁ a₂ hPoly p.1 p.2 o ho
  exact h1.trans (faest_prime_qmb_two_oracle_hilbert_bound A poly grindOk delta hInj z₀₁ z₀₂
    (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ hm)

end TwoOracleGame

/-! ### Bonus: Arbitrary Quantum Superposition `either (standardOracle H₀) (standardOracle H₃)` -/

section SuperpositionEither

section CompileEitherLeft

variable {X Y Qfix W Out : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Qfix] [DecidableEq Qfix] [Fintype W] [DecidableEq W]

private def idleKet (x₀ : X) : Ket (X × Y) := tensor (ket x₀) (uniformKet Y)

omit [DecidableEq Y] in
private lemma isState_idleKet (x₀ : X) : IsState (idleKet (Y := Y) x₀) :=
  (isState_ket x₀).tensor isState_uniformKet

private lemma standardOracle_idleKet (x₀ : X) (H : X → Y) :
    standardOracle H *ᵥ idleKet x₀ = idleKet x₀ := by
  ext ⟨x, y⟩
  rw [standardOracle_mulVec]
  simp [idleKet, uniformKet]

private def eitherEmbed (x₀ : X) :
    Matrix ((X × Y) × (Option Qfix × W)) (((X × Y) ⊕ Qfix) × W) ℂ :=
  of fun a b =>
    if a.2.2 = b.2 then
      match a.2.1, b.1 with
      | none, Sum.inl q => if a.1 = q then 1 else 0
      | some r, Sum.inr r' => if r = r' then idleKet x₀ a.1 else 0
      | _, _ => 0
    else 0

omit [AddCommGroup Y] in
private lemma eitherEmbed_mulVec_inl (x₀ : X) (q : X × Y) (w : W) :
    eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀ *ᵥ ket (Sum.inl q, w) = ket (q, (none, w)) := by
  ext ⟨q', c, w'⟩
  rw [mulVec_ket]
  dsimp only [eitherEmbed]
  rw [of_apply, ket_def]
  cases c <;> by_cases hq : q' = q <;> by_cases hw : w' = w <;> simp [hq, hw]

omit [AddCommGroup Y] in
private lemma eitherEmbed_mulVec_inr (x₀ : X) (r : Qfix) (w : W) :
    eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀ *ᵥ ket (Sum.inr r, w) =
      tensor (idleKet (Y := Y) x₀) (ket (some r, w)) := by
  ext ⟨q', c, w'⟩
  rw [mulVec_ket]
  dsimp only [eitherEmbed]
  rw [of_apply, tensor_apply, ket_def]
  cases c with
  | none => simp
  | some r' =>
    by_cases hr : r' = r <;> by_cases hw : w' = w <;> simp [hr, hw]

omit [AddCommGroup Y] in
private lemma eitherEmbed_mulVec_none (x₀ : X) (ψ : Ket (((X × Y) ⊕ Qfix) × W))
    (q : X × Y) (w : W) :
    (eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀ *ᵥ ψ) (q, (none, w)) = ψ (Sum.inl q, w) := by
  let V := eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀
  change (V *ᵥ ψ) (q, (none, w)) = ψ (Sum.inl q, w)
  rw [← braket_ket_left (q, (none, w)) (V *ᵥ ψ), braket_mulVec_right]
  have hket : Vᴴ *ᵥ ket (q, (none, w)) = ket (Sum.inl q, w) := by
    ext b
    rw [← braket_ket_left b (Vᴴ *ᵥ ket (q, (none, w))), braket_mulVec_right,
      conjTranspose_conjTranspose]
    rcases b with ⟨qb | rb, wb⟩
    · rw [show V *ᵥ ket (Sum.inl qb, wb) = ket (qb, (none, wb)) from
        eitherEmbed_mulVec_inl x₀ qb wb, braket_ket_right]
      by_cases hq : qb = q <;> by_cases hw : wb = w <;> simp [ket_apply, hq, hw, eq_comm]
    · rw [show V *ᵥ ket (Sum.inr rb, wb) = tensor (idleKet x₀) (ket (some rb, wb)) from
        eitherEmbed_mulVec_inr x₀ rb wb, braket_ket_right]
      simp [ket_def]
  rw [hket, braket_ket_left]

omit [AddCommGroup Y] in
private lemma eitherEmbed_mulVec_some (x₀ : X) (ψ : Ket (((X × Y) ⊕ Qfix) × W))
    (q : X × Y) (r : Qfix) (w : W) :
    (eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀ *ᵥ ψ) (q, (some r, w)) =
      idleKet (Y := Y) x₀ q * ψ (Sum.inr r, w) := by
  let V := eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀
  change (V *ᵥ ψ) (q, (some r, w)) = idleKet (Y := Y) x₀ q * ψ (Sum.inr r, w)
  rw [← braket_ket_left (q, (some r, w)) (V *ᵥ ψ), braket_mulVec_right]
  have hket : Vᴴ *ᵥ ket (q, (some r, w)) = star (idleKet (Y := Y) x₀ q) • ket (Sum.inr r, w) := by
    ext b
    rw [← braket_ket_left b (Vᴴ *ᵥ ket (q, (some r, w))), braket_mulVec_right,
      conjTranspose_conjTranspose]
    rcases b with ⟨qb | rb, wb⟩
    · rw [show V *ᵥ ket (Sum.inl qb, wb) = ket (qb, (none, wb)) from
        eitherEmbed_mulVec_inl x₀ qb wb, braket_ket_right]
      simp [ket_def]
    · rw [show V *ᵥ ket (Sum.inr rb, wb) = tensor (idleKet x₀) (ket (some rb, wb)) from
        eitherEmbed_mulVec_inr x₀ rb wb, braket_ket_right]
      by_cases hr : r = rb <;> by_cases hw : w = wb <;>
        simp [ket_def, hr, hw, Ne.symm]
  rw [hket, braket_smul_left, star_star, braket_ket_left]

private lemma isIsometry_eitherEmbed (x₀ : X) :
    IsIsometry (eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀) := by
  let V := eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀
  refine ext_ket fun b => funext fun a => ?_
  have hba : ((Vᴴ * V) *ᵥ ket b) a = braket (V *ᵥ ket a) (V *ᵥ ket b) := by
    rw [← mulVec_mulVec, ← braket_ket_left a (Vᴴ *ᵥ V *ᵥ ket b), braket_mulVec_right,
      conjTranspose_conjTranspose]
  rw [hba, one_mulVec, ket_apply]
  rcases a with ⟨qa | ra, wa⟩ <;> rcases b with ⟨qb | rb, wb⟩
  · rw [show V *ᵥ ket (Sum.inl qa, wa) = ket (qa, (none, wa)) from eitherEmbed_mulVec_inl x₀ qa wa,
      show V *ᵥ ket (Sum.inl qb, wb) = ket (qb, (none, wb)) from eitherEmbed_mulVec_inl x₀ qb wb,
      braket_ket_left]
    simp [ket_apply]
  · rw [show V *ᵥ ket (Sum.inl qa, wa) = ket (qa, (none, wa)) from eitherEmbed_mulVec_inl x₀ qa wa,
      show V *ᵥ ket (Sum.inr rb, wb) = tensor (idleKet x₀) (ket (some rb, wb)) from
        eitherEmbed_mulVec_inr x₀ rb wb, braket_ket_left]
    simp [ket_def]
  · rw [show V *ᵥ ket (Sum.inr ra, wa) = tensor (idleKet x₀) (ket (some ra, wa)) from
        eitherEmbed_mulVec_inr x₀ ra wa,
      show V *ᵥ ket (Sum.inl qb, wb) = ket (qb, (none, wb)) from eitherEmbed_mulVec_inl x₀ qb wb,
      braket_ket_right]
    simp [ket_def]
  · rw [show V *ᵥ ket (Sum.inr ra, wa) = tensor (idleKet x₀) (ket (some ra, wa)) from
        eitherEmbed_mulVec_inr x₀ ra wa,
      show V *ᵥ ket (Sum.inr rb, wb) = tensor (idleKet x₀) (ket (some rb, wb)) from
        eitherEmbed_mulVec_inr x₀ rb wb,
      braket_tensor, (isState_idleKet x₀).braket_self, one_mul, braket_ket_left]
    simp [ket_apply]

private def liftOptionOp (O : Op Qfix) : Op (Option Qfix) :=
  of fun c₁ c₂ =>
    match c₁, c₂ with
    | none, none => 1
    | some r₁, some r₂ => O r₁ r₂
    | _, _ => 0

private lemma isUnitary_liftOptionOp {O : Op Qfix} (hO : IsUnitary O) :
    IsUnitary (liftOptionOp O) := by
  ext c₁ c₂
  rw [mul_apply, Fintype.sum_option]
  cases c₁ with
  | none =>
    cases c₂ with
    | none => simp [liftOptionOp, one_apply]
    | some r₂ => simp [liftOptionOp, one_apply]
  | some r₁ =>
    cases c₂ with
    | none => simp [liftOptionOp, one_apply]
    | some r₂ =>
      have h := congrFun (congrFun hO.conjTranspose_mul r₁) r₂
      simpa only [mul_apply, conjTranspose_apply, liftOptionOp, of_apply, one_apply,
        Option.some.injEq, mul_zero, zero_add] using h

private lemma liftOptionOp_mulVec_none (O : Op Qfix) :
    liftOptionOp O *ᵥ ket (none : Option Qfix) = ket none := by
  ext c
  rw [mulVec_ket]
  dsimp only [liftOptionOp]
  rw [of_apply, ket_def]
  cases c <;> simp

private lemma liftOptionOp_mulVec_some (O : Op Qfix) (r : Qfix) :
    liftOptionOp O *ᵥ ket (some r) = fun c => c.elim 0 (fun r' => O r' r) := by
  ext c
  rw [mulVec_ket]
  dsimp only [liftOptionOp]
  rw [of_apply]
  cases c <;> simp

private def liftFixOp (O : Op Qfix) : Op ((X × Y) × (Option Qfix × W)) :=
  (1 : Op (X × Y)) ⊗ₖ (liftOptionOp O ⊗ₖ (1 : Op W))

omit [AddCommGroup Y] in
private lemma isUnitary_liftFixOp {O : Op Qfix} (hO : IsUnitary O) :
    IsUnitary (liftFixOp (X := X) (Y := Y) (W := W) O) :=
  isUnitary_one.kronecker ((isUnitary_liftOptionOp hO).kronecker isUnitary_one)

private lemma either_mulVec_ket_inl {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (O₁ : Op Q₁) (O₂ : Op Q₂) (q : Q₁) :
    either O₁ O₂ *ᵥ ket (Sum.inl q) = fun b => b.elim (fun q' => O₁ q' q) (fun _ => 0) := by
  ext b
  rw [mulVec_ket]
  cases b <;> simp [either]

private lemma either_mulVec_ket_inr {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (O₁ : Op Q₁) (O₂ : Op Q₂) (r : Q₂) :
    either O₁ O₂ *ᵥ ket (Sum.inr r) = fun b => b.elim (fun _ => 0) (fun r' => O₂ r' r) := by
  ext b
  rw [mulVec_ket]
  cases b <;> simp [either]

private lemma eitherEmbed_intertwines (x₀ : X) (H : X → Y) (O : Op Qfix) :
    liftFixOp (X := X) (Y := Y) (W := W) O *
      (standardOracle H ⊗ₖ (1 : Op (Option Qfix × W))) *
      eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀ =
    eitherEmbed (Y := Y) (Qfix := Qfix) (W := W) x₀ *
      (either (standardOracle H) O ⊗ₖ (1 : Op W)) := by
  refine ext_ket fun ⟨b, w⟩ => ?_
  cases b with
  | inl q =>
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, eitherEmbed_mulVec_inl]
    have hlhs :
        liftFixOp (X := X) (Y := Y) (W := W) O *ᵥ
          (standardOracle H ⊗ₖ (1 : Op (Option Qfix × W))) *ᵥ ket (q, (none, w)) =
        ket ((q.1, q.2 + H q.1), (none, w)) := by
      rw [← tensor_ket, kronecker_mulVec_tensor, one_mulVec, standardOracle, basisMap_mulVec_ket]
      simp only [liftFixOp]
      rw [← tensor_ket (none : Option Qfix) w, kronecker_mulVec_tensor, one_mulVec,
        kronecker_mulVec_tensor, one_mulVec, liftOptionOp_mulVec_none, tensor_ket, tensor_ket]
    have hrhs :
        either (standardOracle H) O ⊗ₖ (1 : Op W) *ᵥ ket (Sum.inl q, w) =
          ket (Sum.inl (q.1, q.2 + H q.1), w) := by
      ext ⟨b', w'⟩
      rw [← tensor_ket, kronecker_mulVec_tensor, one_mulVec, tensor_apply, either_mulVec_ket_inl]
      cases b' with
      | inl q' =>
        by_cases hq' : q' = (q.1, q.2 + H q.1) <;> by_cases hw' : w' = w <;>
          simp [standardOracle, basisMap_apply, ket_def, hq', hw']
      | inr r' =>
        simp [ket_def]
    rw [hlhs, hrhs, eitherEmbed_mulVec_inl]
  | inr r =>
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, eitherEmbed_mulVec_inr]
    have hlhs :
        liftFixOp (X := X) (Y := Y) (W := W) O *ᵥ
          (standardOracle H ⊗ₖ (1 : Op (Option Qfix × W))) *ᵥ
          tensor (idleKet x₀) (ket (some r, w)) =
        tensor (idleKet x₀) (tensor (fun c => c.elim 0 (fun r' => O r' r)) (ket w)) := by
      rw [kronecker_mulVec_tensor, one_mulVec, standardOracle_idleKet]
      simp only [liftFixOp]
      rw [← tensor_ket (some r) w, kronecker_mulVec_tensor, one_mulVec,
        kronecker_mulVec_tensor, one_mulVec, liftOptionOp_mulVec_some]
    rw [hlhs]
    ext ⟨q', c, w'⟩
    have hact (b' : (X × Y) ⊕ Qfix) (w'' : W) :
        (either (standardOracle H) O ⊗ₖ (1 : Op W) *ᵥ ket (Sum.inr r, w)) (b', w'') =
          match b' with
          | Sum.inl _ => 0
          | Sum.inr r' => O r' r * ket w w'' := by
      rw [← tensor_ket, kronecker_mulVec_tensor, one_mulVec, tensor_apply, either_mulVec_ket_inr]
      cases b' with
      | inl q'' => simp
      | inr r' => simp
    cases c with
    | none =>
      rw [eitherEmbed_mulVec_none, hact]
      simp [tensor_apply]
    | some r' =>
      rw [eitherEmbed_mulVec_some, hact]
      simp [tensor_apply]

private lemma isUnitary_extend_by_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix κ ι ℂ} (hV : IsIsometry V) {U : Op ι} (hU : IsUnitary U) :
    IsUnitary (V * U * Vᴴ + (1 - V * Vᴴ)) := by
  have h1 : Vᴴ * (1 - V * Vᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV.conjTranspose_mul, Matrix.one_mul,
      sub_self]
  have h2 : (1 - V * Vᴴ) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV.conjTranspose_mul, Matrix.mul_one,
      sub_self]
  have h3 : (1 - V * Vᴴ)ᴴ = 1 - V * Vᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have h4 : (1 - V * Vᴴ) * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.zero_mul, sub_zero]
  rw [IsUnitary, IsIsometry, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, h3, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have ha : V * (Uᴴ * Vᴴ) * (V * U * Vᴴ) = V * Vᴴ := by
    calc
      V * (Uᴴ * Vᴴ) * (V * U * Vᴴ) = V * Uᴴ * (Vᴴ * V) * U * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Uᴴ * U) * Vᴴ := by
          rw [hV.conjTranspose_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hU.conjTranspose_mul, Matrix.mul_one]
  have hb : V * (Uᴴ * Vᴴ) * (1 - V * Vᴴ) = 0 := by
    calc
      V * (Uᴴ * Vᴴ) * (1 - V * Vᴴ) = V * Uᴴ * (Vᴴ * (1 - V * Vᴴ)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero]
  have hc : (1 - V * Vᴴ) * (V * U * Vᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]
  rw [ha, hb, hc, h4, add_zero, zero_add, add_sub_cancel]

/-- Compile a superposition `either (standardOracle H) O_fix` query algorithm into a pure
`QueryAlgorithm (X × Y) Out` with identical query count and exact output distribution. -/
@[reducible] def compileEitherLeft (x₀ : X) (A : QueryAlgorithm ((X × Y) ⊕ Qfix) Out)
    (O_fix : Op Qfix) (hO_fix : IsUnitary O_fix) : QueryAlgorithm (X × Y) Out :=
  let V := eitherEmbed (Y := Y) (Qfix := Qfix) (W := A.Work) x₀
  have hV : IsIsometry V := isIsometry_eitherEmbed x₀
  { Work := Option Qfix × A.Work
    queries := A.queries
    start := V *ᵥ A.start
    start_isState := hV.isState_mulVec A.start_isState
    step := fun t => (V * A.step t * Vᴴ + (1 - V * Vᴴ)) * liftFixOp O_fix
    step_isUnitary := fun t =>
      (isUnitary_extend_by_isometry hV (A.step_isUnitary t)).mul (isUnitary_liftFixOp hO_fix)
    output := fun z =>
      match z.2.1 with
      | none => A.output (Sum.inl z.1, z.2.2)
      | some r => A.output (Sum.inr r, z.2.2) }

theorem compileEitherLeft_queries (x₀ : X) (A : QueryAlgorithm ((X × Y) ⊕ Qfix) Out)
    (O_fix : Op Qfix) (hO_fix : IsUnitary O_fix) :
    (compileEitherLeft x₀ A O_fix hO_fix).queries = A.queries := rfl

theorem compileEitherLeft_prob (x₀ : X) (A : QueryAlgorithm ((X × Y) ⊕ Qfix) Out)
    (O_fix : Op Qfix) (hO_fix : IsUnitary O_fix) (H : X → Y) (E : Out → Prop) :
    (compileEitherLeft x₀ A O_fix hO_fix).prob (standardOracle H) E =
      A.prob (either (standardOracle H) O_fix) E := by
  let V := eitherEmbed (Y := Y) (Qfix := Qfix) (W := A.Work) x₀
  have hV : IsIsometry V := isIsometry_eitherEmbed x₀
  have hstate (t : ℕ) :
      (compileEitherLeft x₀ A O_fix hO_fix).state (standardOracle H) t =
        V *ᵥ A.state (either (standardOracle H) O_fix) t := by
    induction t with
    | zero =>
      simp only [QueryAlgorithm.state_zero]
      rfl
    | succ t ih =>
      rw [QueryAlgorithm.state_succ, QueryAlgorithm.state_succ, ih]
      change ((V * A.step t * Vᴴ + (1 - V * Vᴴ)) * liftFixOp O_fix) *ᵥ
          (standardOracle H ⊗ₖ (1 : Op (Option Qfix × A.Work))) *ᵥ
          V *ᵥ A.state (either (standardOracle H) O_fix) t =
        V *ᵥ A.step t *ᵥ (either (standardOracle H) O_fix ⊗ₖ (1 : Op A.Work)) *ᵥ
          A.state (either (standardOracle H) O_fix) t
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      congr 1
      have hact : (V * A.step t * Vᴴ + (1 - V * Vᴴ)) * V = V * A.step t := by
        rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (V * A.step t),
          hV.conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc V, hV.conjTranspose_mul,
          Matrix.mul_one, sub_self, add_zero]
      calc
        (V * A.step t * Vᴴ + (1 - V * Vᴴ)) * liftFixOp O_fix *
            (standardOracle H ⊗ₖ (1 : Op (Option Qfix × A.Work))) * V
            = (V * A.step t * Vᴴ + (1 - V * Vᴴ)) *
                (liftFixOp O_fix * (standardOracle H ⊗ₖ (1 : Op (Option Qfix × A.Work))) * V) := by
              simp only [Matrix.mul_assoc]
        _ = (V * A.step t * Vᴴ + (1 - V * Vᴴ)) *
              (V * (either (standardOracle H) O_fix ⊗ₖ (1 : Op A.Work))) := by
              rw [eitherEmbed_intertwines]
        _ = ((V * A.step t * Vᴴ + (1 - V * Vᴴ)) * V) *
              (either (standardOracle H) O_fix ⊗ₖ (1 : Op A.Work)) := by
              simp only [Matrix.mul_assoc]
        _ = V * A.step t * (either (standardOracle H) O_fix ⊗ₖ (1 : Op A.Work)) := by
              rw [hact]
  have hprob_V (ψ : Ket (((X × Y) ⊕ Qfix) × A.Work)) :
      outcomeProb (V *ᵥ ψ) (fun z => E ((compileEitherLeft x₀ A O_fix hO_fix).output z)) =
        outcomeProb ψ (fun z => E (A.output z)) := by
    have hV_none (q : X × Y) (w : A.Work) : (V *ᵥ ψ) (q, (none, w)) = ψ (Sum.inl q, w) :=
      eitherEmbed_mulVec_none x₀ ψ q w
    have hV_some (q : X × Y) (r : Qfix) (w : A.Work) :
        (V *ᵥ ψ) (q, (some r, w)) = idleKet x₀ q * ψ (Sum.inr r, w) :=
      eitherEmbed_mulVec_some x₀ ψ q r w
    change outcomeProb (V *ᵥ ψ)
        (fun z : (X × Y) × (Option Qfix × A.Work) =>
          E (match z.2.1 with
            | none => A.output (Sum.inl z.1, z.2.2)
            | some r => A.output (Sum.inr r, z.2.2))) =
      outcomeProb ψ (fun z => E (A.output z))
    rw [outcomeProb_eq_sum_fst, outcomeProb_eq_sum_fst ψ, Fintype.sum_sum_type]
    have hinner (q : X × Y) :
        outcomeProb (fun cw : Option Qfix × A.Work => (V *ᵥ ψ) (q, cw))
          (fun cw => E (match cw.1 with
            | none => A.output (Sum.inl q, cw.2)
            | some r => A.output (Sum.inr r, cw.2))) =
        outcomeProb (fun w : A.Work => ψ (Sum.inl q, w)) (fun w => E (A.output (Sum.inl q, w))) +
        ∑ r : Qfix, ‖idleKet x₀ q‖ ^ 2 *
          outcomeProb (fun w : A.Work => ψ (Sum.inr r, w)) (fun w => E (A.output (Sum.inr r, w))) := by
      rw [outcomeProb_eq_sum_fst, Fintype.sum_option]
      congr 1
      · refine sum_congr rfl fun w _ => ?_
        dsimp only
        rw [hV_none]
      · refine sum_congr rfl fun r _ => ?_
        simp only [outcomeProb, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        by_cases hE : E (A.output (Sum.inr r, w))
        · simp [hE, hV_some, mul_pow]
        · simp [hE]
    simp only [hinner, sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_mul]
    have h1 : ∑ q : X × Y, ‖idleKet x₀ q‖ ^ 2 = 1 := isState_idleKet x₀
    rw [h1, one_mul]
  rw [QueryAlgorithm.prob, compileEitherLeft_queries, hstate]
  exact hprob_V _

end CompileEitherLeft

section CompileEitherRight

variable {Qfix X Y Out : Type}
  [Fintype Qfix] [DecidableEq Qfix]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

@[reducible] private def swapEitherAlg (A : QueryAlgorithm (Qfix ⊕ (X × Y)) Out) :
    QueryAlgorithm ((X × Y) ⊕ Qfix) Out :=
  let e : ((Qfix ⊕ (X × Y)) × A.Work) ≃ (((X × Y) ⊕ Qfix) × A.Work) :=
    Equiv.prodCongr (Equiv.sumComm Qfix (X × Y)) (Equiv.refl A.Work)
  let S : Matrix (((X × Y) ⊕ Qfix) × A.Work) ((Qfix ⊕ (X × Y)) × A.Work) ℂ := basisMap e
  have hS : IsIsometry S := isIsometry_basisMap e.injective
  have hS_inv : S * Sᴴ = 1 := by
    rw [conjTranspose_basisMap, basisMap_mul_basisMap]
    simpa only [Equiv.self_comp_symm] using (basisMap_id (ι := ((X × Y) ⊕ Qfix) × A.Work))
  { Work := A.Work
    queries := A.queries
    start := S *ᵥ A.start
    start_isState := hS.isState_mulVec A.start_isState
    step := fun t => S * A.step t * Sᴴ
    step_isUnitary := fun t => by
      rw [IsUnitary, IsIsometry, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc
        S * ((A.step t)ᴴ * Sᴴ) * (S * A.step t * Sᴴ)
            = S * (A.step t)ᴴ * (Sᴴ * S) * A.step t * Sᴴ := by simp only [Matrix.mul_assoc]
        _ = S * ((A.step t)ᴴ * A.step t) * Sᴴ := by
            rw [hS.conjTranspose_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = S * Sᴴ := by rw [(A.step_isUnitary t).conjTranspose_mul, Matrix.mul_one]
        _ = 1 := hS_inv
    output := A.output ∘ e.symm }

omit [AddCommGroup Y] in
private lemma swapEitherAlg_prob (A : QueryAlgorithm (Qfix ⊕ (X × Y)) Out)
    (O_fix : Op Qfix) (O : Op (X × Y)) (E : Out → Prop) :
    (swapEitherAlg A).prob (either O O_fix) E = A.prob (either O_fix O) E := by
  let e : ((Qfix ⊕ (X × Y)) × A.Work) ≃ (((X × Y) ⊕ Qfix) × A.Work) :=
    Equiv.prodCongr (Equiv.sumComm Qfix (X × Y)) (Equiv.refl A.Work)
  let S : Matrix (((X × Y) ⊕ Qfix) × A.Work) ((Qfix ⊕ (X × Y)) × A.Work) ℂ := basisMap e
  have hS : IsIsometry S := isIsometry_basisMap e.injective
  have hconj : S * (either O_fix O ⊗ₖ (1 : Op A.Work)) * Sᴴ = either O O_fix ⊗ₖ (1 : Op A.Work) := by
    refine ext_ket fun ⟨b, w⟩ => ?_
    ext ⟨b', w'⟩
    rw [conjTranspose_basisMap, ← mulVec_mulVec, ← mulVec_mulVec, basisMap_mulVec_ket,
      basisMap_equiv_mulVec, Function.comp_apply]
    simp only [e, Equiv.prodCongr_symm, Equiv.sumComm_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      Equiv.sumComm_apply, Equiv.refl_apply, Prod.map_apply]
    rw [← tensor_ket, kronecker_mulVec_tensor, one_mulVec, tensor_apply,
      ← tensor_ket, kronecker_mulVec_tensor, one_mulVec, tensor_apply]
    cases b with
    | inl q =>
      rw [Sum.swap_inl, either_mulVec_ket_inr, either_mulVec_ket_inl]
      cases b' <;> simp
    | inr r =>
      rw [Sum.swap_inr, either_mulVec_ket_inl, either_mulVec_ket_inr]
      cases b' <;> simp
  have hstate (t : ℕ) : (swapEitherAlg A).state (either O O_fix) t = S *ᵥ A.state (either O_fix O) t := by
    induction t with
    | zero =>
      simp only [QueryAlgorithm.state_zero]
      rfl
    | succ t ih =>
      rw [QueryAlgorithm.state_succ, QueryAlgorithm.state_succ, ih]
      change (S * A.step t * Sᴴ) *ᵥ (either O O_fix ⊗ₖ (1 : Op A.Work)) *ᵥ
          S *ᵥ A.state (either O_fix O) t =
        S *ᵥ A.step t *ᵥ (either O_fix O ⊗ₖ (1 : Op A.Work)) *ᵥ A.state (either O_fix O) t
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← hconj]
      congr 1
      calc
        S * A.step t * Sᴴ * (S * (either O_fix O ⊗ₖ (1 : Op A.Work)) * Sᴴ) * S
            = S * A.step t * (Sᴴ * S) * (either O_fix O ⊗ₖ (1 : Op A.Work)) * (Sᴴ * S) := by
              simp only [Matrix.mul_assoc]
        _ = S * A.step t * (either O_fix O ⊗ₖ (1 : Op A.Work)) := by
              rw [hS.conjTranspose_mul, Matrix.mul_one, Matrix.mul_one]
  rw [QueryAlgorithm.prob, QueryAlgorithm.prob]
  dsimp only [swapEitherAlg]
  rw [hstate]
  rw [show S *ᵥ A.state (either O_fix O) A.queries = A.state (either O_fix O) A.queries ∘ e.symm from
    basisMap_equiv_mulVec e _]
  exact outcomeProb_comp_equiv _ (fun z => E (A.output z)) e.symm

end CompileEitherRight

variable {X₀ Y₀ X₃ Y₃ F Out : Type}
  [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀] [AddCommGroup Y₀]
  [Fintype X₃] [DecidableEq X₃] [Fintype Y₃] [DecidableEq Y₃] [AddCommGroup Y₃]
  [Field F] [Fintype F]

/-- **Bonus Theorem (Superposition `either` Oracle FAEST' Quantum Message Binding):**
For ANY `QueryAlgorithm ((X₀ × Y₀) ⊕ (X₃ × Y₃)) Out` querying `either (standardOracle H₀) (standardOracle H₃)`
in arbitrary quantum superposition with total query budget `q = A.queries`, the matching sharp
`√(6p)` two-oracle bound holds with `q₀ = q₃ = A.queries`. -/
theorem faest_prime_qmb_superposition_either_hilbert_bound
    (A : QueryAlgorithm ((X₀ × Y₀) ⊕ (X₃ × Y₃)) Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    {m : ℕ} (hm : 1 ≤ m) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) ≤
      ((2 / 3 : ℝ) * √(6 * (A.queries : ℝ) ^ 3 / Fintype.card Y₀) +
        2 * √(2 / Fintype.card Y₀)) ^ 2 +
      ((A.queries : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y₃) +
        (Fintype.card F : ℝ) ^ 3 * (A.queries.choose m : ℝ) * √(12 / Fintype.card Y₃) ^ m +
        √(2 / Fintype.card Y₃)) ^ 2 := by
  have hunion :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
          (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) ≤
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
          (fun o => z₀₁ o ≠ z₀₂ o ∧ p.1 (z₀₁ o) = p.1 (z₀₂ o))) +
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
          (PolyBindWin poly grindOk delta (x₃₁ p.1) (x₃₂ p.1) ch₃ p.2)) := by
    rw [← Law.ex_add]
    exact Law.ex_mono _ fun p => A.prob_or_le _ _ _
  have hcase1 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
          (fun o => z₀₁ o ≠ z₀₂ o ∧ p.1 (z₀₁ o) = p.1 (z₀₂ o))) ≤
      ((2 / 3 : ℝ) * √(6 * (A.queries : ℝ) ^ 3 / Fintype.card Y₀) +
        2 * √(2 / Fintype.card Y₀)) ^ 2 := by
    by_cases hX₀ : Nonempty X₀
    · obtain ⟨x₀⟩ := hX₀
      rw [Law.ex_prod']
      refine Law.ex_le_const _ fun H₃ => ?_
      let B0 := compileEitherLeft x₀ A (standardOracle H₃) (isUnitary_standardOracle H₃)
      let B : QueryAlgorithm (X₀ × Y₀) (X₀ × X₀) :=
        { Work := B0.Work
          queries := B0.queries
          start := B0.start
          start_isState := B0.start_isState
          step := B0.step
          step_isUnitary := B0.step_isUnitary
          output := fun z => (z₀₁ (B0.output z), z₀₂ (B0.output z)) }
      have hprob (H₀ : X₀ → Y₀) :
          A.prob (either (standardOracle H₀) (standardOracle H₃))
            (fun o => z₀₁ o ≠ z₀₂ o ∧ H₀ (z₀₁ o) = H₀ (z₀₂ o)) =
            B.prob (standardOracle H₀) (fun p => p.1 ≠ p.2 ∧ H₀ p.1 = H₀ p.2) := by
        rw [← compileEitherLeft_prob x₀ A (standardOracle H₃) (isUnitary_standardOracle H₃) H₀]
        rfl
      simp only [hprob]
      simpa only [B, B0, compileEitherLeft_queries] using prob_collision_sharp_six_p_le B
    · refine Law.ex_le_const _ fun p => ?_
      have h0 : A.prob (either (standardOracle p.1) (standardOracle p.2))
          (fun o => z₀₁ o ≠ z₀₂ o ∧ p.1 (z₀₁ o) = p.1 (z₀₂ o)) = 0 := by
        have hfalse : ∀ o, ¬(z₀₁ o ≠ z₀₂ o ∧ p.1 (z₀₁ o) = p.1 (z₀₂ o)) :=
          fun o _ => hX₀ ⟨z₀₁ o⟩
        simp [QueryAlgorithm.prob, outcomeProb, hfalse]
      rw [h0]
      positivity
  have hcase2 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
          (PolyBindWin poly grindOk delta (x₃₁ p.1) (x₃₂ p.1) ch₃ p.2)) ≤
      ((A.queries : ℝ) * √(6 * (m - 1 : ℝ) / Fintype.card Y₃) +
        (Fintype.card F : ℝ) ^ 3 * (A.queries.choose m : ℝ) * √(12 / Fintype.card Y₃) ^ m +
        √(2 / Fintype.card Y₃)) ^ 2 := by
    by_cases hX₃ : Nonempty X₃
    · obtain ⟨x₃₀⟩ := hX₃
      rw [Law.ex_prod]
      refine Law.ex_le_const _ fun H₀ => ?_
      let B := compileEitherLeft x₃₀ (swapEitherAlg A) (standardOracle H₀)
        (isUnitary_standardOracle H₀)
      have hprob (H₃ : X₃ → Y₃) :
          A.prob (either (standardOracle H₀) (standardOracle H₃))
            (PolyBindWin poly grindOk delta (x₃₁ H₀) (x₃₂ H₀) ch₃ H₃) =
          B.prob (standardOracle H₃)
            (PolyBindWin poly grindOk delta (x₃₁ H₀) (x₃₂ H₀) ch₃ H₃) := by
        rw [compileEitherLeft_prob, swapEitherAlg_prob]
      simp only [hprob]
      simpa only [B, compileEitherLeft_queries, swapEitherAlg] using
        faest_h3_poly_binding_hilbert_prob_le B poly grindOk delta hInj (x₃₁ H₀) (x₃₂ H₀) ch₃ hm
    · refine Law.ex_le_const _ fun p => ?_
      have h0 : A.prob (either (standardOracle p.1) (standardOracle p.2))
          (PolyBindWin poly grindOk delta (x₃₁ p.1) (x₃₂ p.1) ch₃ p.2) = 0 := by
        have hfalse : ∀ o, ¬PolyBindWin poly grindOk delta (x₃₁ p.1) (x₃₂ p.1) ch₃ p.2 o :=
          fun o _ => hX₃ ⟨x₃₁ p.1 o⟩
        simp [QueryAlgorithm.prob, outcomeProb, hfalse]
      rw [h0]
      positivity
  exact hunion.trans (add_le_add hcase1 hcase2)

end SuperpositionEither

/-! ## Part 5: Unconditional Concrete Real-Number `< 1/2` Certificates at `λ ∈ {128, 192, 256}` -/

section ConcreteCertificates

set_option exponentiation.threshold 600

/-- Elementary binomial upper bound `C(q, m) ≤ q^m / m!` in `ℝ`. -/
theorem choose_le_pow_div_fact (q m : ℕ) :
    (q.choose m : ℝ) ≤ (q : ℝ) ^ m / (m.factorial : ℝ) := by
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  rw [le_div_iff₀ hfact_pos]
  have hnat : q.choose m * m.factorial ≤ q ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow q m
  exact_mod_cast hnat

/-- Generic real-number heavy-tail bound for even `m = 2 * h`: reduces
`(2^λ)³ * C(q₃, 2h) * √(12 / 2^λ)^(2h) < 2^{-k}` to a single exact `ℕ` inequality. -/
theorem heavy_tail_real_lt_invTwoPow (lam logQ h k q₃ : ℕ)
    (hq₃ : q₃ ≤ 2 ^ logQ)
    (hint : 2 ^ (3 * lam + 2 * h * logQ + k + 2 * h) * 3 ^ h <
      (2 * h).factorial * 2 ^ (lam * h)) :
    ((2 : ℝ) ^ lam) ^ 3 * (q₃.choose (2 * h) : ℝ) *
      √(12 / (2 : ℝ) ^ lam) ^ (2 * h) < 1 / (2 : ℝ) ^ k := by
  have hfact_pos : (0 : ℝ) < ((2 * h).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hpow_lam_pos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
  have hpow_k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsqrt_even : √(12 / (2 : ℝ) ^ lam) ^ (2 * h) = (12 : ℝ) ^ h / (2 : ℝ) ^ (lam * h) := by
    rw [pow_mul, Real.sq_sqrt (by positivity), div_pow, ← pow_mul]
  have hchoose : (q₃.choose (2 * h) : ℝ) ≤ (2 : ℝ) ^ (2 * h * logQ) / ((2 * h).factorial : ℝ) := by
    refine (choose_le_pow_div_fact q₃ (2 * h)).trans ?_
    refine div_le_div_of_nonneg_right ?_ hfact_pos.le
    have hq_real : (q₃ : ℝ) ≤ (2 : ℝ) ^ logQ := by exact_mod_cast hq₃
    calc
      (q₃ : ℝ) ^ (2 * h) ≤ ((2 : ℝ) ^ logQ) ^ (2 * h) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq_real (2 * h)
      _ = (2 : ℝ) ^ (2 * h * logQ) := by rw [← pow_mul, mul_comm]
  have hint_real :
      (2 : ℝ) ^ (3 * lam + 2 * h * logQ + k + 2 * h) * (3 : ℝ) ^ h <
        ((2 * h).factorial : ℝ) * (2 : ℝ) ^ (lam * h) := by
    exact_mod_cast hint
  have h12 : (12 : ℝ) ^ h = (2 : ℝ) ^ (2 * h) * (3 : ℝ) ^ h := by
    rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 by norm_num, mul_pow, ← pow_mul]
  have hlhs_le :
      ((2 : ℝ) ^ lam) ^ 3 * (q₃.choose (2 * h) : ℝ) * √(12 / (2 : ℝ) ^ lam) ^ (2 * h) ≤
        ((2 : ℝ) ^ (3 * lam + 2 * h * logQ + 2 * h) * (3 : ℝ) ^ h) /
          (((2 * h).factorial : ℝ) * (2 : ℝ) ^ (lam * h)) := by
    rw [hsqrt_even]
    calc
      ((2 : ℝ) ^ lam) ^ 3 * (q₃.choose (2 * h) : ℝ) * ((12 : ℝ) ^ h / (2 : ℝ) ^ (lam * h))
          ≤ ((2 : ℝ) ^ lam) ^ 3 * ((2 : ℝ) ^ (2 * h * logQ) / ((2 * h).factorial : ℝ)) *
              ((12 : ℝ) ^ h / (2 : ℝ) ^ (lam * h)) := by gcongr
      _ = ((2 : ℝ) ^ (3 * lam + 2 * h * logQ + 2 * h) * (3 : ℝ) ^ h) /
            (((2 * h).factorial : ℝ) * (2 : ℝ) ^ (lam * h)) := by
          rw [h12, ← pow_mul, mul_comm lam 3]
          simp only [pow_add]
          ring
  refine hlhs_le.trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) hpow_k_pos, one_mul]
  calc
    (2 : ℝ) ^ (3 * lam + 2 * h * logQ + 2 * h) * (3 : ℝ) ^ h * (2 : ℝ) ^ k
        = (2 : ℝ) ^ (3 * lam + 2 * h * logQ + k + 2 * h) * (3 : ℝ) ^ h := by
          simp only [pow_add]; ring
    _ < ((2 * h).factorial : ℝ) * (2 : ℝ) ^ (lam * h) := hint_real

/-- Sharp `H₀` collision upper bound `< 2^{-k}` in `ℝ` whenever `q₀ ≤ 2^{logQ}`,
`3 * logQ + k + 4 ≤ 2 * lam`, and `k + 6 ≤ 2 * lam`. -/
theorem h0_sharp_collision_lt_invTwoPow (lam logQ k q₀ : ℕ)
    (hq₀ : q₀ ≤ 2 ^ logQ) (h1 : 3 * logQ + k + 4 ≤ 2 * lam) (h2 : k + 6 ≤ 2 * lam) :
    ((2 / 3 : ℝ) * √(6 * (q₀ : ℝ) ^ 3 / (2 : ℝ) ^ (2 * lam)) +
      2 * √(2 / (2 : ℝ) ^ (2 * lam))) ^ 2 < 1 / (2 : ℝ) ^ k := by
  have ha_sq : ((2 / 3 : ℝ) * √(6 * (q₀ : ℝ) ^ 3 / (2 : ℝ) ^ (2 * lam))) ^ 2 ≤
      (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ k) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hq_real : (q₀ : ℝ) ≤ (2 : ℝ) ^ logQ := by exact_mod_cast hq₀
    have hq3 : (q₀ : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * logQ) := by
      calc (q₀ : ℝ) ^ 3 ≤ ((2 : ℝ) ^ logQ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_real 3
        _ = (2 : ℝ) ^ (3 * logQ) := by rw [← pow_mul, mul_comm]
    have hpow : (2 : ℝ) ^ (3 * logQ + k + 4) ≤ (2 : ℝ) ^ (2 * lam) :=
      pow_le_pow_right₀ (by norm_num) h1
    have hstep : (2 / 3 : ℝ) ^ 2 * (6 * (q₀ : ℝ) ^ 3 / (2 : ℝ) ^ (2 * lam)) ≤
        (8 / 3 : ℝ) * ((2 : ℝ) ^ (3 * logQ) / (2 : ℝ) ^ (2 * lam)) := by
      have : (2 / 3 : ℝ) ^ 2 * (6 * (q₀ : ℝ) ^ 3 / (2 : ℝ) ^ (2 * lam)) =
          (8 / 3 : ℝ) * ((q₀ : ℝ) ^ 3 / (2 : ℝ) ^ (2 * lam)) := by ring
      rw [this]
      gcongr
    refine hstep.trans ?_
    rw [show (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ k) = 1 / (4 * (2 : ℝ) ^ k) by ring,
      show (8 / 3 : ℝ) * ((2 : ℝ) ^ (3 * logQ) / (2 : ℝ) ^ (2 * lam)) =
        (8 * (2 : ℝ) ^ (3 * logQ)) / (3 * (2 : ℝ) ^ (2 * lam)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h2pow : (2 : ℝ) ^ (3 * logQ + k + 4) = 16 * ((2 : ℝ) ^ (3 * logQ) * (2 : ℝ) ^ k) := by
      simp only [pow_add]; ring
    have hmul : 8 * (2 : ℝ) ^ (3 * logQ) * (4 * (2 : ℝ) ^ k) =
        32 * ((2 : ℝ) ^ (3 * logQ) * (2 : ℝ) ^ k) := by ring
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * logQ) * (2 : ℝ) ^ k := by positivity
    linarith
  have hb_sq : (2 * √(2 / (2 : ℝ) ^ (2 * lam))) ^ 2 < (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ k) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hpow : (2 : ℝ) ^ (k + 6) ≤ (2 : ℝ) ^ (2 * lam) :=
      pow_le_pow_right₀ (by norm_num) h2
    have h2pow : (2 : ℝ) ^ (k + 6) = 64 * (2 : ℝ) ^ k := by simp only [pow_add]; ring
    rw [show (2 : ℝ) ^ 2 * (2 / (2 : ℝ) ^ (2 * lam)) = 8 / (2 : ℝ) ^ (2 * lam) by ring,
      show (1 / 4 : ℝ) * (1 / (2 : ℝ) ^ k) = 1 / (4 * (2 : ℝ) ^ k) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    linarith
  have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
    nlinarith [sq_nonneg (x - y)]
  linarith [hsq ((2 / 3 : ℝ) * √(6 * (q₀ : ℝ) ^ 3 / (2 : ℝ) ^ (2 * lam)))
    (2 * √(2 / (2 : ℝ) ^ (2 * lam)))]

/-- Direct extraction-term real bound: `√(2 / 2^λ) < 2^{-k}` whenever `2 * k + 1 < λ`. -/
theorem sqrt_two_div_twoPow_lt_invTwoPow (lam k : ℕ) (h : 2 * k + 1 < lam) :
    √(2 / (2 : ℝ) ^ lam) < 1 / (2 : ℝ) ^ k := by
  refine Real.sqrt_lt' (by positivity) |>.2 ?_
  rw [div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow : (2 : ℝ) ^ (2 * k + 1) < (2 : ℝ) ^ lam :=
    pow_lt_pow_right₀ (by norm_num) h
  simpa only [pow_succ, mul_comm (2 : ℝ) ((2 : ℝ) ^ (k * 2)), mul_comm 2 k] using hpow

/-- Unified real-number `< 1/2` combination lemma for all three FAEST' security levels:
if `case1 < 2^{-k}`, `main ≤ 7 / 10`, `heavy < 2^{-k}`, `ext < 2^{-k}` with `10 ≤ k`,
then `case1 + (main + heavy + ext)² < 1 / 2`. -/
theorem combined_real_qmb_lt_half {case1 main heavy ext : ℝ} {k : ℕ}
    (hk : 10 ≤ k)
    (hcase1 : case1 < 1 / (2 : ℝ) ^ k)
    (hmain0 : 0 ≤ main) (hmain : main ≤ 7 / 10)
    (hheavy0 : 0 ≤ heavy) (hheavy : heavy < 1 / (2 : ℝ) ^ k)
    (hext0 : 0 ≤ ext) (hext : ext < 1 / (2 : ℝ) ^ k) :
    case1 + (main + heavy + ext) ^ 2 < 1 / 2 := by
  have h2k : (1024 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hinv : 1 / (2 : ℝ) ^ k ≤ 1 / 1024 :=
    one_div_le_one_div_of_le (by norm_num) h2k
  have hc1 : case1 < 1 / 1024 := hcase1.trans_le hinv
  have hsum : main + heavy + ext < 7 / 10 + 2 / 1024 := by linarith
  have hsq : (main + heavy + ext) ^ 2 < (7 / 10 + 2 / 1024 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hsum (by positivity) two_ne_zero
  linarith [show (1 / 1024 : ℝ) + (7 / 10 + 2 / 1024 : ℝ) ^ 2 < 1 / 2 by norm_num]

private lemma main_term_le_seven_tenths (lam logQ m q₃ : ℕ)
    (hm : 1 ≤ m) (hq₃ : q₃ ≤ 2 ^ logQ) (h2log : 2 * logQ ≤ lam)
    (hcheck : 600 * (m - 1) ≤ 49 * 2 ^ (lam - 2 * logQ)) :
    (q₃ : ℝ) * √(6 * (m - 1 : ℝ) / (2 : ℝ) ^ lam) ≤ 7 / 10 := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
  have hq_real : (q₃ : ℝ) ≤ (2 : ℝ) ^ logQ := by exact_mod_cast hq₃
  have hq2 : (q₃ : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * logQ) := by
    calc (q₃ : ℝ) ^ 2 ≤ ((2 : ℝ) ^ logQ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_real 2
      _ = (2 : ℝ) ^ (2 * logQ) := by rw [← pow_mul, mul_comm]
  have hcheck_real : (600 : ℝ) * ((m : ℝ) - 1) ≤ 49 * (2 : ℝ) ^ (lam - 2 * logQ) := by
    have hnat : (600 * (m - 1) : ℕ) ≤ 49 * 2 ^ (lam - 2 * logQ) := hcheck
    have hcast : ((600 * (m - 1) : ℕ) : ℝ) ≤ ((49 * 2 ^ (lam - 2 * logQ) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hm] at hcast
    exact hcast
  have hsplit : (2 : ℝ) ^ lam = (2 : ℝ) ^ (2 * logQ) * (2 : ℝ) ^ (lam - 2 * logQ) := by
    rw [← pow_add, Nat.add_sub_of_le h2log]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num), hsplit]
  have hstep : (q₃ : ℝ) ^ 2 * (6 * ((m : ℝ) - 1)) * 10 ^ 2 ≤
      (2 : ℝ) ^ (2 * logQ) * (600 * ((m : ℝ) - 1)) := by
    have : (q₃ : ℝ) ^ 2 * (6 * ((m : ℝ) - 1)) * 10 ^ 2 =
        (q₃ : ℝ) ^ 2 * (600 * ((m : ℝ) - 1)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hq2 (by positivity)
  have hstep2 : (2 : ℝ) ^ (2 * logQ) * (600 * ((m : ℝ) - 1)) ≤
      (2 : ℝ) ^ (2 * logQ) * (49 * (2 : ℝ) ^ (lam - 2 * logQ)) :=
    mul_le_mul_of_nonneg_left hcheck_real (by positivity)
  linarith [hstep.trans hstep2]

private lemma heavy_int_128 :
    2 ^ (3 * 128 + 2 * 30 * 59 + 60 + 2 * 30) * 3 ^ 30 < (2 * 30).factorial * 2 ^ (128 * 30) := by
  have h : 2 ^ 204 * 3 ^ 30 < (60 : ℕ).factorial := by decide
  have h1 : 3 * 128 + 2 * 30 * 59 + 60 + 2 * 30 = 204 + 128 * 30 := by omega
  rw [h1, pow_add, mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

private lemma heavy_int_192 :
    2 ^ (3 * 192 + 2 * 40 * 91 + 66 + 2 * 40) * 3 ^ 40 < (2 * 40).factorial * 2 ^ (192 * 40) := by
  have h : 2 ^ 322 * 3 ^ 40 < (80 : ℕ).factorial := by decide
  have h1 : 3 * 192 + 2 * 40 * 91 + 66 + 2 * 40 = 322 + 192 * 40 := by omega
  rw [h1, pow_add, mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

private lemma heavy_int_256 :
    2 ^ (3 * 256 + 2 * 49 * 122 + 62 + 2 * 49) * 3 ^ 49 < (2 * 49).factorial * 2 ^ (256 * 49) := by
  have h : 2 ^ 340 * 3 ^ 49 < (98 : ℕ).factorial := by decide
  have h1 : 3 * 256 + 2 * 49 * 122 + 62 + 2 * 49 = 340 + 256 * 49 := by omega
  rw [h1, pow_add, mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

variable {X₀ Y₀ X₃ Y₃ F Out : Type}
  [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀] [AddCommGroup Y₀]
  [Fintype X₃] [DecidableEq X₃] [Fintype Y₃] [DecidableEq Y₃] [AddCommGroup Y₃]
  [Field F] [Fintype F]

/-- **Unconditional FAEST'-128 (`λ = 128`) `< 1/2` `ℂ`-Hilbert Quantum Message-Binding Certificate:**
`|F| = |Y₃| = 2^128`, `|Y₀| = 2^256`, `q₀ ≤ 2^59`, `q₃ ≤ 2^59` (`m = 60`) `⟹ 𝔼_{(H₀,H₃)}[Pr[Win]] < 1/2`. -/
theorem faest_prime_qmb_hilbert_128_lt_half
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (hF : Fintype.card F = 2 ^ 128)
    (hY₃ : Fintype.card Y₃ = 2 ^ 128)
    (hY₀ : Fintype.card Y₀ = 2 ^ 256)
    (hq₀ : A.q₀ ≤ 2 ^ 59)
    (hq₃ : A.q₃ ≤ 2 ^ 59) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) < 1 / 2 := by
  have hbound := faest_prime_qmb_two_oracle_hilbert_bound A poly grindOk delta hInj
    z₀₁ z₀₂ x₃₁ x₃₂ ch₃ (m := 60) (by omega)
  have hF' : (Fintype.card F : ℝ) = (2 : ℝ) ^ 128 := by exact_mod_cast hF
  have hY₃' : (Fintype.card Y₃ : ℝ) = (2 : ℝ) ^ 128 := by exact_mod_cast hY₃
  have hY₀' : (Fintype.card Y₀ : ℝ) = (2 : ℝ) ^ (2 * 128) := by
    rw [show 2 * 128 = 256 by norm_num]; exact_mod_cast hY₀
  rw [hF', hY₃', hY₀'] at hbound
  refine hbound.trans_lt (combined_real_qmb_lt_half (k := 60) (by omega) ?_ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_)
  · exact h0_sharp_collision_lt_invTwoPow 128 59 60 A.q₀ hq₀ (by omega) (by omega)
  · exact main_term_le_seven_tenths 128 59 60 A.q₃ (by omega) hq₃ (by omega) (by norm_num)
  · simpa only [show 2 * 30 = 60 by norm_num] using
      heavy_tail_real_lt_invTwoPow 128 59 30 60 A.q₃ hq₃ heavy_int_128
  · exact sqrt_two_div_twoPow_lt_invTwoPow 128 60 (by omega)

/-- **Unconditional FAEST'-192 (`λ = 192`) `< 1/2` `ℂ`-Hilbert Quantum Message-Binding Certificate:**
`|F| = |Y₃| = 2^192`, `|Y₀| = 2^384`, `q₀ ≤ 2^91`, `q₃ ≤ 2^91` (`m = 80`) `⟹ 𝔼_{(H₀,H₃)}[Pr[Win]] < 1/2`. -/
theorem faest_prime_qmb_hilbert_192_lt_half
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (hF : Fintype.card F = 2 ^ 192)
    (hY₃ : Fintype.card Y₃ = 2 ^ 192)
    (hY₀ : Fintype.card Y₀ = 2 ^ 384)
    (hq₀ : A.q₀ ≤ 2 ^ 91)
    (hq₃ : A.q₃ ≤ 2 ^ 91) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) < 1 / 2 := by
  have hbound := faest_prime_qmb_two_oracle_hilbert_bound A poly grindOk delta hInj
    z₀₁ z₀₂ x₃₁ x₃₂ ch₃ (m := 80) (by omega)
  have hF' : (Fintype.card F : ℝ) = (2 : ℝ) ^ 192 := by exact_mod_cast hF
  have hY₃' : (Fintype.card Y₃ : ℝ) = (2 : ℝ) ^ 192 := by exact_mod_cast hY₃
  have hY₀' : (Fintype.card Y₀ : ℝ) = (2 : ℝ) ^ (2 * 192) := by
    rw [show 2 * 192 = 384 by norm_num]; exact_mod_cast hY₀
  rw [hF', hY₃', hY₀'] at hbound
  refine hbound.trans_lt (combined_real_qmb_lt_half (k := 66) (by omega) ?_ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_)
  · exact h0_sharp_collision_lt_invTwoPow 192 91 66 A.q₀ hq₀ (by omega) (by omega)
  · exact main_term_le_seven_tenths 192 91 80 A.q₃ (by omega) hq₃ (by omega) (by norm_num)
  · simpa only [show 2 * 40 = 80 by norm_num] using
      heavy_tail_real_lt_invTwoPow 192 91 40 66 A.q₃ hq₃ heavy_int_192
  · exact sqrt_two_div_twoPow_lt_invTwoPow 192 66 (by omega)

/-- **Unconditional FAEST'-256 (`λ = 256`) `< 1/2` `ℂ`-Hilbert Quantum Message-Binding Certificate:**
`|F| = |Y₃| = 2^256`, `|Y₀| = 2^512`, `q₀ ≤ 2^122`, `q₃ ≤ 2^122` (`m = 98`) `⟹ 𝔼_{(H₀,H₃)}[Pr[Win]] < 1/2`. -/
theorem faest_prime_qmb_hilbert_256_lt_half
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (hF : Fintype.card F = 2 ^ 256)
    (hY₃ : Fintype.card Y₃ = 2 ^ 256)
    (hY₀ : Fintype.card Y₀ = 2 ^ 512)
    (hq₀ : A.q₀ ≤ 2 ^ 122)
    (hq₃ : A.q₃ ≤ 2 ^ 122) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) < 1 / 2 := by
  have hbound := faest_prime_qmb_two_oracle_hilbert_bound A poly grindOk delta hInj
    z₀₁ z₀₂ x₃₁ x₃₂ ch₃ (m := 98) (by omega)
  have hF' : (Fintype.card F : ℝ) = (2 : ℝ) ^ 256 := by exact_mod_cast hF
  have hY₃' : (Fintype.card Y₃ : ℝ) = (2 : ℝ) ^ 256 := by exact_mod_cast hY₃
  have hY₀' : (Fintype.card Y₀ : ℝ) = (2 : ℝ) ^ (2 * 256) := by
    rw [show 2 * 256 = 512 by norm_num]; exact_mod_cast hY₀
  rw [hF', hY₃', hY₀'] at hbound
  refine hbound.trans_lt (combined_real_qmb_lt_half (k := 62) (by omega) ?_ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_)
  · exact h0_sharp_collision_lt_invTwoPow 256 122 62 A.q₀ hq₀ (by omega) (by omega)
  · exact main_term_le_seven_tenths 256 122 98 A.q₃ (by omega) hq₃ (by omega) (by norm_num)
  · simpa only [show 2 * 49 = 98 by norm_num] using
      heavy_tail_real_lt_invTwoPow 256 122 49 62 A.q₃ hq₃ heavy_int_256
  · exact sqrt_two_div_twoPow_lt_invTwoPow 256 62 (by omega)

/-- **Unconditional FAEST'-128 Edit C3 `< 1/2` `ℂ`-Hilbert Certificate (`q₀, q₃ ≤ 2^59`).** -/
theorem faest_prime_edit_c3_qmb_hilbert_128_lt_half
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃ : Out → Y₀ → X₃) (ch₃ : Out → Y₃)
    (splitMu : Y₀ → F × F) (hSplitInj : Function.Injective splitMu)
    (vFixed a₁ a₂ : Out → F)
    (hPoly : ∀ o μ, poly (x₃ o μ) =
      editC3Poly (vFixed o) (a₁ o) (a₂ o) (delta (ch₃ o)) (splitMu μ).1 (splitMu μ).2)
    (hF : Fintype.card F = 2 ^ 128) (hY₃ : Fintype.card Y₃ = 2 ^ 128)
    (hY₀ : Fintype.card Y₀ = 2 ^ 256) (hq₀ : A.q₀ ≤ 2 ^ 59) (hq₃ : A.q₃ ≤ 2 ^ 59) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) < 1 / 2 := by
  have h1 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) ≤
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂
          (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ p.1 p.2)) :=
    Law.ex_mono _ fun p => A.prob_mono p.1 p.2 fun o ho =>
      faestEditC3Win_imp_faestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃ ch₃
        splitMu hSplitInj vFixed a₁ a₂ hPoly p.1 p.2 o ho
  exact h1.trans_lt (faest_prime_qmb_hilbert_128_lt_half A poly grindOk delta hInj z₀₁ z₀₂
    (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ hF hY₃ hY₀ hq₀ hq₃)

/-- **Unconditional FAEST'-192 Edit C3 `< 1/2` `ℂ`-Hilbert Certificate (`q₀, q₃ ≤ 2^91`).** -/
theorem faest_prime_edit_c3_qmb_hilbert_192_lt_half
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃ : Out → Y₀ → X₃) (ch₃ : Out → Y₃)
    (splitMu : Y₀ → F × F) (hSplitInj : Function.Injective splitMu)
    (vFixed a₁ a₂ : Out → F)
    (hPoly : ∀ o μ, poly (x₃ o μ) =
      editC3Poly (vFixed o) (a₁ o) (a₂ o) (delta (ch₃ o)) (splitMu μ).1 (splitMu μ).2)
    (hF : Fintype.card F = 2 ^ 192) (hY₃ : Fintype.card Y₃ = 2 ^ 192)
    (hY₀ : Fintype.card Y₀ = 2 ^ 384) (hq₀ : A.q₀ ≤ 2 ^ 91) (hq₃ : A.q₃ ≤ 2 ^ 91) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) < 1 / 2 := by
  have h1 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) ≤
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂
          (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ p.1 p.2)) :=
    Law.ex_mono _ fun p => A.prob_mono p.1 p.2 fun o ho =>
      faestEditC3Win_imp_faestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃ ch₃
        splitMu hSplitInj vFixed a₁ a₂ hPoly p.1 p.2 o ho
  exact h1.trans_lt (faest_prime_qmb_hilbert_192_lt_half A poly grindOk delta hInj z₀₁ z₀₂
    (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ hF hY₃ hY₀ hq₀ hq₃)

/-- **Unconditional FAEST'-256 Edit C3 `< 1/2` `ℂ`-Hilbert Certificate (`q₀, q₃ ≤ 2^122`).** -/
theorem faest_prime_edit_c3_qmb_hilbert_256_lt_half
    (A : TwoOracleAlgorithm X₀ Y₀ X₃ Y₃ Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃ : Out → Y₀ → X₃) (ch₃ : Out → Y₃)
    (splitMu : Y₀ → F × F) (hSplitInj : Function.Injective splitMu)
    (vFixed a₁ a₂ : Out → F)
    (hPoly : ∀ o μ, poly (x₃ o μ) =
      editC3Poly (vFixed o) (a₁ o) (a₂ o) (delta (ch₃ o)) (splitMu μ).1 (splitMu μ).2)
    (hF : Fintype.card F = 2 ^ 256) (hY₃ : Fintype.card Y₃ = 2 ^ 256)
    (hY₀ : Fintype.card Y₀ = 2 ^ 512) (hq₀ : A.q₀ ≤ 2 ^ 122) (hq₃ : A.q₃ ≤ 2 ^ 122) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) < 1 / 2 := by
  have h1 :
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestEditC3Win grindOk z₀₁ z₀₂ x₃ ch₃ p.1 p.2)) ≤
      ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
        (fun p => A.prob p.1 p.2 (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂
          (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ p.1 p.2)) :=
    Law.ex_mono _ fun p => A.prob_mono p.1 p.2 fun o ho =>
      faestEditC3Win_imp_faestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃ ch₃
        splitMu hSplitInj vFixed a₁ a₂ hPoly p.1 p.2 o ho
  exact h1.trans_lt (faest_prime_qmb_hilbert_256_lt_half A poly grindOk delta hInj z₀₁ z₀₂
    (fun H o => x₃ o (H (z₀₁ o))) (fun H o => x₃ o (H (z₀₂ o))) ch₃ hF hY₃ hY₀ hq₀ hq₃)

/-- **Unconditional FAEST'-128 Superposition-`either` `< 1/2` `ℂ`-Hilbert Certificate (`A.queries ≤ 2^59`).** -/
theorem faest_prime_qmb_superposition_either_hilbert_128_lt_half
    (A : QueryAlgorithm ((X₀ × Y₀) ⊕ (X₃ × Y₃)) Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (hF : Fintype.card F = 2 ^ 128) (hY₃ : Fintype.card Y₃ = 2 ^ 128)
    (hY₀ : Fintype.card Y₀ = 2 ^ 256) (hq : A.queries ≤ 2 ^ 59) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) < 1 / 2 := by
  have hbound := faest_prime_qmb_superposition_either_hilbert_bound A poly grindOk delta hInj
    z₀₁ z₀₂ x₃₁ x₃₂ ch₃ (m := 60) (by omega)
  have hF' : (Fintype.card F : ℝ) = (2 : ℝ) ^ 128 := by exact_mod_cast hF
  have hY₃' : (Fintype.card Y₃ : ℝ) = (2 : ℝ) ^ 128 := by exact_mod_cast hY₃
  have hY₀' : (Fintype.card Y₀ : ℝ) = (2 : ℝ) ^ (2 * 128) := by
    rw [show 2 * 128 = 256 by norm_num]; exact_mod_cast hY₀
  rw [hF', hY₃', hY₀'] at hbound
  refine hbound.trans_lt (combined_real_qmb_lt_half (k := 60) (by omega) ?_ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_)
  · exact h0_sharp_collision_lt_invTwoPow 128 59 60 A.queries hq (by omega) (by omega)
  · exact main_term_le_seven_tenths 128 59 60 A.queries (by omega) hq (by omega) (by norm_num)
  · simpa only [show 2 * 30 = 60 by norm_num] using
      heavy_tail_real_lt_invTwoPow 128 59 30 60 A.queries hq heavy_int_128
  · exact sqrt_two_div_twoPow_lt_invTwoPow 128 60 (by omega)

/-- **Unconditional FAEST'-192 Superposition-`either` `< 1/2` `ℂ`-Hilbert Certificate (`A.queries ≤ 2^91`).** -/
theorem faest_prime_qmb_superposition_either_hilbert_192_lt_half
    (A : QueryAlgorithm ((X₀ × Y₀) ⊕ (X₃ × Y₃)) Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (hF : Fintype.card F = 2 ^ 192) (hY₃ : Fintype.card Y₃ = 2 ^ 192)
    (hY₀ : Fintype.card Y₀ = 2 ^ 384) (hq : A.queries ≤ 2 ^ 91) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) < 1 / 2 := by
  have hbound := faest_prime_qmb_superposition_either_hilbert_bound A poly grindOk delta hInj
    z₀₁ z₀₂ x₃₁ x₃₂ ch₃ (m := 80) (by omega)
  have hF' : (Fintype.card F : ℝ) = (2 : ℝ) ^ 192 := by exact_mod_cast hF
  have hY₃' : (Fintype.card Y₃ : ℝ) = (2 : ℝ) ^ 192 := by exact_mod_cast hY₃
  have hY₀' : (Fintype.card Y₀ : ℝ) = (2 : ℝ) ^ (2 * 192) := by
    rw [show 2 * 192 = 384 by norm_num]; exact_mod_cast hY₀
  rw [hF', hY₃', hY₀'] at hbound
  refine hbound.trans_lt (combined_real_qmb_lt_half (k := 66) (by omega) ?_ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_)
  · exact h0_sharp_collision_lt_invTwoPow 192 91 66 A.queries hq (by omega) (by omega)
  · exact main_term_le_seven_tenths 192 91 80 A.queries (by omega) hq (by omega) (by norm_num)
  · simpa only [show 2 * 40 = 80 by norm_num] using
      heavy_tail_real_lt_invTwoPow 192 91 40 66 A.queries hq heavy_int_192
  · exact sqrt_two_div_twoPow_lt_invTwoPow 192 66 (by omega)

/-- **Unconditional FAEST'-256 Superposition-`either` `< 1/2` `ℂ`-Hilbert Certificate (`A.queries ≤ 2^122`).** -/
theorem faest_prime_qmb_superposition_either_hilbert_256_lt_half
    (A : QueryAlgorithm ((X₀ × Y₀) ⊕ (X₃ × Y₃)) Out)
    (poly : X₃ → Quad F) (grindOk : Y₃ → Bool) (delta : Y₃ → F)
    (hInj : ∀ y₁ y₂, grindOk y₁ = true → grindOk y₂ = true → delta y₁ = delta y₂ → y₁ = y₂)
    (z₀₁ z₀₂ : Out → X₀) (x₃₁ x₃₂ : (X₀ → Y₀) → Out → X₃) (ch₃ : Out → Y₃)
    (hF : Fintype.card F = 2 ^ 256) (hY₃ : Fintype.card Y₃ = 2 ^ 256)
    (hY₀ : Fintype.card Y₀ = 2 ^ 512) (hq : A.queries ≤ 2 ^ 122) :
    ((unif (X₀ → Y₀)).prod (unif (X₃ → Y₃))).ex
      (fun p => A.prob (either (standardOracle p.1) (standardOracle p.2))
        (FaestMsgBindWin poly grindOk delta z₀₁ z₀₂ x₃₁ x₃₂ ch₃ p.1 p.2)) < 1 / 2 := by
  have hbound := faest_prime_qmb_superposition_either_hilbert_bound A poly grindOk delta hInj
    z₀₁ z₀₂ x₃₁ x₃₂ ch₃ (m := 98) (by omega)
  have hF' : (Fintype.card F : ℝ) = (2 : ℝ) ^ 256 := by exact_mod_cast hF
  have hY₃' : (Fintype.card Y₃ : ℝ) = (2 : ℝ) ^ 256 := by exact_mod_cast hY₃
  have hY₀' : (Fintype.card Y₀ : ℝ) = (2 : ℝ) ^ (2 * 256) := by
    rw [show 2 * 256 = 512 by norm_num]; exact_mod_cast hY₀
  rw [hF', hY₃', hY₀'] at hbound
  refine hbound.trans_lt (combined_real_qmb_lt_half (k := 62) (by omega) ?_ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_)
  · exact h0_sharp_collision_lt_invTwoPow 256 122 62 A.queries hq (by omega) (by omega)
  · exact main_term_le_seven_tenths 256 122 98 A.queries (by omega) hq (by omega) (by norm_num)
  · simpa only [show 2 * 49 = 98 by norm_num] using
      heavy_tail_real_lt_invTwoPow 256 122 49 62 A.queries hq heavy_int_256
  · exact sqrt_two_div_twoPow_lt_invTwoPow 256 62 (by omega)

end ConcreteCertificates

end Bridges.FaestQuantumBindingHilbert

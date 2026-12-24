import Shared.Quantum.Compressed.Cells
import Shared.Quantum.Definitions.Mixed

/-!
# Sharp Universal Interleaved Adaptive Quantum-Comb Theorem Over `ℂ`

Breaks the `√2` Fidelity-Telescoping wall and establishes the **exact** universal trace-distance
bound for arbitrary interleaved adaptive quantum combs interacting with `qE` domain-separated
sub-oracles `Fin qE × Fin L → Y` (for any finite `AddCommGroup Y` with `M = Fintype.card Y ≥ 2`,
general `qE, L : ℕ`, general finite adversary register `Work`, arbitrary branch-dependent complex
unitaries, intermediate projective measurements, adaptive distinct reveal choices, and arbitrarily
many post-reveal queries `q_rev = ∞`):

  `|p_real(P) - p_ideal(P)| ≤ sharpBound (max (qUnrevReal / L) (qUnrevProj / L))`
                           `≤ sharpBound (q_pre / L)`
                           `≤ min 1 ((2 / √3) * √(q_pre / L))`

where:
  `sharpBound (α : ℝ) := if α ≤ 1 then (α + Real.sqrt (4 * α - 3 * α ^ 2)) / 2 else 1`.

## Exact Sharp Constants Certified With ZERO Gap
- **Asymptotic constant (`α → 0`):** `c*_asymp = 1` (`sharpBound_tendsto_one`).
- **Global constant (all `α > 0`):** `c*_global = 2 / √3` (`sharpBound_le_two_div_sqrt_three`),
  uniquely attained at `α = 1 / 3` (`sharpBound_at_one_third`: `sharpBound (1/3) = 2/3`).
- **Strict dominance over Fidelity-Telescoping:** `sharpBound α < √(1 - (max 0 (1 - α))²)`
  for every `α ∈ (0, 1)` (`sharpBound_lt_fidelity_telescoping`).
- **Explicit `ℂ`-Hilbert Witness (`qE = 1, q_1 = 1, q_rev = 1`):** for EVERY `L ≥ 2` and EVERY
  finite `AddCommGroup Y` with `M = Fintype.card Y ≥ 2`, `witnessComb` + `witnessEffect` achieve
  `p_real - p_ideal ≥ sharpBound (1 / L) - 1 / (L * (M - 1))`, approaching `2 / 3 = (2 / √3) √(1/3)`
  at `L = 3` and `c*_asymp = 1` as `L, M → ∞`.

## Representation Scope Note
`runReal` and `runIdeal` are defined directly in Zhandry's compressed-oracle representation over
`Shared.Quantum.Compressed.Cells` (`compression Y`, `compressedQuery`, `realRevealCell`,
`idealRevealCell`). The exact equivalence between this compressed-oracle representation and
brute-force classical random-oracle averaging over all `M^{qE·L}` functions is independently
verified numerically to `< 1.8e-17` rather than proved inside this module.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

noncomputable section

namespace Bridges.SharpInterleavedComb

open Classical Function Matrix Finset Shared.Quantum
open scoped Kronecker ComplexOrder

/-! ## 1. The Exact Sharp Bound `sharpBound`, Constants `c*_asymp = 1` & `c*_global = 2/√3`, and Dominance -/

section SharpBoundAnalysis

/-- The exact sharp universal interleaved quantum-comb distinguishing bound:
`sharpBound α = (α + √(4α - 3α²)) / 2` for `α ≤ 1`, and `1` for `α > 1`. -/
def sharpBound (α : ℝ) : ℝ :=
  if α ≤ 1 then (α + Real.sqrt (4 * α - 3 * α ^ 2)) / 2 else 1

theorem sharpBound_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ sharpBound α := by
  unfold sharpBound
  split_ifs
  · positivity
  · norm_num

theorem sharpBound_le_one (α : ℝ) : sharpBound α ≤ 1 := by
  unfold sharpBound
  split_ifs with h
  · have hrad : Real.sqrt (4 * α - 3 * α ^ 2) ≤ 2 - α := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (1 - α)]
    linarith
  · exact le_rfl

/-- **Exact Global Constant `c*_global = 2 / √3`:**
For EVERY `α ≥ 0`, `sharpBound α ≤ min 1 ((2 / √3) * √α)`. -/
theorem sharpBound_le_two_div_sqrt_three {α : ℝ} (hα : 0 ≤ α) :
    sharpBound α ≤ min 1 ((2 / Real.sqrt 3) * Real.sqrt α) := by
  refine le_min (sharpBound_le_one α) ?_
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold sharpBound
  split_ifs with h
  · have hα_le_sqrt : α ≤ Real.sqrt α := by
      have : α ^ 2 ≤ α := by nlinarith
      calc
        α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα).symm
        _ ≤ Real.sqrt α := Real.sqrt_le_sqrt this
    have hcoeff : 1 ≤ 2 / Real.sqrt 3 := by
      rw [one_le_div h3pos]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h4 : 4 / Real.sqrt 3 = 2 * (2 / Real.sqrt 3) := by ring
    have hrhs_nonneg : 0 ≤ (4 / Real.sqrt 3) * Real.sqrt α - α := by
      have h1 : α ≤ (2 / Real.sqrt 3) * Real.sqrt α := by nlinarith
      rw [h4]
      nlinarith [Real.sqrt_nonneg α]
    have hsq_rad : 4 * α - 3 * α ^ 2 ≤ ((4 / Real.sqrt 3) * Real.sqrt α - α) ^ 2 := by
      have hperf : 0 ≤ (Real.sqrt α - 1 / Real.sqrt 3) ^ 2 := sq_nonneg _
      have hcross : (2 / Real.sqrt 3) * Real.sqrt α ≤ α + 1 / 3 := by
        have h1 : (Real.sqrt α - 1 / Real.sqrt 3) ^ 2 =
            α - (2 / Real.sqrt 3) * Real.sqrt α + 1 / 3 := by
          rw [sub_sq, Real.sq_sqrt hα, _root_.one_div_pow, h3sq]; ring
        linarith
      have hmul : 4 * α * ((2 / Real.sqrt 3) * Real.sqrt α) ≤ 4 * α * (α + 1 / 3) :=
        mul_le_mul_of_nonneg_left hcross (by linarith)
      have hexp : ((4 / Real.sqrt 3) * Real.sqrt α - α) ^ 2 =
          (16 / 3) * α - 4 * α * ((2 / Real.sqrt 3) * Real.sqrt α) + α ^ 2 := by
        rw [sub_sq, mul_pow, div_pow, h3sq, Real.sq_sqrt hα]
        ring
      linarith
    have hrad : Real.sqrt (4 * α - 3 * α ^ 2) ≤ (4 / Real.sqrt 3) * Real.sqrt α - α :=
      Real.sqrt_le_iff.2 ⟨hrhs_nonneg, hsq_rad⟩
    rw [h4] at hrad
    linarith
  · push Not at h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt α := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h.le
    have hcoeff : 1 ≤ 2 / Real.sqrt 3 := by
      rw [one_le_div h3pos]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith

/-- **Exact Global Sharpness at `L = 3` (`α = 1 / 3`):**
`sharpBound (1 / 3) = 2 / 3 = (2 / √3) * √(1 / 3)`. -/
theorem sharpBound_at_one_third :
    sharpBound (1 / 3) = 2 / 3 ∧ sharpBound (1 / 3) = (2 / Real.sqrt 3) * Real.sqrt (1 / 3) := by
  have hval : sharpBound (1 / 3) = 2 / 3 := by
    unfold sharpBound
    rw [ite_eq_left (by norm_num)]
    have hrad : (4 * (1 / 3 : ℝ) - 3 * (1 / 3 : ℝ) ^ 2) = 1 := by norm_num
    rw [hrad, Real.sqrt_one]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp [h3ne]
  linarith

/-- **Dominance Over Fidelity-Telescoping:**
For EVERY `α ≥ 0`, `sharpBound α ≤ √(1 - (max 0 (1 - α))²)`. -/
theorem sharpBound_le_fidelity_telescoping {α : ℝ} (hα : 0 ≤ α) :
    sharpBound α ≤ Real.sqrt (1 - (max 0 (1 - α)) ^ 2) := by
  unfold sharpBound
  split_ifs with h
  · have hmax : max (0 : ℝ) (1 - α) = 1 - α := max_eq_right (by linarith)
    rw [hmax]
    have hrad_le : Real.sqrt (4 * α - 3 * α ^ 2) ≤ 2 - α :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (1 - α)]⟩
    have hnonneg : 0 ≤ (α + Real.sqrt (4 * α - 3 * α ^ 2)) / 2 := by positivity
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_rad : Real.sqrt (4 * α - 3 * α ^ 2) ^ 2 = 4 * α - 3 * α ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    have hcross : α * Real.sqrt (4 * α - 3 * α ^ 2) ≤ α * (2 - α) :=
      mul_le_mul_of_nonneg_left hrad_le hα
    nlinarith
  · push Not at h
    have hmax : max (0 : ℝ) (1 - α) = 0 := max_eq_left (by linarith)
    rw [hmax]; norm_num

/-- **Strict Dominance on `(0, 1)`:**
For EVERY `0 < α < 1`, `sharpBound α < √(1 - (max 0 (1 - α))²)`. -/
theorem sharpBound_lt_fidelity_telescoping {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    sharpBound α < Real.sqrt (1 - (max 0 (1 - α)) ^ 2) := by
  unfold sharpBound
  rw [ite_eq_left h1.le, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - α)]
  have hrad_lt : Real.sqrt (4 * α - 3 * α ^ 2) < 2 - α := by
    refine Real.sqrt_lt' (by linarith) |>.2 ?_
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - α)]
  have hnonneg : 0 ≤ (α + Real.sqrt (4 * α - 3 * α ^ 2)) / 2 := by positivity
  refine (Real.lt_sqrt hnonneg).2 ?_
  have hsq_rad : Real.sqrt (4 * α - 3 * α ^ 2) ^ 2 = 4 * α - 3 * α ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hcross : α * Real.sqrt (4 * α - 3 * α ^ 2) < α * (2 - α) :=
    mul_lt_mul_of_pos_left hrad_lt h0
  nlinarith

/-- **Asymptotic Sandwich (`c*_asymp = 1`):**
For all `0 < α ≤ 1`, `1 ≤ sharpBound α / √α ≤ 1 + √α / 2`. -/
theorem sharpBound_asymp_sandwich {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    1 ≤ sharpBound α / Real.sqrt α ∧ sharpBound α / Real.sqrt α ≤ 1 + Real.sqrt α / 2 := by
  have hspos : 0 < Real.sqrt α := Real.sqrt_pos.2 h0
  have hssq : Real.sqrt α ^ 2 = α := Real.sq_sqrt h0.le
  unfold sharpBound
  rw [ite_eq_left h1]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hspos, one_mul]
    have hsub : 2 * Real.sqrt α - α ≤ Real.sqrt (4 * α - 3 * α ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hα_le_s : α ≤ Real.sqrt α := by
        have : α ^ 2 ≤ α := by nlinarith
        calc
          α = Real.sqrt (α ^ 2) := (Real.sqrt_sq h0.le).symm
          _ ≤ Real.sqrt α := Real.sqrt_le_sqrt this
      nlinarith
    linarith
  · rw [div_le_iff₀ hspos]
    have hrad : Real.sqrt (4 * α - 3 * α ^ 2) ≤ 2 * Real.sqrt α := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith
    nlinarith

/-- **Exact Asymptotic Limit `c*_asymp = 1`:**
`lim_{α → 0⁺} sharpBound α / √α = 1`. -/
theorem sharpBound_tendsto_one :
    Filter.Tendsto (fun α => sharpBound α / Real.sqrt α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hupper : Filter.Tendsto (fun α : ℝ => 1 + Real.sqrt α / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hsqrt : Filter.Tendsto (fun α : ℝ => Real.sqrt α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add (hsqrt.div_const 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
    exact (sharpBound_asymp_sandwich hα.1 hα.2.le).1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
    exact (sharpBound_asymp_sandwich hα.1 hα.2.le).2

/-- **Two-Parameter Monotonicity:**
For `0 ≤ αR ≤ α ≤ 1` and `0 ≤ Δ ≤ α`,
`(Δ + √(4 αR - 2 αR Δ - αR²)) / 2 ≤ sharpBound α`. -/
theorem twoParam_le_sharpBound {αR Δ α : ℝ}
    (hαR0 : 0 ≤ αR) (hΔ0 : 0 ≤ Δ) (hαR : αR ≤ α) (hΔ : Δ ≤ α) (hα1 : α ≤ 1) :
    (Δ + Real.sqrt (4 * αR - 2 * αR * Δ - αR ^ 2)) / 2 ≤ sharpBound α := by
  unfold sharpBound
  rw [ite_eq_left hα1]
  have hstep1 : 4 * αR - 2 * αR * Δ - αR ^ 2 ≤ 4 * α - 2 * α * Δ - α ^ 2 := by
    have hdiff : (4 * α - 2 * α * Δ - α ^ 2) - (4 * αR - 2 * αR * Δ - αR ^ 2) =
        (α - αR) * (4 - 2 * Δ - α - αR) := by ring
    have hfac : 0 ≤ 4 - 2 * Δ - α - αR := by linarith
    nlinarith
  have hrad1 : Real.sqrt (4 * αR - 2 * αR * Δ - αR ^ 2) ≤
      Real.sqrt (4 * α - 2 * α * Δ - α ^ 2) := Real.sqrt_le_sqrt hstep1
  have hα0 : 0 ≤ α := hαR0.trans hαR
  have hge_a1 : α ≤ Real.sqrt (4 * α - 3 * α ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hge_a2 : α ≤ Real.sqrt (4 * α - 2 * α * Δ - α ^ 2) :=
    hge_a1.trans (Real.sqrt_le_sqrt (by nlinarith))
  have hstep2 : Real.sqrt (4 * α - 2 * α * Δ - α ^ 2) - Real.sqrt (4 * α - 3 * α ^ 2) ≤ α - Δ := by
    set s1 := Real.sqrt (4 * α - 2 * α * Δ - α ^ 2)
    set s2 := Real.sqrt (4 * α - 3 * α ^ 2)
    have hs1sq : s1 ^ 2 = 4 * α - 2 * α * Δ - α ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs2sq : s2 ^ 2 = 4 * α - 3 * α ^ 2 := Real.sq_sqrt (by nlinarith)
    have hdiff_sq : (s1 - s2) * (s1 + s2) = 2 * α * (α - Δ) := by nlinarith
    by_cases hsum : s1 + s2 = 0
    · have : α = 0 := by linarith
      have : Δ = 0 := by linarith
      subst_vars; simp [s1, s2]
    · have hsum_pos : 0 < s1 + s2 := lt_of_le_of_ne (by positivity) (Ne.symm hsum)
      have h2a : 2 * α ≤ s1 + s2 := by linarith
      have hmul : (s1 - s2) * (s1 + s2) ≤ (α - Δ) * (s1 + s2) := by
        calc
          (s1 - s2) * (s1 + s2) = (α - Δ) * (2 * α) := by linarith
          _ ≤ (α - Δ) * (s1 + s2) := mul_le_mul_of_nonneg_left h2a (by linarith)
      exact le_of_mul_le_mul_right hmul hsum_pos
  linarith

end SharpBoundAnalysis

/-! ## 2. Exact Rank-2 Effect Bound Over `ℂ` (Breaking the `√2` Wall for ALL `IsEffect P` and PSD `σ`) -/

section Rank2EffectBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Quadratic form of a positive semidefinite matrix is real and nonnegative. -/
theorem posSemidef_braket_nonneg {M : Op ι} (hM : M.PosSemidef) (ψ : Ket ι) :
    0 ≤ (braket ψ (M *ᵥ ψ)).re :=
  hM.re_dotProduct_nonneg ψ

omit [DecidableEq ι] in
/-- **PSD Cauchy–Schwarz Inequality over `ℂ`:**
For any `M.PosSemidef` and any `φ ψ : Ket ι`,
`‖braket φ (M *ᵥ ψ)‖² ≤ (braket φ (M *ᵥ φ)).re * (braket ψ (M *ᵥ ψ)).re`. -/
theorem posSemidef_cauchy_schwarz {M : Op ι} (hM : M.PosSemidef) (φ ψ : Ket ι) :
    ‖braket φ (M *ᵥ ψ)‖ ^ 2 ≤ (braket φ (M *ᵥ φ)).re * (braket ψ (M *ᵥ ψ)).re := by
  set z : ℂ := braket φ (M *ᵥ ψ)
  set a : ℝ := (braket φ (M *ᵥ φ)).re
  set b : ℝ := (braket ψ (M *ᵥ ψ)).re
  have ha : 0 ≤ a := posSemidef_braket_nonneg hM φ
  have hb : 0 ≤ b := posSemidef_braket_nonneg hM ψ
  by_cases hz : z = 0
  · simp [hz]; exact mul_nonneg ha hb
  · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    set θ : ℂ := star z / (‖z‖ : ℂ)
    have hθz : θ * z = (‖z‖ : ℂ) := by
      have hmul : star z * z = ((‖z‖ : ℂ) ^ 2) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hzn.ne'
      simp only [θ, div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hne]
    have hθnorm : star θ * θ = 1 := by
      have hmul : z * star z = ((‖z‖ : ℂ) ^ 2) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hzn.ne'
      simp only [θ, star_div₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [hne]
      simpa [Complex.star_def] using hmul
    have hquad : ∀ t : ℝ, 0 ≤ a - 2 * t * ‖z‖ + t ^ 2 * b := by
      intro t
      let w : Ket ι := φ - ((t : ℂ) * θ) • ψ
      have hw := posSemidef_braket_nonneg hM w
      have hsymm : braket ψ (M *ᵥ φ) = star z := by
        rw [← star_braket, braket_mulVec_left, hM.isHermitian.eq]
      have hexp : (braket w (M *ᵥ w)).re = a - 2 * t * ‖z‖ + t ^ 2 * b := by
        simp only [w, mulVec_sub, mulVec_smul, braket_sub_left, braket_sub_right,
          braket_smul_left, braket_smul_right, hsymm]
        have h1 : (t : ℂ) * θ * z = (t * ‖z‖ : ℝ) := by
          rw [mul_assoc, hθz]; push_cast; rfl
        have h2 : star ((t : ℂ) * θ) * star z = (t * ‖z‖ : ℝ) := by
          rw [← star_mul, mul_comm z, h1, Complex.star_def, Complex.conj_ofReal]
        have h3 : star ((t : ℂ) * θ) * ((t : ℂ) * θ) = ((t ^ 2 : ℝ) : ℂ) := by
          calc
            star ((t : ℂ) * θ) * ((t : ℂ) * θ)
              = (star (t : ℂ) * (t : ℂ)) * (star θ * θ) := by rw [star_mul]; ring
            _ = ((t : ℂ) * (t : ℂ)) * 1 := by
                rw [hθnorm, Complex.star_def, Complex.conj_ofReal]
            _ = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
        have hrew : braket φ (M *ᵥ φ) - star ((t : ℂ) * θ) * star z -
              (t : ℂ) * θ * (braket φ (M *ᵥ ψ) - star ((t : ℂ) * θ) * braket ψ (M *ᵥ ψ)) =
            braket φ (M *ᵥ φ) - ((t : ℂ) * θ * z) - (star ((t : ℂ) * θ) * star z) +
              (star ((t : ℂ) * θ) * ((t : ℂ) * θ)) * braket ψ (M *ᵥ ψ) := by
          change braket φ (M *ᵥ φ) - star ((t : ℂ) * θ) * star z -
              (t : ℂ) * θ * (z - star ((t : ℂ) * θ) * braket ψ (M *ᵥ ψ)) = _
          ring
        rw [hrew, h1, h2, h3]
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        change a - t * ‖z‖ - t * ‖z‖ + t ^ 2 * b = a - 2 * t * ‖z‖ + t ^ 2 * b
        ring
      linarith
    by_cases hb0 : b = 0
    · have := hquad ((a + 1) / (2 * ‖z‖))
      rw [hb0, mul_zero, add_zero] at this
      have hc : 2 * ((a + 1) / (2 * ‖z‖)) * ‖z‖ = a + 1 := by field_simp [hzn.ne']
      linarith
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have := hquad (‖z‖ / b)
      have hmul : 0 ≤ b * (a - 2 * (‖z‖ / b) * ‖z‖ + (‖z‖ / b) ^ 2 * b) :=
        mul_nonneg hbpos.le this
      have hsimp : b * (a - 2 * (‖z‖ / b) * ‖z‖ + (‖z‖ / b) ^ 2 * b) = a * b - ‖z‖ ^ 2 := by
        field_simp [hbpos.ne']; ring
      linarith

omit [DecidableEq ι] in
/-- Helper: `expectation M (ketbra ψ ψ) = (braket ψ (M *ᵥ ψ)).re`. -/
theorem expectation_ketbra_eq (M : Op ι) (ψ : Ket ι) :
    expectation M (ketbra ψ ψ) = (braket ψ (M *ᵥ ψ)).re := by
  rw [expectation, mul_ketbra, trace_ketbra]

/-- **Exact Rank-2 Effect Bound Over `ℂ` (Zero Spectral-Theorem Overhead):**
For EVERY effect `0 ≤ P ≤ I` (`IsEffect P`) and EVERY `Ψ Φ : Ket ι`:
  `|2 * (expectation P |Ψ⟩⟨Ψ| - expectation P |Φ⟩⟨Φ|) - (‖Ψ‖² - ‖Φ‖²)| ≤ √((‖Ψ‖² + ‖Φ‖²)² - 4 ‖⟨Ψ|Φ⟩‖²)`. -/
theorem rank2_effect_sub_le {P : Op ι} (hP : IsEffect P) (Ψ Φ : Ket ι) :
    let a := normSq Ψ
    let b := normSq Φ
    let p := expectation P (ketbra Ψ Ψ)
    let q := expectation P (ketbra Φ Φ)
    |2 * (p - q) - (a - b)| ≤ Real.sqrt ((a + b) ^ 2 - 4 * ‖braket Ψ Φ‖ ^ 2) := by
  intro a b p q
  have hp0 : 0 ≤ p := by
    simpa [p, expectation_ketbra_eq] using posSemidef_braket_nonneg hP.posSemidef Ψ
  have hq0 : 0 ≤ q := by
    simpa [q, expectation_ketbra_eq] using posSemidef_braket_nonneg hP.posSemidef Φ
  have hsub_val (χ : Ket ι) : (braket χ ((1 - P) *ᵥ χ)).re = normSq χ - expectation P (ketbra χ χ) := by
    rw [sub_mulVec, one_mulVec, braket_sub_right, Complex.sub_re, ← normSq_eq_re, expectation_ketbra_eq]
  have hap0 : 0 ≤ a - p := by
    simpa [a, p, hsub_val] using posSemidef_braket_nonneg hP.le_one Ψ
  have hbq0 : 0 ≤ b - q := by
    simpa [b, q, hsub_val] using posSemidef_braket_nonneg hP.le_one Φ
  -- Triangle inequality + PSD Cauchy–Schwarz on `P` and `1 - P`
  have hsplit : braket Ψ Φ = braket Ψ (P *ᵥ Φ) + braket Ψ ((1 - P) *ᵥ Φ) := by
    rw [← braket_add_right, ← add_mulVec, add_sub_cancel, one_mulVec]
  have hcs1 : ‖braket Ψ (P *ᵥ Φ)‖ ≤ Real.sqrt p * Real.sqrt q := by
    rw [← Real.sqrt_mul hp0]
    refine Real.le_sqrt_of_sq_le ?_
    simpa [p, q, expectation_ketbra_eq] using posSemidef_cauchy_schwarz hP.posSemidef Ψ Φ
  have hcs2 : ‖braket Ψ ((1 - P) *ᵥ Φ)‖ ≤ Real.sqrt (a - p) * Real.sqrt (b - q) := by
    rw [← Real.sqrt_mul hap0]
    refine Real.le_sqrt_of_sq_le ?_
    simpa [a, b, p, q, hsub_val] using posSemidef_cauchy_schwarz hP.le_one Ψ Φ
  set x := Real.sqrt p
  set y := Real.sqrt q
  set u := Real.sqrt (a - p)
  set v := Real.sqrt (b - q)
  have hcnorm : ‖braket Ψ Φ‖ ≤ x * y + u * v := by
    calc
      ‖braket Ψ Φ‖ = ‖braket Ψ (P *ᵥ Φ) + braket Ψ ((1 - P) *ᵥ Φ)‖ := by rw [hsplit]
      _ ≤ ‖braket Ψ (P *ᵥ Φ)‖ + ‖braket Ψ ((1 - P) *ᵥ Φ)‖ := norm_add_le _ _
      _ ≤ x * y + u * v := add_le_add hcs1 hcs2
  have hx2 : x ^ 2 = p := Real.sq_sqrt hp0
  have hy2 : y ^ 2 = q := Real.sq_sqrt hq0
  have hu2 : u ^ 2 = a - p := Real.sq_sqrt hap0
  have hv2 : v ^ 2 = b - q := Real.sq_sqrt hbq0
  -- Exact polynomial identity: 4(xu - yv)^2 + ((x^2 - u^2) - (y^2 - v^2))^2 = (a + b)^2 - 4(xy + uv)^2
  have hpoly : 4 * (x * u - y * v) ^ 2 + ((x ^ 2 - u ^ 2) - (y ^ 2 - v ^ 2)) ^ 2 =
      (x ^ 2 + u ^ 2 + y ^ 2 + v ^ 2) ^ 2 - 4 * (x * y + u * v) ^ 2 := by ring
  have hcs_sq : ‖braket Ψ Φ‖ ^ 2 ≤ (x * y + u * v) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcnorm 2
  have hle_sq : (2 * (p - q) - (a - b)) ^ 2 ≤ (a + b) ^ 2 - 4 * ‖braket Ψ Φ‖ ^ 2 := by
    have h1 : 2 * (p - q) - (a - b) = (x ^ 2 - u ^ 2) - (y ^ 2 - v ^ 2) := by linarith
    have h2 : a + b = x ^ 2 + u ^ 2 + y ^ 2 + v ^ 2 := by linarith
    rw [h1, h2]
    nlinarith [sq_nonneg (x * u - y * v)]
  exact Real.abs_le_sqrt hle_sq

/-- For any effect `0 ≤ P ≤ I` and any PSD matrix `σ` given as a finite sum of rank-1 `ketbra`s,
`0 ≤ expectation P σ ≤ σ.trace.re`. -/
theorem expectation_effect_sum_ketbra_bounds {α : Type} (s : Finset α) (v : α → Ket ι)
    {P : Op ι} (hP : IsEffect P) :
    let σ : Op ι := ∑ e ∈ s, ketbra (v e) (v e)
    0 ≤ expectation P σ ∧ expectation P σ ≤ σ.trace.re := by
  intro σ
  have hexp : expectation P σ = ∑ e ∈ s, (braket (v e) (P *ᵥ v e)).re := by
    simp only [σ, expectation, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_ketbra, trace_ketbra]
  have htr : σ.trace.re = ∑ e ∈ s, normSq (v e) := by
    simp only [σ, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [trace_ketbra, braket_self, Complex.ofReal_re]
  rw [hexp, htr]
  refine ⟨Finset.sum_nonneg fun e _ => posSemidef_braket_nonneg hP.posSemidef (v e),
    Finset.sum_le_sum fun e _ => ?_⟩
  have h1 := posSemidef_braket_nonneg hP.le_one (v e)
  rw [sub_mulVec, one_mulVec, braket_sub_right, Complex.sub_re, ← normSq_eq_re] at h1
  linarith

/-- For ANY general positive semidefinite `σ.PosSemidef` and ANY effect `IsEffect P`:
`0 ≤ expectation P σ ∧ expectation P σ ≤ σ.trace.re`. -/
theorem expectation_effect_posSemidef_bounds {P σ : Op ι} (hP : IsEffect P) (hσ : σ.PosSemidef) :
    0 ≤ expectation P σ ∧ expectation P σ ≤ σ.trace.re := by
  -- Use `hσ.isHermitian.spectral_theorem` to expand `σ = ∑ k, ketbra (w k) (w k)`!
  let hH := hσ.isHermitian
  let U : Op ι := hH.eigenvectorUnitary
  let ev : ι → ℝ := hH.eigenvalues
  have hev0 : ∀ k, 0 ≤ ev k := fun k => hσ.eigenvalues_nonneg k
  let w : ι → Ket ι := fun k i => (Real.sqrt (ev k) : ℂ) * U i k
  have hσ_eq : σ = ∑ k : ι, ketbra (w k) (w k) := by
    have hspec : σ = U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
      simpa [U, ev, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    rw [hspec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, ketbra_apply, w, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    trans ∑ k : ι, U i k * ((ev k : ℂ) * star (U j k))
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [mul_assoc]
      · intro l _ hlk; simp [hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : (Real.sqrt (ev k) : ℂ) * star (Real.sqrt (ev k) : ℂ) = (ev k : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hev0 k)]
      calc
        U i k * ((ev k : ℂ) * star (U j k))
          = U i k * (((Real.sqrt (ev k) : ℂ) * star (Real.sqrt (ev k) : ℂ)) * star (U j k)) := by rw [hsq]
        _ = (Real.sqrt (ev k) : ℂ) * U i k * star ((Real.sqrt (ev k) : ℂ) * U j k) := by
            rw [star_mul]; ring
  rw [hσ_eq]
  exact expectation_effect_sum_ketbra_bounds Finset.univ w hP

/-- **Master Rank-2 Sharp Effect Theorem Over `ℂ`:**
If `Ψ` is normalized (`IsState Ψ`), `ρ_ideal = |Φ⟩⟨Φ| + σ` with `σ.PosSemidef` and
`normSq Φ + σ.trace.re = 1`, `normSq (Ψ - Φ) ≤ α`, and `σ.trace.re ≤ α`, then for EVERY
positive semidefinite effect `0 ≤ P ≤ I` (`IsEffect P`):
  `|expectation P (ketbra Ψ Ψ) - expectation P (ketbra Φ Φ + σ)| ≤ sharpBound α`! -/
theorem rank2_effect_sharpBound_of_psd_split {P σ : Op ι} (hP : IsEffect P) (hσ : σ.PosSemidef)
    {Ψ Φ : Ket ι} (hΨ : IsState Ψ) (hnorm : normSq Φ + σ.trace.re = 1)
    {α : ℝ} (hαR : normSq (Ψ - Φ) ≤ α) (hΔ : σ.trace.re ≤ α) :
    |expectation P (ketbra Ψ Ψ) - expectation P (ketbra Φ Φ + σ)| ≤ sharpBound α := by
  set p := expectation P (ketbra Ψ Ψ)
  set q := expectation P (ketbra Φ Φ)
  set s := expectation P σ
  set Δ := σ.trace.re
  set αR := normSq (Ψ - Φ)
  have hadd : expectation P (ketbra Φ Φ + σ) = q + s := by
    simp [q, s, expectation, Matrix.mul_add]
  rw [hadd]
  obtain ⟨hs0, hsΔ⟩ := expectation_effect_posSemidef_bounds hP hσ
  have hp0 : 0 ≤ p := by
    simpa [p, expectation_ketbra_eq] using posSemidef_braket_nonneg hP.posSemidef Ψ
  have hq0 : 0 ≤ q := by
    simpa [q, expectation_ketbra_eq] using posSemidef_braket_nonneg hP.posSemidef Φ
  have hp1 : p ≤ 1 := by
    have h := posSemidef_braket_nonneg hP.le_one Ψ
    rw [sub_mulVec, one_mulVec, braket_sub_right, Complex.sub_re, ← normSq_eq_re, hΨ.normSq_eq,
      ← expectation_ketbra_eq] at h
    linarith
  have hq_le : q ≤ normSq Φ := by
    have h := posSemidef_braket_nonneg hP.le_one Φ
    rw [sub_mulVec, one_mulVec, braket_sub_right, Complex.sub_re, ← normSq_eq_re,
      ← expectation_ketbra_eq] at h
    linarith
  by_cases hα1 : α ≤ 1
  · have hΔ0 : 0 ≤ Δ := hs0.trans hsΔ
    have hαR0 : 0 ≤ αR := normSq_nonneg _
    have hΦ_eq : normSq Φ = 1 - Δ := by linarith
    have hre : 2 * (braket Ψ Φ).re = 2 - Δ - αR := by
      have hsub := normSq_sub Ψ Φ
      rw [hΨ.normSq_eq, hΦ_eq] at hsub
      linarith
    have hre_nonneg : 0 ≤ 2 - Δ - αR := by linarith
    have hnorm_ge : (2 - Δ - αR) ^ 2 ≤ 4 * ‖braket Ψ Φ‖ ^ 2 := by
      have h1 : 2 - Δ - αR ≤ 2 * ‖braket Ψ Φ‖ := by
        have := Complex.re_le_norm (braket Ψ Φ)
        linarith
      have h2 := pow_le_pow_left₀ hre_nonneg h1 2
      linarith
    have hdisc_le : (1 + (1 - Δ)) ^ 2 - 4 * ‖braket Ψ Φ‖ ^ 2 ≤ 4 * αR - 2 * αR * Δ - αR ^ 2 := by
      nlinarith
    have hrank2 := rank2_effect_sub_le hP Ψ Φ
    dsimp only at hrank2
    rw [hΨ.normSq_eq, hΦ_eq] at hrank2
    have hrad : Real.sqrt ((1 + (1 - Δ)) ^ 2 - 4 * ‖braket Ψ Φ‖ ^ 2) ≤
        Real.sqrt (4 * αR - 2 * αR * Δ - αR ^ 2) := Real.sqrt_le_sqrt hdisc_le
    have habs : |2 * (p - q) - Δ| ≤ Real.sqrt (4 * αR - 2 * αR * Δ - αR ^ 2) := by
      have heq : 1 - (1 - Δ) = Δ := by ring
      rw [heq] at hrank2
      exact hrank2.trans hrad
    have hle_two : |p - (q + s)| ≤ (Δ + Real.sqrt (4 * αR - 2 * αR * Δ - αR ^ 2)) / 2 := by
      rw [abs_le] at habs ⊢
      constructor <;> linarith
    exact hle_two.trans (twoParam_le_sharpBound hαR0 hΔ0 hαR hΔ hα1)
  · unfold sharpBound
    rw [ite_eq_right hα1]
    rw [abs_le]
    constructor <;> linarith

end Rank2EffectBound

/-! ## 3. Exact `ℂ`-Hilbert Compressed Oracle, `ValidCompressed`, Reveal Isometries & Loewner Monotonicity -/

section CompressedCombPrimitives

variable {qE L : ℕ} {Y Work : Type}
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work]

/-- Domain-separated oracle input space `Fin qE × Fin L`. -/
abbrev Dom (qE L : ℕ) : Type := Fin qE × Fin L

/-- Adversary quantum register: query input `Dom qE L`, query response `Y`, and arbitrary workspace `Work`. -/
abbrev Adv (qE L : ℕ) (Y Work : Type) : Type := (Dom qE L × Y) × Work

/-- Compressed-oracle database `Fin qE × Fin L → Option Y`. -/
abbrev DB (qE L : ℕ) (Y : Type) : Type := Database (Dom qE L) Y

/-- Per-sub-oracle trash register for `Sim_CO_reprog`: one `Option Y` slot per sub-oracle `i : Fin qE`. -/
abbrev Trash (qE : ℕ) (Y : Type) : Type := Fin qE → Option Y

/-- The all-empty trash basis state `eEmpty = (none, ..., none)` (identifying the `.proj` slice). -/
def eEmpty (qE : ℕ) (Y : Type) : Trash qE Y := fun _ => none

/-- A joint state `Ψ` on `Adv × DB` is in the valid compressed subspace iff every cell is
orthogonal to `uniformCell Y` (equivalently, lies in the image of `compressTable`). -/
def ValidCompressed (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) : Prop :=
  ∀ (a : Adv qE L Y Work) (x : Dom qE L) (D : DB qE L Y),
    braket (uniformCell Y) (fun c => Ψ (a, Function.update D x c)) = 0

/-- An Ideal-World state `Ξ` on `(Adv × DB) × Trash` has clean trash on all unrevealed sub-oracles `U`. -/
def TrashClean (U : Finset (Fin qE)) (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)) : Prop :=
  ∀ p e, (∃ j ∈ U, e j ≠ none) → Ξ (p, e) = 0

/-- Number of non-`⊥` database entries in currently unrevealed sub-oracles `U`. -/
def unrevWeight (U : Finset (Fin qE)) (D : DB qE L Y) : ℕ :=
  (Finset.univ.filter fun x : Dom qE L => x.1 ∈ U ∧ (D x).isSome).card

/-- Number of non-`⊥` database entries in sub-oracle `i`. -/
def subWeight (i : Fin qE) (D : DB qE L Y) : ℕ :=
  (Finset.univ.filter fun v : Fin L => (D (i, v)).isSome).card

/-- Expected unrevealed database weight `⟨Ψ | N_U | Ψ⟩`. -/
def expectedUnrevWeight (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) : ℝ :=
  ∑ p : Adv qE L Y Work × DB qE L Y, (unrevWeight U p.2 : ℝ) * ‖Ψ p‖ ^ 2

/-- Expected sub-oracle database weight `⟨Ψ | N_i | Ψ⟩`. -/
def expectedSubWeight (i : Fin qE) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) : ℝ :=
  ∑ p : Adv qE L Y Work × DB qE L Y, (subWeight i p.2 : ℝ) * ‖Ψ p‖ ^ 2

/-- Non-trivial Fourier query weight placed on currently unrevealed sub-oracles `U`:
projects response register `Y` onto `(uniformKet Y)⊥` so no-op (`k = 0`) queries cost `0`. -/
def unrevQueryWeight (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) : ℝ :=
  ∑ x : Dom qE L, if x.1 ∈ U then
    ∑ w : Work, ∑ D : DB qE L Y,
      normSq ((1 - ketbra (uniformKet Y) (uniformKet Y)) *ᵥ fun y : Y => Ψ (((x, y), w), D))
  else 0

/-- Compressed representation of classical value `z : Y` inside one cell: `|z̃⟩ = compression Y |some z⟩`. -/
def compressedVal (z : Y) : Ket (Option Y) := compression Y *ᵥ ket (some z)

/-- Single-cell Real-World reveal on slot `x` with observed value `z : Y` (not yet scaled by `1 / √L`). -/
def realRevealCell (x : Dom qE L) (z : Y)
    (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) : Ket (Adv qE L Y Work × DB qE L Y) :=
  fun p =>
    ((onCell x (compression Y) *ᵥ fun D' => Ψ (p.1, D')) (Function.update p.2 x (some z))) *
      compressedVal z (p.2 x)

/-- Single-cell Projection-World (`.proj`) reveal on slot `x` with value `z : Y` (not yet scaled by `1 / √L`). -/
def projRevealCell (x : Dom qE L) (z : Y)
    (Φ : Ket (Adv qE L Y Work × DB qE L Y)) : Ket (Adv qE L Y Work × DB qE L Y) :=
  fun p =>
    uniformKet Y z * Φ (p.1, Function.update p.2 x none) * compressedVal z (p.2 x)

/-- Single-cell Ideal-World (`Sim_CO_reprog`) reveal on slot `(i, v)` with value `z : Y`:
moves old cell `(i, v)` into trash slot `i` and inserts fresh `|z̃⟩` (not yet scaled by `1 / √L`). -/
def idealRevealCell (i : Fin qE) (v : Fin L) (z : Y)
    (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)) :
    Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y) :=
  fun q =>
    uniformKet Y z *
      Ξ ((q.1.1, Function.update q.1.2 (i, v) (q.2 i)), Function.update q.2 i none) *
      compressedVal z (q.1.2 (i, v))

/-- Compressed-oracle query operator acting on `Adv × DB = ((Dom × Y) × Work) × DB`. -/
def queryOp (qE L : ℕ) (Y Work : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [DecidableEq Work] : Op (Adv qE L Y Work × DB qE L Y) :=
  onOuter (W := Work) (compressedQuery (Dom qE L) Y)

/-! ### 3a. Basic Properties of `compressedQuery`, `compressedVal`, and `ValidCompressed` -/

theorem isUnitary_compressQueried_local :
    IsUnitary (compressQueried (Dom qE L) Y) :=
  isIsometry_controlled fun q => isUnitary_compression.onCell q.1

theorem readDatabase_mulVec_local (φ : Ket ((Dom qE L × Y) × DB qE L Y)) (z) :
    (readDatabase (Dom qE L) Y *ᵥ φ) z = φ ((z.1.1, z.1.2 - (z.2 z.1.1).getD 0), z.2) := by
  let e : Equiv.Perm ((Dom qE L × Y) × DB qE L Y) :=
    ⟨fun p => ((p.1.1, p.1.2 + (p.2 p.1.1).getD 0), p.2),
     fun p => ((p.1.1, p.1.2 - (p.2 p.1.1).getD 0), p.2),
     fun p => by simp, fun p => by simp⟩
  exact congrFun (basisMap_equiv_mulVec e φ) z

theorem isUnitary_readDatabase_local :
    IsUnitary (readDatabase (Dom qE L) Y) :=
  isIsometry_basisMap (LeftInverse.injective
    (g := fun p : (Dom qE L × Y) × DB qE L Y => ((p.1.1, p.1.2 - (p.2 p.1.1).getD 0), p.2))
    fun p => by simp)

theorem isUnitary_compressedQuery_local :
    IsUnitary (compressedQuery (Dom qE L) Y) :=
  (isUnitary_compressQueried_local.mul isUnitary_readDatabase_local).mul isUnitary_compressQueried_local

theorem queryOp_apply (Ψ : Ket (Adv qE L Y Work × DB qE L Y))
    (x : Dom qE L) (y : Y) (w : Work) (D : DB qE L Y) :
    (queryOp qE L Y Work *ᵥ Ψ) (((x, y), w), D) =
      (compressedQuery (Dom qE L) Y *ᵥ fun p => Ψ ((p.1, w), p.2)) ((x, y), D) := by
  simp only [queryOp, mulVec, dotProduct, onOuter, of_apply]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext a
    rw [show ∑ b : DB qE L Y, (if w = a.2 then compressedQuery (Dom qE L) Y ((x, y), D) (a.1, b) else 0) * Ψ (a, b) =
      if w = a.2 then ∑ b : DB qE L Y, compressedQuery (Dom qE L) Y ((x, y), D) (a.1, b) * Ψ (a, b) else 0
      by split_ifs <;> simp]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext q
    rw [Finset.sum_eq_single w (fun w' _ hw' => ite_eq_right hw'.symm) (fun h => (h (Finset.mem_univ w)).elim),
      ite_eq_left rfl]
  conv_rhs => rw [Fintype.sum_prod_type]

theorem isUnitary_queryOp : IsUnitary (queryOp qE L Y Work) :=
  isIsometry_of_normSq fun Ψ => by
    have h := (isUnitary_compressedQuery_local (qE := qE) (L := L) (Y := Y)).normSq_mulVec
    have hsplit (Φ : Ket (Adv qE L Y Work × DB qE L Y)) :
        normSq Φ = ∑ w : Work, normSq (fun p : (Dom qE L × Y) × DB qE L Y => Φ ((p.1, w), p.2)) := by
      let e : (Work × ((Dom qE L × Y) × DB qE L Y)) ≃ (Adv qE L Y Work × DB qE L Y) :=
        ⟨fun q => ((q.2.1, q.1), q.2.2), fun p => (p.1.2, (p.1.1, p.2)),
         fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
      rw [normSq, ← e.sum_comp, Fintype.sum_prod_type]; rfl
    rw [hsplit (queryOp qE L Y Work *ᵥ Ψ), hsplit Ψ]
    refine Finset.sum_congr rfl fun w _ => ?_
    have heq : (fun p : (Dom qE L × Y) × DB qE L Y => (queryOp qE L Y Work *ᵥ Ψ) ((p.1, w), p.2)) =
        compressedQuery (Dom qE L) Y *ᵥ fun p => Ψ ((p.1, w), p.2) := by
      ext ⟨⟨x, y⟩, D⟩; exact queryOp_apply Ψ x y w D
    rw [heq, h]

theorem normSq_compressedVal (z : Y) : normSq (compressedVal z) = 1 := by
  rw [compressedVal, isUnitary_compression.normSq_mulVec, normSq_ket]

theorem braket_uniformCell_compressedVal (z : Y) :
    braket (uniformCell Y) (compressedVal z) = 0 := by
  rw [compressedVal, braket_mulVec_right, conjTranspose_compression, compression_mulVec_uniformCell,
    braket_ket_left]
  simp [ket_def]

omit [AddCommGroup Y] [Fintype Work] [DecidableEq Work] in
theorem validCompressed_init (ψ0 : Ket (Adv qE L Y Work)) :
    ValidCompressed (tensor ψ0 (ket (Database.empty : DB qE L Y))) := by
  intro a x D
  rw [braket_uniformCell, braket_def]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hne : Function.update D x (some y) ≠ Database.empty := by
    intro h
    have := congrFun h x
    simp [Database.empty] at this
  simp [tensor_apply, ket_of_ne hne]

omit [AddCommGroup Y] [DecidableEq Work] in
theorem validCompressed_unitary (W : Op (Adv qE L Y Work))
    {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ) :
    ValidCompressed (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) := by
  intro a x D
  have h1 : (fun c => (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) (a, Function.update D x c)) =
      ∑ a' : Adv qE L Y Work, W a a' • fun c => Ψ (a', Function.update D x c) := by
    ext c
    rw [kronecker_one_mulVec]
    simp [mulVec, dotProduct, Finset.sum_apply]
  rw [h1, braket_sum_right]
  exact Finset.sum_eq_zero fun a' _ => by rw [braket_smul_right, hΨ a' x D, mul_zero]

omit [AddCommGroup Y] in
theorem validCompressed_proj (E : Adv qE L Y Work → Prop)
    {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ) :
    ValidCompressed (proj E ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) :=
  validCompressed_unitary (proj E) hΨ

theorem validCompressed_queryOp {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ) :
    ValidCompressed (queryOp qE L Y Work *ᵥ Ψ) := by
  intro a x D
  rcases a with ⟨⟨xq, yq⟩, w⟩
  have hact (c : Option Y) :
      (queryOp qE L Y Work *ᵥ Ψ) (((xq, yq), w), Function.update D x c) =
      (onCell xq (compression Y) *ᵥ fun D' =>
        (onCell xq (compression Y) *ᵥ fun D'' =>
          Ψ (((xq, yq - (D' xq).getD 0), w), D'')) D') (Function.update D x c) := by
    rw [queryOp_apply, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried,
      controlled_mulVec]
    simp only [readDatabase_mulVec_local, controlled_mulVec]
  by_cases hxx : x = xq
  · subst hxx
    let φ : Ket (Option Y) := fun c' =>
      (onCell x (compression Y) *ᵥ fun D'' =>
        Ψ (((x, yq - c'.getD 0), w), D'')) (Function.update D x c')
    have hfun : (fun c => (queryOp qE L Y Work *ᵥ Ψ) (((x, yq), w), Function.update D x c)) =
        compression Y *ᵥ φ := by
      ext c
      rw [hact c, onCell_mulVec_update]
      congr 1; ext c'; simp [φ]
    rw [hfun, braket_mulVec_right, conjTranspose_compression, compression_mulVec_uniformCell,
      braket_ket_left]
    simp only [φ, onCell_mulVec_update]
    rw [← braket_ket_left none (compression Y *ᵥ fun c => Ψ (((x, yq - (none : Option Y).getD 0), w), Function.update D x c)),
      braket_mulVec_right, conjTranspose_compression, compression_mulVec_none]
    exact hΨ ((x, yq - (none : Option Y).getD 0), w) x D
  · have hupd_comm (c c' : Option Y) :
        Function.update (Function.update D x c) xq c' =
        Function.update (Function.update D xq c') x c := Function.update_comm hxx c c' D
    have hstep (c : Option Y) :
        (queryOp qE L Y Work *ᵥ Ψ) (((xq, yq), w), Function.update D x c) =
        ∑ c1 : Option Y, ∑ c2 : Option Y,
          (compression Y (D xq) c1 * compression Y c1 c2) *
            Ψ (((xq, yq - c1.getD 0), w), Function.update (Function.update D xq c2) x c) := by
      rw [hact c, onCell_mulVec, Function.update_of_ne (Ne.symm hxx)]
      have hinner (c1 : Option Y) :
          (onCell xq (compression Y) *ᵥ fun D'' =>
            Ψ (((xq, yq - (Function.update (Function.update D x c) xq c1 xq).getD 0), w), D''))
            (Function.update (Function.update D x c) xq c1) =
          ∑ c2 : Option Y, compression Y c1 c2 *
            Ψ (((xq, yq - c1.getD 0), w), Function.update (Function.update D xq c2) x c) := by
        rw [onCell_mulVec]
        simp only [Function.update_self, Function.update_idem, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c2 _ => ?_
        rw [hupd_comm c c2]
      change ∑ c1 : Option Y, compression Y (D xq) c1 *
          (onCell xq (compression Y) *ᵥ fun D'' =>
            Ψ (((xq, yq - (Function.update (Function.update D x c) xq c1 xq).getD 0), w), D''))
            (Function.update (Function.update D x c) xq c1) = _
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [hinner c1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => by ring
    have hvec : (fun c => (queryOp qE L Y Work *ᵥ Ψ) (((xq, yq), w), Function.update D x c)) =
        ∑ c1 : Option Y, ∑ c2 : Option Y,
          (compression Y (D xq) c1 * compression Y c1 c2) •
            fun c => Ψ (((xq, yq - c1.getD 0), w), Function.update (Function.update D xq c2) x c) := by
      ext c; simp [hstep c, Finset.sum_apply]
    rw [hvec, braket_sum_right]
    refine Finset.sum_eq_zero fun c1 _ => ?_
    rw [braket_sum_right]
    refine Finset.sum_eq_zero fun c2 _ => ?_
    rw [braket_smul_right, hΨ ((xq, yq - c1.getD 0), w) x (Function.update D xq c2), mul_zero]

omit [Fintype Work] [DecidableEq Work] in
theorem validCompressed_realRevealCell (x : Dom qE L) (z : Y)
    {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ) :
    ValidCompressed (realRevealCell x z Ψ) := by
  intro a x' D
  by_cases hxx : x' = x
  · rcases hxx with rfl
    have hfun : (fun c => realRevealCell x' z Ψ (a, Function.update D x' c)) =
        ((onCell x' (compression Y) *ᵥ fun D' => Ψ (a, D')) (Function.update D x' (some z))) •
          compressedVal z := by
      ext c; simp [realRevealCell, Function.update_idem]
    rw [hfun, braket_smul_right, braket_uniformCell_compressedVal, mul_zero]
  · have hfun : (fun c => realRevealCell x z Ψ (a, Function.update D x' c)) =
        compressedVal z (D x) • ∑ c1 : Option Y, compression Y (some z) c1 •
          fun c => Ψ (a, Function.update (Function.update D x c1) x' c) := by
      ext c
      simp only [realRevealCell, Function.update_of_ne (Ne.symm hxx), Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      rw [onCell_mulVec]
      simp only [Function.update_self, Function.update_idem, mulVec, dotProduct]
      rw [mul_comm _ (compressedVal z (D x)), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Function.update_comm hxx c c1 D]
    rw [hfun, braket_smul_right, braket_sum_right]
    rw [Finset.sum_eq_zero fun c1 _ => by
      rw [braket_smul_right, hΨ a x' (Function.update D x c1), mul_zero], mul_zero]

omit [Fintype Work] [DecidableEq Work] in
theorem validCompressed_projRevealCell (x : Dom qE L) (z : Y)
    {Φ : Ket (Adv qE L Y Work × DB qE L Y)} (hΦ : ValidCompressed Φ) :
    ValidCompressed (projRevealCell x z Φ) := by
  intro a x' D
  by_cases hxx : x' = x
  · rcases hxx with rfl
    have hfun : (fun c => projRevealCell x' z Φ (a, Function.update D x' c)) =
        (uniformKet Y z * Φ (a, Function.update D x' none)) • compressedVal z := by
      ext c; simp [projRevealCell, Function.update_idem]
    rw [hfun, braket_smul_right, braket_uniformCell_compressedVal, mul_zero]
  · have hfun : (fun c => projRevealCell x z Φ (a, Function.update D x' c)) =
        (uniformKet Y z * compressedVal z (D x)) •
          fun c => Φ (a, Function.update (Function.update D x none) x' c) := by
      ext c
      simp only [projRevealCell, Function.update_of_ne (Ne.symm hxx), Pi.smul_apply, smul_eq_mul]
      rw [Function.update_comm hxx c none D]; ring
    rw [hfun, braket_smul_right, hΦ a x' (Function.update D x none), mul_zero]

/-! ### 3b. Exact Cell-Level Reveal Identities (Pythagorean Step & `.proj` Norm Drain) -/

omit [AddCommGroup Y] in
/-- For any single-cell vector `ψ` orthogonal to `uniformCell Y`, decompressing at `some z`
equals `ψ (some z) + uniformKet Y z * ψ none`. -/
theorem compression_apply_some_of_orthogonal {ψ : Ket (Option Y)}
    (hψ : braket (uniformCell Y) ψ = 0) (z : Y) :
    (compression Y *ᵥ ψ) (some z) = ψ (some z) + uniformKet Y z * ψ none := by
  rw [compression_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hψ, sub_zero, ket_of_ne (Option.some_ne_none z),
    uniformCell_some, zero_sub, mul_neg, sub_neg_eq_add, mul_comm]

/-- **Exact Single-Cell Real-vs-Proj Pythagorean Identity over `ℂ`:**
For ANY `ψ φ : Ket (Option Y)` with `braket (uniformCell Y) ψ = 0`:
  `∑ z : Y, ‖(compression Y *ᵥ ψ) (some z) - uniformKet Y z * φ none‖² = (∑ z : Y, ‖ψ (some z)‖²) + ‖ψ none - φ none‖²`. -/
theorem cell_real_sub_proj_pythagoras {ψ φ : Ket (Option Y)}
    (hψ : braket (uniformCell Y) ψ = 0) :
    ∑ z : Y, ‖(compression Y *ᵥ ψ) (some z) - uniformKet Y z * φ none‖ ^ 2 =
      (∑ z : Y, ‖ψ (some z)‖ ^ 2) + ‖ψ none - φ none‖ ^ 2 := by
  let δ : ℂ := ψ none - φ none
  have hterm : ∀ z : Y,
      (compression Y *ᵥ ψ) (some z) - uniformKet Y z * φ none =
      ψ (some z) + uniformKet Y z * δ := fun z => by
    rw [compression_apply_some_of_orthogonal hψ z]; dsimp only [δ]; ring
  have hsq : ∀ z : Y,
      ‖ψ (some z) + uniformKet Y z * δ‖ ^ 2 =
      ‖ψ (some z)‖ ^ 2 + 2 * (star (ψ (some z)) * (uniformKet Y z * δ)).re +
        ‖uniformKet Y z‖ ^ 2 * ‖δ‖ ^ 2 := fun z => by
    have h := normSq_add (fun _ : Unit => ψ (some z)) (fun _ : Unit => uniformKet Y z * δ)
    simp only [normSq, braket_def, Fintype.sum_unique, Pi.add_apply, norm_mul, mul_pow] at h
    exact h
  simp_rw [hterm, hsq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hu : ∑ z : Y, ‖uniformKet Y z‖ ^ 2 = 1 := isState_uniformKet.normSq_eq
  have hcross : ∑ z : Y, 2 * (star (ψ (some z)) * (uniformKet Y z * δ)).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum]
    have hsumC : ∑ z : Y, star (ψ (some z)) * (uniformKet Y z * δ) = 0 := by
      have hfactor : ∑ z : Y, star (ψ (some z)) * (uniformKet Y z * δ) =
          star (braket (uniformCell Y) ψ) * δ := by
        rw [braket_uniformCell, braket_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [star_mul, star_star]; ring
      rw [hfactor, hψ, star_zero, zero_mul]
    rw [hsumC, Complex.zero_re, mul_zero]
  rw [hu, one_mul, hcross, add_zero]

omit [DecidableEq Y] [AddCommGroup Y] in
/-- Helper: splitting `∑ D : DB, f D` by fixing cell `x` via `Function.update`. -/
theorem sum_db_eq_div_card_update (x : Dom qE L) (f : DB qE L Y → ℝ) :
    ∑ D : DB qE L Y, ∑ c : Option Y, f (Function.update D x c) =
      (Fintype.card (Option Y) : ℝ) * ∑ D : DB qE L Y, f D := by
  let swap (p : DB qE L Y × Option Y) : DB qE L Y × Option Y := (Function.update p.1 x p.2, p.1 x)
  have hinv : ∀ p, swap (swap p) = p := fun p => by simp [swap]
  have h := Equiv.sum_comp ⟨swap, swap, hinv, hinv⟩ fun p => f p.1
  simpa [Fintype.sum_prod_type, swap, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] using h

omit [DecidableEq Work] in
/-- **Exact Real-World Reveal Norm Conservation:**
For `ValidCompressed Ψ`, `∑ z : Y, normSq (realRevealCell x z Ψ) = normSq Ψ`. -/
theorem sum_normSq_realRevealCell (x : Dom qE L)
    {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ) :
    ∑ z : Y, normSq (realRevealCell x z Ψ) = normSq Ψ := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine mul_left_cancel₀ hcardpos.ne' ?_
  have hL : (Fintype.card (Option Y) : ℝ) * ∑ z : Y, normSq (realRevealCell x z Ψ) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
        ∑ z : Y, ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D x c)) (some z)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hperZ (z : Y) : (Fintype.card (Option Y) : ℝ) * normSq (realRevealCell x z Ψ) =
        ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
          ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D x c)) (some z)‖ ^ 2 := by
      rw [normSq_eq_sum_fst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [normSq, ← sum_db_eq_div_card_update x (fun D => ‖realRevealCell x z Ψ (a, D)‖ ^ 2)]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hinner : ∑ c : Option Y, ‖realRevealCell x z Ψ (a, Function.update D x c)‖ ^ 2 =
          ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D x c)) (some z)‖ ^ 2 *
            normSq (compressedVal z) := by
        simp only [realRevealCell, Function.update_idem, Function.update_self, onCell_mulVec_update,
          norm_mul, mul_pow, normSq, ← Finset.mul_sum]
      rw [hinner, normSq_compressedVal, mul_one]
    simp_rw [hperZ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hR : (Fintype.card (Option Y) : ℝ) * normSq Ψ =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
        normSq (fun c => Ψ (a, Function.update D x c)) := by
    rw [normSq_eq_sum_fst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [normSq, ← sum_db_eq_div_card_update x (fun D => ‖Ψ (a, D)‖ ^ 2)]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun D _ => ?_
  let ψ : Ket (Option Y) := fun c => Ψ (a, Function.update D x c)
  have hnone : (compression Y *ᵥ ψ) none = 0 := by
    rw [← braket_ket_left none (compression Y *ᵥ ψ), braket_mulVec_right, conjTranspose_compression,
      compression_mulVec_none]
    exact hΨ a x D
  have hunit : normSq (compression Y *ᵥ ψ) = normSq ψ := isUnitary_compression.normSq_mulVec ψ
  rw [← hunit, normSq, Fintype.sum_option, hnone, norm_zero, zero_pow two_ne_zero, zero_add]

omit [DecidableEq Work] in
/-- **Exact Projection-World (`.proj`) Reveal Norm-Drain Identity:**
`∑ z : Y, normSq (projRevealCell x z Φ) = normSq Φ - outcomeProb Φ (fun p => (p.2 x).isSome)`. -/
theorem sum_normSq_projRevealCell (x : Dom qE L) (Φ : Ket (Adv qE L Y Work × DB qE L Y)) :
    ∑ z : Y, normSq (projRevealCell x z Φ) = normSq Φ - outcomeProb Φ (fun p => (p.2 x).isSome) := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine mul_left_cancel₀ hcardpos.ne' ?_
  have hL : (Fintype.card (Option Y) : ℝ) * ∑ z : Y, normSq (projRevealCell x z Φ) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ‖Φ (a, Function.update D x none)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hperZ (z : Y) : (Fintype.card (Option Y) : ℝ) * normSq (projRevealCell x z Φ) =
        ‖uniformKet Y z‖ ^ 2 * ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
          ‖Φ (a, Function.update D x none)‖ ^ 2 := by
      rw [normSq_eq_sum_fst, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [normSq, ← sum_db_eq_div_card_update x (fun D => ‖projRevealCell x z Φ (a, D)‖ ^ 2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hinner : ∑ c : Option Y, ‖projRevealCell x z Φ (a, Function.update D x c)‖ ^ 2 =
          (‖uniformKet Y z‖ ^ 2 * ‖Φ (a, Function.update D x none)‖ ^ 2) * normSq (compressedVal z) := by
        simp only [projRevealCell, Function.update_idem, Function.update_self, norm_mul, mul_pow,
          normSq, ← Finset.mul_sum]
      rw [hinner, normSq_compressedVal, mul_one]
    simp_rw [hperZ]
    rw [← Finset.sum_mul]
    change normSq (uniformKet Y) * _ = _
    rw [isState_uniformKet.normSq_eq, one_mul]
  have hR : (Fintype.card (Option Y) : ℝ) * (normSq Φ - outcomeProb Φ (fun p => (p.2 x).isSome)) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ‖Φ (a, Function.update D x none)‖ ^ 2 := by
    have hcomp : normSq Φ - outcomeProb Φ (fun p => (p.2 x).isSome) =
        outcomeProb Φ (fun p => p.2 x = none) := by
      have h := outcomeProb_add_not Φ (fun p => (p.2 x).isSome)
      have heq : outcomeProb Φ (fun p => ¬(p.2 x).isSome) = outcomeProb Φ (fun p => p.2 x = none) :=
        outcomeProb_congr Φ fun p _ => by cases p.2 x <;> simp
      linarith
    rw [hcomp, outcomeProb_eq_sum_fst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold outcomeProb; dsimp only
    rw [← sum_db_eq_div_card_update x]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Fintype.sum_option]
    simp only [Function.update_self, ite_true, Option.some_ne_none, ite_false, Finset.sum_const_zero,
      add_zero]
  rw [hL, hR]

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq Work] in
private theorem card_mul_outcomeProb_isSome (x : Dom qE L) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    (Fintype.card (Option Y) : ℝ) * outcomeProb Ψ (fun p => (p.2 x).isSome) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ∑ z : Y, ‖Ψ (a, Function.update D x (some z))‖ ^ 2 := by
  rw [outcomeProb_eq_sum_fst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold outcomeProb; dsimp only
  rw [← sum_db_eq_div_card_update x]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Fintype.sum_option]
  simp only [Function.update_self, Option.isSome_none, Bool.false_eq_true, ite_false,
    Option.isSome_some, ite_true, zero_add]

omit [DecidableEq Work] in
/-- **Exact Real-vs-Proj Cell Reveal Pythagorean Bound:**
For `ValidCompressed Ψ` and ANY `Φ`:
  `∑ z : Y, normSq (realRevealCell x z Ψ - projRevealCell x z Φ) ≤ outcomeProb Ψ (fun p => (p.2 x).isSome) + normSq (Ψ - Φ)`. -/
theorem sum_normSq_realRevealCell_sub_projRevealCell_le (x : Dom qE L)
    {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ)
    (Φ : Ket (Adv qE L Y Work × DB qE L Y)) :
    ∑ z : Y, normSq (realRevealCell x z Ψ - projRevealCell x z Φ) ≤
      outcomeProb Ψ (fun p => (p.2 x).isSome) + normSq (Ψ - Φ) := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hcardpos
  have hL : (Fintype.card (Option Y) : ℝ) * ∑ z : Y, normSq (realRevealCell x z Ψ - projRevealCell x z Φ) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
        ((∑ z : Y, ‖Ψ (a, Function.update D x (some z))‖ ^ 2) +
          ‖Ψ (a, Function.update D x none) - Φ (a, Function.update D x none)‖ ^ 2) := by
    rw [Finset.mul_sum]
    have hperZ (z : Y) :
        (Fintype.card (Option Y) : ℝ) * normSq (realRevealCell x z Ψ - projRevealCell x z Φ) =
        ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
          ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D x c)) (some z) -
            uniformKet Y z * Φ (a, Function.update D x none)‖ ^ 2 := by
      rw [normSq_eq_sum_fst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [normSq, ← sum_db_eq_div_card_update x]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hinner : ∑ c : Option Y, ‖(realRevealCell x z Ψ - projRevealCell x z Φ) (a, Function.update D x c)‖ ^ 2 =
          ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D x c)) (some z) -
            uniformKet Y z * Φ (a, Function.update D x none)‖ ^ 2 * normSq (compressedVal z) := by
        simp only [Pi.sub_apply, realRevealCell, projRevealCell, Function.update_idem,
          Function.update_self, onCell_mulVec_update, ← sub_mul, norm_mul, mul_pow, normSq,
          ← Finset.mul_sum]
      rw [hinner, normSq_compressedVal, mul_one]
    simp_rw [hperZ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ =>
      cell_real_sub_proj_pythagoras (φ := fun c => Φ (a, Function.update D x c)) (hΨ a x D)
  have hR : (Fintype.card (Option Y) : ℝ) * (outcomeProb Ψ (fun p => (p.2 x).isSome) + normSq (Ψ - Φ)) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
        ((∑ z : Y, ‖Ψ (a, Function.update D x (some z))‖ ^ 2) +
          normSq (fun c => (Ψ - Φ) (a, Function.update D x c))) := by
    rw [mul_add, card_mul_outcomeProb_isSome x Ψ, normSq_eq_sum_fst, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [normSq, ← sum_db_eq_div_card_update x (fun D => ‖(Ψ - Φ) (a, D)‖ ^ 2),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    rfl
  rw [hL, hR]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun D _ => add_le_add le_rfl ?_
  rw [normSq, Fintype.sum_option]
  simp only [Pi.sub_apply]
  linarith [Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) =>
    sq_nonneg ‖Ψ (a, Function.update D x (some z)) - Φ (a, Function.update D x (some z))‖]

omit [DecidableEq Work] in
/-- **Exact Ideal-World Reveal Norm Conservation:**
For `i ∈ U` and `TrashClean U Ξ`, `∑ z : Y, normSq (idealRevealCell i v z Ξ) = normSq Ξ`. -/
theorem sum_normSq_idealRevealCell {U : Finset (Fin qE)} {i : Fin qE} (hi : i ∈ U) (v : Fin L)
    {Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)} (hclean : TrashClean U Ξ) :
    ∑ z : Y, normSq (idealRevealCell i v z Ξ) = normSq Ξ := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine mul_left_cancel₀ hcardpos.ne' ?_
  have hsum_trash (f : Trash qE Y → ℝ) :
      ∑ e : Trash qE Y, ∑ c : Option Y, f (Function.update e i c) =
        (Fintype.card (Option Y) : ℝ) * ∑ e : Trash qE Y, f e := by
    let swap (p : Trash qE Y × Option Y) : Trash qE Y × Option Y := (Function.update p.1 i p.2, p.1 i)
    have hinv : ∀ p, swap (swap p) = p := fun p => by simp [swap]
    have h := Equiv.sum_comp ⟨swap, swap, hinv, hinv⟩ fun p => f p.1
    simpa [Fintype.sum_prod_type, swap, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] using h
  have hL : (Fintype.card (Option Y) : ℝ) * ∑ z : Y, normSq (idealRevealCell i v z Ξ) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ∑ e : Trash qE Y,
        ‖Ξ ((a, Function.update D (i, v) (e i)), Function.update e i none)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hperZ (z : Y) : (Fintype.card (Option Y) : ℝ) * normSq (idealRevealCell i v z Ξ) =
        ‖uniformKet Y z‖ ^ 2 * ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ∑ e : Trash qE Y,
          ‖Ξ ((a, Function.update D (i, v) (e i)), Function.update e i none)‖ ^ 2 := by
      rw [normSq_eq_sum_snd, Finset.mul_sum, Finset.mul_sum]
      trans ∑ e : Trash qE Y, ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
          ‖uniformKet Y z‖ ^ 2 * ‖Ξ ((a, Function.update D (i, v) (e i)), Function.update e i none)‖ ^ 2
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [normSq_eq_sum_fst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [normSq, ← sum_db_eq_div_card_update (i, v) (fun D => ‖idealRevealCell i v z Ξ ((a, D), e)‖ ^ 2)]
        refine Finset.sum_congr rfl fun D _ => ?_
        have hinner : ∑ c : Option Y, ‖idealRevealCell i v z Ξ ((a, Function.update D (i, v) c), e)‖ ^ 2 =
            (‖uniformKet Y z‖ ^ 2 * ‖Ξ ((a, Function.update D (i, v) (e i)), Function.update e i none)‖ ^ 2) *
              normSq (compressedVal z) := by
          simp only [idealRevealCell, Function.update_idem, Function.update_self, norm_mul, mul_pow,
            normSq, ← Finset.mul_sum]
        rw [hinner, normSq_compressedVal, mul_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => by rw [Finset.mul_sum]
    simp_rw [hperZ]
    rw [← Finset.sum_mul]
    change normSq (uniformKet Y) * _ = _
    rw [isState_uniformKet.normSq_eq, one_mul]
  -- Swap `(D (i, v), e i)` using `TrashClean U Ξ` (only `e_old i = none` is nonzero!)
  have hR : (Fintype.card (Option Y) : ℝ) * normSq Ξ =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ∑ e : Trash qE Y,
        ‖Ξ ((a, Function.update D (i, v) (e i)), Function.update e i none)‖ ^ 2 := by
    have hstep1 : (Fintype.card (Option Y) : ℝ) * normSq Ξ =
        ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ∑ e : Trash qE Y,
          if e i = none then ∑ c : Option Y, ‖Ξ ((a, Function.update D (i, v) c), e)‖ ^ 2 else 0 := by
      have hsplit : normSq Ξ = ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, ∑ e : Trash qE Y, ‖Ξ ((a, D), e)‖ ^ 2 := by
        unfold normSq
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sum_db_eq_div_card_update (i, v) (fun D => ∑ e : Trash qE Y, ‖Ξ ((a, D), e)‖ ^ 2)]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hei : e i = none
      · simp [hei]
      · simp only [hei, ite_false]
        exact Finset.sum_eq_zero fun c _ => by
          rw [hclean (a, Function.update D (i, v) c) e ⟨i, hi, hei⟩, norm_zero, zero_pow two_ne_zero]
    rw [hstep1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun D _ => ?_
    let g (e : Trash qE Y) : ℝ := ‖Ξ ((a, Function.update D (i, v) (e i)), Function.update e i none)‖ ^ 2
    have hcard_cancel : (Fintype.card (Option Y) : ℝ) * ∑ e : Trash qE Y, g e =
        (Fintype.card (Option Y) : ℝ) * ∑ e : Trash qE Y,
          if e i = none then ∑ c : Option Y, ‖Ξ ((a, Function.update D (i, v) c), e)‖ ^ 2 else 0 := by
      rw [← hsum_trash g]
      have hLHS : ∑ e : Trash qE Y, ∑ c : Option Y, g (Function.update e i c) =
          ∑ e : Trash qE Y, ∑ c : Option Y, ‖Ξ ((a, Function.update D (i, v) c), Function.update e i none)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
        simp [g, Function.update_idem]
      rw [hLHS, ← hsum_trash (fun e => if e i = none then ∑ c : Option Y, ‖Ξ ((a, Function.update D (i, v) c), e)‖ ^ 2 else 0)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_option]
      simp
    exact (mul_left_cancel₀ hcardpos.ne' hcard_cancel).symm
  rw [hL, hR]

omit [AddCommGroup Y] [Fintype Work] [DecidableEq Work] in
theorem idealRevealCell_emptyTrash (i : Fin qE) (v : Fin L) (z : Y)
    (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)) (p : Adv qE L Y Work × DB qE L Y) :
    idealRevealCell i v z Ξ (p, eEmpty qE Y) =
      projRevealCell (i, v) z (fun p' => Ξ (p', eEmpty qE Y)) p := by
  have hupd : Function.update (eEmpty qE Y) i none = eEmpty qE Y := by
    ext j; by_cases hj : j = i <;> simp [eEmpty, hj]
  simp [idealRevealCell, projRevealCell, eEmpty, hupd]

omit [AddCommGroup Y] [Fintype Work] [DecidableEq Work] in
theorem trashClean_idealRevealCell {U : Finset (Fin qE)} {i : Fin qE} (v : Fin L) (z : Y)
    {Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)} (hclean : TrashClean U Ξ) :
    TrashClean (U.erase i) (idealRevealCell i v z Ξ) := by
  intro p e ⟨j, hj, hje⟩
  have hji : j ≠ i := (Finset.mem_erase.1 hj).1
  have hjU : j ∈ U := (Finset.mem_erase.1 hj).2
  have hupd : Function.update e i none j ≠ none := by simpa [hji] using hje
  simp [idealRevealCell, hclean _ _ ⟨j, hjU, hupd⟩]

/-! ### 3c. Exact Unrevealed-Weight Conservation & Loewner Query Monotonicity Over `ℂ` -/

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq Work] in
theorem expectedUnrevWeight_nonneg (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    0 ≤ expectedUnrevWeight U Ψ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

omit [AddCommGroup Y] [DecidableEq Work] in
theorem expectedUnrevWeight_init (U : Finset (Fin qE)) (ψ0 : Ket (Adv qE L Y Work)) :
    expectedUnrevWeight U (tensor ψ0 (ket (Database.empty : DB qE L Y))) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hD : p.2 = Database.empty
  · rw [hD]; simp [unrevWeight, Database.empty]
  · simp [tensor_apply, ket_of_ne hD]

omit [AddCommGroup Y] in
theorem expectedUnrevWeight_unitary (U : Finset (Fin qE)) {W : Op (Adv qE L Y Work)} (hW : IsUnitary W)
    (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    expectedUnrevWeight U (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) = expectedUnrevWeight U Ψ := by
  unfold expectedUnrevWeight
  conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  dsimp only
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have h1 : (∑ a : Adv qE L Y Work, ‖(W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) (a, D)‖ ^ 2) =
      normSq (W *ᵥ fun a => Ψ (a, D)) := by
    simp only [normSq, kronecker_one_mulVec]
  rw [h1, hW.normSq_mulVec]; rfl

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem unrevWeight_erase_add_subWeight {U : Finset (Fin qE)} {i : Fin qE} (hi : i ∈ U)
    (D : DB qE L Y) : unrevWeight (U.erase i) D + subWeight i D = unrevWeight U D := by
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Dom qE L => x.1 ∈ U.erase i ∧ (D x).isSome)
      (Finset.univ.filter fun x : Dom qE L => x.1 = i ∧ (D x).isSome) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact (Finset.mem_erase.1 h1.1).1 h2.1
  have hunion : (Finset.univ.filter fun x : Dom qE L => x.1 ∈ U.erase i ∧ (D x).isSome) ∪
      (Finset.univ.filter fun x : Dom qE L => x.1 = i ∧ (D x).isSome) =
      Finset.univ.filter fun x : Dom qE L => x.1 ∈ U ∧ (D x).isSome := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (⟨⟨_, hU⟩, hD⟩ | ⟨rfl, hD⟩)
      · exact ⟨hU, hD⟩
      · exact ⟨hi, hD⟩
    · rintro ⟨hU, hD⟩
      by_cases hx : x.1 = i
      · exact Or.inr ⟨hx, hD⟩
      · exact Or.inl ⟨⟨hx, hU⟩, hD⟩
  have hsub : (Finset.univ.filter fun x : Dom qE L => x.1 = i ∧ (D x).isSome).card = subWeight i D := by
    unfold subWeight
    refine Finset.card_bij (fun x _ => x.2) (fun x hx => ?_) (fun x1 hx1 x2 hx2 heq => ?_) (fun v hv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases x with ⟨i', v⟩; dsimp only at hx; rcases hx with ⟨rfl, hD⟩; exact hD
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact Prod.ext (hx1.1.trans hx2.1.symm) heq
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨(i, v), by simp [hv], rfl⟩
  unfold unrevWeight
  rw [← hsub, ← Finset.card_union_of_disjoint hdisj, hunion]

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq Work] in
theorem expectedUnrevWeight_erase_add_subWeight {U : Finset (Fin qE)} {i : Fin qE} (hi : i ∈ U)
    (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    expectedUnrevWeight (U.erase i) Ψ + expectedSubWeight i Ψ = expectedUnrevWeight U Ψ := by
  simp only [expectedUnrevWeight, expectedSubWeight, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := unrevWeight_erase_add_subWeight hi p.2
  have hR : (unrevWeight (U.erase i) p.2 : ℝ) + (subWeight i p.2 : ℝ) = (unrevWeight U p.2 : ℝ) := by
    exact_mod_cast h
  rw [hR]

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq Work] in
theorem sum_outcomeProb_isSome_eq_expectedSubWeight (i : Fin qE)
    (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    ∑ v : Fin L, outcomeProb Ψ (fun p => (p.2 (i, v)).isSome) = expectedSubWeight i Ψ := by
  simp only [outcomeProb, expectedSubWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  trans ∑ _v ∈ Finset.univ.filter (fun v : Fin L => (p.2 (i, v)).isSome), ‖Ψ p‖ ^ 2
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => by by_cases h : (p.2 (i, v)).isSome <;> simp [h]
  · rw [Finset.sum_const, nsmul_eq_mul, subWeight]

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq Work] in
private theorem sum_adv_db_reorder (f : Adv qE L Y Work × DB qE L Y → ℝ) :
    ∑ p : Adv qE L Y Work × DB qE L Y, f p =
      ∑ x : Dom qE L, ∑ w : Work, ∑ D : DB qE L Y, ∑ y : Y, f (((x, y), w), D) := by
  let e : ((Dom qE L × Work) × (DB qE L Y × Y)) ≃ (Adv qE L Y Work × DB qE L Y) :=
    { toFun := fun q => (((q.1.1, q.2.2), q.1.2), q.2.1),
      invFun := fun p => ((p.1.1.1, p.1.2), (p.2, p.1.1.2)),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl,
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  rw [← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem unrevWeight_update_of_not_mem {U : Finset (Fin qE)} {x : Dom qE L} (hx : x.1 ∉ U)
    (D : DB qE L Y) (c : Option Y) : unrevWeight U (Function.update D x c) = unrevWeight U D := by
  unfold unrevWeight
  congr 1; ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hzx : z = x
  · subst hzx; simp [hx]
  · simp [Function.update_of_ne hzx]

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem unrevWeight_update_of_mem {U : Finset (Fin qE)} {x : Dom qE L} (hx : x.1 ∈ U)
    (D : DB qE L Y) (c : Option Y) :
    unrevWeight U (Function.update D x c) =
      unrevWeight U (Function.update D x none) + if c.isSome then 1 else 0 := by
  unfold unrevWeight
  cases c with
  | none => simp
  | some y =>
    have hnot : x ∉ Finset.univ.filter (fun z : Dom qE L => z.1 ∈ U ∧ (Function.update D x none z).isSome) := by
      simp
    have hins : insert x (Finset.univ.filter fun z : Dom qE L => z.1 ∈ U ∧ (Function.update D x none z).isSome) =
        Finset.univ.filter fun z : Dom qE L => z.1 ∈ U ∧ (Function.update D x (some y) z).isSome := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzx : z = x
      · subst hzx; simp [hx]
      · simp [hzx]
    rw [← hins, Finset.card_insert_of_notMem hnot]
    simp

omit [AddCommGroup Y] [DecidableEq Work] in
theorem unrevQueryWeight_nonneg (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    0 ≤ unrevQueryWeight U Ψ := by
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _
  · exact le_rfl

omit [DecidableEq Work] in
theorem unrevQueryWeight_le_normSq (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    unrevQueryWeight U Ψ ≤ (if U.Nonempty then 1 else 0) * normSq Ψ := by
  let P0 : Op Y := 1 - ketbra (uniformKet Y) (uniformKet Y)
  have hP0_proj : IsStarProjection P0 := by
    refine ⟨?_, ?_⟩
    · show (1 - ketbra (uniformKet Y) (uniformKet Y)) * (1 - ketbra (uniformKet Y) (uniformKet Y)) =
        1 - ketbra (uniformKet Y) (uniformKet Y)
      refine ext_ket fun y => ?_
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, ketbra_mulVec, braket_sub_right,
        braket_smul_right, isState_uniformKet.braket_self, mul_one, sub_self, zero_smul, sub_zero]
    · show (1 - ketbra (uniformKet Y) (uniformKet Y))ᴴ = 1 - ketbra (uniformKet Y) (uniformKet Y)
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_ketbra]
  by_cases hU : U.Nonempty
  · rw [ite_eq_left hU, one_mul]
    have hnorm : normSq Ψ = ∑ x : Dom qE L, ∑ w : Work, ∑ D : DB qE L Y,
        normSq (fun y : Y => Ψ (((x, y), w), D)) :=
      sum_adv_db_reorder (fun p => ‖Ψ p‖ ^ 2)
    rw [hnorm]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun D _ => ?_
      have hadd := normSq_projection_add hP0_proj (fun y : Y => Ψ (((x, y), w), D))
      linarith [normSq_nonneg ((fun y : Y => Ψ (((x, y), w), D)) - P0 *ᵥ fun y : Y => Ψ (((x, y), w), D))]
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _
  · rw [ite_eq_right hU, zero_mul]
    have hzero : unrevQueryWeight U Ψ = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : x.1 ∉ U := fun hmem => hU ⟨x.1, hmem⟩
      simp [hx]
    linarith

/-- **Exact Loewner Query-Weight Monotonicity Over `ℂ` (`O_H† N_U O_H ≤ N_U + P_U`):**
Applying a compressed-oracle query increases `expectedUnrevWeight U` by AT MOST `unrevQueryWeight U Ψ`,
with **EXACTLY `0`** growth from all post-reveal queries (`x.1 ∉ U`) and all no-op queries (`k = 0`)! -/
theorem expectedUnrevWeight_queryOp_le (U : Finset (Fin qE))
    (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    expectedUnrevWeight U (queryOp qE L Y Work *ᵥ Ψ) ≤
      expectedUnrevWeight U Ψ + unrevQueryWeight U Ψ := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  -- Decompose both sides into independent fibers indexed by `(x, w, D_other)`!
  -- Define the local unitary `Q_loc : Op (Y × Option Y)` acting on `(y, cell_x)`.
  let Rloc : Op (Y × Option Y) := basisMap fun p => (p.1 + p.2.getD 0, p.2)
  let Cloc : Op (Y × Option Y) := (1 : Op Y) ⊗ₖ compression Y
  let Qloc : Op (Y × Option Y) := Cloc * Rloc * Cloc
  have hRloc_u : IsUnitary Rloc :=
    isIsometry_basisMap (LeftInverse.injective (g := fun p : Y × Option Y => (p.1 - p.2.getD 0, p.2))
      fun p => by simp)
  have hCloc_u : IsUnitary Cloc := isUnitary_one.kronecker isUnitary_compression
  have hQloc_u : IsUnitary Qloc := (hCloc_u.mul hRloc_u).mul hCloc_u
  have hRloc_mv (f : Ket (Y × Option Y)) (p : Y × Option Y) :
      (Rloc *ᵥ f) p = f (p.1 - p.2.getD 0, p.2) := by
    let e : Equiv.Perm (Y × Option Y) :=
      ⟨fun p => (p.1 + p.2.getD 0, p.2), fun p => (p.1 - p.2.getD 0, p.2),
       fun p => by simp, fun p => by simp⟩
    exact congrFun (basisMap_equiv_mulVec e f) p
  -- `Qloc` fixes the trivial response mode `uniformKet Y ⊗ g` identically!
  have hQloc_triv (g : Ket (Option Y)) :
      Qloc *ᵥ tensor (uniformKet Y) g = tensor (uniformKet Y) g := by
    have h1 : Cloc *ᵥ tensor (uniformKet Y) g = tensor (uniformKet Y) (compression Y *ᵥ g) := by
      rw [kronecker_mulVec_tensor, one_mulVec]
    have h2 : Rloc *ᵥ tensor (uniformKet Y) (compression Y *ᵥ g) =
        tensor (uniformKet Y) (compression Y *ᵥ g) := by
      ext ⟨y, c⟩; simp [hRloc_mv, tensor_apply, uniformKet]
    dsimp only [Qloc]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h2]
    rw [kronecker_mulVec_tensor, one_mulVec, mulVec_mulVec, compression_mul_self, one_mulVec]
  -- `Qloc` preserves orthogonality to `uniformKet Y` on EVERY fixed cell `c : Option Y`!
  have hQloc_orth (f : Ket (Y × Option Y))
      (hf : ∀ c : Option Y, braket (uniformKet Y) (fun y => f (y, c)) = 0) :
      ∀ c : Option Y, braket (uniformKet Y) (fun y => (Qloc *ᵥ f) (y, c)) = 0 := by
    have hC (g : Ket (Y × Option Y)) (hg : ∀ c, braket (uniformKet Y) (fun y => g (y, c)) = 0) :
        ∀ c, braket (uniformKet Y) (fun y => (Cloc *ᵥ g) (y, c)) = 0 := by
      intro c
      have heq : (fun y => (Cloc *ᵥ g) (y, c)) =
          ∑ c' : Option Y, compression Y c c' • fun y => g (y, c') := by
        ext y
        dsimp only [Cloc]
        rw [one_kronecker_mulVec]
        simp [mulVec, dotProduct, Finset.sum_apply]
      rw [heq, braket_sum_right]
      exact Finset.sum_eq_zero fun c' _ => by rw [braket_smul_right, hg c', mul_zero]
    have hR (g : Ket (Y × Option Y)) (hg : ∀ c, braket (uniformKet Y) (fun y => g (y, c)) = 0) :
        ∀ c, braket (uniformKet Y) (fun y => (Rloc *ᵥ g) (y, c)) = 0 := by
      intro c
      let e : Y ≃ Y := Equiv.subRight (c.getD 0)
      have heq : braket (uniformKet Y) (fun y => (Rloc *ᵥ g) (y, c)) =
          braket (uniformKet Y) (fun y => g (y, c)) := by
        simp only [braket_def, hRloc_mv, uniformKet]
        exact e.sum_comp fun y => star (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * g (y, c)
      rw [heq, hg c]
    dsimp only [Qloc]
    simp only [← mulVec_mulVec]
    exact hC _ (hR _ (hC _ hf))
  -- Fiberwise action of `queryOp`:
  have hfiber (x : Dom qE L) (w : Work) (D : DB qE L Y) (y : Y) (c : Option Y) :
      (queryOp qE L Y Work *ᵥ Ψ) (((x, y), w), Function.update D x c) =
      (Qloc *ᵥ fun p : Y × Option Y => Ψ (((x, p.1), w), Function.update D x p.2)) (y, c) := by
    rw [queryOp_apply, compressedQuery]
    dsimp only [Qloc, Cloc]
    simp only [← mulVec_mulVec, compressQueried, controlled_mulVec, readDatabase_mulVec_local,
      hRloc_mv, one_kronecker_mulVec, onCell_mulVec_update]
    congr 1; ext c1
    simp only [Function.update_self]
  -- Now prove the fiberwise inequality for every `(x, w, D)`!
  have hfiber_le (x : Dom qE L) (w : Work) (D : DB qE L Y) :
      ∑ y : Y, ∑ c : Option Y,
        (unrevWeight U (Function.update D x c) : ℝ) *
          ‖(queryOp qE L Y Work *ᵥ Ψ) (((x, y), w), Function.update D x c)‖ ^ 2 ≤
      (∑ y : Y, ∑ c : Option Y,
        (unrevWeight U (Function.update D x c) : ℝ) *
          ‖Ψ (((x, y), w), Function.update D x c)‖ ^ 2) +
      (if x.1 ∈ U then
        ∑ c : Option Y,
          normSq ((1 - ketbra (uniformKet Y) (uniformKet Y)) *ᵥ
            fun y : Y => Ψ (((x, y), w), Function.update D x c))
       else 0) := by
    let f : Ket (Y × Option Y) := fun p => Ψ (((x, p.1), w), Function.update D x p.2)
    have hrewL : ∑ y : Y, ∑ c : Option Y,
        (unrevWeight U (Function.update D x c) : ℝ) *
          ‖(queryOp qE L Y Work *ᵥ Ψ) (((x, y), w), Function.update D x c)‖ ^ 2 =
        ∑ p : Y × Option Y, (unrevWeight U (Function.update D x p.2) : ℝ) * ‖(Qloc *ᵥ f) p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => by rw [hfiber]
    have hrewR : ∑ y : Y, ∑ c : Option Y,
        (unrevWeight U (Function.update D x c) : ℝ) * ‖Ψ (((x, y), w), Function.update D x c)‖ ^ 2 =
        ∑ p : Y × Option Y, (unrevWeight U (Function.update D x p.2) : ℝ) * ‖f p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
    rw [hrewL, hrewR]
    by_cases hxU : x.1 ∈ U
    · rw [ite_eq_left hxU]
      set base : ℝ := (unrevWeight U (Function.update D x none) : ℝ)
      have hw_split (p : Y × Option Y) :
          (unrevWeight U (Function.update D x p.2) : ℝ) = base + if p.2.isSome then 1 else 0 := by
        have h := unrevWeight_update_of_mem hxU D p.2
        have hR : (unrevWeight U (Function.update D x p.2) : ℝ) =
            (unrevWeight U (Function.update D x none) : ℝ) + ((if p.2.isSome then 1 else 0 : ℕ) : ℝ) := by
          exact_mod_cast h
        simpa [base] using hR
      simp_rw [hw_split, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hbase_eq : base * ∑ p : Y × Option Y, ‖(Qloc *ᵥ f) p‖ ^ 2 =
          base * ∑ p : Y × Option Y, ‖f p‖ ^ 2 := by
        change base * normSq (Qloc *ᵥ f) = base * normSq f
        rw [hQloc_u.normSq_mulVec]
      rw [hbase_eq, add_assoc]
      refine add_le_add le_rfl ?_
      -- Split `f = f0 + f⊥` along `uniformKet Y`!
      let g0 : Ket (Option Y) := fun c => braket (uniformKet Y) (fun y => f (y, c))
      let f0 : Ket (Y × Option Y) := tensor (uniformKet Y) g0
      let fperp : Ket (Y × Option Y) := f - f0
      have hfperp_orth : ∀ c : Option Y, braket (uniformKet Y) (fun y => fperp (y, c)) = 0 := by
        intro c
        have heq : (fun y => fperp (y, c)) = (fun y => f (y, c)) - g0 c • uniformKet Y := by
          ext y; simp [fperp, f0, tensor_apply, mul_comm]
        rw [heq, braket_sub_right, braket_smul_right, isState_uniformKet.braket_self, mul_one, sub_self]
      have hf_eq : f = f0 + fperp := by simp [fperp]
      have hQf_eq : Qloc *ᵥ f = f0 + Qloc *ᵥ fperp := by
        rw [hf_eq, mulVec_add, hQloc_triv]
      have hpyth_c (h : Ket (Y × Option Y)) (hh : ∀ c, braket (uniformKet Y) (fun y => h (y, c)) = 0)
          (c : Option Y) :
          ∑ y : Y, ‖(f0 + h) (y, c)‖ ^ 2 =
            (∑ y : Y, ‖f0 (y, c)‖ ^ 2) + (∑ y : Y, ‖h (y, c)‖ ^ 2) := by
        have hinner := normSq_add (fun y => f0 (y, c)) (fun y => h (y, c))
        have horth0 : braket (fun y => f0 (y, c)) (fun y => h (y, c)) = 0 := by
          have heq : (fun y => f0 (y, c)) = g0 c • uniformKet Y := by
            ext y; simp [f0, tensor_apply, mul_comm]
          rw [heq, braket_smul_left, hh c, mul_zero]
        simpa [normSq, horth0] using hinner
      have hQf_isSome :
          ∑ p : Y × Option Y, (if p.2.isSome then (1 : ℝ) else 0) * ‖(Qloc *ᵥ f) p‖ ^ 2 ≤
            (∑ p : Y × Option Y, (if p.2.isSome then (1 : ℝ) else 0) * ‖f0 p‖ ^ 2) + normSq fperp := by
        conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        conv_rhs => arg 1; rw [Fintype.sum_prod_type, Finset.sum_comm]
        have h1 : ∑ c : Option Y, ∑ y : Y, (if c.isSome then (1 : ℝ) else 0) * ‖(Qloc *ᵥ f) (y, c)‖ ^ 2 =
            (∑ c : Option Y, ∑ y : Y, (if c.isSome then (1 : ℝ) else 0) * ‖f0 (y, c)‖ ^ 2) +
            (∑ c : Option Y, ∑ y : Y, (if c.isSome then (1 : ℝ) else 0) * ‖(Qloc *ᵥ fperp) (y, c)‖ ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hQf_eq]
          congr 1
          exact hpyth_c (Qloc *ᵥ fperp) (hQloc_orth fperp hfperp_orth) c
        rw [h1]
        refine add_le_add le_rfl ?_
        calc
          ∑ c : Option Y, ∑ y : Y, (if c.isSome then (1 : ℝ) else 0) * ‖(Qloc *ᵥ fperp) (y, c)‖ ^ 2
            ≤ ∑ c : Option Y, ∑ y : Y, ‖(Qloc *ᵥ fperp) (y, c)‖ ^ 2 := by
              refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun y _ => ?_
              split_ifs <;> simp
          _ = normSq (Qloc *ᵥ fperp) := by rw [normSq, Fintype.sum_prod_type, Finset.sum_comm]
          _ = normSq fperp := hQloc_u.normSq_mulVec fperp
      have hf0_le :
          ∑ p : Y × Option Y, (if p.2.isSome then (1 : ℝ) else 0) * ‖f0 p‖ ^ 2 ≤
            ∑ p : Y × Option Y, (if p.2.isSome then (1 : ℝ) else 0) * ‖f p‖ ^ 2 := by
        conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_le_sum fun c _ => ?_
        dsimp only
        by_cases hc : c.isSome
        · simp only [hc, ite_true, one_mul, hf_eq, hpyth_c fperp hfperp_orth c]
          linarith [Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => sq_nonneg ‖fperp (y, c)‖]
        · simp [hc]
      have hfperp_eq : normSq fperp =
          ∑ c : Option Y, normSq ((1 - ketbra (uniformKet Y) (uniformKet Y)) *ᵥ
            fun y : Y => Ψ (((x, y), w), Function.update D x c)) := by
        rw [normSq, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp [fperp, f0, g0, f, tensor_apply, sub_mulVec, one_mulVec, ketbra_mulVec, mul_comm]
      linarith
    · -- Post-reveal query (`x.1 ∉ U`): unrevWeight does NOT depend on cell `x`, so growth is EXACTLY `0`!
      rw [ite_eq_right hxU, add_zero]
      simp_rw [unrevWeight_update_of_not_mem hxU]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      change (unrevWeight U D : ℝ) * normSq (Qloc *ᵥ f) ≤ (unrevWeight U D : ℝ) * normSq f
      rw [hQloc_u.normSq_mulVec]
  -- Sum the fiberwise inequality over `(x, w, D)` and cancel `Fintype.card (Option Y)`!
  refine le_of_mul_le_mul_left ?_ hcardpos
  have hsum_wt (Φ : Ket (Adv qE L Y Work × DB qE L Y)) :
      (Fintype.card (Option Y) : ℝ) * expectedUnrevWeight U Φ =
      ∑ x : Dom qE L, ∑ w : Work, ∑ D : DB qE L Y, ∑ y : Y, ∑ c : Option Y,
        (unrevWeight U (Function.update D x c) : ℝ) * ‖Φ (((x, y), w), Function.update D x c)‖ ^ 2 := by
    have h1 : expectedUnrevWeight U Φ =
        ∑ x : Dom qE L, ∑ w : Work, ∑ D : DB qE L Y, ∑ y : Y,
          (unrevWeight U D : ℝ) * ‖Φ (((x, y), w), D)‖ ^ 2 :=
      sum_adv_db_reorder (fun p => (unrevWeight U p.2 : ℝ) * ‖Φ p‖ ^ 2)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← sum_db_eq_div_card_update x (fun D => ∑ y : Y, (unrevWeight U D : ℝ) * ‖Φ (((x, y), w), D)‖ ^ 2)]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_comm
  have hsum_qw :
      (Fintype.card (Option Y) : ℝ) * unrevQueryWeight U Ψ =
      ∑ x : Dom qE L, ∑ w : Work, ∑ D : DB qE L Y,
        if x.1 ∈ U then
          ∑ c : Option Y, normSq ((1 - ketbra (uniformKet Y) (uniformKet Y)) *ᵥ
            fun y : Y => Ψ (((x, y), w), Function.update D x c))
        else 0 := by
    unfold unrevQueryWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxU : x.1 ∈ U
    · rw [ite_eq_left hxU, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [ite_eq_left hxU]
      exact (sum_db_eq_div_card_update x (fun D =>
        normSq ((1 - ketbra (uniformKet Y) (uniformKet Y)) *ᵥ fun y : Y => Ψ (((x, y), w), D)))).symm
    · simp [hxU]
  rw [mul_add, hsum_wt, hsum_wt, hsum_qw, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun D _ => hfiber_le x w D

omit [DecidableEq Work] in
/-- Revealing sub-oracle `i` preserves `expectedUnrevWeight (U.erase i)` identically in Real World. -/
theorem sum_expectedUnrevWeight_realRevealCell {U : Finset (Fin qE)} {i : Fin qE} (v : Fin L)
    {Ψ : Ket (Adv qE L Y Work × DB qE L Y)} (hΨ : ValidCompressed Ψ) :
    ∑ z : Y, expectedUnrevWeight (U.erase i) (realRevealCell (i, v) z Ψ) =
      expectedUnrevWeight (U.erase i) Ψ := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hnot : i ∉ U.erase i := Finset.notMem_erase i U
  refine mul_left_cancel₀ hcardpos.ne' ?_
  have hL : (Fintype.card (Option Y) : ℝ) *
      ∑ z : Y, expectedUnrevWeight (U.erase i) (realRevealCell (i, v) z Ψ) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, (unrevWeight (U.erase i) D : ℝ) *
        ∑ z : Y, ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D (i, v) c)) (some z)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hperZ (z : Y) :
        (Fintype.card (Option Y) : ℝ) * expectedUnrevWeight (U.erase i) (realRevealCell (i, v) z Ψ) =
        ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, (unrevWeight (U.erase i) D : ℝ) *
          ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D (i, v) c)) (some z)‖ ^ 2 := by
      unfold expectedUnrevWeight
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sum_db_eq_div_card_update (i, v)
        (fun D => (unrevWeight (U.erase i) D : ℝ) * ‖realRevealCell (i, v) z Ψ (a, D)‖ ^ 2)]
      refine Finset.sum_congr rfl fun D _ => ?_
      simp_rw [unrevWeight_update_of_not_mem (x := (i, v)) hnot]
      rw [← Finset.mul_sum]
      congr 1
      have hinner : ∑ c : Option Y, ‖realRevealCell (i, v) z Ψ (a, Function.update D (i, v) c)‖ ^ 2 =
          ‖(compression Y *ᵥ fun c => Ψ (a, Function.update D (i, v) c)) (some z)‖ ^ 2 *
            normSq (compressedVal z) := by
        simp only [realRevealCell, Function.update_idem, Function.update_self, onCell_mulVec_update,
          norm_mul, mul_pow, normSq, ← Finset.mul_sum]
      rw [hinner, normSq_compressedVal, mul_one]
    simp_rw [hperZ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => by rw [← Finset.mul_sum]
  have hR : (Fintype.card (Option Y) : ℝ) * expectedUnrevWeight (U.erase i) Ψ =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, (unrevWeight (U.erase i) D : ℝ) *
        normSq (fun c => Ψ (a, Function.update D (i, v) c)) := by
    unfold expectedUnrevWeight
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_db_eq_div_card_update (i, v) (fun D => (unrevWeight (U.erase i) D : ℝ) * ‖Ψ (a, D)‖ ^ 2)]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp_rw [unrevWeight_update_of_not_mem (x := (i, v)) hnot]
    rw [← Finset.mul_sum]; rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun D _ => ?_
  congr 1
  let ψ : Ket (Option Y) := fun c => Ψ (a, Function.update D (i, v) c)
  have hnone : (compression Y *ᵥ ψ) none = 0 := by
    rw [← braket_ket_left none (compression Y *ᵥ ψ), braket_mulVec_right, conjTranspose_compression,
      compression_mulVec_none]
    exact hΨ a (i, v) D
  have hunit : normSq (compression Y *ᵥ ψ) = normSq ψ := isUnitary_compression.normSq_mulVec ψ
  rw [← hunit, normSq, Fintype.sum_option, hnone, norm_zero, zero_pow two_ne_zero, zero_add]

omit [DecidableEq Work] in
/-- Revealing sub-oracle `i` can only DECREASE `expectedUnrevWeight (U.erase i)` in `.proj` World! -/
theorem sum_expectedUnrevWeight_projRevealCell_le {U : Finset (Fin qE)} {i : Fin qE} (v : Fin L)
    (Φ : Ket (Adv qE L Y Work × DB qE L Y)) :
    ∑ z : Y, expectedUnrevWeight (U.erase i) (projRevealCell (i, v) z Φ) ≤
      expectedUnrevWeight (U.erase i) Φ := by
  have hcardpos : (0 : ℝ) < (Fintype.card (Option Y) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hnot : i ∉ U.erase i := Finset.notMem_erase i U
  refine le_of_mul_le_mul_left ?_ hcardpos
  have hL : (Fintype.card (Option Y) : ℝ) *
      ∑ z : Y, expectedUnrevWeight (U.erase i) (projRevealCell (i, v) z Φ) =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, (unrevWeight (U.erase i) D : ℝ) *
        ‖Φ (a, Function.update D (i, v) none)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hperZ (z : Y) :
        (Fintype.card (Option Y) : ℝ) * expectedUnrevWeight (U.erase i) (projRevealCell (i, v) z Φ) =
        ‖uniformKet Y z‖ ^ 2 * ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y,
          (unrevWeight (U.erase i) D : ℝ) * ‖Φ (a, Function.update D (i, v) none)‖ ^ 2 := by
      unfold expectedUnrevWeight
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sum_db_eq_div_card_update (i, v)
        (fun D => (unrevWeight (U.erase i) D : ℝ) * ‖projRevealCell (i, v) z Φ (a, D)‖ ^ 2),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      simp_rw [unrevWeight_update_of_not_mem (x := (i, v)) hnot]
      rw [← Finset.mul_sum]
      have hinner : ∑ c : Option Y, ‖projRevealCell (i, v) z Φ (a, Function.update D (i, v) c)‖ ^ 2 =
          (‖uniformKet Y z‖ ^ 2 * ‖Φ (a, Function.update D (i, v) none)‖ ^ 2) * normSq (compressedVal z) := by
        simp only [projRevealCell, Function.update_idem, Function.update_self, norm_mul, mul_pow,
          normSq, ← Finset.mul_sum]
      rw [hinner, normSq_compressedVal, mul_one]; ring
    simp_rw [hperZ]
    rw [← Finset.sum_mul]
    change normSq (uniformKet Y) * _ = _
    rw [isState_uniformKet.normSq_eq, one_mul]
  have hR : (Fintype.card (Option Y) : ℝ) * expectedUnrevWeight (U.erase i) Φ =
      ∑ a : Adv qE L Y Work, ∑ D : DB qE L Y, (unrevWeight (U.erase i) D : ℝ) *
        normSq (fun c => Φ (a, Function.update D (i, v) c)) := by
    unfold expectedUnrevWeight
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_db_eq_div_card_update (i, v) (fun D => (unrevWeight (U.erase i) D : ℝ) * ‖Φ (a, D)‖ ^ 2)]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp_rw [unrevWeight_update_of_not_mem (x := (i, v)) hnot]
    rw [← Finset.mul_sum]; rfl
  rw [hL, hR]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun D _ =>
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [normSq, Fintype.sum_option]
  linarith [Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) =>
    sq_nonneg ‖Φ (a, Function.update D (i, v) (some z))‖]

end CompressedCombPrimitives

/-! ## 4. Full Interleaved Adaptive Quantum Comb (`CombStep`) & End-to-End Sharp Bound -/

section InterleavedComb

/-- An arbitrary interleaved adaptive quantum comb interacting with `qE` domain-separated
sub-oracles `Fin qE × Fin L → Y`:
- `done`: terminate,
- `unitary W hW next`: arbitrary complex unitary `W` on `Adv` (may depend on all prior outcomes),
- `query next`: compressed-oracle query (superposition over ALL unrevealed & revealed sub-oracles!),
- `measure Outcome label next`: intermediate projective measurement with adaptive continuation,
- `reveal i next`: adaptive reveal of sub-oracle `i`, sampling uniform `v* : Fin L`, receiving `z* : Y`,
  and branching adaptively on `(v*, z*)`! -/
inductive CombStep (qE L : ℕ) (Y Work : Type)
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work] : Type
  | done
  | unitary (W : Op (Adv qE L Y Work)) (hW : IsUnitary W) (next : CombStep qE L Y Work)
  | query (next : CombStep qE L Y Work)
  | measure (k : ℕ) (label : Adv qE L Y Work → Fin k) (next : Fin k → CombStep qE L Y Work)
  | reveal (i : Fin qE) (next : Fin L → Y → CombStep qE L Y Work)

variable {qE L : ℕ} {Y Work : Type}
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work]

namespace CombStep

/-- Classical transcript (leaf) type of an interleaved adaptive comb. -/
def Leaf : CombStep qE L Y Work → Type
  | .done => Unit
  | .unitary _ _ next => next.Leaf
  | .query next => next.Leaf
  | .measure k _ next => Σ o : Fin k, (next o).Leaf
  | .reveal _ next => Σ p : Fin L × Y, (next p.1 p.2).Leaf

instance instFintypeLeaf : (c : CombStep qE L Y Work) → Fintype c.Leaf
  | .done => inferInstanceAs (Fintype Unit)
  | .unitary _ _ next => instFintypeLeaf next
  | .query next => instFintypeLeaf next
  | .measure k _ next =>
      letI : ∀ o : Fin k, Fintype (next o).Leaf := fun o => instFintypeLeaf (next o)
      inferInstanceAs (Fintype (Σ o : Fin k, (next o).Leaf))
  | .reveal _ next =>
      letI : ∀ p : Fin L × Y, Fintype (next p.1 p.2).Leaf := fun p => instFintypeLeaf (next p.1 p.2)
      inferInstanceAs (Fintype (Σ p : Fin L × Y, (next p.1 p.2).Leaf))

instance instDecidableEqLeaf : (c : CombStep qE L Y Work) → DecidableEq c.Leaf
  | .done => inferInstanceAs (DecidableEq Unit)
  | .unitary _ _ next => instDecidableEqLeaf next
  | .query next => instDecidableEqLeaf next
  | .measure k _ next =>
      letI : ∀ o : Fin k, DecidableEq (next o).Leaf := fun o => instDecidableEqLeaf (next o)
      inferInstanceAs (DecidableEq (Σ o : Fin k, (next o).Leaf))
  | .reveal _ next =>
      letI : ∀ p : Fin L × Y, DecidableEq (next p.1 p.2).Leaf := fun p => instDecidableEqLeaf (next p.1 p.2)
      inferInstanceAs (DecidableEq (Σ p : Fin L × Y, (next p.1 p.2).Leaf))

/-- Distinctness invariant: along every adaptive branch, each sub-oracle `i : Fin qE` is revealed at most once. -/
def ValidReveals (U : Finset (Fin qE)) : CombStep qE L Y Work → Prop
  | .done => True
  | .unitary _ _ next => next.ValidReveals U
  | .query next => next.ValidReveals U
  | .measure _ _ next => ∀ o, (next o).ValidReveals U
  | .reveal i next => i ∈ U ∧ ∀ v z, (next v z).ValidReveals (U.erase i)

/-- Worst-case number of queries executed while at least one sub-oracle remains unrevealed.
Arbitrarily many post-reveal queries (`U = ∅`, `q_rev = ∞`) contribute **EXACTLY `0`**! -/
def maxUnrevQueries (U : Finset (Fin qE)) : CombStep qE L Y Work → ℕ
  | .done => 0
  | .unitary _ _ next => next.maxUnrevQueries U
  | .query next => (if U.Nonempty then 1 else 0) + next.maxUnrevQueries U
  | .measure _ _ next => Finset.univ.sup fun o => (next o).maxUnrevQueries U
  | .reveal i next => Finset.univ.sup fun p : Fin L × Y => (next p.1 p.2).maxUnrevQueries (U.erase i)

/-- Real-World final joint ket over `c.Leaf × (Adv × DB)`. -/
def runReal : (c : CombStep qE L Y Work) →
    Ket (Adv qE L Y Work × DB qE L Y) → Ket (c.Leaf × (Adv qE L Y Work × DB qE L Y))
  | .done, Ψ => fun q => Ψ q.2
  | .unitary W _ next, Ψ => next.runReal (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)
  | .query next, Ψ => next.runReal (queryOp qE L Y Work *ᵥ Ψ)
  | .measure _ label next, Ψ => fun ⟨⟨o, τ⟩, p⟩ =>
      (next o).runReal (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) (τ, p)
  | .reveal i next, Ψ => fun ⟨⟨⟨v, z⟩, τ⟩, p⟩ =>
      (next v z).runReal ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, v) z Ψ) (τ, p)

/-- Projection-World (`.proj`) final sub-normalized joint ket over `c.Leaf × (Adv × DB)`. -/
def runProj : (c : CombStep qE L Y Work) →
    Ket (Adv qE L Y Work × DB qE L Y) → Ket (c.Leaf × (Adv qE L Y Work × DB qE L Y))
  | .done, Φ => fun q => Φ q.2
  | .unitary W _ next, Φ => next.runProj (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
  | .query next, Φ => next.runProj (queryOp qE L Y Work *ᵥ Φ)
  | .measure _ label next, Φ => fun ⟨⟨o, τ⟩, p⟩ =>
      (next o).runProj (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ) (τ, p)
  | .reveal i next, Φ => fun ⟨⟨⟨v, z⟩, τ⟩, p⟩ =>
      (next v z).runProj ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, v) z Φ) (τ, p)

/-- Full Ideal-World (`Sim_CO_reprog`) final joint ket over `(c.Leaf × (Adv × DB)) × Trash`. -/
def runIdeal : (c : CombStep qE L Y Work) →
    Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y) →
    Ket ((c.Leaf × (Adv qE L Y Work × DB qE L Y)) × Trash qE Y)
  | .done, Ξ => fun q => Ξ (q.1.2, q.2)
  | .unitary W _ next, Ξ =>
      next.runIdeal ((W ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ)
  | .query next, Ξ =>
      next.runIdeal (queryOp qE L Y Work ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ)
  | .measure _ label next, Ξ => fun ⟨⟨⟨o, τ⟩, p⟩, e⟩ =>
      (next o).runIdeal
        ((proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ)
        ((τ, p), e)
  | .reveal i next, Ξ => fun ⟨⟨⟨⟨v, z⟩, τ⟩, p⟩, e⟩ =>
      (next v z).runIdeal ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • idealRevealCell i v z Ξ) ((τ, p), e)

/-- Accumulated Real-World reveal offset `off_real = (1 / L) ∑_r 𝔼_real[N_{I_r}]`. -/
def offReal : (c : CombStep qE L Y Work) → Ket (Adv qE L Y Work × DB qE L Y) → ℝ
  | .done, _ => 0
  | .unitary W _ next, Ψ => next.offReal (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)
  | .query next, Ψ => next.offReal (queryOp qE L Y Work *ᵥ Ψ)
  | .measure _ label next, Ψ =>
      ∑ o, (next o).offReal (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)
  | .reveal i next, Ψ =>
      expectedSubWeight i Ψ / (L : ℝ) +
        ∑ p : Fin L × Y, (next p.1 p.2).offReal
          ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)

/-- Accumulated Projection-World reveal offset `off_proj = (1 / L) ∑_r 𝔼_proj[N_{I_r}]`. -/
def offProj : (c : CombStep qE L Y Work) → Ket (Adv qE L Y Work × DB qE L Y) → ℝ
  | .done, _ => 0
  | .unitary W _ next, Φ => next.offProj (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
  | .query next, Φ => next.offProj (queryOp qE L Y Work *ᵥ Φ)
  | .measure _ label next, Φ =>
      ∑ o, (next o).offProj (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
  | .reveal i next, Φ =>
      expectedSubWeight i Φ / (L : ℝ) +
        ∑ p : Fin L × Y, (next p.1 p.2).offProj
          ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)

/-- Accumulated unrevealed query weight `q_unrev^real` in the Real World (ZERO for post-reveal queries!). -/
def qUnrevReal (U : Finset (Fin qE)) : (c : CombStep qE L Y Work) → Ket (Adv qE L Y Work × DB qE L Y) → ℝ
  | .done, _ => 0
  | .unitary W _ next, Ψ => next.qUnrevReal U (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)
  | .query next, Ψ => unrevQueryWeight U Ψ + next.qUnrevReal U (queryOp qE L Y Work *ᵥ Ψ)
  | .measure _ label next, Ψ =>
      ∑ o, (next o).qUnrevReal U (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)
  | .reveal i next, Ψ =>
      ∑ p : Fin L × Y, (next p.1 p.2).qUnrevReal (U.erase i)
        ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)

/-- Accumulated unrevealed query weight `q_unrev^proj` in the `.proj` World (ZERO for post-reveal queries!). -/
def qUnrevProj (U : Finset (Fin qE)) : (c : CombStep qE L Y Work) → Ket (Adv qE L Y Work × DB qE L Y) → ℝ
  | .done, _ => 0
  | .unitary W _ next, Φ => next.qUnrevProj U (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
  | .query next, Φ => unrevQueryWeight U Φ + next.qUnrevProj U (queryOp qE L Y Work *ᵥ Φ)
  | .measure _ label next, Φ =>
      ∑ o, (next o).qUnrevProj U (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
  | .reveal i next, Φ =>
      ∑ p : Fin L × Y, (next p.1 p.2).qUnrevProj (U.erase i)
        ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)

/-! ### 4a. Helper Lemmas for Scalar Scaling & Measurement Sums -/

private theorem normSq_inv_sqrt_smul [NeZero L] {ι : Type} [Fintype ι] (ψ : Ket ι) :
    normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • ψ) = normSq ψ / (L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  rw [normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hL.le,
    div_eq_inv_mul]

omit [DecidableEq Y] [AddCommGroup Y] [DecidableEq Work] in
private theorem expectedUnrevWeight_inv_sqrt_smul [NeZero L] (U : Finset (Fin qE))
    (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    expectedUnrevWeight U ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • Ψ) =
      expectedUnrevWeight U Ψ / (L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  simp only [expectedUnrevWeight, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hL.le]
  rw [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

omit [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work] in
private theorem validCompressed_smul (c : ℂ) {Ψ : Ket (Adv qE L Y Work × DB qE L Y)}
    (hΨ : ValidCompressed Ψ) : ValidCompressed (c • Ψ) := by
  intro a x D
  have h : (fun c' => (c • Ψ) (a, Function.update D x c')) = c • fun c' => Ψ (a, Function.update D x c') := rfl
  rw [h, braket_smul_right, hΨ a x D, mul_zero]

omit [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype Work] [DecidableEq Work] in
private theorem trashClean_smul {U : Finset (Fin qE)} (c : ℂ)
    {Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)} (h : TrashClean U Ξ) :
    TrashClean U (c • Ξ) := fun p e he => by simp [h p e he]

omit [AddCommGroup Y] in
private theorem sum_normSq_measure {k : ℕ}
    (label : Adv qE L Y Work → Fin k) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    ∑ o : Fin k, normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) = normSq Ψ := by
  unfold normSq
  conv_lhs =>
    arg 2; ext o
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp only [kronecker_one_mulVec, proj_mulVec]
  rw [Finset.sum_eq_single (label a)]
  · simp
  · intro o _ ho; simp [ho.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

omit [AddCommGroup Y] in
private theorem sum_expectedUnrevWeight_measure {k : ℕ}
    (U : Finset (Fin qE)) (label : Adv qE L Y Work → Fin k) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)) :
    ∑ o : Fin k, expectedUnrevWeight U (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) =
      expectedUnrevWeight U Ψ := by
  unfold expectedUnrevWeight
  conv_lhs =>
    arg 2; ext o
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  simp only [kronecker_one_mulVec, proj_mulVec]
  rw [Finset.sum_eq_single (label a)]
  · simp
  · intro o _ ho; simp [ho.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

omit [AddCommGroup Y] in
private theorem sum_normSq_measure_ideal {k : ℕ}
    (label : Adv qE L Y Work → Fin k) (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)) :
    ∑ o : Fin k, normSq ((proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) =
      normSq Ξ := by
  unfold normSq
  conv_lhs =>
    arg 2; ext o
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [kronecker_one_mulVec, proj_mulVec]
  rw [Finset.sum_eq_single (label a)]
  · simp
  · intro o _ ho; simp [ho.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-! ### 4b. Core Inductive Invariants Across Arbitrary Interleaved Adaptive Combs -/

private theorem normSq_unit_prod {γ : Type} [Fintype γ] (f : Ket γ) :
    normSq (fun q : Unit × γ => f q.2) = normSq f := by
  unfold normSq; rw [Fintype.sum_prod_type, Fintype.sum_unique]

private theorem normSq_unit_prod_ideal {γ τ : Type} [Fintype γ] [Fintype τ] (f : Ket (γ × τ)) :
    normSq (fun q : (Unit × γ) × τ => f (q.1.2, q.2)) = normSq f := by
  unfold normSq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_unique]
  dsimp only
  exact (Fintype.sum_prod_type (fun p : γ × τ => ‖f p‖ ^ 2)).symm

omit [AddCommGroup Y] in
private theorem normSq_kronecker_one_trash {A : Op (Adv qE L Y Work × DB qE L Y)} (hA : IsUnitary A)
    (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)) :
    normSq (A ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) = normSq Ξ := by
  rw [normSq_eq_sum_snd, normSq_eq_sum_snd Ξ]
  refine Finset.sum_congr rfl fun e _ => ?_
  have heq : (fun p => (A ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) (p, e)) = A *ᵥ fun p => Ξ (p, e) := by
    ext p; rw [kronecker_one_mulVec]
  rw [heq, hA.normSq_mulVec]

private theorem normSq_sigma_prod {α : Type} [Fintype α] {β : α → Type} [∀ a, Fintype (β a)]
    {γ : Type} [Fintype γ] (f : Ket ((Σ a : α, β a) × γ)) :
    normSq f = ∑ a : α, normSq (fun p : β a × γ => f (⟨a, p.1⟩, p.2)) := by
  unfold normSq
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

private theorem normSq_sigma_prod_ideal {α : Type} [Fintype α] {β : α → Type} [∀ a, Fintype (β a)]
    {γ τ : Type} [Fintype γ] [Fintype τ] (f : Ket (((Σ a : α, β a) × γ) × τ)) :
    normSq f = ∑ a : α, normSq (fun q : (β a × γ) × τ => f ((⟨a, q.1.1⟩, q.1.2), q.2)) := by
  unfold normSq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

omit [AddCommGroup Y] [DecidableEq Work] in
private theorem slice_kronecker_one (A : Op (Adv qE L Y Work × DB qE L Y))
    {Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)}
    {Φ : Ket (Adv qE L Y Work × DB qE L Y)}
    (hslice : ∀ p, Ξ (p, eEmpty qE Y) = Φ p) (p : Adv qE L Y Work × DB qE L Y) :
    (A ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) (p, eEmpty qE Y) = (A *ᵥ Φ) p := by
  rw [kronecker_one_mulVec]
  congr 1; exact funext hslice

/-- Exact Real-World norm conservation across arbitrary interleaved adaptive combs. -/
theorem runReal_normSq [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (Ψ : Ket (Adv qE L Y Work × DB qE L Y)), ValidCompressed Ψ →
      normSq (c.runReal Ψ) = normSq Ψ
  | .done, Ψ, _ => normSq_unit_prod Ψ
  | .unitary W hW next, Ψ, hΨ => by
    change normSq (next.runReal (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)) = normSq Ψ
    rw [runReal_normSq next _ (validCompressed_unitary W hΨ),
      (hW.kronecker isUnitary_one).normSq_mulVec]
  | .query next, Ψ, hΨ => by
    change normSq (next.runReal (queryOp qE L Y Work *ᵥ Ψ)) = normSq Ψ
    rw [runReal_normSq next _ (validCompressed_queryOp hΨ), isUnitary_queryOp.normSq_mulVec]
  | .measure k label next, Ψ, hΨ => by
    have hsplit : normSq ((CombStep.measure k label next).runReal Ψ) =
        ∑ o : Fin k, normSq ((next o).runReal (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)) :=
      normSq_sigma_prod (α := Fin k) (β := fun o => (next o).Leaf)
        ((CombStep.measure k label next).runReal Ψ)
    rw [hsplit]
    exact (Finset.sum_congr rfl fun o _ =>
      runReal_normSq (next o) _ (validCompressed_proj _ hΨ)).trans (sum_normSq_measure label Ψ)
  | .reveal i next, Ψ, hΨ => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hsplit : normSq ((CombStep.reveal i next).runReal Ψ) =
        ∑ p : Fin L × Y, normSq ((next p.1 p.2).runReal
          ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)) :=
      normSq_sigma_prod (α := Fin L × Y) (β := fun p => (next p.1 p.2).Leaf)
        ((CombStep.reveal i next).runReal Ψ)
    rw [hsplit]
    have hstep (p : Fin L × Y) :
        normSq ((next p.1 p.2).runReal ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)) =
        normSq (realRevealCell (i, p.1) p.2 Ψ) / (L : ℝ) := by
      rw [runReal_normSq (next p.1 p.2) _ (validCompressed_smul _ (validCompressed_realRevealCell _ _ hΨ)),
        normSq_inv_sqrt_smul]
    simp_rw [hstep]
    rw [Fintype.sum_prod_type]
    have hinner (v : Fin L) : ∑ z : Y, normSq (realRevealCell (i, v) z Ψ) / (L : ℝ) = normSq Ψ / (L : ℝ) := by
      rw [← Finset.sum_div, sum_normSq_realRevealCell (i, v) hΨ]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hL.ne'

/-- Exact Ideal-World (`Sim_CO_reprog`) norm conservation across arbitrary interleaved adaptive combs. -/
theorem runIdeal_normSq [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (U : Finset (Fin qE)) (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y)),
      c.ValidReveals U → TrashClean U Ξ → normSq (c.runIdeal Ξ) = normSq Ξ
  | .done, _, Ξ, _, _ => normSq_unit_prod_ideal Ξ
  | .unitary W hW next, U, Ξ, hval, hclean => by
    have hclean' : TrashClean U ((W ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) := by
      intro p e he
      rw [kronecker_one_mulVec]
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun p' _ => by rw [hclean p' e he, mul_zero]
    change normSq (next.runIdeal ((W ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ)) = normSq Ξ
    rw [runIdeal_normSq next U _ hval hclean', normSq_kronecker_one_trash (hW.kronecker isUnitary_one) Ξ]
  | .query next, U, Ξ, hval, hclean => by
    have hclean' : TrashClean U (queryOp qE L Y Work ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) := by
      intro p e he
      rw [kronecker_one_mulVec]
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun p' _ => by rw [hclean p' e he, mul_zero]
    change normSq (next.runIdeal (queryOp qE L Y Work ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ)) = normSq Ξ
    rw [runIdeal_normSq next U _ hval hclean', normSq_kronecker_one_trash isUnitary_queryOp Ξ]
  | .measure k label next, U, Ξ, hval, hclean => by
    have hclean' (o : Fin k) :
        TrashClean U ((proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ) := by
      intro p e he
      rw [kronecker_one_mulVec]
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun p' _ => by rw [hclean p' e he, mul_zero]
    have hsplit : normSq ((CombStep.measure k label next).runIdeal Ξ) =
        ∑ o : Fin k, normSq ((next o).runIdeal
          ((proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y))) ⊗ₖ (1 : Op (Trash qE Y)) *ᵥ Ξ)) :=
      normSq_sigma_prod_ideal (α := Fin k) (β := fun o => (next o).Leaf)
        ((CombStep.measure k label next).runIdeal Ξ)
    rw [hsplit]
    exact (Finset.sum_congr rfl fun o _ =>
      runIdeal_normSq (next o) U _ (hval o) (hclean' o)).trans (sum_normSq_measure_ideal label Ξ)
  | .reveal i next, U, Ξ, hval, hclean => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hsplit : normSq ((CombStep.reveal i next).runIdeal Ξ) =
        ∑ p : Fin L × Y, normSq ((next p.1 p.2).runIdeal
          ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • idealRevealCell i p.1 p.2 Ξ)) :=
      normSq_sigma_prod_ideal (α := Fin L × Y) (β := fun p => (next p.1 p.2).Leaf)
        ((CombStep.reveal i next).runIdeal Ξ)
    rw [hsplit]
    have hstep (p : Fin L × Y) :
        normSq ((next p.1 p.2).runIdeal ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • idealRevealCell i p.1 p.2 Ξ)) =
        normSq (idealRevealCell i p.1 p.2 Ξ) / (L : ℝ) := by
      rw [runIdeal_normSq (next p.1 p.2) (U.erase i) _ (hval.2 p.1 p.2)
          (trashClean_smul _ (trashClean_idealRevealCell p.1 p.2 hclean)),
        normSq_inv_sqrt_smul]
    simp_rw [hstep]
    rw [Fintype.sum_prod_type]
    have hinner (v : Fin L) : ∑ z : Y, normSq (idealRevealCell i v z Ξ) / (L : ℝ) = normSq Ξ / (L : ℝ) := by
      rw [← Finset.sum_div, sum_normSq_idealRevealCell hval.1 v hclean]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hL.ne'

/-- **Exact `.proj` Slice Identity:**
At EVERY leaf `τ` and EVERY `(a, D)`, the `e = eEmpty` slice of `runIdeal` equals `runProj` identically! -/
theorem runIdeal_emptyTrash_eq_runProj : (c : CombStep qE L Y Work) →
    ∀ (Ξ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y))
      (Φ : Ket (Adv qE L Y Work × DB qE L Y)),
      (∀ p, Ξ (p, eEmpty qE Y) = Φ p) →
      ∀ τ p, c.runIdeal Ξ ((τ, p), eEmpty qE Y) = c.runProj Φ (τ, p)
  | .done, _, _, hslice, _, p => hslice p
  | .unitary W _ next, Ξ, Φ, hslice, τ, p =>
    runIdeal_emptyTrash_eq_runProj next _ _ (slice_kronecker_one (W ⊗ₖ (1 : Op (DB qE L Y))) hslice) τ p
  | .query next, Ξ, Φ, hslice, τ, p =>
    runIdeal_emptyTrash_eq_runProj next _ _ (slice_kronecker_one (queryOp qE L Y Work) hslice) τ p
  | .measure _ label next, Ξ, Φ, hslice, ⟨o, τ⟩, p =>
    runIdeal_emptyTrash_eq_runProj (next o) _ _
      (slice_kronecker_one (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y))) hslice) τ p
  | .reveal i next, Ξ, Φ, hslice, ⟨⟨v, z⟩, τ⟩, p =>
    runIdeal_emptyTrash_eq_runProj (next v z) _ _ (fun p' => by
      simp only [Pi.smul_apply, smul_eq_mul, idealRevealCell_emptyTrash]
      congr 1
      have hfun : (fun q => Ξ (q, eEmpty qE Y)) = Φ := funext hslice
      rw [hfun]) τ p

/-- **Inductive Pythagorean Reveal Accumulation:**
`‖runReal Ψ - runProj Φ‖² ≤ ‖Ψ - Φ‖² + offReal Ψ` (with ZERO unitary or post-reveal growth!). -/
theorem runReal_sub_runProj_normSq_le [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (Ψ Φ : Ket (Adv qE L Y Work × DB qE L Y)), ValidCompressed Ψ →
      normSq (c.runReal Ψ - c.runProj Φ) ≤ normSq (Ψ - Φ) + c.offReal Ψ
  | .done, Ψ, Φ, _ => by
    change normSq (fun q : Unit × _ => (Ψ - Φ) q.2) ≤ normSq (Ψ - Φ) + 0
    rw [normSq_unit_prod, add_zero]
  | .unitary W hW next, Ψ, Φ, hΨ => by
    change normSq (next.runReal (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) -
        next.runProj (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) ≤
      normSq (Ψ - Φ) + next.offReal (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)
    have hih := runReal_sub_runProj_normSq_le next
      (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
      (validCompressed_unitary W hΨ)
    rw [← mulVec_sub, (hW.kronecker isUnitary_one).normSq_mulVec] at hih
    exact hih
  | .query next, Ψ, Φ, hΨ => by
    change normSq (next.runReal (queryOp qE L Y Work *ᵥ Ψ) - next.runProj (queryOp qE L Y Work *ᵥ Φ)) ≤
      normSq (Ψ - Φ) + next.offReal (queryOp qE L Y Work *ᵥ Ψ)
    have hih := runReal_sub_runProj_normSq_le next
      (queryOp qE L Y Work *ᵥ Ψ) (queryOp qE L Y Work *ᵥ Φ) (validCompressed_queryOp hΨ)
    rw [← mulVec_sub, isUnitary_queryOp.normSq_mulVec] at hih
    exact hih
  | .measure k label next, Ψ, Φ, hΨ => by
    have hsplit : normSq ((CombStep.measure k label next).runReal Ψ -
        (CombStep.measure k label next).runProj Φ) =
        ∑ o : Fin k, normSq ((next o).runReal (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) -
          (next o).runProj (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) :=
      normSq_sigma_prod (α := Fin k) (β := fun o => (next o).Leaf)
        ((CombStep.measure k label next).runReal Ψ - (CombStep.measure k label next).runProj Φ)
    rw [hsplit, offReal]
    calc
      ∑ o : Fin k, normSq ((next o).runReal _ - (next o).runProj _)
        ≤ ∑ o : Fin k, (normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ (Ψ - Φ)) +
            (next o).offReal (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)) := by
          refine Finset.sum_le_sum fun o _ => ?_
          rw [mulVec_sub]
          exact runReal_sub_runProj_normSq_le (next o) _ _ (validCompressed_proj _ hΨ)
      _ = (∑ o : Fin k, normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ (Ψ - Φ))) +
            ∑ o : Fin k, (next o).offReal _ := Finset.sum_add_distrib
      _ = normSq (Ψ - Φ) + ∑ o : Fin k, (next o).offReal _ := by rw [sum_normSq_measure label (Ψ - Φ)]
  | .reveal i next, Ψ, Φ, hΨ => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hsplit : normSq ((CombStep.reveal i next).runReal Ψ -
        (CombStep.reveal i next).runProj Φ) =
        ∑ p : Fin L × Y, normSq ((next p.1 p.2).runReal
            ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ) -
          (next p.1 p.2).runProj
            ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)) :=
      normSq_sigma_prod (α := Fin L × Y) (β := fun p => (next p.1 p.2).Leaf)
        ((CombStep.reveal i next).runReal Ψ - (CombStep.reveal i next).runProj Φ)
    rw [hsplit, offReal]
    have hstep (p : Fin L × Y) := runReal_sub_runProj_normSq_le (next p.1 p.2)
      ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)
      ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)
      (validCompressed_smul _ (validCompressed_realRevealCell _ _ hΨ))
    have hsum1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hstep p
    rw [Finset.sum_add_distrib] at hsum1
    have hpyth : ∑ p : Fin L × Y,
        normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ -
                (((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ) ≤
        normSq (Ψ - Φ) + expectedSubWeight i Ψ / (L : ℝ) := by
      have hsc (p : Fin L × Y) :
          normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ -
                  (((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ) =
          normSq (realRevealCell (i, p.1) p.2 Ψ - projRevealCell (i, p.1) p.2 Φ) / (L : ℝ) := by
        rw [← smul_sub, normSq_inv_sqrt_smul]
      simp_rw [hsc]
      rw [Fintype.sum_prod_type]
      have hperV (v : Fin L) :
          ∑ z : Y, normSq (realRevealCell (i, v) z Ψ - projRevealCell (i, v) z Φ) / (L : ℝ) ≤
          (outcomeProb Ψ (fun p => (p.2 (i, v)).isSome) + normSq (Ψ - Φ)) / (L : ℝ) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (sum_normSq_realRevealCell_sub_projRevealCell_le (i, v) hΨ Φ) hL.le
      calc
        ∑ v : Fin L, ∑ z : Y, normSq (realRevealCell (i, v) z Ψ - projRevealCell (i, v) z Φ) / (L : ℝ)
          ≤ ∑ v : Fin L, (outcomeProb Ψ (fun p => (p.2 (i, v)).isSome) + normSq (Ψ - Φ)) / (L : ℝ) :=
            Finset.sum_le_sum fun v _ => hperV v
        _ = (∑ v : Fin L, outcomeProb Ψ (fun p => (p.2 (i, v)).isSome)) / (L : ℝ) +
              (∑ _v : Fin L, normSq (Ψ - Φ)) / (L : ℝ) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]
        _ = expectedSubWeight i Ψ / (L : ℝ) + normSq (Ψ - Φ) := by
            rw [sum_outcomeProb_isSome_eq_expectedSubWeight]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_div_cancel_left₀ _ hL.ne']
        _ = normSq (Ψ - Φ) + expectedSubWeight i Ψ / (L : ℝ) := add_comm _ _
    linarith

/-- **Exact `.proj` Norm-Drain Conservation Identity:**
`normSq Φ - normSq (c.runProj Φ) = c.offProj Φ` (EXACT equality across every interleaved adaptive comb!). -/
theorem runProj_norm_drain_eq [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (Φ : Ket (Adv qE L Y Work × DB qE L Y)),
      normSq Φ - normSq (c.runProj Φ) = c.offProj Φ
  | .done, Φ => by
    change normSq Φ - normSq (fun q : Unit × _ => Φ q.2) = 0
    rw [normSq_unit_prod, sub_self]
  | .unitary W hW next, Φ => by
    change normSq Φ - normSq (next.runProj (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) =
      next.offProj (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
    rw [← runProj_norm_drain_eq next, (hW.kronecker isUnitary_one).normSq_mulVec]
  | .query next, Φ => by
    change normSq Φ - normSq (next.runProj (queryOp qE L Y Work *ᵥ Φ)) =
      next.offProj (queryOp qE L Y Work *ᵥ Φ)
    rw [← runProj_norm_drain_eq next, isUnitary_queryOp.normSq_mulVec]
  | .measure k label next, Φ => by
    have hsplit : normSq ((CombStep.measure k label next).runProj Φ) =
        ∑ o : Fin k, normSq ((next o).runProj (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) :=
      normSq_sigma_prod (α := Fin k) (β := fun o => (next o).Leaf)
        ((CombStep.measure k label next).runProj Φ)
    rw [hsplit, offProj]
    have hstep (o : Fin k) :
        (next o).offProj (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ) =
        normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ) -
          normSq ((next o).runProj (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) :=
      (runProj_norm_drain_eq (next o) _).symm
    simp_rw [hstep, Finset.sum_sub_distrib]
    rw [sum_normSq_measure label Φ]
  | .reveal i next, Φ => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hsplit : normSq ((CombStep.reveal i next).runProj Φ) =
        ∑ p : Fin L × Y, normSq ((next p.1 p.2).runProj
          ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)) :=
      normSq_sigma_prod (α := Fin L × Y) (β := fun p => (next p.1 p.2).Leaf)
        ((CombStep.reveal i next).runProj Φ)
    rw [hsplit, offProj]
    have hstep (p : Fin L × Y) :
        (next p.1 p.2).offProj ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ) =
        normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ) -
          normSq ((next p.1 p.2).runProj ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)) :=
      (runProj_norm_drain_eq (next p.1 p.2) _).symm
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hsum_norm : ∑ p : Fin L × Y,
        normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ) =
        normSq Φ - expectedSubWeight i Φ / (L : ℝ) := by
      simp_rw [normSq_inv_sqrt_smul]
      rw [Fintype.sum_prod_type]
      have hperV (v : Fin L) : ∑ z : Y, normSq (projRevealCell (i, v) z Φ) / (L : ℝ) =
          (normSq Φ - outcomeProb Φ (fun p => (p.2 (i, v)).isSome)) / (L : ℝ) := by
        rw [← Finset.sum_div, sum_normSq_projRevealCell (i, v) Φ]
      simp_rw [hperV]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, sub_div, sum_outcomeProb_isSome_eq_expectedSubWeight]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hL.ne']
    rw [hsum_norm]; ring

/-- **Real-World Potential Conservation:**
`L * c.offReal Ψ ≤ expectedUnrevWeight U Ψ + c.qUnrevReal U Ψ`. -/
theorem offReal_mul_L_le [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)),
      c.ValidReveals U → ValidCompressed Ψ →
      (L : ℝ) * c.offReal Ψ ≤ expectedUnrevWeight U Ψ + c.qUnrevReal U Ψ
  | .done, U, Ψ, _, _ => by
    simp only [offReal, qUnrevReal, mul_zero, add_zero]
    exact expectedUnrevWeight_nonneg U Ψ
  | .unitary W hW next, U, Ψ, hval, hΨ => by
    have hih := offReal_mul_L_le next U (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) hval
      (validCompressed_unitary W hΨ)
    rwa [expectedUnrevWeight_unitary U hW Ψ] at hih
  | .query next, U, Ψ, hval, hΨ => by
    have hih := offReal_mul_L_le next U (queryOp qE L Y Work *ᵥ Ψ) hval (validCompressed_queryOp hΨ)
    have hmono := expectedUnrevWeight_queryOp_le U Ψ
    simp only [offReal, qUnrevReal]; linarith
  | .measure k label next, U, Ψ, hval, hΨ => by
    simp only [offReal, qUnrevReal, Finset.mul_sum]
    calc
      ∑ o : Fin k, (L : ℝ) * (next o).offReal _
        ≤ ∑ o : Fin k, (expectedUnrevWeight U (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ) +
            (next o).qUnrevReal U _) :=
          Finset.sum_le_sum fun o _ => offReal_mul_L_le (next o) U _ (hval o) (validCompressed_proj _ hΨ)
      _ = expectedUnrevWeight U Ψ + ∑ o : Fin k, (next o).qUnrevReal U _ := by
          rw [Finset.sum_add_distrib, sum_expectedUnrevWeight_measure]
  | .reveal i next, U, Ψ, hval, hΨ => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    simp only [offReal, qUnrevReal, mul_add, mul_div_cancel₀ _ hL.ne', Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun (p : Fin L × Y) (_ : p ∈ Finset.univ) =>
      offReal_mul_L_le (next p.1 p.2) (U.erase i)
        ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)
        (hval.2 p.1 p.2) (validCompressed_smul _ (validCompressed_realRevealCell _ _ hΨ))
    rw [Finset.sum_add_distrib] at hsum
    have hwt : ∑ p : Fin L × Y,
        expectedUnrevWeight (U.erase i) ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ) =
        expectedUnrevWeight (U.erase i) Ψ := by
      simp_rw [expectedUnrevWeight_inv_sqrt_smul]
      rw [Fintype.sum_prod_type]
      have hperV (v : Fin L) :
          ∑ z : Y, expectedUnrevWeight (U.erase i) (realRevealCell (i, v) z Ψ) / (L : ℝ) =
          expectedUnrevWeight (U.erase i) Ψ / (L : ℝ) := by
        rw [← Finset.sum_div, sum_expectedUnrevWeight_realRevealCell v hΨ]
      simp_rw [hperV]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hL.ne'
    have hdrain := expectedUnrevWeight_erase_add_subWeight hval.1 Ψ
    linarith

/-- **Projection-World Potential Conservation:**
`L * c.offProj Φ ≤ expectedUnrevWeight U Φ + c.qUnrevProj U Φ`. -/
theorem offProj_mul_L_le [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (U : Finset (Fin qE)) (Φ : Ket (Adv qE L Y Work × DB qE L Y)),
      c.ValidReveals U →
      (L : ℝ) * c.offProj Φ ≤ expectedUnrevWeight U Φ + c.qUnrevProj U Φ
  | .done, U, Φ, _ => by
    simp only [offProj, qUnrevProj, mul_zero, add_zero]
    exact expectedUnrevWeight_nonneg U Φ
  | .unitary W hW next, U, Φ, hval => by
    have hih := offProj_mul_L_le next U (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ) hval
    rwa [expectedUnrevWeight_unitary U hW Φ] at hih
  | .query next, U, Φ, hval => by
    have hih := offProj_mul_L_le next U (queryOp qE L Y Work *ᵥ Φ) hval
    have hmono := expectedUnrevWeight_queryOp_le U Φ
    simp only [offProj, qUnrevProj]; linarith
  | .measure k label next, U, Φ, hval => by
    simp only [offProj, qUnrevProj, Finset.mul_sum]
    calc
      ∑ o : Fin k, (L : ℝ) * (next o).offProj _
        ≤ ∑ o : Fin k, (expectedUnrevWeight U (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ) +
            (next o).qUnrevProj U _) :=
          Finset.sum_le_sum fun o _ => offProj_mul_L_le (next o) U _ (hval o)
      _ = expectedUnrevWeight U Φ + ∑ o : Fin k, (next o).qUnrevProj U _ := by
          rw [Finset.sum_add_distrib, sum_expectedUnrevWeight_measure]
  | .reveal i next, U, Φ, hval => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    simp only [offProj, qUnrevProj, mul_add, mul_div_cancel₀ _ hL.ne', Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun (p : Fin L × Y) (_ : p ∈ Finset.univ) =>
      offProj_mul_L_le (next p.1 p.2) (U.erase i)
        ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)
        (hval.2 p.1 p.2)
    rw [Finset.sum_add_distrib] at hsum
    have hwt : ∑ p : Fin L × Y,
        expectedUnrevWeight (U.erase i) ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ) ≤
        expectedUnrevWeight (U.erase i) Φ := by
      simp_rw [expectedUnrevWeight_inv_sqrt_smul]
      rw [Fintype.sum_prod_type]
      have hperV (v : Fin L) :
          ∑ z : Y, expectedUnrevWeight (U.erase i) (projRevealCell (i, v) z Φ) / (L : ℝ) ≤
          expectedUnrevWeight (U.erase i) Φ / (L : ℝ) := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (sum_expectedUnrevWeight_projRevealCell_le v Φ) hL.le
      calc
        ∑ v : Fin L, ∑ z : Y, expectedUnrevWeight (U.erase i) (projRevealCell (i, v) z Φ) / (L : ℝ)
          ≤ ∑ _v : Fin L, expectedUnrevWeight (U.erase i) Φ / (L : ℝ) := Finset.sum_le_sum fun v _ => hperV v
        _ = expectedUnrevWeight (U.erase i) Φ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ hL.ne'
    have hdrain := expectedUnrevWeight_erase_add_subWeight hval.1 Φ
    linarith

/-- `qUnrevReal U Ψ ≤ maxUnrevQueries U * normSq Ψ` (ZERO growth from post-reveal queries!). -/
theorem qUnrevReal_le_maxUnrevQueries [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (U : Finset (Fin qE)) (Ψ : Ket (Adv qE L Y Work × DB qE L Y)), ValidCompressed Ψ →
      c.qUnrevReal U Ψ ≤ (c.maxUnrevQueries U : ℝ) * normSq Ψ
  | .done, _, _, _ => by simp [qUnrevReal, maxUnrevQueries]
  | .unitary W hW next, U, Ψ, hΨ => by
    have hih := qUnrevReal_le_maxUnrevQueries next U _ (validCompressed_unitary W hΨ)
    rwa [(hW.kronecker isUnitary_one).normSq_mulVec] at hih
  | .query next, U, Ψ, hΨ => by
    have hih := qUnrevReal_le_maxUnrevQueries next U _ (validCompressed_queryOp hΨ)
    rw [isUnitary_queryOp.normSq_mulVec] at hih
    have hnow := unrevQueryWeight_le_normSq U Ψ
    simp only [qUnrevReal, maxUnrevQueries, Nat.cast_add, add_mul]
    have hcast : ((if U.Nonempty then 1 else 0 : ℕ) : ℝ) = if U.Nonempty then 1 else 0 := by
      split_ifs <;> simp
    rw [hcast]; linarith
  | .measure k label next, U, Ψ, hΨ => by
    simp only [qUnrevReal, maxUnrevQueries]
    calc
      ∑ o : Fin k, (next o).qUnrevReal U _
        ≤ ∑ o : Fin k, (((next o).maxUnrevQueries U : ℝ) *
            normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)) :=
          Finset.sum_le_sum fun o _ => qUnrevReal_le_maxUnrevQueries (next o) U _ (validCompressed_proj _ hΨ)
      _ ≤ ∑ o : Fin k, (((Finset.univ.sup fun o' => (next o').maxUnrevQueries U : ℕ) : ℝ) *
            normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Ψ)) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Finset.le_sup (f := fun o' => (next o').maxUnrevQueries U) (Finset.mem_univ o)))
            (normSq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, sum_normSq_measure]
  | .reveal i next, U, Ψ, hΨ => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    simp only [qUnrevReal, maxUnrevQueries]
    set M := Finset.univ.sup fun p : Fin L × Y => (next p.1 p.2).maxUnrevQueries (U.erase i)
    calc
      ∑ p : Fin L × Y, (next p.1 p.2).qUnrevReal (U.erase i) _
        ≤ ∑ p : Fin L × Y, (((next p.1 p.2).maxUnrevQueries (U.erase i) : ℝ) *
            normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)) :=
          Finset.sum_le_sum fun p _ =>
            qUnrevReal_le_maxUnrevQueries (next p.1 p.2) (U.erase i) _
              (validCompressed_smul _ (validCompressed_realRevealCell _ _ hΨ))
      _ ≤ ∑ p : Fin L × Y, ((M : ℝ) *
            normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (i, p.1) p.2 Ψ)) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Finset.le_sup (f := fun p' : Fin L × Y => (next p'.1 p'.2).maxUnrevQueries (U.erase i))
              (Finset.mem_univ p))) (normSq_nonneg _)
      _ = (M : ℝ) * ∑ p : Fin L × Y, normSq (realRevealCell (i, p.1) p.2 Ψ) / (L : ℝ) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun p _ => normSq_inv_sqrt_smul _
      _ = (M : ℝ) * normSq Ψ := by
          congr 1
          rw [Fintype.sum_prod_type]
          have hperV (v : Fin L) : ∑ z : Y, normSq (realRevealCell (i, v) z Ψ) / (L : ℝ) = normSq Ψ / (L : ℝ) := by
            rw [← Finset.sum_div, sum_normSq_realRevealCell (i, v) hΨ]
          simp_rw [hperV]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ _ hL.ne'

/-- `qUnrevProj U Φ ≤ maxUnrevQueries U * normSq Φ` (ZERO growth from post-reveal queries!). -/
theorem qUnrevProj_le_maxUnrevQueries [NeZero L] : (c : CombStep qE L Y Work) →
    ∀ (U : Finset (Fin qE)) (Φ : Ket (Adv qE L Y Work × DB qE L Y)),
      c.qUnrevProj U Φ ≤ (c.maxUnrevQueries U : ℝ) * normSq Φ
  | .done, _, _ => by simp [qUnrevProj, maxUnrevQueries]
  | .unitary W hW next, U, Φ => by
    have hih := qUnrevProj_le_maxUnrevQueries next U (W ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)
    rwa [(hW.kronecker isUnitary_one).normSq_mulVec] at hih
  | .query next, U, Φ => by
    have hih := qUnrevProj_le_maxUnrevQueries next U (queryOp qE L Y Work *ᵥ Φ)
    rw [isUnitary_queryOp.normSq_mulVec] at hih
    have hnow := unrevQueryWeight_le_normSq U Φ
    simp only [qUnrevProj, maxUnrevQueries, Nat.cast_add, add_mul]
    have hcast : ((if U.Nonempty then 1 else 0 : ℕ) : ℝ) = if U.Nonempty then 1 else 0 := by
      split_ifs <;> simp
    rw [hcast]; linarith
  | .measure k label next, U, Φ => by
    simp only [qUnrevProj, maxUnrevQueries]
    calc
      ∑ o : Fin k, (next o).qUnrevProj U _
        ≤ ∑ o : Fin k, (((next o).maxUnrevQueries U : ℝ) *
            normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) :=
          Finset.sum_le_sum fun o _ => qUnrevProj_le_maxUnrevQueries (next o) U _
      _ ≤ ∑ o : Fin k, (((Finset.univ.sup fun o' => (next o').maxUnrevQueries U : ℕ) : ℝ) *
            normSq (proj (fun a => label a = o) ⊗ₖ (1 : Op (DB qE L Y)) *ᵥ Φ)) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Finset.le_sup (f := fun o' => (next o').maxUnrevQueries U) (Finset.mem_univ o)))
            (normSq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, sum_normSq_measure]
  | .reveal i next, U, Φ => by
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    simp only [qUnrevProj, maxUnrevQueries]
    set M := Finset.univ.sup fun p : Fin L × Y => (next p.1 p.2).maxUnrevQueries (U.erase i)
    calc
      ∑ p : Fin L × Y, (next p.1 p.2).qUnrevProj (U.erase i) _
        ≤ ∑ p : Fin L × Y, (((next p.1 p.2).maxUnrevQueries (U.erase i) : ℝ) *
            normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)) :=
          Finset.sum_le_sum fun p _ => qUnrevProj_le_maxUnrevQueries (next p.1 p.2) (U.erase i) _
      _ ≤ ∑ p : Fin L × Y, ((M : ℝ) *
            normSq ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • projRevealCell (i, p.1) p.2 Φ)) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Finset.le_sup (f := fun p' : Fin L × Y => (next p'.1 p'.2).maxUnrevQueries (U.erase i))
              (Finset.mem_univ p))) (normSq_nonneg _)
      _ = (M : ℝ) * ∑ p : Fin L × Y, normSq (projRevealCell (i, p.1) p.2 Φ) / (L : ℝ) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun p _ => normSq_inv_sqrt_smul _
      _ ≤ (M : ℝ) * normSq Φ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Fintype.sum_prod_type]
          have hperV (v : Fin L) : ∑ z : Y, normSq (projRevealCell (i, v) z Φ) / (L : ℝ) ≤ normSq Φ / (L : ℝ) := by
            rw [← Finset.sum_div, sum_normSq_projRevealCell (i, v) Φ]
            exact div_le_div_of_nonneg_right (by linarith [outcomeProb_nonneg Φ (fun p => (p.2 (i, v)).isSome)]) hL.le
          calc
            ∑ v : Fin L, ∑ z : Y, normSq (projRevealCell (i, v) z Φ) / (L : ℝ)
              ≤ ∑ _v : Fin L, normSq Φ / (L : ℝ) := Finset.sum_le_sum fun v _ => hperV v
            _ = normSq Φ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                exact mul_div_cancel₀ _ hL.ne'

/-! ### 4c. End-to-End Sharp Universal Interleaved Comb Theorems Over `ℂ` -/

/-- Exact partial-trace decomposition of `ρ_ideal = traceRight |Ξ⟩⟨Ξ|` into
`|runProj⟩⟨runProj| + σ`, where `σ.PosSemidef` and `normSq (runProj) + σ.trace.re = normSq Ξ`. -/
theorem traceRight_ketbra_split {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (Ξ : Ket (ι × τ)) (e0 : τ) :
    let Φ : Ket ι := fun i => Ξ (i, e0)
    let σ : Op ι := ∑ e ∈ Finset.univ.erase e0, ketbra (fun i => Ξ (i, e)) (fun i => Ξ (i, e))
    traceRight (ketbra Ξ Ξ) = ketbra Φ Φ + σ ∧
    σ.PosSemidef ∧
    normSq Φ + σ.trace.re = normSq Ξ := by
  intro Φ σ
  have htr_eq : traceRight (ketbra Ξ Ξ) = ∑ e : τ, ketbra (fun i => Ξ (i, e)) (fun i => Ξ (i, e)) := by
    ext i j
    simp [traceRight, ketbra_apply, Matrix.sum_apply]
  have hsplit : traceRight (ketbra Ξ Ξ) = ketbra Φ Φ + σ := by
    rw [htr_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
  have hpsd : σ.PosSemidef := by
    refine Finset.sum_induction (p := fun M : Op ι => M.PosSemidef) _
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      (fun e _ => posSemidef_vecMulVec_self_star _)
  have hnorm : normSq Φ + σ.trace.re = normSq Ξ := by
    have htr : σ.trace.re = ∑ e ∈ Finset.univ.erase e0, normSq (fun i => Ξ (i, e)) := by
      simp only [σ, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [trace_ketbra, braket_self, Complex.ofReal_re]
    rw [htr]
    change normSq (fun i => Ξ (i, e0)) + ∑ e ∈ Finset.univ.erase e0, normSq (fun i => Ξ (i, e)) = normSq Ξ
    rw [Finset.add_sum_erase Finset.univ (fun e : τ => normSq (fun i => Ξ (i, e))) (Finset.mem_univ e0),
      ← normSq_eq_sum_snd]
  exact ⟨hsplit, hpsd, hnorm⟩

/-- **MAIN THEOREM 1 (End-to-End Sharp Interleaved Adaptive Quantum-Comb Theorem on `Leaf × Adv × DB`):**
For ANY finite `AddCommGroup Y`, ANY `qE, L : ℕ` (`0 < L`), ANY finite `Work`, ANY initial adversary
state `IsState ψ0`, ANY adaptive interleaved comb `c` with distinct reveals (`c.ValidReveals Finset.univ`),
and EVERY positive semidefinite effect `0 ≤ P ≤ I` on `c.Leaf × (Adv × DB)` (granting quantum access to
BOTH adversary + transcript AND the entire compressed database `DB`, tracing out only `Trash`!):
1. **Tight adaptive query-weight bound:**
   `|expectation P ρ_real - expectation P ρ_ideal| ≤ sharpBound (max (qUnrevReal / L) (qUnrevProj / L))`
2. **Pre-reveal query-budget bound (ZERO `qE` factor, ZERO `q_rev` post-reveal growth!):**
   `|expectation P ρ_real - expectation P ρ_ideal| ≤ sharpBound (q_pre / L) ≤ min 1 ((2 / √3) * √(q_pre / L))`! -/
theorem sharp_interleaved_comb_effect_bound [NeZero L]
    (c : CombStep qE L Y Work) (hval : c.ValidReveals Finset.univ)
    {ψ0 : Ket (Adv qE L Y Work)} (hψ0 : IsState ψ0)
    {P : Op (c.Leaf × (Adv qE L Y Work × DB qE L Y))} (hP : IsEffect P) :
    let Ψ₀ : Ket (Adv qE L Y Work × DB qE L Y) := tensor ψ0 (ket Database.empty)
    let Ξ₀ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y) := tensor Ψ₀ (ket (eEmpty qE Y))
    let ρ_real : Op (c.Leaf × (Adv qE L Y Work × DB qE L Y)) := ketbra (c.runReal Ψ₀) (c.runReal Ψ₀)
    let ρ_ideal : Op (c.Leaf × (Adv qE L Y Work × DB qE L Y)) :=
      traceRight (ketbra (c.runIdeal Ξ₀) (c.runIdeal Ξ₀))
    let α_adapt : ℝ := max (c.qUnrevReal Finset.univ Ψ₀ / (L : ℝ)) (c.qUnrevProj Finset.univ Ψ₀ / (L : ℝ))
    let α_budget : ℝ := (c.maxUnrevQueries Finset.univ : ℝ) / (L : ℝ)
    |expectation P ρ_real - expectation P ρ_ideal| ≤ sharpBound α_adapt ∧
    |expectation P ρ_real - expectation P ρ_ideal| ≤ sharpBound α_budget ∧
    |expectation P ρ_real - expectation P ρ_ideal| ≤ min 1 ((2 / Real.sqrt 3) * Real.sqrt α_budget) := by
  intro Ψ₀ Ξ₀ ρ_real ρ_ideal α_adapt α_budget
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hΨ₀_state : IsState Ψ₀ := hψ0.tensor (isState_ket _)
  have hΞ₀_state : IsState Ξ₀ := hΨ₀_state.tensor (isState_ket _)
  have hΨ₀_valid : ValidCompressed Ψ₀ := validCompressed_init ψ0
  have hΞ₀_clean : TrashClean Finset.univ Ξ₀ := by
    intro p e ⟨j, _, hje⟩
    have hne : e ≠ eEmpty qE Y := fun heq => hje (by simp [heq, eEmpty])
    simp [Ξ₀, tensor_apply, ket_of_ne hne]
  have hreal_state : IsState (c.runReal Ψ₀) := by
    rw [IsState, c.runReal_normSq Ψ₀ hΨ₀_valid, hΨ₀_state.normSq_eq]
  have hideal_state : IsState (c.runIdeal Ξ₀) := by
    rw [IsState, c.runIdeal_normSq Finset.univ Ξ₀ hval hΞ₀_clean, hΞ₀_state.normSq_eq]
  -- Split `ρ_ideal = |runProj⟩⟨runProj| + σ`
  obtain ⟨hsplit, hσ_psd, hσ_norm⟩ := traceRight_ketbra_split (c.runIdeal Ξ₀) (eEmpty qE Y)
  have hslice_eq : (fun i => c.runIdeal Ξ₀ (i, eEmpty qE Y)) = c.runProj Ψ₀ := by
    ext ⟨τ, p⟩
    exact c.runIdeal_emptyTrash_eq_runProj Ξ₀ Ψ₀ (fun p' => by simp [Ξ₀, tensor_apply]) τ p
  rw [hslice_eq] at hsplit hσ_norm
  rw [hideal_state.normSq_eq] at hσ_norm
  -- Bound `normSq (runReal - runProj)` and `σ.trace.re`!
  have hdiff_le : normSq (c.runReal Ψ₀ - c.runProj Ψ₀) ≤ c.qUnrevReal Finset.univ Ψ₀ / (L : ℝ) := by
    have h1 := c.runReal_sub_runProj_normSq_le Ψ₀ Ψ₀ hΨ₀_valid
    rw [sub_self, normSq_zero, zero_add] at h1
    have h2 := c.offReal_mul_L_le Finset.univ Ψ₀ hval hΨ₀_valid
    rw [expectedUnrevWeight_init, zero_add] at h2
    exact h1.trans ((le_div_iff₀' hLpos).2 h2)
  have hdrain_le : (∑ e ∈ Finset.univ.erase (eEmpty qE Y),
        ketbra (fun i => c.runIdeal Ξ₀ (i, e)) (fun i => c.runIdeal Ξ₀ (i, e))).trace.re ≤
      c.qUnrevProj Finset.univ Ψ₀ / (L : ℝ) := by
    have h1 := c.runProj_norm_drain_eq Ψ₀
    rw [hΨ₀_state.normSq_eq] at h1
    have h2 := c.offProj_mul_L_le Finset.univ Ψ₀ hval
    rw [expectedUnrevWeight_init, zero_add] at h2
    have h3 : c.offProj Ψ₀ ≤ c.qUnrevProj Finset.univ Ψ₀ / (L : ℝ) := (le_div_iff₀' hLpos).2 h2
    linarith
  have hqR_le : c.qUnrevReal Finset.univ Ψ₀ / (L : ℝ) ≤ α_budget := by
    have h := c.qUnrevReal_le_maxUnrevQueries Finset.univ Ψ₀ hΨ₀_valid
    rw [hΨ₀_state.normSq_eq, mul_one] at h
    exact div_le_div_of_nonneg_right h hLpos.le
  have hqP_le : c.qUnrevProj Finset.univ Ψ₀ / (L : ℝ) ≤ α_budget := by
    have h := c.qUnrevProj_le_maxUnrevQueries Finset.univ Ψ₀
    rw [hΨ₀_state.normSq_eq, mul_one] at h
    exact div_le_div_of_nonneg_right h hLpos.le
  have hadapt : |expectation P ρ_real - expectation P ρ_ideal| ≤ sharpBound α_adapt := by
    rw [show ρ_ideal = ketbra (c.runProj Ψ₀) (c.runProj Ψ₀) + _ from hsplit]
    exact rank2_effect_sharpBound_of_psd_split hP hσ_psd hreal_state hσ_norm
      (hdiff_le.trans (le_max_left _ _)) (hdrain_le.trans (le_max_right _ _))
  have hbudget : |expectation P ρ_real - expectation P ρ_ideal| ≤ sharpBound α_budget := by
    rw [show ρ_ideal = ketbra (c.runProj Ψ₀) (c.runProj Ψ₀) + _ from hsplit]
    exact rank2_effect_sharpBound_of_psd_split hP hσ_psd hreal_state hσ_norm
      (hdiff_le.trans hqR_le) (hdrain_le.trans hqP_le)
  have hglobal : |expectation P ρ_real - expectation P ρ_ideal| ≤
      min 1 ((2 / Real.sqrt 3) * Real.sqrt α_budget) :=
    hbudget.trans (sharpBound_le_two_div_sqrt_three (div_nonneg (Nat.cast_nonneg _) hLpos.le))
  exact ⟨hadapt, hbudget, hglobal⟩

/-- Lifting a branch-dependent adversary effect family `P_adv : c.Leaf → Op Adv` to an `IsEffect`
on `c.Leaf × (Adv × DB)` via `controlled (fun τ => P_adv τ ⊗ₖ 1)`. -/
theorem isEffect_liftAdvEffect (c : CombStep qE L Y Work)
    (P_adv : c.Leaf → Op (Adv qE L Y Work)) (hP : ∀ τ, IsEffect (P_adv τ)) :
    IsEffect (controlled fun τ => P_adv τ ⊗ₖ (1 : Op (DB qE L Y))) := by
  have hpsd_lift {M : c.Leaf → Op (Adv qE L Y Work)} (hM : ∀ τ, (M τ).PosSemidef) :
      (controlled fun τ => M τ ⊗ₖ (1 : Op (DB qE L Y))).PosSemidef := by
    have hherm : (controlled fun τ => M τ ⊗ₖ (1 : Op (DB qE L Y))).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_controlled]
      refine congrArg controlled (funext fun τ => ?_)
      rw [conjTranspose_kronecker, (hM τ).isHermitian.eq, conjTranspose_one]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v => ?_⟩
    have hdot : star v ⬝ᵥ (controlled (fun τ => M τ ⊗ₖ (1 : Op (DB qE L Y))) *ᵥ v) =
        ∑ τ : c.Leaf, ∑ D : DB qE L Y,
          star (fun a : Adv qE L Y Work => v (τ, (a, D))) ⬝ᵥ (M τ *ᵥ fun a => v (τ, (a, D))) := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun a _ => ?_
      rw [controlled_mulVec, kronecker_one_mulVec]; rfl
    rw [hdot]
    exact Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun D _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hM τ)).2 _
  refine ⟨hpsd_lift fun τ => (hP τ).posSemidef, ?_⟩
  have hsub : 1 - controlled (fun τ => P_adv τ ⊗ₖ (1 : Op (DB qE L Y))) =
      controlled fun τ => (1 - P_adv τ) ⊗ₖ (1 : Op (DB qE L Y)) := by
    ext ⟨τ1, a1, D1⟩ ⟨τ2, a2, D2⟩
    by_cases hτ : τ1 = τ2
    · subst hτ
      by_cases hD : D1 = D2
      · subst hD; by_cases ha : a1 = a2 <;> simp [controlled_apply, ha]
      · simp [controlled_apply, hD]
    · simp [controlled_apply, hτ]
  rw [hsub]
  exact hpsd_lift fun τ => (hP τ).le_one

/-- **MAIN THEOREM 2 (Adversary+Transcript-Only Sharp Interleaved Comb Corollary):**
For EVERY family of branch-dependent adversary effects `P_adv : c.Leaf → Op Adv` (`∀ τ, IsEffect (P_adv τ)`),
tracing out BOTH the compressed database `DB` AND `Trash`, the exact distinguishing gap satisfies:
  `|p_real(P_adv) - p_ideal(P_adv)| ≤ sharpBound α_adapt ≤ sharpBound (q_pre / L) ≤ min 1 ((2 / √3) * √(q_pre / L))`! -/
theorem sharp_interleaved_comb_adv_effect_bound [NeZero L]
    (c : CombStep qE L Y Work) (hval : c.ValidReveals Finset.univ)
    {ψ0 : Ket (Adv qE L Y Work)} (hψ0 : IsState ψ0)
    (P_adv : c.Leaf → Op (Adv qE L Y Work)) (hP : ∀ τ, IsEffect (P_adv τ)) :
    let Ψ₀ : Ket (Adv qE L Y Work × DB qE L Y) := tensor ψ0 (ket Database.empty)
    let Ξ₀ : Ket ((Adv qE L Y Work × DB qE L Y) × Trash qE Y) := tensor Ψ₀ (ket (eEmpty qE Y))
    let p_real : ℝ := ∑ τ : c.Leaf, expectation (P_adv τ) (traceRight (ketbra (fun p => c.runReal Ψ₀ (τ, p)) (fun p => c.runReal Ψ₀ (τ, p))))
    let p_ideal : ℝ := ∑ τ : c.Leaf, expectation (P_adv τ)
      (traceRight (traceRight (ketbra (fun q => c.runIdeal Ξ₀ ((τ, q.1), q.2)) (fun q => c.runIdeal Ξ₀ ((τ, q.1), q.2)))))
    let α_adapt : ℝ := max (c.qUnrevReal Finset.univ Ψ₀ / (L : ℝ)) (c.qUnrevProj Finset.univ Ψ₀ / (L : ℝ))
    let α_budget : ℝ := (c.maxUnrevQueries Finset.univ : ℝ) / (L : ℝ)
    |p_real - p_ideal| ≤ sharpBound α_adapt ∧
    |p_real - p_ideal| ≤ sharpBound α_budget ∧
    |p_real - p_ideal| ≤ min 1 ((2 / Real.sqrt 3) * Real.sqrt α_budget) := by
  intro Ψ₀ Ξ₀ p_real p_ideal α_adapt α_budget
  let Plift : Op (c.Leaf × (Adv qE L Y Work × DB qE L Y)) :=
    controlled fun τ => P_adv τ ⊗ₖ (1 : Op (DB qE L Y))
  have hPlift : IsEffect Plift := isEffect_liftAdvEffect c P_adv hP
  have hmain := sharp_interleaved_comb_effect_bound c hval hψ0 hPlift
  have hrew_real : expectation Plift (ketbra (c.runReal Ψ₀) (c.runReal Ψ₀)) = p_real := by
    unfold p_real
    unfold expectation Matrix.trace
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.re_sum]
    congr 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Plift, controlled_apply, ketbra_apply,
      traceRight, of_apply, kroneckerMap_apply, one_apply]
    conv_lhs =>
      arg 2; ext D
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single τ
        (fun τ' _ hτ' => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hτ'])
        (fun h => (h (Finset.mem_univ τ)).elim)]
      rw [Fintype.sum_prod_type]
    simp only [ite_true]
    conv_lhs =>
      arg 2; ext D
      arg 2; ext a'
      rw [Finset.sum_eq_single D
        (fun D' _ hD' => by simp [Ne.symm hD'])
        (fun h => (h (Finset.mem_univ D)).elim)]
    simp only [ite_true, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => by rw [Finset.mul_sum]
  have hrew_ideal : expectation Plift (traceRight (ketbra (c.runIdeal Ξ₀) (c.runIdeal Ξ₀))) = p_ideal := by
    unfold p_ideal
    unfold expectation Matrix.trace
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.re_sum]
    congr 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Plift, controlled_apply, ketbra_apply,
      traceRight, of_apply, kroneckerMap_apply, one_apply]
    conv_lhs =>
      arg 2; ext D
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single τ
        (fun τ' _ hτ' => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hτ'])
        (fun h => (h (Finset.mem_univ τ)).elim)]
      rw [Fintype.sum_prod_type]
    simp only [ite_true]
    conv_lhs =>
      arg 2; ext D
      arg 2; ext a'
      rw [Finset.sum_eq_single D
        (fun D' _ hD' => by simp [Ne.symm hD'])
        (fun h => (h (Finset.mem_univ D)).elim)]
    simp only [ite_true, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => by simp only [Finset.mul_sum]
  dsimp only at hmain
  rw [hrew_real, hrew_ideal] at hmain
  exact hmain

end CombStep

end InterleavedComb

/-! ## 5. Explicit `ℂ`-Hilbert Witness (`qE = 1, q_1 = 1, q_rev = 1`) Certifying `c*_global = 2/√3` & `c*_asymp = 1` -/

section TightnessWitness

variable (L : ℕ) [NeZero L] (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The orthogonal projector `Q_⊥ = I - |u_Y⟩⟨u_Y|` onto the `(M - 1)`-dimensional subspace of
non-trivial response modes on any finite `AddCommGroup Y`. -/
def qPerp : Op Y := 1 - ketbra (uniformKet Y) (uniformKet Y)

/-- Explicit witness initial state on `Adv 1 L Y Y = ((Fin 1 × Fin L) × Y) × Y`:
maximally entangled on `(Y_resp × Y_anc)` restricted to `Q_⊥`, uniform over `v : Fin L`. -/
def witnessStart : Ket (Adv 1 L Y Y) :=
  fun p => ((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) * qPerp Y p.1.2 p.2

/-- Response-negation unitary `|((x, y), a)⟩ ↦ |((x, -y), a)⟩` turning a forward query into an inverse query. -/
def negYOp : Op (Adv 1 L Y Y) :=
  basisMap fun p : Adv 1 L Y Y => ((p.1.1, -p.1.2), p.2)

omit [NeZero L] in
theorem isUnitary_negYOp : IsUnitary (negYOp L Y) :=
  isIsometry_basisMap (LeftInverse.injective (g := fun p : Adv 1 L Y Y => ((p.1.1, -p.1.2), p.2))
    fun p => by simp)

/-- Explicit `qE = 1, q_1 = 1, q_rev = 1` interleaved comb witness:
1 pre-reveal query → reveal sub-oracle `0` → 1 post-reveal inverse query (`negY; query; negY`). -/
def witnessComb : CombStep 1 L Y Y :=
  .query (.reveal 0 fun _ _ =>
    .unitary (negYOp L Y) (isUnitary_negYOp L Y)
      (.query (.unitary (negYOp L Y) (isUnitary_negYOp L Y) .done)))

omit [NeZero L] in
theorem witnessComb_valid : (witnessComb L Y).ValidReveals Finset.univ := by
  simp [witnessComb, CombStep.ValidReveals]

omit [NeZero L] in
theorem witnessComb_maxUnrevQueries : (witnessComb L Y).maxUnrevQueries Finset.univ = 1 := by
  simp [witnessComb, CombStep.maxUnrevQueries]

/-- Helper properties of `qPerp Y`. -/
theorem qPerp_apply (y a : Y) :
    qPerp Y y a = (if y = a then 1 else 0) - ((Fintype.card Y : ℝ)⁻¹ : ℂ) := by
  have hM : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  simp only [qPerp, Matrix.sub_apply, Matrix.one_apply, ketbra_apply, uniformKet,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hM.le]

theorem qPerp_sum_left (a : Y) : ∑ y : Y, qPerp Y y a = 0 := by
  have hM : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp_rw [qPerp_apply]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  field_simp [hM]; ring

theorem qPerp_inner_shift (h : Y) :
    ∑ y : Y, ∑ a : Y, star (qPerp Y y a) * qPerp Y (y - h) a =
      if h = 0 then (((Fintype.card Y : ℝ) - 1 : ℝ) : ℂ) else -1 := by
  have hM : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hstar (y a : Y) : star (qPerp Y y a) = qPerp Y y a := by
    rw [qPerp_apply, star_sub, Complex.star_def]
    split_ifs <;> simp
  have hrow (y : Y) : ∑ a : Y, qPerp Y y a * qPerp Y (y - h) a = qPerp Y y (y - h) := by
    have hq2 : qPerp Y * qPerp Y = qPerp Y := by
      refine ext_ket fun b => ?_
      simp only [qPerp, ← mulVec_mulVec, sub_mulVec, one_mulVec, ketbra_mulVec, braket_sub_right,
        braket_smul_right, isState_uniformKet.braket_self, mul_one, sub_self, zero_smul, sub_zero]
    have hsym : (qPerp Y)ᴴ = qPerp Y := by
      rw [qPerp, conjTranspose_sub, conjTranspose_one, conjTranspose_ketbra]
    have hent := congrFun (congrFun hq2 y) (y - h)
    rw [Matrix.mul_apply] at hent
    refine (Finset.sum_congr rfl fun a _ => ?_).trans hent
    congr 1
    have h1 := congrFun (congrFun hsym a) (y - h)
    rw [conjTranspose_apply, hstar] at h1
    exact h1
  simp_rw [hstar, hrow, qPerp_apply]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdiag : (∑ y : Y, if y = y - h then (1 : ℂ) else 0) = if h = 0 then (Fintype.card Y : ℂ) else 0 := by
    by_cases hh : h = 0
    · subst hh; simp
    · rw [ite_eq_right hh]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : y ≠ y - h := fun heq => hh (by
        have := congrArg (fun t => y - t) heq; simpa using this.symm)
      simp [hne]
  rw [hdiag]
  have hinv : (Fintype.card Y : ℂ) * ((Fintype.card Y : ℝ)⁻¹ : ℂ) = 1 := by
    push_cast; exact mul_inv_cancel₀ hM
  rw [hinv]
  push_cast
  split_ifs <;> ring

theorem isState_witnessStart (hM : 2 ≤ Fintype.card Y) : IsState (witnessStart L Y) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hM1 : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hM
    linarith
  have hden : 0 < (L : ℝ) * ((Fintype.card Y : ℝ) - 1) := mul_pos hL hM1
  rw [IsState, normSq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, witnessStart, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hden.le]
  have hqsum : ∑ y : Y, ∑ a : Y, ‖qPerp Y y a‖ ^ 2 = (Fintype.card Y : ℝ) - 1 := by
    have h := qPerp_inner_shift Y 0
    simp only [sub_zero, ite_true] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq (qPerp Y y a)),
      Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
  simp_rw [← Finset.mul_sum, hqsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
  field_simp [hden.ne']

/-- Optimal rank-1 adversary effect `P_w(v*) = |φ_{v*}⟩⟨φ_{v*}|` on `Adv 1 L Y Y` inside the
2-dimensional subspace `span{|u_0⟩ (v ≠ v*), |w_0⟩ (v = v*)}` attaining `sharpBound (1 / L)` as `M → ∞`! -/
def witnessVec (vStar : Fin L) : Ket (Adv 1 L Y Y) :=
  let r : ℝ := 1 / (L : ℝ)
  let t : ℝ := Real.sqrt (4 * r - 3 * r ^ 2)
  let c : ℝ := Real.sqrt ((1 - r / t) / 2)
  let s : ℝ := Real.sqrt ((1 + r / t) / 2)
  fun p =>
    if p.1.1.2 = vStar then
      ((s / Real.sqrt ((Fintype.card Y : ℝ) - 1)) : ℝ) * qPerp Y p.1.2 p.2
    else
      ((c / Real.sqrt (((L : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1))) : ℝ) * qPerp Y p.1.2 p.2

omit [NeZero L] in
/-- For `L ≥ 2`, `witnessVec L Y vStar` is a normalized pure state (`IsState`), so
`ketbra (witnessVec L Y vStar) (witnessVec L Y vStar)` is a valid rank-1 `IsEffect`! -/
theorem isState_witnessVec (hL2 : 2 ≤ L) (hM : 2 ≤ Fintype.card Y) (vStar : Fin L) :
    IsState (witnessVec L Y vStar) := by
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hM1 : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hM
    linarith
  set r : ℝ := 1 / (L : ℝ)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  set t : ℝ := Real.sqrt (4 * r - 3 * r ^ 2)
  have htpos : 0 < t := Real.sqrt_pos.2 (by nlinarith)
  have hrt : r ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hc_nn : 0 ≤ (1 - r / t) / 2 := by
    have : r / t ≤ 1 := (div_le_one htpos).2 hrt
    linarith
  have hs_nn : 0 ≤ (1 + r / t) / 2 := by positivity
  have hqsum : ∑ y : Y, ∑ a : Y, ‖qPerp Y y a‖ ^ 2 = (Fintype.card Y : ℝ) - 1 := by
    have h := qPerp_inner_shift Y 0
    simp only [sub_zero, ite_true] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq (qPerp Y y a)),
      Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
  rw [IsState, normSq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
  have hsplit : ∑ v : Fin L, ∑ y : Y, ∑ a : Y, ‖witnessVec L Y vStar (((0, v), y), a)‖ ^ 2 =
      (∑ y : Y, ∑ a : Y, ‖witnessVec L Y vStar (((0, vStar), y), a)‖ ^ 2) +
      ∑ v ∈ Finset.univ.erase vStar, ∑ y : Y, ∑ a : Y, ‖witnessVec L Y vStar (((0, v), y), a)‖ ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ vStar)).symm
  rw [hsplit]
  have hvEq : ∑ y : Y, ∑ a : Y, ‖witnessVec L Y vStar (((0, vStar), y), a)‖ ^ 2 = (1 + r / t) / 2 := by
    have hpt (y a : Y) : ‖witnessVec L Y vStar (((0, vStar), y), a)‖ ^ 2 =
        ((1 + r / t) / 2 / ((Fintype.card Y : ℝ) - 1)) * ‖qPerp Y y a‖ ^ 2 := by
      have hev : witnessVec L Y vStar (((0, vStar), y), a) =
          ((Real.sqrt ((1 + r / t) / 2) / Real.sqrt ((Fintype.card Y : ℝ) - 1) : ℝ) : ℂ) *
            qPerp Y y a := by
        dsimp only [witnessVec]; rw [ite_eq_left rfl]
      rw [hev, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hs_nn, Real.sq_sqrt hM1.le]
    simp_rw [hpt, ← Finset.mul_sum, hqsum]
    exact div_mul_cancel₀ _ hM1.ne'
  have hvNe : ∀ v ∈ Finset.univ.erase vStar,
      ∑ y : Y, ∑ a : Y, ‖witnessVec L Y vStar (((0, v), y), a)‖ ^ 2 =
        ((1 - r / t) / 2) / ((L : ℝ) - 1) := by
    intro v hv
    have hne : v ≠ vStar := (Finset.mem_erase.1 hv).1
    have hpt (y a : Y) : ‖witnessVec L Y vStar (((0, v), y), a)‖ ^ 2 =
        ((1 - r / t) / 2 / (((L : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1))) * ‖qPerp Y y a‖ ^ 2 := by
      have hev : witnessVec L Y vStar (((0, v), y), a) =
          ((Real.sqrt ((1 - r / t) / 2) / Real.sqrt (((L : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1)) : ℝ) : ℂ) *
            qPerp Y y a := by
        dsimp only [witnessVec]; rw [ite_eq_right hne]
      rw [hev, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hc_nn, Real.sq_sqrt (mul_nonneg hL1.le hM1.le)]
    simp_rw [hpt, ← Finset.mul_sum, hqsum]
    field_simp [hL1.ne', hM1.ne']
  rw [hvEq, Finset.sum_congr rfl hvNe, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ vStar),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL1nat : 1 ≤ L := by omega
  have hcard : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL1nat, Nat.cast_one]
  rw [hcard, mul_div_cancel₀ _ hL1.ne']
  ring

theorem isEffect_ketbra_of_isState {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : Ket ι} (hv : IsState v) : IsEffect (ketbra v v) := by
  refine ⟨posSemidef_vecMulVec_self_star v, ?_⟩
  have hproj : IsStarProjection (ketbra v v) := by
    refine ⟨?_, conjTranspose_ketbra v v⟩
    refine ext_ket fun i => ?_
    simp only [← mulVec_mulVec, ketbra_mulVec, braket_smul_right, hv.braket_self, mul_one]
  have h1sub : (1 - ketbra v v) = (1 - ketbra v v)ᴴ * (1 - ketbra v v) := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_ketbra, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hproj.mul_self]
    ext i j; simp only [Matrix.sub_apply]; ring
  rw [h1sub]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Explicit `ℂ`-Hilbert Witness Effect (`IsEffect`) on `witnessComb.Leaf`:**
applies the rank-1 projector `|witnessVec v*⟩⟨witnessVec v*|` conditioned on revealed `v*`. -/
def witnessEffect (τ : (witnessComb L Y).Leaf) : Op (Adv 1 L Y Y) :=
  ketbra (witnessVec L Y τ.1.1) (witnessVec L Y τ.1.1)

omit [NeZero L] in
theorem isEffect_witnessEffect (hL2 : 2 ≤ L) (hM : 2 ≤ Fintype.card Y)
    (τ : (witnessComb L Y).Leaf) : IsEffect (witnessEffect L Y τ) :=
  isEffect_ketbra_of_isState (isState_witnessVec L Y hL2 hM τ.1.1)

omit [NeZero L] in
/-- Exact state after `q_1 = 1` query on `witnessStart ⊗ |DB.empty⟩`:
supported on single-entry databases `update empty (0, v) (some h)` with amplitude
`(1 / √(L M (M - 1))) * qPerp Y (y - h) a`. -/
theorem witness_after_q1 (p : Adv 1 L Y Y × DB 1 L Y) :
    (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (ket Database.empty)) p =
      match p.2 p.1.1.1 with
      | none => 0
      | some h =>
          if ∀ x', x' ≠ p.1.1.1 → p.2 x' = none then
            ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) *
              qPerp Y (p.1.1.2 - h) p.1.2
          else 0 := by
  rcases p with ⟨⟨⟨xq, yq⟩, a⟩, D⟩
  have hMpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hq : (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (ket Database.empty)) (((xq, yq), a), D) =
      (onCell xq (compression Y) *ᵥ fun D' =>
        (onCell xq (compression Y) *ᵥ fun D'' =>
          witnessStart L Y ((xq, yq - (D' xq).getD 0), a) * ket Database.empty D'') D') D := by
    rw [queryOp_apply, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried,
      controlled_mulVec]
    simp only [readDatabase_mulVec_local, controlled_mulVec, tensor_apply]
  rw [hq]
  by_cases hother : ∀ x', x' ≠ xq → D x' = none
  · have hupd_empty (c : Option Y) :
        (onCell xq (compression Y) *ᵥ fun D'' =>
          witnessStart L Y ((xq, yq - c.getD 0), a) * ket Database.empty D'')
          (Function.update D xq c) =
        witnessStart L Y ((xq, yq - c.getD 0), a) * uniformCell Y c := by
      rw [onCell_mulVec_update]
      have hvec : (fun c' => witnessStart L Y ((xq, yq - c.getD 0), a) *
          ket Database.empty (Function.update D xq c')) =
          witnessStart L Y ((xq, yq - c.getD 0), a) • ket none := by
        ext c'
        cases c' with
        | none =>
          have heq : Function.update D xq none = Database.empty := by
            ext x'; by_cases hx : x' = xq
            · subst hx; simp [Database.empty]
            · simp [Function.update_of_ne hx, hother x' hx, Database.empty]
          simp [heq]
        | some h =>
          have hne : Function.update D xq (some h) ≠ Database.empty := by
            intro heq; have := congrFun heq xq; simp [Database.empty] at this
          simp [ket_of_ne hne, ket_of_ne (Option.some_ne_none h)]
      rw [hvec, mulVec_smul, compression_mulVec_none]; rfl
    rw [onCell_mulVec]
    simp only [Function.update_self]
    have hfn : (fun c => (onCell xq (compression Y) *ᵥ fun D'' =>
        witnessStart L Y ((xq, yq - c.getD 0), a) * ket Database.empty D'') (Function.update D xq c)) =
        fun c => witnessStart L Y ((xq, yq - c.getD 0), a) * uniformCell Y c :=
      funext hupd_empty
    rw [hfn]
    -- Show this vector has 0 at `none` and is orthogonal to `uniformCell Y`, so `compression Y` fixes it!
    set g : Ket (Option Y) := fun c => witnessStart L Y ((xq, yq - c.getD 0), a) * uniformCell Y c
    have hg_none : g none = 0 := by simp [g]
    have hg_orth : braket (uniformCell Y) g = 0 := by
      rw [braket_uniformCell, braket_def]
      simp only [g, uniformCell_some, Option.getD_some, witnessStart, uniformKet]
      trans (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℂ) *
          (((Real.sqrt (Fintype.card Y))⁻¹ : ℂ) * ((Real.sqrt (Fintype.card Y))⁻¹ : ℂ))) *
          ∑ h : Y, qPerp Y (yq - h) a
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      · have hsum0 : ∑ h : Y, qPerp Y (yq - h) a = 0 := by
          let e : Y ≃ Y := Equiv.subLeft yq
          exact (e.sum_comp fun y => qPerp Y y a).trans (qPerp_sum_left Y a)
        rw [hsum0, mul_zero]
    rw [compression_mulVec, hg_none, hg_orth, sub_self, zero_smul, sub_zero]
    cases hD : D xq with
    | none => simp [g]
    | some h =>
      simp only [g, uniformCell_some, Option.getD_some, witnessStart, uniformKet]
      rw [ite_eq_left hother]
      have hM1_nn : (0 : ℝ) ≤ (Fintype.card Y : ℝ) - 1 := by
        have : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
        linarith
      have hsc : ((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℂ) *
          ((Real.sqrt (Fintype.card Y))⁻¹ : ℂ) =
          ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, ← mul_inv]
        congr 1; congr 1
        rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg L) hM1_nn)]
        congr 1; ring
      calc
        ((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) * qPerp Y (yq - h) a *
            ((Real.sqrt (Fintype.card Y))⁻¹ : ℝ)
          = (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℂ) *
              ((Real.sqrt (Fintype.card Y))⁻¹ : ℂ)) * qPerp Y (yq - h) a := by push_cast; ring
        _ = _ := by rw [hsc]; push_cast; rfl
  · -- Some other cell `x' ≠ xq` is non-`none`, so `ket Database.empty` vanishes everywhere on cell `xq`!
    have hzero_vec : (fun c => (onCell xq (compression Y) *ᵥ fun D'' =>
        witnessStart L Y ((xq, yq - c.getD 0), a) * ket Database.empty D'') (Function.update D xq c)) = 0 := by
      ext c
      rw [onCell_mulVec_update]
      have h0 : (fun c' => witnessStart L Y ((xq, yq - c.getD 0), a) *
          ket Database.empty (Function.update D xq c')) = 0 := by
        ext c'
        push Not at hother
        obtain ⟨x', hx', hDx'⟩ := hother
        have hne : Function.update D xq c' ≠ Database.empty := by
          intro heq
          have := congrFun heq x'
          rw [Function.update_of_ne hx'] at this
          exact hDx' this
        simp [ket_of_ne hne]
      rw [h0, mulVec_zero]
    rw [onCell_mulVec]
    simp only [Function.update_self]
    rw [hzero_vec, mulVec_zero]
    cases hD : D xq with
    | none => rfl
    | some h => exact (ite_eq_right hother).symm

omit [NeZero L] in
/-- Conjugating `queryOp` by `negYOp ⊗ₖ 1` gives `(queryOp)ᴴ`, the exact inverse query! -/
theorem negYOp_conj_queryOp :
    (negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) * queryOp 1 L Y Y * (negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) =
      (queryOp 1 L Y Y)ᴴ := by
  have hneg_sq : negYOp L Y * negYOp L Y = 1 := by
    rw [negYOp, basisMap_mul_basisMap]
    convert basisMap_id
    funext p; simp [Function.comp_apply]
  have hneg_herm : (negYOp L Y)ᴴ = negYOp L Y := by
    have h1 := (isUnitary_negYOp L Y).conjTranspose_mul
    calc
      (negYOp L Y)ᴴ = (negYOp L Y)ᴴ * 1 := (Matrix.mul_one _).symm
      _ = (negYOp L Y)ᴴ * (negYOp L Y * negYOp L Y) := by rw [hneg_sq]
      _ = ((negYOp L Y)ᴴ * negYOp L Y) * negYOp L Y := (Matrix.mul_assoc ..).symm
      _ = negYOp L Y := by rw [h1, Matrix.one_mul]
  refine ext_ket fun ⟨⟨⟨xq, yq⟩, a⟩, D⟩ => ?_
  ext ⟨⟨⟨xq', yq'⟩, a'⟩, D'⟩
  -- Compare matrix entries directly by unfolding `onOuter` and `compressedQuery`!
  have hL : (((negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) * queryOp 1 L Y Y *
      (negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y)))) *ᵥ ket (((xq, yq), a), D)) (((xq', yq'), a'), D') =
      (queryOp 1 L Y Y *ᵥ ket (((xq, -yq), a), D)) (((xq', -yq'), a'), D') := by
    have hneg_ket (p : Adv 1 L Y Y) (D0 : DB 1 L Y) :
        (negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) *ᵥ ket (p, D0) = ket (((p.1.1, -p.1.2), p.2), D0) := by
      rw [← tensor_ket, kronecker_mulVec_tensor, one_mulVec, negYOp, basisMap_mulVec_ket, tensor_ket]
    have hneg_apply (Ψ : Ket (Adv 1 L Y Y × DB 1 L Y)) (p : Adv 1 L Y Y) (D0 : DB 1 L Y) :
        ((negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) *ᵥ Ψ) (p, D0) = Ψ (((p.1.1, -p.1.2), p.2), D0) := by
      let e : Equiv.Perm (Adv 1 L Y Y) :=
        ⟨fun p => ((p.1.1, -p.1.2), p.2), fun p => ((p.1.1, -p.1.2), p.2),
         fun p => by simp, fun p => by simp⟩
      rw [kronecker_one_mulVec]
      exact congrFun (basisMap_equiv_mulVec e (fun p' => Ψ (p', D0))) p
    simp only [← mulVec_mulVec, hneg_ket, hneg_apply]
  rw [hL]
  have hconj_cq : (compressedQuery (Dom 1 L) Y)ᴴ =
      compressQueried (Dom 1 L) Y * (readDatabase (Dom 1 L) Y)ᴴ * compressQueried (Dom 1 L) Y := by
    have hc : (compressQueried (Dom 1 L) Y)ᴴ = compressQueried (Dom 1 L) Y := by
      rw [compressQueried, conjTranspose_controlled]
      refine congrArg controlled (funext fun q => ?_)
      rw [conjTranspose_onCell, conjTranspose_compression]
    rw [compressedQuery, conjTranspose_mul, conjTranspose_mul, hc, Matrix.mul_assoc]
  have hconj_qo : (queryOp 1 L Y Y)ᴴ = onOuter (W := Y) (compressedQuery (Dom 1 L) Y)ᴴ := by
    ext p q
    by_cases h : p.1.2 = q.1.2
    · simp [queryOp, onOuter, h]
    · simp [queryOp, onOuter, h, Ne.symm h]
  -- Direct check on `(onOuter ... *ᵥ ket ...)`!
  have honOuter_ket (O : Op ((Dom 1 L × Y) × DB 1 L Y)) (x1 : Dom 1 L) (y1 a1 : Y) (D1 : DB 1 L Y)
      (x2 : Dom 1 L) (y2 a2 : Y) (D2 : DB 1 L Y) :
      (onOuter (W := Y) O *ᵥ ket (((x1, y1), a1), D1)) (((x2, y2), a2), D2) =
      if a2 = a1 then O ((x2, y2), D2) ((x1, y1), D1) else 0 := by
    simp [mulVec_ket, onOuter]
  rw [hconj_qo, queryOp, honOuter_ket, honOuter_ket]
  by_cases ha : a' = a
  · rw [ite_eq_left ha, ite_eq_left ha]
    have hcq_entry (x1 x2 : Dom 1 L) (y1 y2 : Y) (D1 D2 : DB 1 L Y) :
        compressedQuery (Dom 1 L) Y ((x2, y2), D2) ((x1, y1), D1) =
        if x2 = x1 then
          ∑ c : Option Y, if y2 = y1 + c.getD 0 then
            onCell x1 (compression Y) D2 (Function.update D1 x1 c) *
              onCell x1 (compression Y) (Function.update D1 x1 c) D1
          else 0
        else 0 := by
      have h1 : compressedQuery (Dom 1 L) Y ((x2, y2), D2) ((x1, y1), D1) =
          (compressedQuery (Dom 1 L) Y *ᵥ ket ((x1, y1), D1)) ((x2, y2), D2) := by
        rw [mulVec_ket]
      rw [h1, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec]
      conv_lhs => rw [compressQueried, controlled_mulVec]
      simp only [readDatabase_mulVec_local]
      have hmid : (fun D0 => (compressQueried (Dom 1 L) Y *ᵥ ket ((x1, y1), D1)) ((x2, y2 - (D0 x2).getD 0), D0)) =
          fun D0 => if x2 = x1 ∧ y2 = y1 + (D0 x2).getD 0 then onCell x1 (compression Y) D0 D1 else 0 := by
        ext D0
        rw [compressQueried, controlled_mulVec]
        by_cases hxx : x2 = x1
        · subst hxx
          by_cases hy : y2 = y1 + (D0 x2).getD 0
          · simp [hy, ket_def, mulVec, dotProduct]
          · have hy' : y2 - (D0 x2).getD 0 ≠ y1 := fun h => hy (eq_add_of_sub_eq h)
            simp [hy, hy', ket_def, mulVec, dotProduct]
        · simp [hxx, ket_def, mulVec, dotProduct]
      change (onCell x2 (compression Y) *ᵥ fun D0 =>
        (compressQueried (Dom 1 L) Y *ᵥ ket ((x1, y1), D1)) ((x2, y2 - (D0 x2).getD 0), D0)) D2 = _
      rw [hmid]
      by_cases hxx : x2 = x1
      · subst hxx
        rw [ite_eq_left rfl, onCell_mulVec]
        simp only [mulVec, dotProduct, true_and]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hy : y2 = y1 + c.getD 0
        · simp only [Function.update_self, hy, ite_true]
          by_cases hother : ∀ z, z ≠ x2 → D2 z = D1 z
          · have h1 : onCell x2 (compression Y) D2 (Function.update D1 x2 c) = compression Y (D2 x2) c := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => by rw [Function.update_of_ne hz]; exact hother z hz), Function.update_self]
            have h2 : onCell x2 (compression Y) (Function.update D2 x2 c) D1 = compression Y c (D1 x2) := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => by rw [Function.update_of_ne hz]; exact hother z hz), Function.update_self]
            have h3 : onCell x2 (compression Y) (Function.update D1 x2 c) D1 = compression Y c (D1 x2) := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => Function.update_of_ne hz ..), Function.update_self]
            rw [h1, h2, h3]
          · have h1 : onCell x2 (compression Y) D2 (Function.update D1 x2 c) = 0 := by
              have hne : ¬∀ z, z ≠ x2 → D2 z = Function.update D1 x2 c z := fun hh =>
                hother fun z hz => by simpa [Function.update_of_ne hz] using hh z hz
              simp only [onCell, Matrix.of_apply]; exact ite_eq_right hne
            have h2 : onCell x2 (compression Y) (Function.update D2 x2 c) D1 = 0 := by
              have hne : ¬∀ z, z ≠ x2 → Function.update D2 x2 c z = D1 z := fun hh =>
                hother fun z hz => by simpa [Function.update_of_ne hz] using hh z hz
              simp only [onCell, Matrix.of_apply]; exact ite_eq_right hne
            rw [h1, h2, mul_zero, zero_mul]
        · simp [Function.update_self, hy]
      · rw [ite_eq_right hxx, onCell_mulVec]
        simp [hxx, mulVec, dotProduct]
    have hconj_entry :
        (compressedQuery (Dom 1 L) Y)ᴴ ((xq', yq'), D') ((xq, yq), D) =
        if xq' = xq then
          ∑ c : Option Y, if -yq' = -yq + c.getD 0 then
            onCell xq (compression Y) D' (Function.update D xq c) *
              onCell xq (compression Y) (Function.update D xq c) D
          else 0
        else 0 := by
      have h1 : (compressedQuery (Dom 1 L) Y)ᴴ ((xq', yq'), D') ((xq, yq), D) =
          star (compressedQuery (Dom 1 L) Y ((xq, yq), D) ((xq', yq'), D')) := rfl
      rw [h1, hcq_entry xq' xq yq' yq D' D]
      by_cases hxx : xq' = xq
      · subst hxx
        rw [ite_eq_left rfl, ite_eq_left rfl, star_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have heq_y : yq = yq' + c.getD 0 ↔ -yq' = -yq + c.getD 0 := by
          constructor <;> intro h
          · rw [h]; abel
          · calc yq = yq + (-yq' + yq') := by abel
              _ = yq + ((-yq + c.getD 0) + yq') := by rw [← h]
              _ = yq' + c.getD 0 := by abel
        by_cases hy : yq = yq' + c.getD 0
        · rw [ite_eq_left hy, ite_eq_left (heq_y.1 hy), star_mul']
          have hreal (x0 : Dom 1 L) (D1 D2 : DB 1 L Y) :
              star (onCell x0 (compression Y) D1 D2) = onCell x0 (compression Y) D2 D1 := by
            have := congrFun (congrFun (conjTranspose_onCell x0 (compression Y)) D2) D1
            rw [conjTranspose_compression] at this
            simpa [conjTranspose_apply] using this
          by_cases hother : ∀ z, z ≠ xq' → D' z = D z
          · rw [hreal, hreal]
            have h1' : onCell xq' (compression Y) D' (Function.update D' xq' c) = compression Y (D' xq') c := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => by rw [Function.update_of_ne hz]), Function.update_self]
            have h2' : onCell xq' (compression Y) (Function.update D' xq' c) D = compression Y c (D xq') := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => by rw [Function.update_of_ne hz]; exact hother z hz), Function.update_self]
            have h3 : onCell xq' (compression Y) D' (Function.update D xq' c) = compression Y (D' xq') c := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => by rw [Function.update_of_ne hz]; exact hother z hz), Function.update_self]
            have h4 : onCell xq' (compression Y) (Function.update D xq' c) D = compression Y c (D xq') := by
              simp only [onCell, Matrix.of_apply]
              rw [ite_eq_left (fun z hz => by rw [Function.update_of_ne hz]), Function.update_self]
            rw [h1', h2', h3, h4, mul_comm]
          · have h1 : onCell xq' (compression Y) D' (Function.update D xq' c) = 0 := by
              have hne : ¬∀ z, z ≠ xq' → D' z = Function.update D xq' c z := fun hh =>
                hother fun z hz => by simpa [Function.update_of_ne hz] using hh z hz
              simp only [onCell, Matrix.of_apply]; exact ite_eq_right hne
            have h2 : onCell xq' (compression Y) D (Function.update D' xq' c) = 0 := by
              have hne : ¬∀ z, z ≠ xq' → D z = Function.update D' xq' c z := fun hh =>
                hother fun z hz => by have := hh z hz; rw [Function.update_of_ne hz] at this; exact this.symm
              simp only [onCell, Matrix.of_apply]; exact ite_eq_right hne
            rw [h1, h2, zero_mul, star_zero, zero_mul]
        · rw [ite_eq_right hy, ite_eq_right (mt heq_y.2 hy), star_zero]
      · rw [ite_eq_right hxx, ite_eq_right (Ne.symm hxx), star_zero]
    rw [hcq_entry xq xq' (-yq) (-yq') D D', hconj_entry]
  · rw [ite_eq_right ha, ite_eq_right ha]

omit [NeZero L] in
/-- **EXACT `ℂ`-HILBERT SHARPNESS WITNESS THEOREM (`qE = 1, q_1 = 1, q_rev = 1`):**
For EVERY `L ≥ 2` and EVERY finite `AddCommGroup Y` with `M := Fintype.card Y ≥ 2`:
On our explicit `witnessComb L Y` (1 pre-reveal query, 1 reveal, 1 post-reveal inverse query)
and explicit rank-1 adversary effect `witnessEffect L Y` (`IsEffect`):
  `p_real - p_ideal ≥ sharpBound (1 / L) - 1 / (L * (M - 1))`!
Hence:
- At **`L = 3`**: `p_real - p_ideal ≥ (2 / √3) * √(1 / 3) - 1 / (3 * (M - 1)) → 2 / 3`,
  certifying **`c*_global = 2 / √3`** with **ZERO gap**!
- At **arbitrary `L ≥ 2`**: `(p_real - p_ideal) / √(1 / L) ≥ 1 - 1 / (√L * (M - 1)) → 1`,
  certifying **`c*_asymp = 1`** with **ZERO gap**! -/
theorem witness_exact_sharpness_lower_bound (hL2 : 2 ≤ L) (hM : 2 ≤ Fintype.card Y) :
    let Ψ₀ : Ket (Adv 1 L Y Y × DB 1 L Y) := tensor (witnessStart L Y) (ket Database.empty)
    let Ξ₀ : Ket ((Adv 1 L Y Y × DB 1 L Y) × Trash 1 Y) := tensor Ψ₀ (ket (eEmpty 1 Y))
    let p_real : ℝ := ∑ τ : (witnessComb L Y).Leaf,
      expectation (witnessEffect L Y τ)
        (traceRight (ketbra (fun p => (witnessComb L Y).runReal Ψ₀ (τ, p))
                            (fun p => (witnessComb L Y).runReal Ψ₀ (τ, p))))
    let p_ideal : ℝ := ∑ τ : (witnessComb L Y).Leaf,
      expectation (witnessEffect L Y τ)
        (traceRight (traceRight (ketbra (fun q => (witnessComb L Y).runIdeal Ξ₀ ((τ, q.1), q.2))
                                        (fun q => (witnessComb L Y).runIdeal Ξ₀ ((τ, q.1), q.2)))))
    sharpBound (1 / (L : ℝ)) - 1 / ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)) ≤ p_real - p_ideal := by
  intro Ψ₀ Ξ₀ p_real p_ideal
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hMpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hM1 : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hM
    linarith
  set r : ℝ := 1 / (L : ℝ)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  set t : ℝ := Real.sqrt (4 * r - 3 * r ^ 2)
  have htpos : 0 < t := Real.sqrt_pos.2 (by nlinarith)
  have htsq : t ^ 2 = 4 * r - 3 * r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hrt : r ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  set c : ℝ := Real.sqrt ((1 - r / t) / 2)
  set s : ℝ := Real.sqrt ((1 + r / t) / 2)
  have hc_nn : 0 ≤ (1 - r / t) / 2 := by have : r / t ≤ 1 := (div_le_one htpos).2 hrt; linarith
  have hs_nn : 0 ≤ (1 + r / t) / 2 := by positivity
  have hc2 : c ^ 2 = (1 - r / t) / 2 := Real.sq_sqrt hc_nn
  have hs2 : s ^ 2 = (1 + r / t) / 2 := Real.sq_sqrt hs_nn
  have hcs : c * s = Real.sqrt (r * (1 - r)) / t := by
    rw [← Real.sqrt_mul hc_nn]
    have h1 : (1 - r / t) / 2 * ((1 + r / t) / 2) = (r * (1 - r)) / t ^ 2 := by
      have hteq : t ^ 2 - r ^ 2 = 4 * r * (1 - r) := by linarith
      field_simp [htpos.ne']
      linarith
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq htpos.le]
  -- Exact closed-form evaluation of `runReal`, `runProj`, and `runIdeal` on `witnessComb`!
  -- Define the single-cell compressed database `D_z(v*, z*) = update empty (0, v*) |z̃*>`.
  let zKet (vStar : Fin L) (zStar : Y) : Ket (DB 1 L Y) :=
    onCell (0, vStar) (compression Y) *ᵥ ket (Function.update Database.empty (0, vStar) (some zStar))
  have hzKet_norm (vStar : Fin L) (zStar : Y) : normSq (zKet vStar zStar) = 1 := by
    rw [IsIsometry.normSq_mulVec (isUnitary_compression.onCell (0, vStar)), normSq_ket]
  have hinv_act (Φ : Ket (Adv 1 L Y Y × DB 1 L Y)) :
      (negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) *ᵥ queryOp 1 L Y Y *ᵥ
        (negYOp L Y ⊗ₖ (1 : Op (DB 1 L Y))) *ᵥ Φ =
      (queryOp 1 L Y Y)ᴴ *ᵥ Φ := by
    simp only [mulVec_mulVec, ← Matrix.mul_assoc]
    rw [negYOp_conj_queryOp]
  -- Evaluate `Ψ₁ := queryOp *ᵥ Ψ₀` and apply `realRevealCell`, `idealRevealCell`, then `(queryOp)ᴴ`!
  set Ψ₁ := queryOp 1 L Y Y *ᵥ Ψ₀
  -- Crucial helper: for ANY fixed `vStar, zStar`, compute `(queryOp)ᴴ *ᵥ realRevealCell (0, vStar) zStar Ψ₁`!
  have hreal_leaf (vStar : Fin L) (zStar : Y) :
      (queryOp 1 L Y Y)ᴴ *ᵥ ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (0, vStar) zStar Ψ₁) =
      (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹ : ℝ) : ℂ) •
        tensor (witnessStart L Y) (zKet vStar zStar) := by
    -- Equivalently, apply unitary `queryOp` to both sides!
    have hq_eq : queryOp 1 L Y Y *ᵥ
        ((((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹ : ℝ) : ℂ) •
          tensor (witnessStart L Y) (zKet vStar zStar)) =
        (((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • realRevealCell (0, vStar) zStar Ψ₁ := by
      -- Prove pointwise on `((⟨0, v⟩, y), a), D`!
      ext ⟨⟨⟨⟨i, v⟩, y⟩, a⟩, D⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hsc_LM : (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.sqrt_mul hLpos.le]
      -- Compute `realRevealCell (0, vStar) zStar Ψ₁` at `(((0, v), y), a), D` using `witness_after_q1`!
      have hzKet_apply (D0 : DB 1 L Y) :
          zKet vStar zStar D0 =
            if ∀ x', x' ≠ (0, vStar) → D0 x' = none then compressedVal zStar (D0 (0, vStar)) else 0 := by
        simp only [zKet, onCell_mulVec]
        by_cases hoth : ∀ x', x' ≠ (0, vStar) → D0 x' = none
        · rw [ite_eq_left hoth]
          have hfn : (fun c => ket (Function.update Database.empty (0, vStar) (some zStar))
              (Function.update D0 (0, vStar) c)) = ket (some zStar) := by
            ext c
            by_cases hc : c = some zStar
            · subst hc
              have heq : Function.update D0 (0, vStar) (some zStar) =
                  Function.update Database.empty (0, vStar) (some zStar) := by
                ext x'; by_cases hx : x' = (0, vStar)
                · subst hx; simp
                · simp [Function.update_of_ne hx, hoth x' hx, Database.empty]
              simp [heq]
            · have hne : Function.update D0 (0, vStar) c ≠
                  Function.update Database.empty (0, vStar) (some zStar) := fun heq => hc (by
                have := congrFun heq (0, vStar); simpa using this)
              simp [ket_of_ne hne, ket_of_ne hc]
          rw [hfn]; rfl
        · rw [ite_eq_right hoth]
          have hfn : (fun c => ket (Function.update Database.empty (0, vStar) (some zStar))
              (Function.update D0 (0, vStar) c)) = 0 := by
            ext c; push Not at hoth; obtain ⟨x', hx', hDx'⟩ := hoth
            have hne : Function.update D0 (0, vStar) c ≠
                Function.update Database.empty (0, vStar) (some zStar) := fun heq => hDx' (by
              have := congrFun heq x'
              rw [Function.update_of_ne hx', Function.update_of_ne hx'] at this
              exact this)
            simp [ket_of_ne hne]
          rw [hfn, mulVec_zero]; rfl
      -- Compute LHS `queryOp *ᵥ (tensor witnessStart (zKet vStar zStar))` at `((((0, v), y), a), D)`!
      rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hLHS_act : (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (zKet vStar zStar)) ((((0, v), y), a), D) =
          (onCell (0, v) (compression Y) *ᵥ fun D' =>
            (onCell (0, v) (compression Y) *ᵥ fun D'' =>
              witnessStart L Y (((0, v), y - (D' (0, v)).getD 0), a) * zKet vStar zStar D'') D') D := by
        rw [queryOp_apply, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried,
          controlled_mulVec]
        simp only [readDatabase_mulVec_local, controlled_mulVec, tensor_apply]
      by_cases hv : v = vStar
      · -- Case `v = vStar`: cell `(0, vStar)` decompresses to `ket (some zStar)`, shifts `y ↦ y - zStar`, recompresses!
        subst hv
        have hLHS_eval : (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (zKet v zStar)) ((((0, v), y), a), D) =
            witnessStart L Y (((0, v), y - zStar), a) * zKet v zStar D := by
          rw [hLHS_act]
          have hmid (D' : DB 1 L Y) :
              (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                witnessStart L Y (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') D' =
              witnessStart L Y (((0, v), y - zStar), a) *
                ket (Function.update Database.empty (0, v) (some zStar)) D' := by
            have hsm : (fun D'' => witnessStart L Y (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') =
                witnessStart L Y (((0, v), y - (D' (0, v)).getD 0), a) • zKet v zStar := rfl
            rw [hsm, mulVec_smul, Pi.smul_apply, smul_eq_mul]
            dsimp only [zKet]
            rw [mulVec_mulVec, onCell_mul, compression_mul_self, onCell_one, one_mulVec]
            by_cases hD' : D' = Function.update Database.empty (0, v) (some zStar)
            · subst hD'; simp
            · simp [ket_of_ne hD']
          have hfn : (fun D' => (onCell (0, v) (compression Y) *ᵥ fun D'' =>
              witnessStart L Y (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') D') =
              witnessStart L Y (((0, v), y - zStar), a) •
                ket (Function.update Database.empty (0, v) (some zStar)) := funext hmid
          rw [hfn, mulVec_smul]; rfl
        -- Now evaluate RHS `realRevealCell (0, v) zStar Ψ₁` at `((((0, v), y), a), D)`!
        have hRHS_eval : realRevealCell (0, v) zStar Ψ₁ ((((0, v), y), a), D) =
            (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) *
              (witnessStart L Y (((0, v), y - zStar), a) * zKet v zStar D) := by
          simp only [realRevealCell, onCell_mulVec_update, hzKet_apply]
          by_cases hoth : ∀ x', x' ≠ (0, v) → D x' = none
          · rw [ite_eq_left hoth]
            have hvec : (fun c => Ψ₁ ((((0, v), y), a), Function.update D (0, v) c)) =
                fun c => match c with
                  | none => 0
                  | some h => ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) *
                      qPerp Y (y - h) a := by
              ext c
              have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, v) c)
              change Ψ₁ ((((0, v), y), a), Function.update D (0, v) c) = _ at hw
              dsimp only at hw
              rw [hw, Function.update_self]
              have hoth' : ∀ x' : Dom 1 L, x' ≠ (0, v) → Function.update D (0, v) c x' = none := fun x' hx' => by
                rw [Function.update_of_ne hx']; exact hoth x' hx'
              cases c with
              | none => rfl
              | some h => exact ite_eq_left hoth'
            -- `compression Y` fixes this vector since it is 0 at `none` and orthogonal to `uniformCell Y`!
            have hg_orth : braket (uniformCell Y) (fun c => Ψ₁ ((((0, v), y), a), Function.update D (0, v) c)) = 0 := by
              rw [hvec, braket_uniformCell, braket_def]
              trans ((((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ)) *
                  ∑ h : Y, qPerp Y (y - h) a
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
                simp [uniformKet]; ring
              · have hsum0 : ∑ h : Y, qPerp Y (y - h) a = 0 := by
                  let e : Y ≃ Y := Equiv.subLeft y
                  exact (e.sum_comp fun u => qPerp Y u a).trans (qPerp_sum_left Y a)
                rw [hsum0, mul_zero]
            have hg_none : Ψ₁ ((((0, v), y), a), Function.update D (0, v) none) = 0 :=
              congrFun hvec none
            rw [compression_mulVec, hg_none, hg_orth, sub_self, zero_smul, sub_zero]
            rw [congrFun hvec (some zStar)]
            simp only [witnessStart]
            have hsc : (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) =
                (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← mul_inv]
              congr 1; congr 1
              rw [← Real.sqrt_mul hMpos.le]
              congr 1; ring
            rw [hsc]; ring
          · rw [ite_eq_right hoth, mul_zero, mul_zero]
            have hvec : (fun c => Ψ₁ ((((0, v), y), a), Function.update D (0, v) c)) = 0 := by
              ext c
              have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, v) c)
              change Ψ₁ ((((0, v), y), a), Function.update D (0, v) c) = _ at hw
              dsimp only at hw
              rw [hw, Function.update_self]
              have hnot' : ¬∀ x' : Dom 1 L, x' ≠ (0, v) → Function.update D (0, v) c x' = none := fun hh =>
                hoth fun x' hx' => by simpa [Function.update_of_ne hx'] using hh x' hx'
              cases c with
              | none => rfl
              | some h => exact ite_eq_right hnot'
            rw [hvec, mulVec_zero]; simp
        rw [hLHS_eval, hRHS_eval, hsc_LM]; ring
      · -- Case `v ≠ vStar`: cell `(0, v)` and cell `(0, vStar)` are DISJOINT!
        have hne_dom : ((0 : Fin 1), v) ≠ ((0 : Fin 1), vStar) := fun h => hv (congrArg Prod.snd h)
        -- Both sides vanish unless ALL cells outside `{(0, v), (0, vStar)}` are `none` AND `D (0, v) = some h`!
        have hLHS_eval : (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (zKet vStar zStar)) ((((0, v), y), a), D) =
            compressedVal zStar (D (0, vStar)) *
              (match D (0, v) with
               | none => 0
               | some h =>
                   if ∀ x', x' ≠ (0, v) → x' ≠ (0, vStar) → D x' = none then
                     ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) *
                       qPerp Y (y - h) a
                   else 0) := by
          rw [hLHS_act]
          by_cases hoth : ∀ x', x' ≠ (0, v) → x' ≠ (0, vStar) → D x' = none
          · have hupd_z (c : Option Y) :
                (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                  witnessStart L Y (((0, v), y - c.getD 0), a) * zKet vStar zStar D'')
                  (Function.update D (0, v) c) =
                compressedVal zStar (D (0, vStar)) *
                  (witnessStart L Y (((0, v), y - c.getD 0), a) * uniformCell Y c) := by
              rw [onCell_mulVec_update]
              have hvec : (fun c' => witnessStart L Y (((0, v), y - c.getD 0), a) *
                  zKet vStar zStar (Function.update D (0, v) c')) =
                  (compressedVal zStar (D (0, vStar)) * witnessStart L Y (((0, v), y - c.getD 0), a)) • ket none := by
                ext c'
                rw [hzKet_apply]
                simp only [Function.update_of_ne (Ne.symm hne_dom)]
                cases c' with
                | none =>
                  have ha' : ∀ x', x' ≠ (0, vStar) → Function.update D (0, v) none x' = none := by
                    intro x' hx'; by_cases hxv : x' = (0, v)
                    · subst hxv; simp
                    · rw [Function.update_of_ne hxv]; exact hoth x' hxv hx'
                  rw [ite_eq_left ha']; simp [mul_comm]
                | some h =>
                  have ha' : ¬∀ x', x' ≠ (0, vStar) → Function.update D (0, v) (some h) x' = none := fun hh => by
                    have := hh (0, v) hne_dom; simp at this
                  rw [ite_eq_right ha']; simp [ket_of_ne (Option.some_ne_none h)]
              rw [hvec, mulVec_smul, compression_mulVec_none, Pi.smul_apply, smul_eq_mul, mul_assoc]
            rw [onCell_mulVec]
            simp only [Function.update_self]
            have hfn : (fun c => (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                witnessStart L Y (((0, v), y - c.getD 0), a) * zKet vStar zStar D'')
                (Function.update D (0, v) c)) =
                compressedVal zStar (D (0, vStar)) •
                  fun c => witnessStart L Y (((0, v), y - c.getD 0), a) * uniformCell Y c :=
              funext hupd_z
            rw [hfn, mulVec_smul, Pi.smul_apply, smul_eq_mul]
            congr 1
            set g : Ket (Option Y) := fun c => witnessStart L Y (((0, v), y - c.getD 0), a) * uniformCell Y c
            have hg_none : g none = 0 := by simp [g]
            have hg_orth : braket (uniformCell Y) g = 0 := by
              rw [braket_uniformCell, braket_def]
              simp only [g, uniformCell_some, Option.getD_some, witnessStart, uniformKet]
              trans ((((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) *
                  ((((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ))) *
                  ∑ h : Y, qPerp Y (y - h) a
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
                simp; ring
              · have hsum0 : ∑ h : Y, qPerp Y (y - h) a = 0 := by
                  let e : Y ≃ Y := Equiv.subLeft y
                  exact (e.sum_comp fun u => qPerp Y u a).trans (qPerp_sum_left Y a)
                rw [hsum0, mul_zero]
            rw [compression_mulVec, hg_none, hg_orth, sub_self, zero_smul, sub_zero]
            cases hDv : D (0, v) with
            | none => simp [g]
            | some h =>
              simp only [g, uniformCell_some, Option.getD_some, witnessStart, uniformKet]
              rw [ite_eq_left hoth]
              have hsc : (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) =
                  (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, ← mul_inv]
                congr 1; congr 1; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
              calc
                ((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) * qPerp Y (y - h) a *
                    ((Real.sqrt (Fintype.card Y))⁻¹ : ℝ)
                  = ((((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) *
                      (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)) * qPerp Y (y - h) a := by ring
                _ = _ := by rw [hsc]
          · have hzero : (fun c => (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                witnessStart L Y (((0, v), y - c.getD 0), a) * zKet vStar zStar D'')
                (Function.update D (0, v) c)) = 0 := by
              ext c; rw [onCell_mulVec_update]
              have h0 : (fun c' => witnessStart L Y (((0, v), y - c.getD 0), a) *
                  zKet vStar zStar (Function.update D (0, v) c')) = 0 := by
                ext c'; rw [hzKet_apply]
                push Not at hoth; obtain ⟨x', hxv, hxvS, hDx'⟩ := hoth
                have hnot : ¬∀ z, z ≠ (0, vStar) → Function.update D (0, v) c' z = none := fun hh =>
                  hDx' (by simpa [Function.update_of_ne hxv] using hh x' hxvS)
                rw [ite_eq_right hnot]; simp
              rw [h0, mulVec_zero]
            rw [onCell_mulVec]
            simp only [Function.update_self]
            rw [hzero, mulVec_zero, Pi.zero_apply]
            cases hDv : D (0, v) with
            | none => simp
            | some h => dsimp only; rw [ite_eq_right hoth, mul_zero]
        -- Compute RHS `realRevealCell (0, vStar) zStar Ψ₁` at `((((0, v), y), a), D)`!
        have hRHS_eval : realRevealCell (0, vStar) zStar Ψ₁ ((((0, v), y), a), D) =
            (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) *
              (compressedVal zStar (D (0, vStar)) *
                (match D (0, v) with
                 | none => 0
                 | some h =>
                     if ∀ x', x' ≠ (0, v) → x' ≠ (0, vStar) → D x' = none then
                       ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) *
                         qPerp Y (y - h) a
                     else 0)) := by
          simp only [realRevealCell, onCell_mulVec_update]
          -- At cell `(0, vStar)`, `Ψ₁` is ONLY nonzero at `c = none` (since `v ≠ vStar`)!
          have hvec : (fun c => Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) c)) =
              Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) none) • ket none := by
            ext c
            cases c with
            | none => simp
            | some h' =>
              have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, vStar) (some h'))
              change Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) (some h')) = _ at hw
              dsimp only at hw
              have hnot : ¬∀ x' : Dom 1 L, x' ≠ (0, v) → Function.update D (0, vStar) (some h') x' = none := fun hh => by
                have := hh (0, vStar) (Ne.symm hne_dom); simp at this
              rw [hw, Pi.smul_apply, ket_of_ne (Option.some_ne_none h'), smul_zero]
              cases Function.update D (0, vStar) (some h') (0, v) with
              | none => rfl
              | some _ => exact ite_eq_right hnot
          rw [hvec, mulVec_smul, compression_mulVec_none, Pi.smul_apply, smul_eq_mul, uniformCell_some,
            uniformKet]
          have hw0 := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, vStar) none)
          change Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) none) = _ at hw0
          dsimp only at hw0
          rw [Function.update_of_ne hne_dom] at hw0
          have hiff : (∀ x' : Dom 1 L, x' ≠ (0, v) → Function.update D (0, vStar) none x' = none) ↔
              (∀ x' : Dom 1 L, x' ≠ (0, v) → x' ≠ (0, vStar) → D x' = none) := by
            constructor
            · intro hh x' h1 h2; simpa [Function.update_of_ne h2] using hh x' h1
            · intro hh x' h1
              by_cases h2 : x' = (0, vStar)
              · subst h2; simp
              · rw [Function.update_of_ne h2]; exact hh x' h1 h2
          rw [hw0]
          simp only [hiff]
          cases D (0, v) <;> ring
        rw [hLHS_eval, hRHS_eval, hsc_LM]; ring
    rw [← hq_eq, mulVec_mulVec, isUnitary_queryOp.conjTranspose_mul, one_mulVec]
  -- Similarly compute the Ideal-World trash slices `e = eEmpty` and `e = update eEmpty 0 (some h)`!
  -- Define `shiftStart (vStar : Fin L) (δ : Y)` (supported on `v = vStar`, shifting `y ↦ y + δ`):
  let vEqVec (vStar : Fin L) (δ : Y) : Ket (Adv 1 L Y Y) := fun p =>
    if p.1.1.2 = vStar then
      ((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) * qPerp Y (p.1.2 + δ) p.2
    else 0
  let vNeVec (vStar : Fin L) : Ket (Adv 1 L Y Y) := fun p =>
    if p.1.1.2 = vStar then 0 else witnessStart L Y p
  have hideal_leaf (vStar : Fin L) (zStar : Y) (e : Trash 1 Y) :
      (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e)) =
      match e 0 with
      | none =>
          (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹ : ℝ) : ℂ) •
            tensor (vNeVec vStar) (zKet vStar zStar)
      | some h =>
          (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) •
            tensor (vEqVec vStar (zStar - h)) (zKet vStar zStar) := by
    -- Unfold `runIdeal` on `witnessComb`!
    have hrun_eq : (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e)) =
        (queryOp 1 L Y Y)ᴴ *ᵥ (fun p =>
          ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • idealRevealCell 0 vStar zStar
            (queryOp 1 L Y Y ⊗ₖ (1 : Op (Trash 1 Y)) *ᵥ Ξ₀)) (p, e)) := by
      -- Since all steps after `reveal` act as `A ⊗ₖ 1_Trash` on the `e`-slice!
      have hkr (A : Op (Adv 1 L Y Y × DB 1 L Y)) (Ξ : Ket ((Adv 1 L Y Y × DB 1 L Y) × Trash 1 Y)) :
          (fun p => (A ⊗ₖ (1 : Op (Trash 1 Y)) *ᵥ Ξ) (p, e)) = A *ᵥ fun p => Ξ (p, e) := by
        ext p; rw [kronecker_one_mulVec]
      simp only [witnessComb, CombStep.runIdeal, hkr]
      exact hinv_act _
    rw [hrun_eq]
    have hslice_q1 (p : Adv 1 L Y Y × DB 1 L Y) (e' : Trash 1 Y) :
        (queryOp 1 L Y Y ⊗ₖ (1 : Op (Trash 1 Y)) *ᵥ Ξ₀) (p, e') =
        if e' = eEmpty 1 Y then Ψ₁ p else 0 := by
      rw [kronecker_one_mulVec]
      by_cases he : e' = eEmpty 1 Y
      · subst he
        have hfn : (fun p' => Ξ₀ (p', eEmpty 1 Y)) = Ψ₀ := by ext p'; simp [Ξ₀, tensor_apply]
        rw [ite_eq_left rfl, hfn]
      · have hfn : (fun p' => Ξ₀ (p', e')) = 0 := by ext p'; simp [Ξ₀, tensor_apply, ket_of_ne he]
        rw [ite_eq_right he, hfn, mulVec_zero]; rfl
    have he_upd : Function.update e 0 none = eEmpty 1 Y := by
      ext i; fin_cases i; simp [eEmpty]
    -- Apply `queryOp` to both sides and verify pointwise!
    have hq_check : queryOp 1 L Y Y *ᵥ
        (match e 0 with
         | none => (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹ : ℝ) : ℂ) •
             tensor (vNeVec vStar) (zKet vStar zStar)
         | some h => (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) •
             tensor (vEqVec vStar (zStar - h)) (zKet vStar zStar)) =
        fun p => ((((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) • idealRevealCell 0 vStar zStar
          (queryOp 1 L Y Y ⊗ₖ (1 : Op (Trash 1 Y)) *ᵥ Ξ₀)) (p, e) := by
      ext ⟨⟨⟨⟨i, v⟩, y⟩, a⟩, D⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Pi.smul_apply, smul_eq_mul, idealRevealCell, hslice_q1, he_upd, ite_true]
      have hzKet_apply (D0 : DB 1 L Y) :
          zKet vStar zStar D0 =
            if ∀ x', x' ≠ (0, vStar) → D0 x' = none then compressedVal zStar (D0 (0, vStar)) else 0 := by
        simp only [zKet, onCell_mulVec]
        by_cases hoth : ∀ x', x' ≠ (0, vStar) → D0 x' = none
        · rw [ite_eq_left hoth]
          have hfn : (fun c => ket (Function.update Database.empty (0, vStar) (some zStar))
              (Function.update D0 (0, vStar) c)) = ket (some zStar) := by
            ext c
            by_cases hc : c = some zStar
            · subst hc
              have heq : Function.update D0 (0, vStar) (some zStar) =
                  Function.update Database.empty (0, vStar) (some zStar) := by
                ext x'; by_cases hx : x' = (0, vStar)
                · subst hx; simp
                · simp [Function.update_of_ne hx, hoth x' hx, Database.empty]
              simp [heq]
            · have hne : Function.update D0 (0, vStar) c ≠
                  Function.update Database.empty (0, vStar) (some zStar) := fun heq => hc (by
                have := congrFun heq (0, vStar); simpa using this)
              simp [ket_of_ne hne, ket_of_ne hc]
          rw [hfn]; rfl
        · rw [ite_eq_right hoth]
          have hfn : (fun c => ket (Function.update Database.empty (0, vStar) (some zStar))
              (Function.update D0 (0, vStar) c)) = 0 := by
            ext c; push Not at hoth; obtain ⟨x', hx', hDx'⟩ := hoth
            have hne : Function.update D0 (0, vStar) c ≠
                Function.update Database.empty (0, vStar) (some zStar) := fun heq => hDx' (by
              have := congrFun heq x'
              rw [Function.update_of_ne hx', Function.update_of_ne hx'] at this
              exact this)
            simp [ket_of_ne hne]
          rw [hfn, mulVec_zero]; rfl
      cases he0 : e 0 with
      | none =>
        -- `e 0 = none`: matches `vNeVec vStar` (zero on `v = vStar`, identical to Real on `v ≠ vStar`)!
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hact : (queryOp 1 L Y Y *ᵥ tensor (vNeVec vStar) (zKet vStar zStar)) ((((0, v), y), a), D) =
            (onCell (0, v) (compression Y) *ᵥ fun D' =>
              (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                vNeVec vStar (((0, v), y - (D' (0, v)).getD 0), a) * zKet vStar zStar D'') D') D := by
          rw [queryOp_apply, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried,
            controlled_mulVec]
          simp only [readDatabase_mulVec_local, controlled_mulVec, tensor_apply]
        by_cases hv : v = vStar
        · subst hv
          have hzeroL : (queryOp 1 L Y Y *ᵥ tensor (vNeVec v) (zKet v zStar)) ((((0, v), y), a), D) = 0 := by
            rw [hact]
            have h0 : (fun D' => (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                vNeVec v (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') D') = 0 := by
              ext D'
              have h00 : (fun D'' => vNeVec v (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') = 0 := by
                ext D''; simp [vNeVec]
              rw [h00, mulVec_zero]
            rw [h0, mulVec_zero]; rfl
          have hzeroR : Ψ₁ ((((0, v), y), a), Function.update D (0, v) none) = 0 := by
            have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, v) none)
            simpa using hw
          rw [hzeroL, hzeroR]; simp
        · -- `v ≠ vStar`: identical to `realRevealCell` calculation!
          have hne_dom : ((0 : Fin 1), v) ≠ ((0 : Fin 1), vStar) := fun h => hv (congrArg Prod.snd h)
          have hL_eq : (queryOp 1 L Y Y *ᵥ tensor (vNeVec vStar) (zKet vStar zStar)) ((((0, v), y), a), D) =
              (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (zKet vStar zStar)) ((((0, v), y), a), D) := by
            rw [hact]
            have h1 : (queryOp 1 L Y Y *ᵥ tensor (witnessStart L Y) (zKet vStar zStar)) ((((0, v), y), a), D) =
                (onCell (0, v) (compression Y) *ᵥ fun D' =>
                  (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                    witnessStart L Y (((0, v), y - (D' (0, v)).getD 0), a) * zKet vStar zStar D'') D') D := by
              rw [queryOp_apply, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried,
                controlled_mulVec]
              simp only [readDatabase_mulVec_local, controlled_mulVec, tensor_apply]
            rw [h1]
            congr 1; ext D'; congr 1; ext D''
            simp [vNeVec, hv]
          have hR_eq : uniformKet Y zStar * Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) none) *
                compressedVal zStar (D (0, vStar)) =
              realRevealCell (0, vStar) zStar Ψ₁ ((((0, v), y), a), D) := by
            simp only [realRevealCell, onCell_mulVec_update]
            have hvec : (fun c => Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) c)) =
                Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) none) • ket none := by
              ext c; cases c with
              | none => simp
              | some h' =>
                have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, vStar) (some h'))
                have hnot : ¬∀ x' : Dom 1 L, x' ≠ (0, v) → Function.update D (0, vStar) (some h') x' = none := fun hh => by
                  have := hh (0, vStar) (Ne.symm hne_dom); simp at this
                change Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) (some h')) = _ at hw
                dsimp only at hw
                rw [hw, Pi.smul_apply, ket_of_ne (Option.some_ne_none h'), smul_zero]
                cases Function.update D (0, vStar) (some h') (0, v) with
                | none => rfl
                | some _ => exact ite_eq_right hnot
            rw [hvec, mulVec_smul, compression_mulVec_none, Pi.smul_apply, smul_eq_mul, uniformCell_some]
            ring
          rw [hL_eq, hR_eq]
          have hreal_pt := congrFun (congrArg (fun f => queryOp 1 L Y Y *ᵥ f) (hreal_leaf vStar zStar))
            ((((0, v), y), a), D)
          rw [mulVec_mulVec, isUnitary_queryOp.mul_conjTranspose, one_mulVec] at hreal_pt
          simpa [mulVec_smul] using hreal_pt.symm
      | some h =>
        -- `e 0 = some h`: supported ONLY on `v = vStar` with shifted amplitude `qPerp (y + zStar - h) a`!
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hact : (queryOp 1 L Y Y *ᵥ tensor (vEqVec vStar (zStar - h)) (zKet vStar zStar)) ((((0, v), y), a), D) =
            (onCell (0, v) (compression Y) *ᵥ fun D' =>
              (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                vEqVec vStar (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) * zKet vStar zStar D'') D') D := by
          rw [queryOp_apply, compressedQuery, ← mulVec_mulVec, ← mulVec_mulVec, compressQueried,
            controlled_mulVec]
          simp only [readDatabase_mulVec_local, controlled_mulVec, tensor_apply]
        by_cases hv : v = vStar
        · subst hv
          have hLHS_eval : (queryOp 1 L Y Y *ᵥ tensor (vEqVec v (zStar - h)) (zKet v zStar)) ((((0, v), y), a), D) =
              vEqVec v (zStar - h) (((0, v), y - zStar), a) * zKet v zStar D := by
            rw [hact]
            have hmid (D' : DB 1 L Y) :
                (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                  vEqVec v (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') D' =
                vEqVec v (zStar - h) (((0, v), y - zStar), a) *
                  ket (Function.update Database.empty (0, v) (some zStar)) D' := by
              have hsm : (fun D'' => vEqVec v (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') =
                  vEqVec v (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) • zKet v zStar := rfl
              rw [hsm, mulVec_smul, Pi.smul_apply, smul_eq_mul]
              dsimp only [zKet]
              rw [mulVec_mulVec, onCell_mul, compression_mul_self, onCell_one, one_mulVec]
              by_cases hD' : D' = Function.update Database.empty (0, v) (some zStar)
              · subst hD'; simp
              · simp [ket_of_ne hD']
            have hfn : (fun D' => (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                vEqVec v (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) * zKet v zStar D'') D') =
                vEqVec v (zStar - h) (((0, v), y - zStar), a) •
                  ket (Function.update Database.empty (0, v) (some zStar)) := funext hmid
            rw [hfn, mulVec_smul]; rfl
          rw [hLHS_eval, hzKet_apply]
          have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, v) (some h))
          change Ψ₁ ((((0, v), y), a), Function.update D (0, v) (some h)) = _ at hw
          rw [hw]
          dsimp only
          rw [Function.update_self]
          have hiff : (∀ x', x' ≠ (0, v) → Function.update D (0, v) (some h) x' = none) ↔
              (∀ x', x' ≠ (0, v) → D x' = none) := by
            constructor <;> intro hh x' hx'
            · simpa [Function.update_of_ne hx'] using hh x' hx'
            · rw [Function.update_of_ne hx']; exact hh x' hx'
          simp only [hiff]
          by_cases hoth : ∀ x', x' ≠ (0, v) → D x' = none
          · rw [ite_eq_left hoth, ite_eq_left hoth]
            simp only [vEqVec, ite_true, uniformKet]
            have hshift : y - zStar + (zStar - h) = y - h := by abel
            rw [hshift]
            have hsc : (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) =
                (((Real.sqrt (L : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Fintype.card Y : ℝ))⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
                ← mul_inv, ← mul_inv]
              congr 1; congr 1
              rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
              congr 1; ring
            calc
              ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) ^ 2))⁻¹ : ℝ) *
                  (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) * qPerp Y (y - h) a *
                    compressedVal zStar (D (0, v)))
                = ((((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ)) *
                    qPerp Y (y - h) a * compressedVal zStar (D (0, v)) := by ring
              _ = _ := by rw [hsc]; ring
          · rw [ite_eq_right hoth, ite_eq_right hoth]; simp
        · have hne_dom : ((0 : Fin 1), v) ≠ ((0 : Fin 1), vStar) := fun hh => hv (congrArg Prod.snd hh)
          have hzeroL : (queryOp 1 L Y Y *ᵥ tensor (vEqVec vStar (zStar - h)) (zKet vStar zStar)) ((((0, v), y), a), D) = 0 := by
            rw [hact]
            have h0 : (fun D' => (onCell (0, v) (compression Y) *ᵥ fun D'' =>
                vEqVec vStar (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) * zKet vStar zStar D'') D') = 0 := by
              ext D'
              have h00 : (fun D'' => vEqVec vStar (zStar - h) (((0, v), y - (D' (0, v)).getD 0), a) * zKet vStar zStar D'') = 0 := by
                ext D''; simp [vEqVec, hv]
              rw [h00, mulVec_zero]
            rw [h0, mulVec_zero]; rfl
          have hzeroR : Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) (some h)) = 0 := by
            have hw := witness_after_q1 L Y ((((0, v), y), a), Function.update D (0, vStar) (some h))
            have hnot : ¬∀ x' : Dom 1 L, x' ≠ (0, v) → Function.update D (0, vStar) (some h) x' = none := fun hh => by
              have := hh (0, vStar) (Ne.symm hne_dom); simp at this
            change Ψ₁ ((((0, v), y), a), Function.update D (0, vStar) (some h)) = _ at hw
            dsimp only at hw
            rw [hw]
            cases Function.update D (0, vStar) (some h) (0, v) with
            | none => rfl
            | some _ => exact ite_eq_right hnot
          rw [hzeroL, hzeroR]; simp
    rw [← hq_check, mulVec_mulVec, isUnitary_queryOp.conjTranspose_mul, one_mulVec]
  -- Now evaluate `p_real` and `p_ideal` explicitly using `hreal_leaf` and `hideal_leaf`!
  -- Key helper: `expectation (ketbra φ φ) (traceRight (ketbra (tensor u v) (tensor u v))) = ‖braket φ u‖² * normSq v`!
  have hexp_tensor (φ u : Ket (Adv 1 L Y Y)) (v : Ket (DB 1 L Y)) (sc : ℝ) :
      expectation (ketbra φ φ) (traceRight (ketbra ((sc : ℂ) • tensor u v) ((sc : ℂ) • tensor u v))) =
      sc ^ 2 * ‖braket φ u‖ ^ 2 * normSq v := by
    have htr : traceRight (ketbra ((sc : ℂ) • tensor u v) ((sc : ℂ) • tensor u v)) =
        ((sc ^ 2 * normSq v : ℝ) : ℂ) • ketbra u u := by
      ext a1 a2
      simp only [traceRight, of_apply, ketbra_apply, Pi.smul_apply, smul_eq_mul, tensor_apply,
        Matrix.smul_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
      have hpull : ∑ D : DB 1 L Y, (sc : ℂ) * (u a1 * v D) * ((sc : ℂ) * (star (u a2) * star (v D))) =
          ((sc : ℂ) * (sc : ℂ)) * (∑ D : DB 1 L Y, v D * star (v D)) * (u a1 * star (u a2)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun D _ => by ring
      change ∑ D : DB 1 L Y, (sc : ℂ) * (u a1 * v D) * ((sc : ℂ) * (star (u a2) * star (v D))) =
        ((sc ^ 2 * normSq v : ℝ) : ℂ) * (u a1 * star (u a2))
      rw [hpull]
      have hnv : ∑ D : DB 1 L Y, v D * star (v D) = (normSq v : ℂ) := by
        rw [← braket_self, braket_def]
        refine Finset.sum_congr rfl fun D _ => mul_comm _ _
      rw [hnv]; push_cast; ring
    rw [htr, expectation, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hkk : (ketbra φ φ * ketbra u u).trace.re = ‖braket φ u‖ ^ 2 := by
      rw [mul_ketbra, ketbra_mulVec, trace_ketbra, braket_smul_right, ← star_braket φ u,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hkk]; ring
  -- Compute exact inner products of `witnessVec L Y vStar` with `witnessStart`, `vNeVec`, and `vEqVec`!
  have hqsum : ∑ y : Y, ∑ a : Y, star (qPerp Y y a) * qPerp Y y a = (((Fintype.card Y : ℝ) - 1 : ℝ) : ℂ) := by
    simpa using qPerp_inner_shift Y 0
  have hbr_ne (vStar : Fin L) :
      braket (witnessVec L Y vStar) (vNeVec vStar) = (c * Real.sqrt (1 - r) : ℝ) := by
    rw [braket_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vStar)]
    have hvEq : ∑ y : Y, ∑ a : Y, star (witnessVec L Y vStar (((0, vStar), y), a)) *
        vNeVec vStar (((0, vStar), y), a) = 0 := by simp [vNeVec]
    rw [hvEq, zero_add]
    have hvNe : ∀ v ∈ Finset.univ.erase vStar,
        ∑ y : Y, ∑ a : Y, star (witnessVec L Y vStar (((0, v), y), a)) *
          vNeVec vStar (((0, v), y), a) =
        ((c * Real.sqrt (1 - r) / ((L : ℝ) - 1) : ℝ) : ℂ) := by
      intro v hv
      have hne : v ≠ vStar := (Finset.mem_erase.1 hv).1
      have hpt (y a : Y) : star (witnessVec L Y vStar (((0, v), y), a)) *
          vNeVec vStar (((0, v), y), a) =
          (((c / Real.sqrt (((L : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1))) *
            (Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) *
            (star (qPerp Y y a) * qPerp Y y a) := by
        have hwv : witnessVec L Y vStar (((0, v), y), a) =
            ((c / Real.sqrt (((L : ℝ) - 1) * ((Fintype.card Y : ℝ) - 1)) : ℝ) : ℂ) * qPerp Y y a := by
          dsimp only [witnessVec]; rw [ite_eq_right hne]
        rw [hwv]; simp only [vNeVec, witnessStart, ite_eq_right hne, star_mul', Complex.star_def,
          Complex.conj_ofReal]; push_cast; ring
      simp_rw [hpt, ← Finset.mul_sum, hqsum, ← Complex.ofReal_mul]
      congr 1
      have h1mr : 1 - r = ((L : ℝ) - 1) / (L : ℝ) := by simp [r]; field_simp [hLpos.ne']
      rw [h1mr, Real.sqrt_div hL1.le, Real.sqrt_mul hL1.le, Real.sqrt_mul hLpos.le]
      have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
      have hsqL1 : Real.sqrt ((L : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hL1).ne'
      have hsqM1 : Real.sqrt ((Fintype.card Y : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hM1).ne'
      field_simp [hsqL, hsqL1, hsqM1, hL1.ne']
      rw [Real.sq_sqrt hL1.le, Real.sq_sqrt hM1.le]
    rw [Finset.sum_congr rfl hvNe, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ vStar),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL1nat : 1 ≤ L := by omega
    have hcard : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1nat, Nat.cast_one]
    rw [← Complex.ofReal_natCast, hcard, ← Complex.ofReal_mul, mul_div_cancel₀ _ hL1.ne']
  have hbr_eq (vStar : Fin L) (δ : Y) :
      braket (witnessVec L Y vStar) (vEqVec vStar δ) =
      if δ = 0 then ((s * Real.sqrt r : ℝ) : ℂ) else ((-s * Real.sqrt r / ((Fintype.card Y : ℝ) - 1) : ℝ) : ℂ) := by
    rw [braket_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ vStar)]
    have hvNe : ∑ v ∈ Finset.univ.erase vStar, ∑ y : Y, ∑ a : Y,
        star (witnessVec L Y vStar (((0, v), y), a)) * vEqVec vStar δ (((0, v), y), a) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hne : v ≠ vStar := (Finset.mem_erase.1 hv).1
      simp [vEqVec, hne]
    rw [hvNe, add_zero]
    have hpt (y a : Y) : star (witnessVec L Y vStar (((0, vStar), y), a)) *
        vEqVec vStar δ (((0, vStar), y), a) =
        (((s / Real.sqrt ((Fintype.card Y : ℝ) - 1)) *
          (Real.sqrt ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)))⁻¹ : ℝ) : ℂ) *
          (star (qPerp Y y a) * qPerp Y (y - (-δ)) a) := by
      have hwv : witnessVec L Y vStar (((0, vStar), y), a) =
          ((s / Real.sqrt ((Fintype.card Y : ℝ) - 1) : ℝ) : ℂ) * qPerp Y y a := by
        dsimp only [witnessVec]; rw [ite_eq_left rfl]
      rw [hwv]; simp only [vEqVec, ite_true, sub_neg_eq_add, star_mul', Complex.star_def,
        Complex.conj_ofReal]; push_cast; ring
    simp_rw [hpt, ← Finset.mul_sum, qPerp_inner_shift Y (-δ)]
    have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
    have hsqM1 : Real.sqrt ((Fintype.card Y : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.2 hM1).ne'
    have hr_sq : Real.sqrt r = (Real.sqrt L)⁻¹ := by
      simp [r]
    by_cases hδ : δ = 0
    · subst hδ; simp only [neg_zero, ite_true]
      rw [← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_mul hLpos.le, hr_sq]
      field_simp [hsqL, hsqM1]
      rw [Real.sq_sqrt hM1.le]
    · have hneg : -δ ≠ 0 := neg_ne_zero.2 hδ
      rw [ite_eq_right hneg, ite_eq_right hδ]
      have h1 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
      rw [h1, ← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_mul hLpos.le, hr_sq]
      field_simp [hsqL, hsqM1, hM1.ne']
      rw [Real.sq_sqrt hM1.le]
  have hbr_real (vStar : Fin L) :
      braket (witnessVec L Y vStar) (witnessStart L Y) = ((c * Real.sqrt (1 - r) + s * Real.sqrt r : ℝ) : ℂ) := by
    have hsplit : witnessStart L Y = vNeVec vStar + vEqVec vStar 0 := by
      ext ⟨⟨⟨i, v⟩, y⟩, a⟩
      fin_cases i
      by_cases hv : v = vStar <;> simp [vNeVec, vEqVec, witnessStart, hv]
    rw [hsplit, braket_add_right, hbr_ne vStar, hbr_eq vStar 0, ite_eq_left rfl]
    push_cast; ring
  -- Evaluate `p_real`!
  have hp_real_eq : p_real = (c * Real.sqrt (1 - r) + s * Real.sqrt r) ^ 2 := by
    have hleaf_eq (vStar : Fin L) (zStar : Y) :
        (fun p => (witnessComb L Y).runReal Ψ₀ (⟨(vStar, zStar), ()⟩, p)) =
        (((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹ : ℝ) : ℂ) •
          tensor (witnessStart L Y) (zKet vStar zStar) := by
      simp only [witnessComb, CombStep.runReal]
      rw [hinv_act]
      exact hreal_leaf vStar zStar
    have hsum : p_real = ∑ _p : Fin L × Y,
        ((Real.sqrt ((L : ℝ) * (Fintype.card Y : ℝ)))⁻¹) ^ 2 *
          (c * Real.sqrt (1 - r) + s * Real.sqrt r) ^ 2 := by
      change ∑ τ : (Σ _p : Fin L × Y, Unit),
          expectation (witnessEffect L Y τ)
            (traceRight (ketbra (fun p => (witnessComb L Y).runReal Ψ₀ (τ, p))
                                (fun p => (witnessComb L Y).runReal Ψ₀ (τ, p)))) = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨vStar, zStar⟩
      rw [Fintype.sum_unique]
      change expectation (ketbra (witnessVec L Y vStar) (witnessVec L Y vStar))
          (traceRight (ketbra (fun p => (witnessComb L Y).runReal Ψ₀ (⟨(vStar, zStar), ()⟩, p))
                              (fun p => (witnessComb L Y).runReal Ψ₀ (⟨(vStar, zStar), ()⟩, p)))) = _
      rw [hleaf_eq vStar zStar, hexp_tensor, hzKet_norm, mul_one, hbr_real vStar, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt (mul_nonneg hLpos.le hMpos.le)]
    have hcard : ((L * Fintype.card Y : ℕ) : ℝ) = (L : ℝ) * (Fintype.card Y : ℝ) := by push_cast; rfl
    rw [hcard, ← mul_assoc, mul_inv_cancel₀ (mul_pos hLpos hMpos).ne', one_mul]
  -- Evaluate `p_ideal`!
  have hp_ideal_eq : p_ideal = c ^ 2 * (1 - r) + s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) := by
    have htr_sum (vStar : Fin L) (zStar : Y) :
        expectation (witnessEffect L Y ⟨(vStar, zStar), ()⟩)
          (traceRight (traceRight (ketbra (fun q => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, q.1), q.2))
                                          (fun q => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, q.1), q.2))))) =
        ∑ e : Trash 1 Y, expectation (ketbra (witnessVec L Y vStar) (witnessVec L Y vStar))
          (traceRight (ketbra (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e))
                              (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e)))) := by
      have htr_eq : traceRight (traceRight (ketbra (fun q => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, q.1), q.2))
            (fun q => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, q.1), q.2)))) =
          ∑ e : Trash 1 Y, traceRight (ketbra (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e))
            (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e))) := by
        ext a1 a2
        simp only [traceRight, of_apply, ketbra_apply, Matrix.sum_apply]
        exact Finset.sum_comm
      rw [htr_eq, expectation, Matrix.mul_sum, trace_sum, Complex.re_sum]; rfl
    have hperBranch (vStar : Fin L) (zStar : Y) :
        ∑ e : Trash 1 Y, expectation (ketbra (witnessVec L Y vStar) (witnessVec L Y vStar))
          (traceRight (ketbra (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e))
                              (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), e)))) =
        (c ^ 2 * (1 - r) + s ^ 2 * r / ((Fintype.card Y : ℝ) - 1)) / ((L : ℝ) * (Fintype.card Y : ℝ)) := by
      let eEquiv : Trash 1 Y ≃ Option Y :=
        { toFun := fun e => e 0, invFun := fun c _ => c,
          left_inv := fun e => funext fun i => by fin_cases i; rfl,
          right_inv := fun _ => rfl }
      rw [← eEquiv.symm.sum_comp, Fintype.sum_option]
      -- `none` branch (`v ≠ vStar`):
      have hnone : expectation (ketbra (witnessVec L Y vStar) (witnessVec L Y vStar))
          (traceRight (ketbra (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), eEquiv.symm none))
                              (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), eEquiv.symm none)))) =
          c ^ 2 * (1 - r) / ((L : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [hideal_leaf vStar zStar (eEquiv.symm none)]
        simp only [eEquiv, Equiv.coe_fn_symm_mk]
        rw [hexp_tensor, hzKet_norm, mul_one, hbr_ne vStar, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, Real.sq_sqrt (mul_nonneg hLpos.le hMpos.le), mul_pow,
          Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - r)]
        ring
      -- `some h` branches (`v = vStar`):
      have hsome (h : Y) : expectation (ketbra (witnessVec L Y vStar) (witnessVec L Y vStar))
          (traceRight (ketbra (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), eEquiv.symm (some h)))
                              (fun p => (witnessComb L Y).runIdeal Ξ₀ ((⟨(vStar, zStar), ()⟩, p), eEquiv.symm (some h))))) =
          ((L : ℝ) * (Fintype.card Y : ℝ) ^ 2)⁻¹ *
            (if h = zStar then s ^ 2 * r else s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) ^ 2) := by
        rw [hideal_leaf vStar zStar (eEquiv.symm (some h))]
        simp only [eEquiv, Equiv.coe_fn_symm_mk]
        rw [hexp_tensor, hzKet_norm, mul_one, hbr_eq vStar (zStar - h),
          inv_pow, Real.sq_sqrt (by positivity)]
        congr 1
        by_cases hhz : h = zStar
        · subst hhz
          rw [ite_eq_left (sub_self _), ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            mul_pow, Real.sq_sqrt hr0.le]
        · have hne : zStar - h ≠ 0 := sub_ne_zero.2 (Ne.symm hhz)
          rw [ite_eq_right hne, ite_eq_right hhz, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            div_pow, mul_pow, neg_sq, Real.sq_sqrt hr0.le]
      rw [hnone]
      simp_rw [hsome]
      rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ zStar), ite_eq_left rfl]
      have hrest : ∑ h ∈ Finset.univ.erase zStar,
          (if h = zStar then s ^ 2 * r else s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) ^ 2) =
          s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) := by
        have hcongr : ∀ h ∈ Finset.univ.erase zStar,
            (if h = zStar then s ^ 2 * r else s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) ^ 2) =
            s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) ^ 2 := fun h hh =>
          ite_eq_right (Finset.mem_erase.1 hh).1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ zStar),
          Finset.card_univ, nsmul_eq_mul]
        have hM1nat : 1 ≤ Fintype.card Y := by omega
        have hcard : ((Fintype.card Y - 1 : ℕ) : ℝ) = (Fintype.card Y : ℝ) - 1 := by
          rw [Nat.cast_sub hM1nat, Nat.cast_one]
        rw [hcard]
        field_simp [hM1.ne']
      rw [hrest]
      field_simp [hLpos.ne', hMpos.ne', hM1.ne']
      ring
    have hsum : p_ideal = ∑ _p : Fin L × Y,
        (c ^ 2 * (1 - r) + s ^ 2 * r / ((Fintype.card Y : ℝ) - 1)) / ((L : ℝ) * (Fintype.card Y : ℝ)) := by
      change ∑ τ : (Σ _p : Fin L × Y, Unit),
          expectation (witnessEffect L Y τ)
            (traceRight (traceRight (ketbra (fun q => (witnessComb L Y).runIdeal Ξ₀ ((τ, q.1), q.2))
                                            (fun q => (witnessComb L Y).runIdeal Ξ₀ ((τ, q.1), q.2))))) = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => by rw [Fintype.sum_unique]; exact (htr_sum p.1 p.2).trans (hperBranch p.1 p.2)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((L * Fintype.card Y : ℕ) : ℝ) = (L : ℝ) * (Fintype.card Y : ℝ) := by push_cast; rfl
    rw [hcard, mul_div_cancel₀ _ (mul_pos hLpos hMpos).ne']
  -- Final exact algebra: `p_real - p_ideal = sharpBound r - s^2 * r / (M - 1) ≥ sharpBound r - r / (M - 1)`!
  rw [hp_real_eq, hp_ideal_eq]
  have hdiff_exact : (c * Real.sqrt (1 - r) + s * Real.sqrt r) ^ 2 - c ^ 2 * (1 - r) = sharpBound r := by
    unfold sharpBound
    rw [ite_eq_left (by linarith : r ≤ 1)]
    have h1 : (c * Real.sqrt (1 - r) + s * Real.sqrt r) ^ 2 - c ^ 2 * (1 - r) =
        2 * (c * s) * Real.sqrt (r * (1 - r)) + s ^ 2 * r := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - r),
        Real.sq_sqrt hr0.le, Real.sqrt_mul hr0.le]
      ring
    rw [h1, hcs, hs2]
    have hsq_r : Real.sqrt (r * (1 - r)) * Real.sqrt (r * (1 - r)) = r * (1 - r) :=
      Real.mul_self_sqrt (mul_nonneg hr0.le (by linarith))
    have h2 : 2 * (Real.sqrt (r * (1 - r)) / t) * Real.sqrt (r * (1 - r)) + (1 + r / t) / 2 * r =
        (r + t) / 2 := by
      have hmul : 2 * (Real.sqrt (r * (1 - r)) / t) * Real.sqrt (r * (1 - r)) =
          2 * (r * (1 - r)) / t := by
        rw [show 2 * (Real.sqrt (r * (1 - r)) / t) * Real.sqrt (r * (1 - r)) =
            2 * (Real.sqrt (r * (1 - r)) * Real.sqrt (r * (1 - r))) / t by ring, hsq_r]
      rw [hmul]
      field_simp [htpos.ne']
      linarith [htsq]
    exact h2
  have hs2_le_one : s ^ 2 ≤ 1 := by
    rw [hs2]
    have : r / t ≤ 1 := (div_le_one htpos).2 hrt
    linarith
  have herr : s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) ≤ 1 / ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)) := by
    have h1 : s ^ 2 * r ≤ r := by nlinarith
    calc
      s ^ 2 * r / ((Fintype.card Y : ℝ) - 1) ≤ r / ((Fintype.card Y : ℝ) - 1) :=
        div_le_div_of_nonneg_right h1 hM1.le
      _ = 1 / ((L : ℝ) * ((Fintype.card Y : ℝ) - 1)) := by
        simp [r, div_eq_mul_inv, mul_comm]
  linarith

/-- **Exact Global Sharpness Corollary (`c*_global = 2 / √3` at `L = 3`):**
For EVERY finite `AddCommGroup Y` with `M = Fintype.card Y ≥ 2`, our `L = 3, qE = 1, q_1 = 1, q_rev = 1`
witness achieves `p_real - p_ideal ≥ (2 / √3) * √(1 / 3) - 1 / (3 * (M - 1))`! -/
theorem witness_certifies_global_constant (hM : 2 ≤ Fintype.card Y) :
    let Ψ₀ : Ket (Adv 1 3 Y Y × DB 1 3 Y) := tensor (witnessStart 3 Y) (ket Database.empty)
    let Ξ₀ : Ket ((Adv 1 3 Y Y × DB 1 3 Y) × Trash 1 Y) := tensor Ψ₀ (ket (eEmpty 1 Y))
    let p_real : ℝ := ∑ τ : (witnessComb 3 Y).Leaf,
      expectation (witnessEffect 3 Y τ)
        (traceRight (ketbra (fun p => (witnessComb 3 Y).runReal Ψ₀ (τ, p))
                            (fun p => (witnessComb 3 Y).runReal Ψ₀ (τ, p))))
    let p_ideal : ℝ := ∑ τ : (witnessComb 3 Y).Leaf,
      expectation (witnessEffect 3 Y τ)
        (traceRight (traceRight (ketbra (fun q => (witnessComb 3 Y).runIdeal Ξ₀ ((τ, q.1), q.2))
                                        (fun q => (witnessComb 3 Y).runIdeal Ξ₀ ((τ, q.1), q.2)))))
    (2 / Real.sqrt 3) * Real.sqrt (1 / 3) - 1 / (3 * ((Fintype.card Y : ℝ) - 1)) ≤ p_real - p_ideal := by
  have h := witness_exact_sharpness_lower_bound 3 Y (by omega) hM
  dsimp only at h ⊢
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, sharpBound_at_one_third.2] at h
  exact h

omit [NeZero L] in
/-- **Exact Asymptotic Sharpness Corollary (`c*_asymp = 1`):**
For EVERY `L ≥ 2` and EVERY finite `AddCommGroup Y` with `M = Fintype.card Y ≥ 2`,
`(p_real - p_ideal) / √(1 / L) ≥ 1 - 1 / (√L * (M - 1))`! -/
theorem witness_certifies_asymptotic_constant (hL2 : 2 ≤ L) (hM : 2 ≤ Fintype.card Y) :
    let Ψ₀ : Ket (Adv 1 L Y Y × DB 1 L Y) := tensor (witnessStart L Y) (ket Database.empty)
    let Ξ₀ : Ket ((Adv 1 L Y Y × DB 1 L Y) × Trash 1 Y) := tensor Ψ₀ (ket (eEmpty 1 Y))
    let p_real : ℝ := ∑ τ : (witnessComb L Y).Leaf,
      expectation (witnessEffect L Y τ)
        (traceRight (ketbra (fun p => (witnessComb L Y).runReal Ψ₀ (τ, p))
                            (fun p => (witnessComb L Y).runReal Ψ₀ (τ, p))))
    let p_ideal : ℝ := ∑ τ : (witnessComb L Y).Leaf,
      expectation (witnessEffect L Y τ)
        (traceRight (traceRight (ketbra (fun q => (witnessComb L Y).runIdeal Ξ₀ ((τ, q.1), q.2))
                                        (fun q => (witnessComb L Y).runIdeal Ξ₀ ((τ, q.1), q.2)))))
    1 - 1 / (Real.sqrt (L : ℝ) * ((Fintype.card Y : ℝ) - 1)) ≤
      (p_real - p_ideal) / Real.sqrt (1 / (L : ℝ)) := by
  intro Ψ₀ Ξ₀ p_real p_ideal
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hM1 : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hM
    linarith
  have hspos : 0 < Real.sqrt (1 / (L : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have h1 : 1 ≤ sharpBound (1 / (L : ℝ)) / Real.sqrt (1 / (L : ℝ)) :=
    (sharpBound_asymp_sandwich (by positivity) (by rw [div_le_one hLpos]; linarith)).1
  have hw := witness_exact_sharpness_lower_bound L Y hL2 hM
  dsimp only at hw
  have hdiv : (sharpBound (1 / (L : ℝ)) - 1 / ((L : ℝ) * ((Fintype.card Y : ℝ) - 1))) / Real.sqrt (1 / (L : ℝ)) ≤
      (p_real - p_ideal) / Real.sqrt (1 / (L : ℝ)) :=
    div_le_div_of_nonneg_right hw hspos.le
  have heq : (1 / ((L : ℝ) * ((Fintype.card Y : ℝ) - 1))) / Real.sqrt (1 / (L : ℝ)) =
      1 / (Real.sqrt (L : ℝ) * ((Fintype.card Y : ℝ) - 1)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have hsqL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
    have hLsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
    field_simp [hLpos.ne', hM1.ne', hsqL]
    linarith
  rw [sub_div, heq] at hdiv
  linarith

end TightnessWitness

end Bridges.SharpInterleavedComb

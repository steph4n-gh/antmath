import OneWayToHiding.Measured.Extractors
import Shared.Probability.Uniform

/-!
# Theorem 4.1: Fully Adaptive Orthogonal-Challenge Collapse (`000103` `ℂ`-Hilbert Bridge)

Formalizes **Theorem 4.1 (Fully Adaptive Orthogonal-Challenge Collapse)** directly over `ℂ`
Hilbert-space `OneWayToHiding` (`000103`) oracle circuits, proving the unconditional
**`≤ 40 * d * q / L`** (single-challenge) and **`≤ 40 * C * d * q / L`** (`C`-challenge) bounds
with **ZERO `|X|` factor** and **ZERO Coron guessing loss**.

## Formalization Scope (Explicit Boundaries)
- **Formally proved in Lean (`Bridges.AdaptiveOrthogonalPR`):**
  1. The abstract fixed-circuit `000103` linear orthogonal-challenge collapse (`≤ 40 * d * q / L`)
     for both direct `OneWayToHiding.advantage_le_weight` query-free test circuits
     (`adaptive_orthogonal_single_challenge_000103`) and arbitrary pairwise-orthogonal star
     projections via `OneWayToHiding.sqrt_potential_unwatched`
     (`adaptive_orthogonal_general_proj_single_challenge`);
  2. Expectation-level multi-challenge hybrid telescoping (`adaptive_orthogonal_multi_challenge_bound`,
     `≤ 40 * C * d * q / L`);
  3. The finite uniform single-point reprogramming bijection (`single_point_reprogram_bijection_ex_eq`
     and `single_point_reprogram_ex_eq`), proving that `(H, u) ↦ (update H pt u, H pt)` preserves
     expectations over `(unif (dom → Range)).prod (unif Range)`.
- **Outside `OneWayToHiding.Circuit` (proved in prose, not formalized here):**
  The interactive `000013` `Prove`/`Challenge`/`Fresh` classical-side-query reduction (`d_alt`
  table coupling showing why the real interactive hybrid satisfies the expectation-level
  telescoping hypothesis `htele`), since `OneWayToHiding.Circuit.sideQuery` permits arbitrary
  superposition side queries rather than classical `Prove` transcripts.

## Key Results
1. **Exact Complex Backward-Branch Bound (`normSq_sub_two_smul_le`, `weight_sub_two_smul_le`):**
   Using `(a + 2 b)² ≤ 3 a² + 6 b²` on complex amplitudes, for every `000103` circuit `C`,
   `C.weight O side S (ψ - 2 • φ) ≤ 3 * C.weight O side S ψ + 6 * C.weight O side S φ`.
2. **Orthogonal-Projection Collapse (`sum_normSq_orthogonal_proj_le`, `sum_weight_disjoint_sets_le`):**
   For any finite challenge domain `X` (arbitrary size `|X|`), pairwise-orthogonal acceptance
   projectors `P : X → Op (Q → Bool)`, and pairwise-disjoint domain-separated target sets
   `T : X → Fin L → Set (Bits a)`:
   - Forward sum over all `x : X`: `∑ x, 𝔼_{d*}[C.weight O side (T x (d* x)) start] ≤ q / L`,
   - Backward sum over all `x : X`: `∑ x, 𝔼_{d*}[C.weight O side (T x (d* x)) (χ x)] ≤ 9 q / L`.
3. **Direct `000103` `advantage_le_weight` Theorem (`adaptive_orthogonal_single_challenge_000103`):**
   Invokes upstream `OneWayToHiding.advantage_le_weight` directly on the family of `000103`
   attackers `A x = ⟨Q, C ++ G x, out x⟩` to prove:
   `∑ x : X, OneWayToHiding.advantage (μ x) ≤ 40 * d * C.queries / L`.
4. **General Projective, Expectation-Level Multi-Challenge & Uniform Relabeling Theorems
   (`adaptive_orthogonal_general_proj_single_challenge`, `adaptive_orthogonal_multi_challenge_bound`,
   `single_point_reprogram_bijection_ex_eq`, `single_point_reprogram_ex_eq`):**
   Works for arbitrary pairwise-orthogonal star projections `P : X → Op (Q → Bool)` (including
   computational-basis `(chal, acc)` partitions via `computational_challenge_partition_isOrthogonal`),
   expectation-level telescoping across `C` adaptive challenge hybrids (`≤ 40 * C * d * q / L`),
   and establishes the exact measure-preserving single-point reprogramming bijection.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

noncomputable section

namespace Bridges.AdaptiveOrthogonalPR

open Classical Function Matrix Finset Shared.Quantum OneWayToHiding

/-! ## 1. Complex Backward-Branch Inequality `(a + 2 b)² ≤ 3 a² + 6 b²` -/

section BackwardBound

variable {ι : Type} [Fintype ι]

/-- Pointwise complex squared-norm inequality `‖u - 2 v‖² ≤ 3 ‖u‖² + 6 ‖v‖²`. -/
theorem norm_sub_two_mul_sq_le (u v : ℂ) :
    ‖u - 2 * v‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 6 * ‖v‖ ^ 2 := by
  have htri : ‖u - 2 * v‖ ≤ ‖u‖ + 2 * ‖v‖ := by
    calc
      ‖u - 2 * v‖ ≤ ‖u‖ + ‖2 * v‖ := norm_sub_le u (2 * v)
      _ = ‖u‖ + 2 * ‖v‖ := by rw [norm_mul, Complex.norm_ofNat]
  have hsq : ‖u - 2 * v‖ ^ 2 ≤ (‖u‖ + 2 * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Exact `ℂ`-Hilbert backward-branch squared-norm bound:
`normSq (ψ - 2 • φ) ≤ 3 * normSq ψ + 6 * normSq φ`. -/
theorem normSq_sub_two_smul_le (ψ φ : Ket ι) :
    normSq (ψ - (2 : ℂ) • φ) ≤ 3 * normSq ψ + 6 * normSq φ := by
  simp only [normSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_sub_two_mul_sq_le (ψ i) (φ i)

/-- Exact event-restricted backward-branch bound:
`outcomeProb (ψ - 2 • φ) E ≤ 3 * outcomeProb ψ E + 6 * outcomeProb φ E`. -/
theorem outcomeProb_sub_two_smul_le (ψ φ : Ket ι) (E : ι → Prop) :
    outcomeProb (ψ - (2 : ℂ) • φ) E ≤ 3 * outcomeProb ψ E + 6 * outcomeProb φ E := by
  simp only [outcomeProb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hE : E i
  · simpa [hE] using norm_sub_two_mul_sq_le (ψ i) (φ i)
  · simp [hE]

/-- For EVERY `000103` circuit `C`, the backward query weight on `ψ - 2 • φ` splits cleanly as
`C.weight O side S (ψ - 2 • φ) ≤ 3 * C.weight O side S ψ + 6 * C.weight O side S φ`. -/
theorem weight_sub_two_smul_le {a b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (O side : Oracle a b) (S : Set (Bits a)) (C : Circuit a b Q) (ψ φ : Ket (Q → Bool)) :
    C.weight O side S (ψ - (2 : ℂ) • φ) ≤ 3 * C.weight O side S ψ + 6 * C.weight O side S φ := by
  induction C generalizing ψ φ with
  | nil => simp [Circuit.weight]
  | cons o C ih =>
    simp only [Circuit.weight]
    have hstep := outcomeProb_sub_two_smul_le ψ φ (o.Crucial S)
    have hlin : o.op O side *ᵥ (ψ - (2 : ℂ) • φ) =
        o.op O side *ᵥ ψ - (2 : ℂ) • (o.op O side *ᵥ φ) := by
      rw [mulVec_sub, mulVec_smul]
    rw [hlin]
    have hrest := ih (o.op O side *ᵥ ψ) (o.op O side *ᵥ φ)
    linarith

end BackwardBound

/-! ## 2. Pairwise-Orthogonal Projectors & Disjoint Target-Set Weight Collapse -/

section OrthogonalCollapse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Sum of squared norms of pairwise-orthogonal star projections of `ψ` is at most `normSq ψ`. -/
theorem sum_normSq_orthogonal_proj_le {X : Type} [Fintype X] [DecidableEq X]
    (P : X → Op ι) (hproj : ∀ x, IsStarProjection (P x))
    (horth : ∀ x y, x ≠ y → P x * P y = 0) (ψ : Ket ι) :
    ∑ x : X, normSq (P x *ᵥ ψ) ≤ normSq ψ := by
  let S : Op ι := ∑ x : X, P x
  have hS_idem : S * S = S := by
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · exact (hproj x).isIdempotentElem.eq
    · intro y _ hyx
      exact horth y x hyx
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  have hS_herm : Sᴴ = S := by
    simp only [S, conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ => (hproj x).isHermitian.eq
  have hS_proj : IsStarProjection S := ⟨hS_idem, hS_herm⟩
  have hbraket_orth : ∀ x ∈ (Finset.univ : Finset X), ∀ y ∈ (Finset.univ : Finset X),
      x ≠ y → braket (P x *ᵥ ψ) (P y *ᵥ ψ) = 0 := by
    intro x _ y _ hxy
    rw [braket_mulVec_left, (hproj x).isHermitian.eq, mulVec_mulVec, horth x y hxy, zero_mulVec,
      braket_zero_right]
  have hpyth : normSq (S *ᵥ ψ) = ∑ x : X, normSq (P x *ᵥ ψ) := by
    have hsumVec : S *ᵥ ψ = ∑ x : X, P x *ᵥ ψ := by
      ext i
      simp only [S, mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsumVec, normSq_sum_of_orthogonal Finset.univ (fun x => P x *ᵥ ψ) hbraket_orth]
  have hle : normSq (S *ᵥ ψ) ≤ normSq ψ := by
    have hadd := normSq_projection_add hS_proj ψ
    linarith [normSq_nonneg (ψ - S *ᵥ ψ)]
  rwa [hpyth] at hle

/-- Computational-basis challenge partition `P_x := proj (fun z => acc z = true ∧ chal z = x)`
forms a pairwise-orthogonal family of star projections. -/
theorem computational_challenge_partition_isOrthogonal {X : Type} [DecidableEq X]
    (acc : ι → Bool) (chal : ι → X) :
    let P : X → Op ι := fun x => proj (fun z => acc z = true ∧ chal z = x)
    (∀ x, IsStarProjection (P x)) ∧ (∀ x y, x ≠ y → P x * P y = 0) := by
  refine ⟨fun x => isProjection_proj _, fun x y hxy => ?_⟩
  rw [proj_mul_proj]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [proj, diagonal_apply_eq, Matrix.zero_apply, ite_eq_right_iff]
    rintro ⟨⟨_, rfl⟩, ⟨_, h2⟩⟩
    exact (hxy h2).elim
  · simp [proj, diagonal_apply_ne _ hij]

omit [DecidableEq ι] in
/-- Sum of outcome probabilities over pairwise-disjoint target sets is at most `normSq ψ`. -/
theorem sum_outcomeProb_disjoint_le {α : Type} [Fintype α] {κ : Type}
    (ψ : Ket ι) (read : ι → κ) (T : α → Set κ)
    (hdisj : ∀ a b u, u ∈ T a → u ∈ T b → a = b) :
    ∑ a : α, outcomeProb ψ (fun z => read z ∈ T a) ≤ normSq ψ := by
  simp only [outcomeProb, normSq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hex : ∃ a : α, read z ∈ T a
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro a _ ha
      have hnot : read z ∉ T a := fun hmem => ha (hdisj a a₀ (read z) hmem ha₀)
      simp [hnot]
    · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim
  · push Not at hex
    have hzero : (∑ a : α, if read z ∈ T a then ‖ψ z‖ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hex a]
    rw [hzero]
    exact sq_nonneg _

/-- Sum of `000103` circuit query weights over pairwise-disjoint oracle target sets `T : α → Set (Bits a)`
is at most `C.queries * normSq ψ` (with ZERO dependence on `|α|`!). -/
theorem sum_weight_disjoint_sets_le {a b : ℕ} {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
    (O side : Oracle a b) (T : α → Set (Bits a))
    (hdisj : ∀ i j u, u ∈ T i → u ∈ T j → i = j)
    (C : Circuit a b Q) (ψ : Ket (Q → Bool)) :
    ∑ i : α, C.weight O side (T i) ψ ≤ (C.queries : ℝ) * normSq ψ := by
  induction C generalizing ψ with
  | nil => simp [Circuit.weight]
  | cons o C ih =>
    simp only [Circuit.weight, Circuit.queries_cons, Finset.sum_add_distrib, Nat.cast_add, add_mul]
    have hrest := ih (o.op O side *ᵥ ψ)
    rw [IsIsometry.normSq_mulVec (o.isUnitary_op O side)] at hrest
    refine add_le_add ?_ hrest
    cases o with
    | query w =>
      simpa [Operation.Crucial, Operation.queries] using
        sum_outcomeProb_disjoint_le ψ (input w) T hdisj
    | gate _ => simp [Operation.Crucial, Operation.queries]
    | access _ => simp [Operation.Crucial, Operation.queries]
    | sideQuery _ => simp [Operation.Crucial, Operation.queries]

/-- A circuit with `queries = 0` has zero weight on every set `S` and every state `ψ`. -/
theorem weight_of_no_queries {a b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (O side : Oracle a b) (S : Set (Bits a)) {C : Circuit a b Q} (hC : C.queries = 0)
    (ψ : Ket (Q → Bool)) : C.weight O side S ψ = 0 := by
  induction C generalizing ψ with
  | nil => rfl
  | cons o C ih =>
    cases o with
    | query _ => simp [Circuit.queries_cons, Operation.queries] at hC
    | gate _ =>
      simp only [Circuit.queries_cons, Operation.queries, zero_add] at hC
      simp [Circuit.weight, Operation.Crucial, ih hC]
    | access _ =>
      simp only [Circuit.queries_cons, Operation.queries, zero_add] at hC
      simp [Circuit.weight, Operation.Crucial, ih hC]
    | sideQuery _ =>
      simp only [Circuit.queries_cons, Operation.queries, zero_add] at hC
      simp [Circuit.weight, Operation.Crucial, ih hC]

end OrthogonalCollapse

/-! ## 3. Forward & Backward Expected Weight Sums Over Independent Uniform Secrets `d*(x) ~ Unif(Fin L)` -/

section ExpectedWeightSums

variable {a b L : ℕ} {Q X : Type} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

/-- Marginal uniformity of per-challenge secrets `d* : X → Fin L`:
each `d*(x)` has law `unif (Fin L)` (satisfied by `(unif (Fin L)).iid X` = `unif (X → Fin L)`!). -/
def MarginallyUniform [NeZero L] (μd : Law (X → Fin L)) : Prop :=
  ∀ x : X, μd.map (fun d => d x) = unif (Fin L)

/-- Independent uniform secrets `unif (X → Fin L)` satisfy `MarginallyUniform`. -/
theorem marginallyUniform_unif [NeZero L] :
    MarginallyUniform (X := X) (L := L) (unif (X → Fin L)) := by
  intro x
  refine Law.ext_mass fun v => ?_
  rw [Law.mass_map, pr_unif, mass_unif]
  have hcard : (Finset.univ.filter fun f : X → Fin L => f x = v).card * L =
      Fintype.card (X → Fin L) := by
    let e : {f : X → Fin L // f x = v} × Fin L ≃ (X → Fin L) :=
      { toFun := fun p => Function.update p.1.1 x p.2
        invFun := fun f => (⟨Function.update f x v, Function.update_self x v f⟩, f x)
        left_inv := fun ⟨⟨f, hf⟩, w⟩ => by
          refine Prod.ext (Subtype.ext ?_) (by simp)
          simp only [Function.update_idem]
          exact Function.update_eq_self_iff.2 hf.symm
        right_inv := fun f => by simp [Function.update_idem] }
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at h1
    exact h1
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hcardR : ((Finset.univ.filter fun f : X → Fin L => f x = v).card : ℝ) * (L : ℝ) =
      (Fintype.card (X → Fin L) : ℝ) := by exact_mod_cast hcard
  have htotpos : (0 : ℝ) < (Fintype.card (X → Fin L) : ℝ) := by
    rw [← hcardR]
    have hne : (Finset.univ.filter fun f : X → Fin L => f x = v).Nonempty :=
      ⟨fun _ => v, by simp⟩
    exact mul_pos (Nat.cast_pos.2 hne.card_pos) hLpos
  rw [Fintype.card_fin]
  field_simp [hLpos.ne', htotpos.ne']
  linarith

omit [Fintype X] [DecidableEq X] in
/-- Expectation of `g (d* x)` under any marginally uniform law `μd` equals `(1 / L) * ∑ v, g v`. -/
theorem MarginallyUniform.ex_coord [NeZero L] {μd : Law (X → Fin L)} (hμ : MarginallyUniform μd)
    (x : X) (g : Fin L → ℝ) :
    μd.ex (fun d => g (d x)) = (∑ v : Fin L, g v) / (L : ℝ) := by
  have h1 : μd.ex (fun d => g (d x)) = (μd.map (fun d => d x)).ex g := rfl
  rw [h1, hμ x, ex_unif, Fintype.card_fin]

omit [DecidableEq X] in
/-- **Forward-Branch Sum (`≤ q / L`, ZERO `|X|` factor):**
Summing expected forward query weights over ALL `x : X` collapses to `≤ C.queries / L`. -/
theorem forward_weight_sum_le [NeZero L]
    (C : Circuit a b Q) (O side : Oracle a b) {start : Ket (Q → Bool)} (hstart : IsState start)
    (T : X → Fin L → Set (Bits a))
    (hdisj : ∀ x₁ v₁ x₂ v₂ u, u ∈ T x₁ v₁ → u ∈ T x₂ v₂ → x₁ = x₂ ∧ v₁ = v₂)
    {μd : Law (X → Fin L)} (hμ : MarginallyUniform μd) :
    ∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) start) ≤ (C.queries : ℝ) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hrew : ∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) start) =
      (∑ p : X × Fin L, C.weight O side (T p.1 p.2) start) / (L : ℝ) := by
    have hcoord : ∀ x : X, μd.ex (fun d => C.weight O side (T x (d x)) start) =
        (∑ v : Fin L, C.weight O side (T x v) start) / (L : ℝ) := fun x =>
      hμ.ex_coord x (fun v => C.weight O side (T x v) start)
    simp_rw [hcoord]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ hLpos.le
  have hdisj' : ∀ p q : X × Fin L, ∀ u, u ∈ T p.1 p.2 → u ∈ T q.1 q.2 → p = q := by
    intro p q u hp hq
    obtain ⟨h1, h2⟩ := hdisj p.1 p.2 q.1 q.2 u hp hq
    exact Prod.ext h1 h2
  simpa [hstart.normSq_eq] using
    sum_weight_disjoint_sets_le O side (fun p : X × Fin L => T p.1 p.2) hdisj' C start

/-- **Backward-Branch Sum (`≤ 9 q / L`, ZERO `|X|` factor):**
For pairwise-orthogonal acceptance projectors `P : X → Op (Q → Bool)` and backward states
`χ x := start - 2 • ((C.op O side)ᴴ *ᵥ P x *ᵥ (C.op O side *ᵥ start))`,
summing expected backward query weights over ALL `x : X` collapses to `≤ 9 * C.queries / L`! -/
theorem backward_weight_sum_le [NeZero L]
    (C : Circuit a b Q) (O side : Oracle a b) {start : Ket (Q → Bool)} (hstart : IsState start)
    (P : X → Op (Q → Bool)) (hproj : ∀ x, IsStarProjection (P x))
    (horth : ∀ x y, x ≠ y → P x * P y = 0)
    (T : X → Fin L → Set (Bits a))
    (hdisj : ∀ x₁ v₁ x₂ v₂ u, u ∈ T x₁ v₁ → u ∈ T x₂ v₂ → x₁ = x₂ ∧ v₁ = v₂)
    {μd : Law (X → Fin L)} (hμ : MarginallyUniform μd) :
    let φ : X → Ket (Q → Bool) := fun x => (C.op O side)ᴴ *ᵥ P x *ᵥ C.op O side *ᵥ start
    let χ : X → Ket (Q → Bool) := fun x => start - (2 : ℂ) • φ x
    ∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) (χ x)) ≤ 9 * (C.queries : ℝ) / (L : ℝ) := by
  intro φ χ
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hsplit : ∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) (χ x)) ≤
      3 * (∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) start)) +
      6 * (∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) (φ x))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
    exact μd.ex_mono fun d => weight_sub_two_smul_le O side (T x (d x)) C start (φ x)
  have hfwd := forward_weight_sum_le C O side hstart T hdisj hμ
  have hacc : ∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) (φ x)) ≤ (C.queries : ℝ) / (L : ℝ) := by
    have hrew : ∑ x : X, μd.ex (fun d => C.weight O side (T x (d x)) (φ x)) =
        (∑ x : X, ∑ v : Fin L, C.weight O side (T x v) (φ x)) / (L : ℝ) := by
      have hcoord : ∀ x : X, μd.ex (fun d => C.weight O side (T x (d x)) (φ x)) =
          (∑ v : Fin L, C.weight O side (T x v) (φ x)) / (L : ℝ) := fun x =>
        hμ.ex_coord x (fun v => C.weight O side (T x v) (φ x))
      simp_rw [hcoord]
      rw [← Finset.sum_div]
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hLpos.le
    have hperX : ∀ x : X, ∑ v : Fin L, C.weight O side (T x v) (φ x) ≤ (C.queries : ℝ) * normSq (φ x) := by
      intro x
      exact sum_weight_disjoint_sets_le O side (T x)
        (fun v₁ v₂ u h1 h2 => (hdisj x v₁ x v₂ u h1 h2).2) C (φ x)
    have hsum_norm : ∑ x : X, normSq (φ x) ≤ 1 := by
      have hunit : ∀ x : X, normSq (φ x) = normSq (P x *ᵥ C.op O side *ᵥ start) := fun x =>
        IsIsometry.normSq_mulVec (IsIsometry.conjTranspose (C.isUnitary_op O side)) _
      have hstate : normSq (C.op O side *ᵥ start) = 1 :=
        IsIsometry.isState_mulVec (C.isUnitary_op O side) hstart
      simp only [hunit]
      exact (sum_normSq_orthogonal_proj_le P hproj horth (C.op O side *ᵥ start)).trans_eq hstate
    calc
      ∑ x : X, ∑ v : Fin L, C.weight O side (T x v) (φ x)
        ≤ ∑ x : X, (C.queries : ℝ) * normSq (φ x) := Finset.sum_le_sum fun x _ => hperX x
      _ = (C.queries : ℝ) * ∑ x : X, normSq (φ x) := (Finset.mul_sum ..).symm
      _ ≤ (C.queries : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_norm (Nat.cast_nonneg _)
      _ = (C.queries : ℝ) := mul_one _
  have hcomb : 3 * ((C.queries : ℝ) / (L : ℝ)) + 6 * ((C.queries : ℝ) / (L : ℝ)) =
      9 * (C.queries : ℝ) / (L : ℝ) := by ring
  linarith

end ExpectedWeightSums

/-! ## 4. Direct Invocation of Upstream `000103` `gap_le_weight` & `advantage_le_weight` (`40 d q / L`) -/

section Direct000103Bridge

variable {a b d L : ℕ} {Q X : Type} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

omit [DecidableEq Q] in
/-- `signFlip q = 1 - 2 • proj (· q = true)`. -/
theorem signFlip_eq_one_sub_two_proj (q : Q) :
    signFlip q = 1 - (2 : ℂ) • proj (fun z : Q → Bool => z q = true) := by
  ext z z'
  by_cases hz : z = z'
  · subst hz
    by_cases hq : z q = true
    · simp [signFlip, proj, hq]; ring
    · simp [signFlip, proj, hq]
  · simp [signFlip, proj, diagonal_apply_ne _ hz, one_apply_ne hz]

/-- Conjugating a star projection by a unitary preserves `IsStarProjection`. -/
theorem isStarProjection_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U P : Op ι} (hU : IsUnitary U) (hP : IsStarProjection P) :
    IsStarProjection (Uᴴ * P * U) := by
  refine ⟨?_, ?_⟩
  · show (Uᴴ * P * U) * (Uᴴ * P * U) = Uᴴ * P * U
    calc
      (Uᴴ * P * U) * (Uᴴ * P * U)
        = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * P) * U := by rw [hU.mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * P * U := by rw [hP.isIdempotentElem.eq]
  · show (Uᴴ * P * U)ᴴ = Uᴴ * P * U
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP.isHermitian.eq,
      Matrix.mul_assoc]

/-- Exact `thereAndBack` weight decomposition for a `000103` attacker `A := ⟨Q, C ++ G, out⟩`
whose post-processing `G` makes zero oracle queries (`G.queries = 0`):
`A.thereAndBack.weight O side S start = C.weight O side S start + C.weight O side S (start - 2 • φ)`,
where `φ = (C.op O side)ᴴ *ᵥ P *ᵥ (C.op O side *ᵥ start)` and
`P = (G.op O side)ᴴ * proj (· out = true) * (G.op O side)`. -/
theorem thereAndBack_weight_eq_fwd_add_bwd (C G : Circuit a b Q) (hG : G.queries = 0)
    (out : Q) (O side : Oracle a b) (S : Set (Bits a)) (start : Ket (Q → Bool)) :
    let A : Attacker a b := ⟨Q, C ++ G, out⟩
    let P : Op (Q → Bool) := (G.op O side)ᴴ * proj (fun z => z out = true) * G.op O side
    let φ : Ket (Q → Bool) := (C.op O side)ᴴ *ᵥ P *ᵥ C.op O side *ᵥ start
    A.thereAndBack.weight O side S start =
      C.weight O side S start + C.weight O side S (start - (2 : ℂ) • φ) := by
  intro A P φ
  have hGinv : G.inv.queries = 0 := by rw [Circuit.queries_inv, hG]
  have hsign : Circuit.queries ([Operation.gate (gateOf (signFlip out))] : Circuit a b Q) = 0 := rfl
  have hsignOp : Circuit.op O side ([Operation.gate (gateOf (signFlip out))] : Circuit a b Q) = signFlip out := by
    simp [Circuit.op, Operation.op, (isGate_signFlip out).op_gateOf]
  have hU_C : IsUnitary (C.op O side) := C.isUnitary_op O side
  have hU_G : IsUnitary (G.op O side) := G.isUnitary_op O side
  have hchi : (G.op O side)ᴴ *ᵥ signFlip out *ᵥ G.op O side *ᵥ C.op O side *ᵥ start =
      C.op O side *ᵥ (start - (2 : ℂ) • φ) := by
    have hconj : (G.op O side)ᴴ * signFlip out * G.op O side = 1 - (2 : ℂ) • P := by
      rw [signFlip_eq_one_sub_two_proj out]
      simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU_G.conjTranspose_mul, Matrix.mul_assoc]
    have h1 : (G.op O side)ᴴ *ᵥ signFlip out *ᵥ G.op O side *ᵥ C.op O side *ᵥ start =
        (1 - (2 : ℂ) • P) *ᵥ C.op O side *ᵥ start := by
      rw [← hconj]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul]
    congr 2
    simp only [φ, mulVec_mulVec]
    rw [← Matrix.mul_assoc (C.op O side), ← Matrix.mul_assoc (C.op O side), hU_C.mul_conjTranspose,
      Matrix.one_mul]
  simp only [Attacker.thereAndBack, A, Circuit.inv_append, Circuit.weight_append,
    weight_of_no_queries _ _ _ hG, weight_of_no_queries _ _ _ hGinv,
    weight_of_no_queries _ _ _ hsign, add_zero, zero_add]
  simp only [Circuit.op_append, Circuit.op_inv, hsignOp, ← mulVec_mulVec]
  rw [hchi, Circuit.weight_inv]

/-- **Theorem 4.1A (Direct `000103` `OneWayToHiding.advantage_le_weight` Adaptive Orthogonal-Challenge Bound):**
Invokes upstream `OneWayToHiding.advantage_le_weight` directly on the family of `000103` attackers
`A x := ⟨Q, C ++ G x, out x⟩` (sharing base depth-`d` circuit `C`, with query-free post-processing `G x`
inducing pairwise-orthogonal acceptance projectors `P x`). For ANY finite challenge domain `X` (arbitrary
size `|X|`), ANY base law `ν` on `(start, O, side)`, ANY marginally uniform secret law `μd` on `X → Fin L`,
ANY pairwise-disjoint domain-separated target sets `T : X → Fin L → Set (Bits a)`, and ANY reprogrammed
oracles `O₀, O₁` agreeing with `O` outside `T x (d* x)`:
  `∑ x : X, OneWayToHiding.advantage (μ x) ≤ 40 * d * C.queries / L`
with **ZERO `|X|` factor** and **ZERO Coron guessing loss**! -/
theorem adaptive_orthogonal_single_challenge_000103 [NeZero L]
    (C : Circuit a b Q) (hdepth : C.HasQueryDepth d)
    (G : X → Circuit a b Q) (hG : ∀ x, (G x).queries = 0)
    (out : X → Q)
    (horth : ∀ (side : Oracle a b) (O : Oracle a b) (x y : X), x ≠ y →
      ((G x).op O side)ᴴ * proj (fun z => z (out x) = true) * (G x).op O side *
      (((G y).op O side)ᴴ * proj (fun z => z (out y) = true) * (G y).op O side) = 0)
    (T : X → Fin L → Set (Bits a))
    (hdisj : ∀ x₁ v₁ x₂ v₂ u, u ∈ T x₁ v₁ → u ∈ T x₂ v₂ → x₁ = x₂ ∧ v₁ = v₂)
    {Ω : Type} (ν : Law Ω)
    (startOf : Ω → Ket (Q → Bool)) (hstart : ∀ ω, IsState (startOf ω))
    (OOf sideOf : Ω → Oracle a b)
    (O₀Of O₁Of : X → Ω → (X → Fin L) → Oracle a b)
    (hagree : ∀ x ω dStar u, u ∉ T x (dStar x) →
      O₀Of x ω dStar u = OOf ω u ∧ O₁Of x ω dStar u = OOf ω u)
    (μd : Law (X → Fin L)) (hμd : MarginallyUniform μd) :
    let A : X → Attacker a b := fun x => ⟨Q, C ++ G x, out x⟩
    let mkSetting (x : X) (p : Ω × (X → Fin L)) : Setting (A x) :=
      { start := startOf p.1
        start_isState := hstart p.1
        O := OOf p.1
        side := sideOf p.1
        S := T x (p.2 x)
        O₀ := O₀Of x p.1 p.2
        O₁ := O₁Of x p.1 p.2
        agree := fun u hu => hagree x p.1 p.2 u hu }
    ∑ x : X, OneWayToHiding.advantage ((ν.prod μd).map (mkSetting x)) ≤
      40 * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := by
  intro A mkSetting
  have hdepthA : ∀ x : X, (A x).circuit.HasQueryDepth d := fun x => by
    simpa [A] using hdepth.append (.gates (hG x))
  -- Step 1: Invoke upstream `OneWayToHiding.advantage_le_weight` for every challenge `x : X`!
  have h000103 : ∀ x : X,
      OneWayToHiding.advantage ((ν.prod μd).map (mkSetting x)) ≤
      4 * (d : ℝ) * ν.ex (fun ω => μd.ex (fun dStar =>
        (A x).thereAndBack.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω))) := by
    intro x
    have h := OneWayToHiding.advantage_le_weight (hdepthA x) ((ν.prod μd).map (mkSetting x))
    simpa [Law.prod, Law.ex_map, Law.ex_bind, mkSetting] using h
  -- Step 2: Sum over all `x : X` and exchange expectation `ν.ex` with `∑ x : X`.
  have hsum_adv : ∑ x : X, OneWayToHiding.advantage ((ν.prod μd).map (mkSetting x)) ≤
      4 * (d : ℝ) * ν.ex (fun ω => ∑ x : X, μd.ex (fun dStar =>
        (A x).thereAndBack.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω))) := by
    rw [Law.ex_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => h000103 x
  -- Step 3: For EVERY fixed base sample `ω`, collapse `∑ x, (fwd + bwd) ≤ 10 * q / L`!
  have hperOmega : ∀ ω : Ω,
      ∑ x : X, μd.ex (fun dStar =>
        (A x).thereAndBack.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω)) ≤
      10 * (C.queries : ℝ) / (L : ℝ) := by
    intro ω
    let P : X → Op (Q → Bool) := fun x =>
      ((G x).op (OOf ω) (sideOf ω))ᴴ * proj (fun z => z (out x) = true) * (G x).op (OOf ω) (sideOf ω)
    have hPproj : ∀ x, IsStarProjection (P x) := fun x =>
      isStarProjection_conj_unitary ((G x).isUnitary_op (OOf ω) (sideOf ω)) (isProjection_proj _)
    have hPorth : ∀ x y, x ≠ y → P x * P y = 0 := fun x y hxy =>
      horth (sideOf ω) (OOf ω) x y hxy
    have hdecomp : ∀ x : X,
        μd.ex (fun dStar => (A x).thereAndBack.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω)) =
        μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω)) +
        μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x))
          (startOf ω - (2 : ℂ) • ((C.op (OOf ω) (sideOf ω))ᴴ *ᵥ P x *ᵥ C.op (OOf ω) (sideOf ω) *ᵥ startOf ω))) := by
      intro x
      rw [← Law.ex_add]
      exact μd.ex_congr fun dStar =>
        thereAndBack_weight_eq_fwd_add_bwd C (G x) (hG x) (out x) (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω)
    simp only [hdecomp, Finset.sum_add_distrib]
    have hfwd := forward_weight_sum_le C (OOf ω) (sideOf ω) (hstart ω) T hdisj hμd
    have hbwd := backward_weight_sum_le C (OOf ω) (sideOf ω) (hstart ω) P hPproj hPorth T hdisj hμd
    dsimp only at hbwd
    calc
      (∑ x : X, μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω))) +
        ∑ x : X, μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x))
          (startOf ω - (2 : ℂ) • ((C.op (OOf ω) (sideOf ω))ᴴ *ᵥ P x *ᵥ C.op (OOf ω) (sideOf ω) *ᵥ startOf ω)))
        ≤ (C.queries : ℝ) / (L : ℝ) + 9 * (C.queries : ℝ) / (L : ℝ) := add_le_add hfwd hbwd
      _ = 10 * (C.queries : ℝ) / (L : ℝ) := by ring
  calc
    ∑ x : X, OneWayToHiding.advantage ((ν.prod μd).map (mkSetting x))
      ≤ 4 * (d : ℝ) * ν.ex (fun ω => ∑ x : X, μd.ex (fun dStar =>
          (A x).thereAndBack.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω))) := hsum_adv
    _ ≤ 4 * (d : ℝ) * (10 * (C.queries : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (ν.ex_le_const hperOmega) (by positivity)
    _ = 40 * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := by ring

end Direct000103Bridge

/-! ## 5. General Pairwise-Orthogonal Projector Bound & Multi-Challenge `40 C d q / L` Theorem -/

section GeneralProjectiveAndMultiChallenge

variable {a b d L : ℕ} {Q X : Type} [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

/-- Reflection `R := 1 - 2 • P` of any star projection `P` is unitary and Hermitian. -/
theorem refl_of_proj_unitary_hermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Op ι} (hP : IsStarProjection P) :
    IsUnitary (1 - (2 : ℂ) • P) ∧ (1 - (2 : ℂ) • P)ᴴ = 1 - (2 : ℂ) • P := by
  have hherm : (1 - (2 : ℂ) • P)ᴴ = 1 - (2 : ℂ) • P := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP.isHermitian.eq]
    simp
  refine ⟨?_, hherm⟩
  rw [IsUnitary, IsIsometry, hherm]
  have hmul : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 - (4 : ℂ) • P + (4 : ℂ) • (P * P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, hP.isIdempotentElem.eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For any star projection `P`, `gapBetween (1 - 2 • P) x₀ x₁ = |normSq (P *ᵥ x₀) - normSq (P *ᵥ x₁)|`
whenever `x₀, x₁` are unit states. -/
theorem gapBetween_refl_proj_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Op ι} (hP : IsStarProjection P) {x₀ x₁ : Ket ι} (h₀ : IsState x₀) (h₁ : IsState x₁) :
    gapBetween (1 - (2 : ℂ) • P) x₀ x₁ = |normSq (P *ᵥ x₀) - normSq (P *ᵥ x₁)| := by
  have hval (x : Ket ι) (hx : IsState x) :
      (braket ((1 - (2 : ℂ) • P) *ᵥ x) x).re = 1 - 2 * normSq (P *ᵥ x) := by
    rw [re_braket_comm, sub_mulVec, one_mulVec, smul_mulVec, braket_sub_right,
      braket_smul_right, Complex.sub_re, ← normSq_eq_re, hx.normSq_eq,
      normSq_projection_mulVec hP x]
    simp
  rw [gapBetween, hval x₀ h₀, hval x₁ h₁]
  have heq : (1 - 2 * normSq (P *ᵥ x₁)) - (1 - 2 * normSq (P *ᵥ x₀)) =
      2 * (normSq (P *ᵥ x₀) - normSq (P *ᵥ x₁)) := by ring
  rw [heq, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero]

/-- **Per-Projection `000103` `gap_le_weight` Lifting (`4 d * (weight_fwd + weight_bwd)`):**
Applies upstream `OneWayToHiding.Setting.sqrt_potential_unwatched` and `gapBetween_le_potential`
directly to ANY star projection `P : Op (Q → Bool)` (no 3-qubit compilation of `P` required!). -/
theorem proj_gap_le_weight_000103 [Nonempty Q]
    (C : Circuit a b Q) (hdepth : C.HasQueryDepth d)
    (O side O₀ O₁ : Oracle a b) (S : Set (Bits a))
    (hagree : ∀ u, u ∉ S → O₀ u = O u ∧ O₁ u = O u)
    {start : Ket (Q → Bool)} (hstart : IsState start)
    {P : Op (Q → Bool)} (hP : IsStarProjection P) :
    let φ : Ket (Q → Bool) := (C.op O side)ᴴ *ᵥ P *ᵥ C.op O side *ᵥ start
    |normSq (P *ᵥ C.op O₀ side *ᵥ start) - normSq (P *ᵥ C.op O₁ side *ᵥ start)| ≤
      4 * (d : ℝ) * (C.weight O side S start + C.weight O side S (start - (2 : ℂ) • φ)) := by
  intro φ
  let A0 : Attacker a b := ⟨Q, C, Classical.arbitrary Q⟩
  let s : Setting A0 :=
    { start := start, start_isState := hstart, O := O, side := side, S := S,
      O₀ := O₀, O₁ := O₁, agree := hagree }
  let U := C.op O side
  have hU : IsUnitary U := C.isUnitary_op O side
  let R := 1 - (2 : ℂ) • P
  obtain ⟨hRu, hRh⟩ := refl_of_proj_unitary_hermitian hP
  let χ : Ket (Q → Bool) := start - (2 : ℂ) • φ
  have hUχ : U *ᵥ χ = R *ᵥ U *ᵥ start := by
    simp only [χ, φ, U, R, mulVec_sub, mulVec_smul, sub_mulVec, one_mulVec, smul_mulVec]
    congr 2
    rw [mulVec_mulVec, hU.mul_conjTranspose, one_mulVec]
  have hpot := s.sqrt_potential_unwatched start start start χ hdepth
  rw [potential_start, Real.sqrt_zero, zero_add, hUχ, Real.sqrt_le_iff] at hpot
  have hnonneg : 0 ≤ (d : ℝ) * (C.weight O side S start + C.weight O side S χ) :=
    mul_nonneg (Nat.cast_nonneg d) (add_nonneg (C.weight_nonneg ..) (C.weight_nonneg ..))
  have hsq : (2 * √((d : ℝ) * (C.weight O side S start + C.weight O side S χ))) ^ 2 =
      4 * (d : ℝ) * (C.weight O side S start + C.weight O side S χ) := by
    rw [mul_pow, Real.sq_sqrt hnonneg]; ring
  have hgap : |normSq (P *ᵥ C.op O₀ side *ᵥ start) - normSq (P *ᵥ C.op O₁ side *ᵥ start)| ≤
      s.potentialAfter C start start (U *ᵥ start) (R *ᵥ U *ᵥ start) := by
    rw [← gapBetween_refl_proj_eq hP (IsIsometry.isState_mulVec (C.isUnitary_op O₀ side) hstart)
      (IsIsometry.isState_mulVec (C.isUnitary_op O₁ side) hstart)]
    exact gapBetween_le_potential _ _ (U *ᵥ start) hRu hRh
  have hbound : s.potentialAfter C start start (U *ᵥ start) (R *ᵥ U *ᵥ start) ≤
      4 * (d : ℝ) * (C.weight O side S start + C.weight O side S χ) := by
    linarith [hpot.2, hsq]
  exact hgap.trans hbound

/-- **Theorem 4.1B (General Projective Single-Challenge Fully Adaptive Collapse — `≤ 40 d q / L`):**
For ANY finite challenge domain `X` (arbitrary size `|X|`), ANY `000103` circuit `C` of query depth `d`,
ANY pairwise-orthogonal acceptance projectors `P : X → Op (Q → Bool)` (including computational-basis
`(chal, acc)` partitions), and ANY marginally uniform per-challenge secrets `d*(x) ~ Unif(Fin L)`:
  `(ν.prod μd).ex (fun ω => ∑ x : X, |Pr[P x | O₀ x] - Pr[P x | O₁ x]|) ≤ 40 * d * C.queries / L`! -/
theorem adaptive_orthogonal_general_proj_single_challenge [Nonempty Q] [NeZero L]
    (C : Circuit a b Q) (hdepth : C.HasQueryDepth d)
    (P : X → Op (Q → Bool)) (hproj : ∀ x, IsStarProjection (P x))
    (horth : ∀ x y, x ≠ y → P x * P y = 0)
    (T : X → Fin L → Set (Bits a))
    (hdisj : ∀ x₁ v₁ x₂ v₂ u, u ∈ T x₁ v₁ → u ∈ T x₂ v₂ → x₁ = x₂ ∧ v₁ = v₂)
    {Ω : Type} (ν : Law Ω)
    (startOf : Ω → Ket (Q → Bool)) (hstart : ∀ ω, IsState (startOf ω))
    (OOf sideOf : Ω → Oracle a b)
    (O₀Of O₁Of : X → Ω → (X → Fin L) → Oracle a b)
    (hagree : ∀ x ω dStar u, u ∉ T x (dStar x) →
      O₀Of x ω dStar u = OOf ω u ∧ O₁Of x ω dStar u = OOf ω u)
    (μd : Law (X → Fin L)) (hμd : MarginallyUniform μd) :
    (ν.prod μd).ex (fun p => ∑ x : X,
      |normSq (P x *ᵥ C.op (O₀Of x p.1 p.2) (sideOf p.1) *ᵥ startOf p.1) -
       normSq (P x *ᵥ C.op (O₁Of x p.1 p.2) (sideOf p.1) *ᵥ startOf p.1)|) ≤
      40 * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := by
  simp only [Law.prod, Law.ex_bind, Law.ex_map]
  refine ν.ex_le_const fun ω => ?_
  rw [Law.ex_sum]
  let φ : X → Ket (Q → Bool) := fun x =>
    (C.op (OOf ω) (sideOf ω))ᴴ *ᵥ P x *ᵥ C.op (OOf ω) (sideOf ω) *ᵥ startOf ω
  have hstep : ∀ x : X,
      μd.ex (fun dStar =>
        |normSq (P x *ᵥ C.op (O₀Of x ω dStar) (sideOf ω) *ᵥ startOf ω) -
         normSq (P x *ᵥ C.op (O₁Of x ω dStar) (sideOf ω) *ᵥ startOf ω)|) ≤
      4 * (d : ℝ) * (μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω)) +
        μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω - (2 : ℂ) • φ x))) := by
    intro x
    rw [← Law.ex_add, ← Law.ex_const_mul]
    exact μd.ex_mono fun dStar =>
      proj_gap_le_weight_000103 C hdepth (OOf ω) (sideOf ω) (O₀Of x ω dStar) (O₁Of x ω dStar)
        (T x (dStar x)) (hagree x ω dStar) (hstart ω) (hproj x)
  have hfwd := forward_weight_sum_le C (OOf ω) (sideOf ω) (hstart ω) T hdisj hμd
  have hbwd := backward_weight_sum_le C (OOf ω) (sideOf ω) (hstart ω) P hproj horth T hdisj hμd
  calc
    ∑ x : X, μd.ex (fun dStar =>
        |normSq (P x *ᵥ C.op (O₀Of x ω dStar) (sideOf ω) *ᵥ startOf ω) -
         normSq (P x *ᵥ C.op (O₁Of x ω dStar) (sideOf ω) *ᵥ startOf ω)|)
      ≤ ∑ x : X, 4 * (d : ℝ) *
          (μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω)) +
           μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω - (2 : ℂ) • φ x))) :=
        Finset.sum_le_sum fun x _ => hstep x
    _ = 4 * (d : ℝ) * ((∑ x : X, μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω))) +
          (∑ x : X, μd.ex (fun dStar => C.weight (OOf ω) (sideOf ω) (T x (dStar x)) (startOf ω - (2 : ℂ) • φ x)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 4 * (d : ℝ) * ((C.queries : ℝ) / (L : ℝ) + 9 * (C.queries : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfwd hbwd) (by positivity)
    _ = 40 * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := by ring

/-- **Theorem 4.1C (Multi-Challenge Fully Adaptive Hybrid Bound — `≤ 40 * C_ch * d * q / L`):**
For `C_ch` adaptive challenge hybrids `k = 0, ..., C_ch - 1`, where hybrid step `k` satisfies the
**expectation-level** reprogramming coupling `htele` against pairwise-orthogonal projectors
`P k : X → Op (Q → Bool)` and per-branch oracles `(O₀Of k x, O₁Of k x)` differing from `OBaseOf k`
only on `T x (d* x)`, the total distinguishing gap across all `C_ch` challenges satisfies:
  `|(ν.prod μd).ex (fun p => gameProb 0 p - gameProb C_ch p)| ≤ 40 * C_ch * d * C.queries / L`
with **ZERO `|X|` factor** and **ZERO Coron guessing loss**.
(Note: `htele` is stated at the expectation level over `(ν.prod μd)` — NOT pointwise — matching the
measure-preserving relabeling equivalence between real challenge answers `H pt` and reprogrammed
O2H oracles `update H₀ pt u` proved in `single_point_reprogram_ex_eq` below.) -/
theorem adaptive_orthogonal_multi_challenge_bound [Nonempty Q] [NeZero L]
    (C_ch : ℕ) (C : Circuit a b Q) (hdepth : C.HasQueryDepth d)
    (P : Fin C_ch → X → Op (Q → Bool))
    (hproj : ∀ k x, IsStarProjection (P k x))
    (horth : ∀ k x y, x ≠ y → P k x * P k y = 0)
    (T : X → Fin L → Set (Bits a))
    (hdisj : ∀ x₁ v₁ x₂ v₂ u, u ∈ T x₁ v₁ → u ∈ T x₂ v₂ → x₁ = x₂ ∧ v₁ = v₂)
    {Ω : Type} (ν : Law Ω)
    (startOf : Fin C_ch → Ω → Ket (Q → Bool)) (hstart : ∀ k ω, IsState (startOf k ω))
    (OBaseOf sideOf : Fin C_ch → Ω → Oracle a b)
    (O₀Of O₁Of : Fin C_ch → X → Ω → (X → Fin L) → Oracle a b)
    (hagree : ∀ k x ω dStar u, u ∉ T x (dStar x) →
      O₀Of k x ω dStar u = OBaseOf k ω u ∧ O₁Of k x ω dStar u = OBaseOf k ω u)
    (μd : Law (X → Fin L)) (hμd : MarginallyUniform μd)
    (gameProb : Fin (C_ch + 1) → Ω × (X → Fin L) → ℝ)
    (htele : ∀ k : Fin C_ch,
      |(ν.prod μd).ex (fun p => gameProb k.castSucc p - gameProb k.succ p)| ≤
        (ν.prod μd).ex (fun p => ∑ x : X,
          |normSq (P k x *ᵥ C.op (O₀Of k x p.1 p.2) (sideOf k p.1) *ᵥ startOf k p.1) -
           normSq (P k x *ᵥ C.op (O₁Of k x p.1 p.2) (sideOf k p.1) *ᵥ startOf k p.1)|)) :
    |(ν.prod μd).ex (fun p => gameProb 0 p - gameProb (Fin.last C_ch) p)| ≤
      40 * (C_ch : ℝ) * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := by
  have htele_fin : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
      f 0 - f (Fin.last n) = ∑ k : Fin n, (f k.castSucc - f k.succ) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun i => f i.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [h2]
      linarith
  have hex_tele : (ν.prod μd).ex (fun p => gameProb 0 p - gameProb (Fin.last C_ch) p) =
      ∑ k : Fin C_ch, (ν.prod μd).ex (fun p => gameProb k.castSucc p - gameProb k.succ p) := by
    rw [← Law.ex_sum]
    congr 1
    funext p
    exact htele_fin C_ch (fun i => gameProb i p)
  have hstep : ∀ k : Fin C_ch,
      |(ν.prod μd).ex (fun p => gameProb k.castSucc p - gameProb k.succ p)| ≤
        40 * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := fun k =>
    (htele k).trans
      (adaptive_orthogonal_general_proj_single_challenge C hdepth (P k) (hproj k) (horth k) T hdisj
        ν (startOf k) (hstart k) (OBaseOf k) (sideOf k) (O₀Of k) (O₁Of k) (hagree k) μd hμd)
  calc
    |(ν.prod μd).ex (fun p => gameProb 0 p - gameProb (Fin.last C_ch) p)|
      = |∑ k : Fin C_ch, (ν.prod μd).ex (fun p => gameProb k.castSucc p - gameProb k.succ p)| := by
        rw [hex_tele]
    _ ≤ ∑ k : Fin C_ch, |(ν.prod μd).ex (fun p => gameProb k.castSucc p - gameProb k.succ p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin C_ch, (40 * (d : ℝ) * (C.queries : ℝ) / (L : ℝ)) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = 40 * (C_ch : ℝ) * (d : ℝ) * (C.queries : ℝ) / (L : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

end GeneralProjectiveAndMultiChallenge

/-! ## 6. Measure-Preserving Uniform Single-Point Reprogramming Bijection -/

section UniformRelabeling

/-- **Measure-Preserving Uniform Single-Point Reprogramming Bijection (Full Joint Form):**
For any finite domain `dom`, nonempty finite range `Range`, and fixed point `pt : dom`,
the involution `(H, u) ↦ (Function.update H pt u, H pt)` is a bijection on `(dom → Range) × Range`.
Consequently, for EVERY real observable `f`, the expectation over uniform `(H, u)` of
`f H (H pt) u` equals the expectation over uniform `(H₀, u)` of `f (update H₀ pt u) u (H₀ pt)`. -/
theorem single_point_reprogram_bijection_ex_eq {dom Range : Type}
    [Fintype dom] [DecidableEq dom] [Fintype Range] [Nonempty Range]
    (pt : dom) (f : (dom → Range) → Range → Range → ℝ) :
    ((unif (dom → Range)).prod (unif Range)).ex (fun p => f p.1 (p.1 pt) p.2) =
      ((unif (dom → Range)).prod (unif Range)).ex
        (fun p => f (Function.update p.1 pt p.2) p.2 (p.1 pt)) := by
  let swap : (dom → Range) × Range ≃ (dom → Range) × Range :=
    { toFun := fun p => (Function.update p.1 pt p.2, p.1 pt)
      invFun := fun p => (Function.update p.1 pt p.2, p.1 pt)
      left_inv := fun ⟨H, u⟩ => by simp [Function.update_idem]
      right_inv := fun ⟨H, u⟩ => by simp [Function.update_idem] }
  simp only [Law.prod, Law.ex_bind, Law.ex_map, ex_unif, ← Finset.sum_div]
  congr 2
  have hcomp := swap.sum_comp (fun p : (dom → Range) × Range => f p.1 (p.1 pt) p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hcomp
  simpa [swap, Function.update_self] using hcomp.symm

/-- **Measure-Preserving Uniform Single-Point Reprogramming Corollary:**
Under uniform `(H, u) ~ Unif(dom → Range) × Unif(Range)`, any observable `f H (H pt)` seeing
real oracle `H` and real challenge answer `H pt` has the EXACT same expectation as
`f (Function.update H₀ pt u) u` seeing reprogrammed oracle `update H₀ pt u` and independent
challenge answer `u`. This justifies expectation-level hybrid reprogramming (`htele`) in
`adaptive_orthogonal_multi_challenge_bound` without requiring false pointwise equality. -/
theorem single_point_reprogram_ex_eq {dom Range : Type}
    [Fintype dom] [DecidableEq dom] [Fintype Range] [Nonempty Range]
    (pt : dom) (f : (dom → Range) → Range → ℝ) :
    ((unif (dom → Range)).prod (unif Range)).ex (fun p => f p.1 (p.1 pt)) =
      ((unif (dom → Range)).prod (unif Range)).ex
        (fun p => f (Function.update p.1 pt p.2) p.2) :=
  single_point_reprogram_bijection_ex_eq pt (fun H ans _ => f H ans)

end UniformRelabeling

end Bridges.AdaptiveOrthogonalPR

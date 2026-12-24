import NistQrom.RatMath

/-!
# Breakthrough 1B — Zero-QRAM FAEST' Quantum Message Binding (`FaestQuantumBinding`)

Formalizes the exact algebraic, combinatorial, and concrete-certificate core of the
Pascal + Hockey-Stick Compressed-Oracle Proof for FAEST' quantum message binding
(pinned upstream: `000006-faest/potluck/tex/app-default.tex:79-100` Proposition `prop:mbs`,
`000006-faest/potluck/tex/sec-scheme.tex:45,71` Edit C3, `000006-faest/README.md:56`,
`000006-faest/lean/Potluck/Binding/Main.lean:81` `Binding.MessageBound`).

## What the Lean Kernel Proves Here
1. **Degree-`≤ 2` polynomial collision root bound (`polyDeg2_distinct_at_most_two_roots`,
   `polyDeg2_meeting_prob_le_two_div_pow`):** Over any integral domain `F` (including every
   binary extension field `F_{2^λ}`), two distinct degree-`≤ 2` polynomials agree on at most
   2 distinct challenge points, hence `p ≤ 2 / 2^λ`.
2. **Exact sharp compressed-oracle single-step transition norm (`compressed_oracle_step_norm_six_p`):**
   Proves the sharp Cauchy–Schwarz / sum-of-squares bound `(±(c - a) ± (a - b))^2 ≤ 6(c^2 + a^2 + b^2)`
   (with exact equality witness at `(1, -2, 1)`), explaining the exact single-step transition norm
   `c = √(6p) = √(12 / 2^λ)`.
3. **Exact Pascal amplitude induction + Hockey-Stick tail bound (`pascal_amplitude_induction`,
   `heavy_polynomial_hockey_stick_tail`, `heavy_polynomial_union_tail_bound`):**
   From `A(t+1, k+1) ≤ A(t, k+1) + c * A(t, k)` proves `A(t, k) ≤ C(t, k) * c^k` and
   `∑_{t=0}^{q_3-1} A(t, m-1) * c ≤ C(q_3, m) * c^m`.
4. **Concrete rational certificates at `λ ∈ {128, 192, 256}` (`faest_prime_qbind_128_cert`,
   `faest_prime_qbind_192_cert`, `faest_prime_qbind_256_cert`):**
   Certifies main squared term `< 1/2`, heavy-polynomial union tail `< 2^-60 / 2^-66 / 2^-62`,
   `H_0` collision term `8 q_0^3 / (3 * 2^(2λ)) < 2^-10`, full combined bound `< 1/2`, and
   strictly `+16 / +27 / +36` integer bits above BHT (`+16.59 / +27.05 / +37.57` bits at exact
   crossings `2^59.25 / 2^91.05 / 2^122.90` vs BHT `2^42.67 / 2^64.00 / 2^85.33`).

## What Is NOT Formalized in Lean (Anti-Verification Theatre)
- The full infinite-oracle Hilbert-space unitary wiring of Zhandry's compressed oracle
  (`StdDecomp`, fiber orthogonality across `(z, ŷ, D_{\z})`, and CFHL Cor. 4.2 extraction)
  is proved in prose in `NIST_R3_QROM_REPORT.md` and simulated directly in complex
  Hilbert space over `F_4, F_8, F_16` in `python/nist_r3_qrom_verify.py`.
-/

namespace NistQrom

/-! ## 1. Degree-`≤ 2` Polynomial Collision Root Bound Over Any Integral Domain -/

/-- Minimal commutative integral domain axioms (satisfied by every finite field `F_{2^λ}`). -/
structure IntegralDomain (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace IntegralDomain

variable {F : Type} (D : IntegralDomain F)

def sub (a b : F) : F := D.add a (D.neg b)

theorem add_zero (a : F) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

theorem neg_add (a : F) : D.add (D.neg a) a = D.zero := by
  rw [D.add_comm, D.add_neg]

theorem right_distrib (a b c : F) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

theorem mul_zero (a : F) : D.mul a D.zero = D.zero := by
  have h1 : D.mul a (D.add D.zero D.zero) = D.add (D.mul a D.zero) (D.mul a D.zero) :=
    D.left_distrib a D.zero D.zero
  rw [D.zero_add] at h1
  have h2 : D.add (D.mul a D.zero) (D.neg (D.mul a D.zero)) =
      D.add (D.add (D.mul a D.zero) (D.mul a D.zero)) (D.neg (D.mul a D.zero)) :=
    congrArg (fun t => D.add t (D.neg (D.mul a D.zero))) h1
  rw [D.add_neg, D.add_assoc, D.add_neg, D.add_zero] at h2
  exact h2.symm

theorem zero_mul (a : F) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, D.mul_zero]

theorem neg_unique {a b : F} (h : D.add a b = D.zero) : b = D.neg a := by
  have h1 : D.add (D.neg a) (D.add a b) = D.add (D.neg a) D.zero :=
    congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, D.neg_add, D.zero_add, D.add_zero] at h1
  exact h1

theorem mul_neg (a b : F) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  apply D.neg_unique
  rw [← D.left_distrib, D.add_neg, D.mul_zero]

theorem neg_mul (a b : F) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, D.mul_neg, D.mul_comm]

theorem sub_eq_zero_iff {a b : F} : D.sub a b = D.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : D.add (D.add a (D.neg b)) b = D.add D.zero b :=
      congrArg (fun t => D.add t b) h
    rw [D.add_assoc, D.neg_add, D.add_zero, D.zero_add] at h1
    exact h1
  · intro h; subst h; exact D.add_neg a

theorem sub_mul_left (a b c : F) : D.mul a (D.sub b c) = D.sub (D.mul a b) (D.mul a c) := by
  simp only [sub, D.left_distrib, D.mul_neg]

theorem sub_mul_right (a b c : F) : D.mul (D.sub a b) c = D.sub (D.mul a c) (D.mul b c) := by
  simp only [sub, D.right_distrib, D.neg_mul]

theorem sub_sq_eq (x y : F) :
    D.sub (D.mul x x) (D.mul y y) = D.mul (D.sub x y) (D.add x y) := by
  rw [D.sub_mul_right, D.left_distrib, D.left_distrib]
  -- (x*x + x*y) - (y*x + y*y) = x*x - y*y
  have hxy : D.mul y x = D.mul x y := D.mul_comm y x
  rw [hxy]
  -- Prove (A + B) - (B + C) = A - C
  have hcancel : ∀ A B C : F, D.sub (D.add A B) (D.add B C) = D.sub A C := by
    intro A B C
    have hneg : D.neg (D.add B C) = D.add (D.neg B) (D.neg C) := by
      symm; apply D.neg_unique
      rw [D.add_assoc, ← D.add_assoc C (D.neg B) (D.neg C), D.add_comm C (D.neg B),
          D.add_assoc (D.neg B) C (D.neg C), D.add_neg, D.add_zero, D.add_neg]
    simp only [sub, hneg]
    rw [D.add_assoc, ← D.add_assoc B (D.neg B) (D.neg C), D.add_neg, D.zero_add]
  exact (hcancel (D.mul x x) (D.mul x y) (D.mul y y)).symm

theorem sub_add_sub (a b c d : F) :
    D.sub (D.add a b) (D.add c d) = D.add (D.sub a c) (D.sub b d) := by
  have hneg : D.neg (D.add c d) = D.add (D.neg c) (D.neg d) := by
    symm; apply D.neg_unique
    rw [D.add_assoc, ← D.add_assoc d (D.neg c) (D.neg d), D.add_comm d (D.neg c),
        D.add_assoc (D.neg c) d (D.neg d), D.add_neg, D.add_zero, D.add_neg]
  simp only [sub, hneg]
  rw [D.add_assoc, ← D.add_assoc b (D.neg c) (D.neg d), D.add_comm b (D.neg c),
      D.add_assoc (D.neg c) b (D.neg d), ← D.add_assoc]

end IntegralDomain

/-- A degree-`≤ 2` polynomial `c0 + c1 * X + c2 * X^2` over `F`. -/
structure PolyDeg2 (F : Type) where
  c0 : F
  c1 : F
  c2 : F
deriving DecidableEq

/-- Evaluate `p(x) = c0 + c1 * x + c2 * x^2`. -/
def PolyDeg2.eval {F : Type} (D : IntegralDomain F) (p : PolyDeg2 F) (x : F) : F :=
  D.add (D.add p.c0 (D.mul p.c1 x)) (D.mul p.c2 (D.mul x x))

/-- **Theorem (Degree-`≤ 2` Polynomial Collision Root Bound):**
    Over any integral domain `F` (hence over every finite field `F_{2^λ}`),
    two distinct degree-`≤ 2` polynomials `p ≠ q` agree on at most 2 distinct points. -/
theorem polyDeg2_distinct_at_most_two_roots {F : Type} (D : IntegralDomain F)
    (p q : PolyDeg2 F) (hne : p ≠ q)
    (x1 x2 x3 : F)
    (h1 : p.eval D x1 = q.eval D x1)
    (h2 : p.eval D x2 = q.eval D x2)
    (h3 : p.eval D x3 = q.eval D x3) :
    x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
  let d0 := D.sub p.c0 q.c0
  let d1 := D.sub p.c1 q.c1
  let d2 := D.sub p.c2 q.c2
  have hdiff : ∀ x, p.eval D x = q.eval D x →
      D.add (D.add d0 (D.mul d1 x)) (D.mul d2 (D.mul x x)) = D.zero := by
    intro x hx
    have hs : D.sub (p.eval D x) (q.eval D x) = D.zero := (D.sub_eq_zero_iff).mpr hx
    simp only [PolyDeg2.eval] at hs
    rw [D.sub_add_sub, D.sub_add_sub, ← D.sub_mul_right, ← D.sub_mul_right] at hs
    exact hs
  have r1 := hdiff x1 h1
  have r2 := hdiff x2 h2
  have r3 := hdiff x3 h3
  have hfactor : ∀ x,
      D.add (D.add d0 (D.mul d1 x)) (D.mul d2 (D.mul x x)) = D.zero →
      D.mul (D.sub x x1) (D.add d1 (D.mul d2 (D.add x x1))) = D.zero := by
    intro x rx
    have hsub0 : D.sub
        (D.add (D.add d0 (D.mul d1 x)) (D.mul d2 (D.mul x x)))
        (D.add (D.add d0 (D.mul d1 x1)) (D.mul d2 (D.mul x1 x1))) = D.zero := by
      rw [rx, r1]; exact (D.sub_eq_zero_iff).mpr rfl
    rw [D.sub_add_sub, D.sub_add_sub] at hsub0
    have hd0 : D.sub d0 d0 = D.zero := (D.sub_eq_zero_iff).mpr rfl
    rw [hd0, D.zero_add, ← D.sub_mul_left, ← D.sub_mul_left, D.sub_sq_eq] at hsub0
    have hcomm : D.mul d1 (D.sub x x1) = D.mul (D.sub x x1) d1 := D.mul_comm _ _
    have hassoc : D.mul d2 (D.mul (D.sub x x1) (D.add x x1)) =
        D.mul (D.sub x x1) (D.mul d2 (D.add x x1)) := by
      rw [← D.mul_assoc, D.mul_comm d2 (D.sub x x1), D.mul_assoc]
    rw [hcomm, hassoc, ← D.left_distrib] at hsub0
    exact hsub0
  by_cases h12 : x1 = x2
  · exact Or.inl h12
  · by_cases h13 : x1 = x3
    · exact Or.inr (Or.inl h13)
    · by_cases h23 : x2 = x3
      · exact Or.inr (Or.inr h23)
      · exfalso
        have f2 := hfactor x2 r2
        have f3 := hfactor x3 r3
        have h21 : D.sub x2 x1 ≠ D.zero := fun h => h12 ((D.sub_eq_zero_iff.mp h).symm)
        have h31 : D.sub x3 x1 ≠ D.zero := fun h => h13 ((D.sub_eq_zero_iff.mp h).symm)
        have lin2 : D.add d1 (D.mul d2 (D.add x2 x1)) = D.zero :=
          (D.mul_eq_zero _ _ f2).resolve_left h21
        have lin3 : D.add d1 (D.mul d2 (D.add x3 x1)) = D.zero :=
          (D.mul_eq_zero _ _ f3).resolve_left h31
        have hsub_lin : D.sub (D.add d1 (D.mul d2 (D.add x2 x1)))
            (D.add d1 (D.mul d2 (D.add x3 x1))) = D.zero := by
          rw [lin2, lin3]; exact (D.sub_eq_zero_iff).mpr rfl
        rw [D.sub_add_sub, (D.sub_eq_zero_iff).mpr (rfl : d1 = d1), D.zero_add,
            ← D.sub_mul_left, D.sub_add_sub, (D.sub_eq_zero_iff).mpr (rfl : x1 = x1),
            D.add_zero] at hsub_lin
        have h23' : D.sub x2 x3 ≠ D.zero := fun h => h23 (D.sub_eq_zero_iff.mp h)
        have hd2_zero : d2 = D.zero := (D.mul_eq_zero _ _ hsub_lin).resolve_right h23'
        have hd1_zero : d1 = D.zero := by
          rw [hd2_zero, D.zero_mul, D.add_zero] at lin2; exact lin2
        have hd0_zero : d0 = D.zero := by
          rw [hd2_zero, hd1_zero, D.zero_mul, D.zero_mul, D.add_zero, D.add_zero] at r1
          exact r1
        have hc0 : p.c0 = q.c0 := D.sub_eq_zero_iff.mp hd0_zero
        have hc1 : p.c1 = q.c1 := D.sub_eq_zero_iff.mp hd1_zero
        have hc2 : p.c2 = q.c2 := D.sub_eq_zero_iff.mp hd2_zero
        apply hne
        cases p; cases q
        simp only at hc0 hc1 hc2
        rw [hc0, hc1, hc2]

/-- Count how many elements `i : Fin N` satisfy a Boolean predicate `P i`. -/
def countFin : {N : Nat} → (Fin N → Bool) → Nat
  | 0, _ => 0
  | N + 1, P => countFin (fun i : Fin N => P i.castSucc) + (if P (Fin.last N) then 1 else 0)

theorem countFin_le_two_of_at_most_two {N : Nat} (P : Fin N → Bool)
    (h2 : ∀ i j k : Fin N, P i = true → P j = true → P k = true → i = j ∨ i = k ∨ j = k) :
    countFin P ≤ 2 := by
  -- Proof by tracking witness existence in `Fin N`:
  have haux : ∀ (n : Nat) (Q : Fin n → Bool),
      (∀ i j k : Fin n, Q i = true → Q j = true → Q k = true → i = j ∨ i = k ∨ j = k) →
      (countFin Q = 0 → ∀ i, Q i = false) ∧
      (countFin Q = 1 → ∃ a, Q a = true) ∧
      (countFin Q = 2 → ∃ a b, a ≠ b ∧ Q a = true ∧ Q b = true) ∧
      countFin Q ≤ 2 := by
    intro n Q hQ
    induction n with
    | zero =>
      refine ⟨fun _ i => Fin.elim0 i, fun h => by simp [countFin] at h,
              fun h => by simp [countFin] at h, by simp [countFin]⟩
    | succ n ih =>
      let Q' : Fin n → Bool := fun i => Q i.castSucc
      have hQ' : ∀ i j k : Fin n, Q' i = true → Q' j = true → Q' k = true →
          i = j ∨ i = k ∨ j = k := by
        intro i j k hi hj hk
        rcases hQ i.castSucc j.castSucc k.castSucc hi hj hk with e | e | e
        · exact Or.inl (Fin.ext (congrArg (@Fin.val (n + 1)) e))
        · exact Or.inr (Or.inl (Fin.ext (congrArg (@Fin.val (n + 1)) e)))
        · exact Or.inr (Or.inr (Fin.ext (congrArg (@Fin.val (n + 1)) e)))
      obtain ⟨h0, h1, h2', hle⟩ := ih Q' hQ'
      cases hlast : Q (Fin.last n)
      · -- Q (Fin.last n) = false
        have hcnt : countFin Q = countFin Q' := by simp [countFin, Q', hlast]
        rw [hcnt]
        refine ⟨?_, ?_, ?_, hle⟩
        · intro hc i
          by_cases hil : i = Fin.last n
          · subst hil; exact hlast
          · have hlt : i.val < n := by
              have : i.val ≠ n := fun hv => hil (Fin.ext hv)
              omega
            exact h0 hc ⟨i.val, hlt⟩
        · intro hc
          obtain ⟨a, ha⟩ := h1 hc
          exact ⟨a.castSucc, ha⟩
        · intro hc
          obtain ⟨a, b, hab, ha, hb⟩ := h2' hc
          exact ⟨a.castSucc, b.castSucc,
            fun he => hab (Fin.ext (congrArg (@Fin.val (n + 1)) he)), ha, hb⟩
      · -- Q (Fin.last n) = true
        have hcnt : countFin Q = countFin Q' + 1 := by simp [countFin, Q', hlast]
        have hle1 : countFin Q' ≤ 1 := by
          cases hc : countFin Q' with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m' =>
              exfalso
              have heq2 : countFin Q' = 2 := by omega
              obtain ⟨a, b, hab, ha, hb⟩ := h2' heq2
              rcases hQ a.castSucc b.castSucc (Fin.last n) ha hb hlast with e | e | e
              · exact hab (Fin.ext (congrArg (@Fin.val (n + 1)) e))
              · have : a.val = n := congrArg (@Fin.val (n + 1)) e
                omega
              · have : b.val = n := congrArg (@Fin.val (n + 1)) e
                omega
        rw [hcnt]
        refine ⟨fun hc => by omega, ?_, ?_, by omega⟩
        · intro _
          exact ⟨Fin.last n, hlast⟩
        · intro hc
          have hc1 : countFin Q' = 1 := by omega
          obtain ⟨a, ha⟩ := h1 hc1
          refine ⟨a.castSucc, Fin.last n, ?_, ha, hlast⟩
          intro he
          have : a.val = n := congrArg (@Fin.val (n + 1)) he
          omega
  exact (haux N P h2).2.2.2

/-- **Corollary (FAEST' Degree-`≤ 2` Meeting Probability Bound `p ≤ 2 / 2^λ` with Grinding):**
    For any challenge admissibility predicate `grindOk : Fin (2^λ) → Bool` and challenge-to-field
    map `Δ : Fin (2^λ) → F` that is injective on `{i : grindOk i = true}` (matching upstream
    `000006/lean/Potluck/Binding/Verify.lean:18-19, 41`), and any two distinct degree-`≤ 2`
    polynomials `p ≠ q`, the exact rational fraction of challenges that are BOTH grinding-valid
    (`grindOk i = true`) AND satisfy `p(Δ(i)) = q(Δ(i))` is at most `2 / 2^λ`. -/
theorem polyDeg2_meeting_prob_le_two_div_pow {F : Type} [DecidableEq F]
    (D : IntegralDomain F) (lam : Nat)
    (grindOk : Fin (2 ^ lam) → Bool)
    (Δ : Fin (2 ^ lam) → F)
    (hΔ_inj : ∀ i j, grindOk i = true → grindOk j = true → Δ i = Δ j → i = j)
    (p q : PolyDeg2 F) (hne : p ≠ q) :
    NNRat.mkDiv
      (countFin (fun i : Fin (2 ^ lam) => grindOk i && decide (p.eval D (Δ i) = q.eval D (Δ i))))
      (2 ^ lam) (Nat.two_pow_pos lam) ≤
    NNRat.mkDiv 2 (2 ^ lam) (Nat.two_pow_pos lam) := by
  show countFin _ * 2 ^ lam ≤ 2 * 2 ^ lam
  apply Nat.mul_le_mul_right
  apply countFin_le_two_of_at_most_two
  intro i j k hi hj hk
  have ⟨gi, di⟩ := Bool.and_eq_true_iff.mp hi
  have ⟨gj, dj⟩ := Bool.and_eq_true_iff.mp hj
  have ⟨gk, dk⟩ := Bool.and_eq_true_iff.mp hk
  have ei : p.eval D (Δ i) = q.eval D (Δ i) := of_decide_eq_true di
  have ej : p.eval D (Δ j) = q.eval D (Δ j) := of_decide_eq_true dj
  have ek : p.eval D (Δ k) = q.eval D (Δ k) := of_decide_eq_true dk
  rcases polyDeg2_distinct_at_most_two_roots D p q hne (Δ i) (Δ j) (Δ k) ei ej ek with
    e | e | e
  · exact Or.inl (hΔ_inj i j gi gj e)
  · exact Or.inr (Or.inl (hΔ_inj i k gi gk e))
  · exact Or.inr (Or.inr (hΔ_inj j k gj gk e))

/-! ## 2. Sharp Compressed-Oracle Single-Step Constant `√(6p)` -/

/-- **Theorem (Sharp Compressed-Oracle Step Norm `√(6p)`):**
    For any `c, a, b : Int` representing the orthonormal-basis projections
    `(c_⊥, ⟨u|φ⟩, ⟨u_ŷ|φ⟩)` of a unit state in `Ran(I - P_L)`, and any signs
    `s1, s2 ∈ {±1}` coming from `P_L |u_ŷ⟩` and `P_L |u⟩`, we have
    `(s1*(c - a) + s2*(a - b))^2 ≤ 6 * (c^2 + a^2 + b^2)`.
    Combined with `‖P_L |u⟩‖ = ‖P_L |u_ŷ⟩‖ = √p`, this yields the exact transition norm
    `‖P_L cStO_{x,ŷ} (I - P_L)‖ ≤ √(6p)` — and equality holds at `(c, a, b) = (1, -2, 1)`. -/
theorem compressed_oracle_step_norm_six_p (c a b : Int) (s1 s2 : Bool) :
    let t1 := if s1 then (c - a) else -(c - a)
    let t2 := if s2 then (a - b) else -(a - b)
    (t1 + t2) * (t1 + t2) ≤ 6 * (c * c + a * a + b * b) := by
  have hmain : (c - 2 * a + b) * (c - 2 * a + b) ≤ 6 * (c * c + a * a + b * b) := by
    have hs1 : 0 ≤ (c - b) * (c - b) := int_sq_nonneg _
    have hs2 : 0 ≤ (2 * c + a) * (2 * c + a) := int_sq_nonneg _
    have hs3 : 0 ≤ (a + 2 * b) * (a + 2 * b) := int_sq_nonneg _
    have hid : 6 * (c * c + a * a + b * b) - (c - 2 * a + b) * (c - 2 * a + b) =
        (c - b) * (c - b) + (2 * c + a) * (2 * c + a) + (a + 2 * b) * (a + 2 * b) := by
      have e0 : (c - 2 * a + b) * (c - 2 * a + b) =
          c * c + 4 * (a * a) + b * b - 4 * (c * a) + 2 * (c * b) - 4 * (a * b) := by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
        have h1 : a * c = c * a := Int.mul_comm a c
        have h2 : b * c = c * b := Int.mul_comm b c
        have h3 : b * a = a * b := Int.mul_comm b a
        have h4 : 2 * a * c = 2 * (c * a) := by rw [Int.mul_assoc, h1]
        have h5 : c * (2 * a) = 2 * (c * a) := by rw [← Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]
        have h6 : 2 * a * (2 * a) = 4 * (a * a) := by
          have : (2 : Int) * a * (2 * a) = (2 * 2) * (a * a) := by
            rw [Int.mul_assoc, ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc, ← Int.mul_assoc]
          omega
        have h7 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
        have h8 : b * (2 * a) = 2 * (a * b) := by
          rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc, h3]
        omega
      have e1 : (c - b) * (c - b) = c * c - 2 * (c * b) + b * b := by
        simp only [Int.sub_mul, Int.mul_sub]
        have : b * c = c * b := Int.mul_comm b c
        omega
      have e2 : (2 * c + a) * (2 * c + a) = 4 * (c * c) + 4 * (c * a) + a * a := by
        simp only [Int.add_mul, Int.mul_add]
        have h1 : a * (2 * c) = 2 * (c * a) := by
          rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc, Int.mul_comm a c]
        have h2 : 2 * c * a = 2 * (c * a) := Int.mul_assoc 2 c a
        have h3 : 2 * c * (2 * c) = 4 * (c * c) := by
          have : (2 : Int) * c * (2 * c) = (2 * 2) * (c * c) := by
            rw [Int.mul_assoc, ← Int.mul_assoc c 2 c, Int.mul_comm c 2, Int.mul_assoc, ← Int.mul_assoc]
          omega
        omega
      have e3 : (a + 2 * b) * (a + 2 * b) = a * a + 4 * (a * b) + 4 * (b * b) := by
        simp only [Int.add_mul, Int.mul_add]
        have h1 : 2 * b * a = 2 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
        have h2 : a * (2 * b) = 2 * (a * b) := by
          rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
        have h3 : 2 * b * (2 * b) = 4 * (b * b) := by
          have : (2 : Int) * b * (2 * b) = (2 * 2) * (b * b) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2, Int.mul_assoc, ← Int.mul_assoc]
          omega
        omega
      omega
    omega
  have hcb : (c - b) * (c - b) ≤ 6 * (c * c + a * a + b * b) := by
    have h2 : (c + b) * (c + b) ≥ 0 := int_sq_nonneg _
    have ha : 0 ≤ a * a := int_sq_nonneg _
    have hc : 0 ≤ c * c := int_sq_nonneg _
    have hb : 0 ≤ b * b := int_sq_nonneg _
    have h1 : (c - b) * (c - b) + (c + b) * (c + b) = 2 * (c * c + b * b) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      have : b * c = c * b := Int.mul_comm b c
      omega
    omega
  cases s1 <;> cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · -- false, false: -(c - a) + -(a - b) = -(c - b)
    have heq : -(c - a) + -(a - b) = -(c - b) := by omega
    rw [heq, Int.neg_mul_neg]; exact hcb
  · -- false, true: -(c - a) + (a - b) = -(c - 2a + b)
    have heq : -(c - a) + (a - b) = -(c - 2 * a + b) := by omega
    rw [heq, Int.neg_mul_neg]; exact hmain
  · -- true, false: (c - a) + -(a - b) = c - 2a + b
    have heq : (c - a) + -(a - b) = c - 2 * a + b := by omega
    rw [heq]; exact hmain
  · -- true, true: (c - a) + (a - b) = c - b
    have heq : (c - a) + (a - b) = c - b := by omega
    rw [heq]; exact hcb

/-- Exact tightness witness: equality `6 * (1^2 + (-2)^2 + 1^2) = 36 = (1 - 2*(-2) + 1)^2` holds. -/
theorem compressed_oracle_step_norm_six_p_sharp :
    let c : Int := 1
    let a : Int := -2
    let b : Int := 1
    ((c - a) + -(a - b)) * ((c - a) + -(a - b)) = 6 * (c * c + a * a + b * b) := by
  decide

/-! ## 3. Exact Pascal Amplitude Induction & Hockey-Stick Heavy-Polynomial Tail -/

/-- **Theorem (Pascal Amplitude Induction):**
    If `A(t, k)` satisfies the compressed-oracle heavy-polynomial recurrence
    `A(t, 0) ≤ 1`, `A(0, k+1) ≤ 0`, and `A(t+1, k+1) ≤ A(t, k+1) + c * A(t, k)`,
    then for ALL `t, k : Nat`:
    `A(t, k) ≤ C(t, k) * c^k`. -/
theorem pascal_amplitude_induction (A : Nat → Nat → NNRat) (c : NNRat)
    (h0 : ∀ t, A t 0 ≤ 1)
    (hk : ∀ k, A 0 (k + 1) ≤ 0)
    (hstep : ∀ t k, A (t + 1) (k + 1) ≤ A t (k + 1) + c * A t k) :
    ∀ t k, A t k ≤ NNRat.ofNat (binom t k) * NNRat.pow c k := by
  intro t
  induction t with
  | zero =>
    intro k
    cases k with
    | zero =>
      exact NNRat.le_trans (h0 0) (NNRat.le_mul_one 1)
    | succ k =>
      exact NNRat.le_trans (hk k) (NNRat.zero_le _)
  | succ t ih =>
    intro k
    cases k with
    | zero =>
      exact NNRat.le_trans (h0 (t + 1)) (NNRat.le_mul_one 1)
    | succ k =>
      have h1 : A t (k + 1) ≤ NNRat.ofNat (binom t (k + 1)) * NNRat.pow c (k + 1) :=
        ih (k + 1)
      have h2 : c * A t k ≤ c * (NNRat.ofNat (binom t k) * NNRat.pow c k) :=
        NNRat.mul_le_mul (NNRat.le_refl c) (ih k)
      have h2' : c * (NNRat.ofNat (binom t k) * NNRat.pow c k) ≤
          NNRat.ofNat (binom t k) * NNRat.pow c (k + 1) := by
        have e1 : c * (NNRat.ofNat (binom t k) * NNRat.pow c k) ≤
            (c * NNRat.ofNat (binom t k)) * NNRat.pow c k :=
          NNRat.mul_assoc_ge _ _ _
        have e2 : (c * NNRat.ofNat (binom t k)) * NNRat.pow c k ≤
            (NNRat.ofNat (binom t k) * c) * NNRat.pow c k :=
          NNRat.mul_le_mul (NNRat.mul_comm_le _ _) (NNRat.le_refl _)
        have e3 : (NNRat.ofNat (binom t k) * c) * NNRat.pow c k ≤
            NNRat.ofNat (binom t k) * (c * NNRat.pow c k) :=
          NNRat.mul_assoc_le _ _ _
        exact NNRat.le_trans e1 (NNRat.le_trans e2 e3)
      have hsum : A (t + 1) (k + 1) ≤
          NNRat.ofNat (binom t (k + 1)) * NNRat.pow c (k + 1) +
          NNRat.ofNat (binom t k) * NNRat.pow c (k + 1) :=
        NNRat.le_trans (hstep t k) (NNRat.add_le_add h1 (NNRat.le_trans h2 h2'))
      have hfac :
          NNRat.ofNat (binom t (k + 1)) * NNRat.pow c (k + 1) +
          NNRat.ofNat (binom t k) * NNRat.pow c (k + 1) ≤
          (NNRat.ofNat (binom t (k + 1)) + NNRat.ofNat (binom t k)) * NNRat.pow c (k + 1) :=
        NNRat.mul_add_right_le _ _ _
      have hadd : NNRat.ofNat (binom t (k + 1)) + NNRat.ofNat (binom t k) ≤
          NNRat.ofNat (binom (t + 1) (k + 1)) := by
        rw [binom_succ_succ, Nat.add_comm (binom t k) (binom t (k + 1))]
        exact NNRat.ofNat_add_le _ _
      exact NNRat.le_trans hsum (NNRat.le_trans hfac (NNRat.mul_le_mul hadd (NNRat.le_refl _)))

/-- **Theorem (Hockey-Stick Heavy-Polynomial Tail Bound):**
    Summing step-by-step heavy-polynomial entry amplitudes `A(t, m - 1) * c` over all
    `t = 0, ..., q_3 - 1` yields the exact closed-form Hockey-Stick bound `C(q_3, m) * c^m`. -/
theorem heavy_polynomial_hockey_stick_tail (A : Nat → Nat → NNRat) (c : NNRat)
    (h0 : ∀ t, A t 0 ≤ 1)
    (hk : ∀ k, A 0 (k + 1) ≤ 0)
    (hstep : ∀ t k, A (t + 1) (k + 1) ≤ A t (k + 1) + c * A t k)
    (q3 m : Nat) (hm : 1 ≤ m) :
    NNRat.finSum (fun t : Fin q3 => A t.val (m - 1) * c) ≤
      NNRat.ofNat (binom q3 m) * NNRat.pow c m := by
  have hind := pascal_amplitude_induction A c h0 hk hstep
  have hpt : ∀ t : Fin q3,
      A t.val (m - 1) * c ≤ NNRat.ofNat (binom t.val (m - 1)) * NNRat.pow c m := by
    intro t
    have h1 := NNRat.mul_le_mul (hind t.val (m - 1)) (NNRat.le_refl c)
    have h2 : (NNRat.ofNat (binom t.val (m - 1)) * NNRat.pow c (m - 1)) * c ≤
        NNRat.ofNat (binom t.val (m - 1)) * (NNRat.pow c (m - 1) * c) :=
      NNRat.mul_assoc_le _ _ _
    have h3 : NNRat.pow c (m - 1) * c ≤ NNRat.pow c m := by
      have hm_eq : m - 1 + 1 = m := by omega
      have hp := NNRat.pow_mul_le c (m - 1)
      rwa [hm_eq] at hp
    exact NNRat.le_trans h1 (NNRat.le_trans h2 (NNRat.mul_le_mul (NNRat.le_refl _) h3))
  have hsum1 := NNRat.finSum_le_of_pointwise hpt
  have hsum2 := NNRat.finSum_mul_right_le (fun t : Fin q3 => NNRat.ofNat (binom t.val (m - 1)))
    (NNRat.pow c m)
  have hsum3 := NNRat.finSum_ofNat_le (fun t : Fin q3 => binom t.val (m - 1))
  rw [hockey_stick_identity q3 m hm] at hsum3
  exact NNRat.le_trans hsum1 (NNRat.le_trans hsum2 (NNRat.mul_le_mul hsum3 (NNRat.le_refl _)))

/-- Exact symbolic heavy-polynomial union bound for even threshold `m = 2 * r`:
    `2^(3λ) * C(q_3, 2r) * (12 / 2^λ)^r ≤ (2^(3λ) * q_3^(2r) * 12^r) / ((2r)! * (2^λ)^r)`. -/
theorem heavy_polynomial_union_tail_even (lam q3 r : Nat) :
    NNRat.twoPow (3 * lam) *
      (NNRat.ofNat (binom q3 (2 * r)) *
        NNRat.pow (NNRat.mkDiv 12 (2 ^ lam) (Nat.two_pow_pos lam)) r) ≤
    NNRat.mkDiv (2 ^ (3 * lam) * q3 ^ (2 * r) * 12 ^ r)
      (fact (2 * r) * (2 ^ lam) ^ r)
      (Nat.mul_pos (fact_pos (2 * r)) (Nat.pow_pos (Nat.two_pow_pos lam))) := by
  show (2 ^ (3 * lam) * (binom q3 (2 * r) * (NNRat.pow (NNRat.mkDiv 12 (2 ^ lam) _) r).num)) *
         (fact (2 * r) * (2 ^ lam) ^ r) ≤
       (2 ^ (3 * lam) * q3 ^ (2 * r) * 12 ^ r) *
         (1 * (1 * (NNRat.pow (NNRat.mkDiv 12 (2 ^ lam) _) r).den))
  rw [NNRat.pow_num, NNRat.pow_den]
  simp only [NNRat.mkDiv, Nat.one_mul]
  have hbf : binom q3 (2 * r) * fact (2 * r) ≤ q3 ^ (2 * r) :=
    binom_mul_fact_le_pow q3 (2 * r)
  have hL : 2 ^ (3 * lam) * (binom q3 (2 * r) * 12 ^ r) * (fact (2 * r) * (2 ^ lam) ^ r) =
      (binom q3 (2 * r) * fact (2 * r)) * (2 ^ (3 * lam) * 12 ^ r * (2 ^ lam) ^ r) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hR : 2 ^ (3 * lam) * q3 ^ (2 * r) * 12 ^ r * (2 ^ lam) ^ r =
      q3 ^ (2 * r) * (2 ^ (3 * lam) * 12 ^ r * (2 ^ lam) ^ r) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hL, hR]
  exact Nat.mul_le_mul_right _ hbf

/-- Helper reducing the concrete heavy-polynomial union tail `2^(3λ) * C(2^e, 2r) * (12 / 2^λ)^r < 2^-T`
    to a tiny exponent-cancelled integer inequality `2^E1 * 2^E2 * 3^r < (2r)!` (split so every
    power-of-two exponent stays `≤ 256`, zero threshold warnings!). -/
theorem heavy_tail_lt_invTwoPow (lam e r T E1 E2 : Nat)
    (hexp : 3 * lam + 2 * r * e + 2 * r + T = lam * r + (E1 + E2))
    (hcheck : 2 ^ E1 * 2 ^ E2 * 3 ^ r < fact (2 * r)) :
    NNRat.twoPow (3 * lam) *
      (NNRat.ofNat (binom (2 ^ e) (2 * r)) *
        NNRat.pow (NNRat.mkDiv 12 (2 ^ lam) (Nat.two_pow_pos lam)) r) <
    NNRat.invTwoPow T := by
  apply NNRat.lt_of_le_of_lt (heavy_polynomial_union_tail_even lam (2 ^ e) r)
  show (2 ^ (3 * lam) * (2 ^ e) ^ (2 * r) * 12 ^ r) * 2 ^ T <
       1 * (fact (2 * r) * (2 ^ lam) ^ r)
  rw [Nat.one_mul]
  have h12 : (12 : Nat) ^ r = 2 ^ (2 * r) * 3 ^ r := by
    have h4 : (12 : Nat) = 4 * 3 := rfl
    rw [h4, Nat.mul_pow]
    have h4pow : (4 : Nat) ^ r = 2 ^ (2 * r) := by
      have : (4 : Nat) = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_mul]
    rw [h4pow]
  have hepow : (2 ^ e) ^ (2 * r) = 2 ^ (2 * r * e) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hlampow : (2 ^ lam) ^ r = 2 ^ (lam * r) := by
    rw [← Nat.pow_mul]
  rw [h12, hepow, hlampow]
  have hL : 2 ^ (3 * lam) * 2 ^ (2 * r * e) * (2 ^ (2 * r) * 3 ^ r) * 2 ^ T =
      (2 ^ E1 * 2 ^ E2 * 3 ^ r) * 2 ^ (lam * r) := by
    have hcombine :
        2 ^ (3 * lam) * 2 ^ (2 * r * e) * (2 ^ (2 * r) * 3 ^ r) * 2 ^ T =
        2 ^ (3 * lam + 2 * r * e + 2 * r + T) * 3 ^ r := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      ac_rfl
    rw [hcombine, hexp, Nat.pow_add, Nat.pow_add]
    ac_rfl
  rw [hL]
  exact Nat.mul_lt_mul_of_pos_right hcheck (Nat.two_pow_pos (lam * r))

/-- Helper for the `H_0` collision term `8 * (2^e)^3 / (3 * 2^(2λ)) < 2^-T`. -/
theorem h0_collision_lt_invTwoPow (lam e T : Nat)
    (h : 3 + 3 * e + T ≤ 2 * lam) :
    NNRat.mkDiv (8 * (2 ^ e) ^ 3) (3 * 2 ^ (2 * lam))
      (Nat.mul_pos (by decide) (Nat.two_pow_pos (2 * lam))) <
    NNRat.invTwoPow T := by
  show (8 * (2 ^ e) ^ 3) * 2 ^ T < 1 * (3 * 2 ^ (2 * lam))
  rw [Nat.one_mul]
  have hL : (8 * (2 ^ e) ^ 3) * 2 ^ T = 2 ^ (3 + 3 * e + T) := by
    have h8 : (8 : Nat) = 2 ^ 3 := rfl
    have h3e : (2 ^ e) ^ 3 = 2 ^ (3 * e) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h8, h3e, ← Nat.pow_add, ← Nat.pow_add]
  rw [hL]
  have hle : 2 ^ (3 + 3 * e + T) ≤ 2 ^ (2 * lam) := Nat.pow_le_pow_right (by decide) h
  have hpos : 0 < 2 ^ (2 * lam) := Nat.two_pow_pos (2 * lam)
  omega

/-- Helper for main squared term `6 * m * (2^e)^2 / 2^lam < 1/2`. -/
theorem main_sq_lt_half (lam m e : Nat)
    (h : 2 * e ≤ lam)
    (hcheck : 12 * m < 2 ^ (lam - 2 * e)) :
    NNRat.mkDiv (6 * m * (2 ^ e) ^ 2) (2 ^ lam) (Nat.two_pow_pos lam) <
      NNRat.mkDiv 1 2 := by
  show (6 * m * (2 ^ e) ^ 2) * 2 < 1 * 2 ^ lam
  rw [Nat.one_mul]
  have h2e : (2 ^ e) ^ 2 = 2 ^ (2 * e) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h2e]
  have hL : 6 * m * 2 ^ (2 * e) * 2 = (12 * m) * 2 ^ (2 * e) := by
    calc 6 * m * 2 ^ (2 * e) * 2 = (6 * 2) * m * 2 ^ (2 * e) := by ac_rfl
      _ = (12 * m) * 2 ^ (2 * e) := rfl
  have hR : 2 ^ lam = 2 ^ (lam - 2 * e) * 2 ^ (2 * e) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  rw [hL, hR]
  exact Nat.mul_lt_mul_of_pos_right hcheck (Nat.two_pow_pos (2 * e))

/-! ## 4. Exact Rational Concrete Certificates at `λ ∈ {128, 192, 256}` -/

/-- Exact rational upper bound for the combined FAEST' quantum message-binding probability
    `(s + tail + ext)^2 + h0 < 1/2` via `sqrt_add_sq_le_of_le_one`, requiring only
    `main_sq + 2 * B + B^2 + h0 < 1/2`. -/
theorem combined_qbind_lt_half {s A tail ext h0 B : NNRat}
    (hs : s * s ≤ A) (hA : A ≤ 1)
    (hB : tail + ext ≤ B)
    (htot : A + (2 : NNRat) * B + B * B + h0 < NNRat.mkDiv 1 2) :
    (s + (tail + ext)) * (s + (tail + ext)) + h0 < NNRat.mkDiv 1 2 := by
  have h1 : (s + (tail + ext)) * (s + (tail + ext)) ≤ (s + B) * (s + B) :=
    NNRat.mul_le_mul (NNRat.add_le_add (NNRat.le_refl s) hB)
      (NNRat.add_le_add (NNRat.le_refl s) hB)
  have h2 := NNRat.sqrt_add_sq_le_of_le_one (B := B) hs hA
  have h3 := NNRat.add_le_add (NNRat.le_trans h1 h2) (NNRat.le_refl h0)
  exact NNRat.lt_of_le_of_lt h3 htot

/-- **Concrete Certificate (`λ = 128`, `m = 60`, `q_3 = q_0 = 2^59`):**
    Exact crossing `2^59.25` vs upstream BHT `2^42.67` (`+16.59` bits).
    Certifies:
    (1) Main squared term `6 * 60 * (2^59)^2 / 2^128 < 1/2` (`= 45/128`),
    (2) Heavy-polynomial union tail `2^(3*128) * C(2^59, 60) * (12 / 2^128)^30 < 2^-60`,
    (3) `H_0` collision term `8 * (2^59)^3 / (3 * 2^256) < 2^-10`,
    (4) Full combined quantum binding bound `< 1/2` (for any `s` with `s^2 ≤ 45/128`),
    (5) `2^59 / 2^43 = 2^16` (strictly 16 integer bits above `2^43` BHT). -/
theorem faest_prime_qbind_128_cert :
    (NNRat.mkDiv (6 * 60 * (2 ^ 59) ^ 2) (2 ^ 128) (Nat.two_pow_pos 128) < NNRat.mkDiv 1 2) ∧
    (NNRat.twoPow (3 * 128) *
      (NNRat.ofNat (binom (2 ^ 59) 60) *
        NNRat.pow (NNRat.mkDiv 12 (2 ^ 128) (Nat.two_pow_pos 128)) 30) < NNRat.invTwoPow 60) ∧
    (NNRat.mkDiv (8 * (2 ^ 59) ^ 3) (3 * 2 ^ (2 * 128))
      (Nat.mul_pos (by decide) (Nat.two_pow_pos (2 * 128))) < NNRat.invTwoPow 10) ∧
    (NNRat.mkDiv 45 128 + (2 : NNRat) * NNRat.invTwoPow 59 +
      NNRat.invTwoPow 59 * NNRat.invTwoPow 59 + NNRat.invTwoPow 10 < NNRat.mkDiv 1 2) ∧
    (2 ^ 59 = 2 ^ 43 * 2 ^ 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact main_sq_lt_half 128 60 59 (by omega) (by decide)
  · exact heavy_tail_lt_invTwoPow 128 59 30 60 104 100 (by omega) (by decide)
  · exact h0_collision_lt_invTwoPow 128 59 10 (by omega)
  · decide
  · decide

/-- **Concrete Certificate (`λ = 192`, `m = 80`, `q_3 = q_0 = 2^91`):**
    Exact crossing `2^91.05` vs upstream BHT `2^64.00` (`+27.05` bits).
    Certifies:
    (1) Main squared term `6 * 80 * (2^91)^2 / 2^192 < 1/2` (`= 15/32`),
    (2) Heavy-polynomial union tail `2^(3*192) * C(2^91, 80) * (12 / 2^192)^40 < 2^-66`,
    (3) `H_0` collision term `8 * (2^91)^3 / (3 * 2^384) < 2^-10`,
    (4) Full combined quantum binding bound `< 1/2`,
    (5) `2^91 = 2^64 * 2^27` (`+27` integer bits above BHT `2^64`). -/
theorem faest_prime_qbind_192_cert :
    (NNRat.mkDiv (6 * 80 * (2 ^ 91) ^ 2) (2 ^ 192) (Nat.two_pow_pos 192) < NNRat.mkDiv 1 2) ∧
    (NNRat.twoPow (3 * 192) *
      (NNRat.ofNat (binom (2 ^ 91) 80) *
        NNRat.pow (NNRat.mkDiv 12 (2 ^ 192) (Nat.two_pow_pos 192)) 40) < NNRat.invTwoPow 66) ∧
    (NNRat.mkDiv (8 * (2 ^ 91) ^ 3) (3 * 2 ^ (2 * 192))
      (Nat.mul_pos (by decide) (Nat.two_pow_pos (2 * 192))) < NNRat.invTwoPow 10) ∧
    (NNRat.mkDiv 15 32 + (2 : NNRat) * NNRat.invTwoPow 65 +
      NNRat.invTwoPow 65 * NNRat.invTwoPow 65 + NNRat.invTwoPow 10 < NNRat.mkDiv 1 2) ∧
    (2 ^ 91 = 2 ^ 64 * 2 ^ 27) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact main_sq_lt_half 192 80 91 (by omega) (by decide)
  · exact heavy_tail_lt_invTwoPow 192 91 40 66 162 160 (by omega) (by decide)
  · exact h0_collision_lt_invTwoPow 192 91 10 (by omega)
  · decide
  · decide

/-- **Concrete Certificate (`λ = 256`, `m = 98`, `q_3 = q_0 = 2^122`):**
    Exact crossing `2^122.90` vs upstream BHT `2^85.33` (`+37.57` bits).
    Certifies:
    (1) Main squared term `6 * 98 * (2^122)^2 / 2^256 < 1/2` (`= 147/1024`),
    (2) Heavy-polynomial union tail `2^(3*256) * C(2^122, 98) * (12 / 2^256)^49 < 2^-62`,
    (3) `H_0` collision term `8 * (2^122)^3 / (3 * 2^512) < 2^-10`,
    (4) Full combined quantum binding bound `< 1/2`,
    (5) `2^122 = 2^86 * 2^36` (`> 36` integer bits above `2^85.33` BHT). -/
theorem faest_prime_qbind_256_cert :
    (NNRat.mkDiv (6 * 98 * (2 ^ 122) ^ 2) (2 ^ 256) (Nat.two_pow_pos 256) < NNRat.mkDiv 1 2) ∧
    (NNRat.twoPow (3 * 256) *
      (NNRat.ofNat (binom (2 ^ 122) 98) *
        NNRat.pow (NNRat.mkDiv 12 (2 ^ 256) (Nat.two_pow_pos 256)) 49) < NNRat.invTwoPow 62) ∧
    (NNRat.mkDiv (8 * (2 ^ 122) ^ 3) (3 * 2 ^ (2 * 256))
      (Nat.mul_pos (by decide) (Nat.two_pow_pos (2 * 256))) < NNRat.invTwoPow 10) ∧
    (NNRat.mkDiv 147 1024 + (2 : NNRat) * NNRat.invTwoPow 61 +
      NNRat.invTwoPow 61 * NNRat.invTwoPow 61 + NNRat.invTwoPow 10 < NNRat.mkDiv 1 2) ∧
    (2 ^ 122 = 2 ^ 86 * 2 ^ 36) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact main_sq_lt_half 256 98 122 (by omega) (by decide)
  · exact heavy_tail_lt_invTwoPow 256 122 49 62 170 170 (by omega) (by decide)
  · exact h0_collision_lt_invTwoPow 256 122 10 (by omega)
  · decide
  · decide

end NistQrom

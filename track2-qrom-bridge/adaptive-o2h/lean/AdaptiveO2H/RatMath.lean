/-!
# Exact Arithmetic & Discrete Cauchy–Schwarz (`RatMath`) — Zero-Mathlib, Zero-Axiom Kernel Math

Self-contained kernel foundations for:
1. Exact nonnegative rationals `NNRat` (`add`, `mul`, `div`, `twoPow`, `invTwoPow`, `SqLe`).
2. Exact finite sums over `Fin n` (`finSumInt`, `finSumNat`) with linearity and discrete
   Cauchy–Schwarz (`finSumInt_sq_le_mul_finSumInt_sq`, `finSumNat_sq_le_mul_finSumNat_sq`),
   used directly in our finite-dimensional Hilbert-space POVM validity and compressed-oracle
   upper bound proofs.
-/

namespace AdaptiveO2H

/-! ## 1. Finite Sums over `Fin n` and Exact Discrete Cauchy–Schwarz -/

/-- Exact sum `∑_{i : Fin n} f i` in `Int`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Exact sum `∑_{i : Fin n} f i` in `Nat`. -/
def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSumInt_zero (n : Nat) : finSumInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumInt, ih]

theorem finSumInt_const (n : Nat) (c : Int) :
    finSumInt (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
    rw [hcast, Int.add_mul, Int.one_mul]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih]
    omega

theorem finSumInt_neg {n : Nat} (f : Fin n → Int) :
    finSumInt (fun i => -f i) = -finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih]
    omega

theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih, Int.mul_add]

theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSumInt (fun i => f i * c) = finSumInt f * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih, Int.add_mul]

theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumInt_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumInt f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSumInt]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    omega

theorem finSumInt_single {n : Nat} (k : Fin n) (v : Int) :
    finSumInt (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumInt]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSumInt (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have : i.val = n := congrArg Fin.val heq
            omega
          simp [hne]
      simp [h0]
    · have hlt : k.val < n := by
        have hk2 : k.val ≠ n := by
          intro hval; apply hk; exact Fin.ext hval
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hne_last : Fin.last n ≠ k := fun h => hk h.symm
      have hsub : finSumInt (fun i : Fin n => if i.castSucc = k then v else 0) = v := by
        rw [finSumInt_congr (g := fun i : Fin n => if i = k' then v else 0)]
        · exact ih k'
        · intro i
          have hiff : (i.castSucc = k) ↔ (i = k') := by
            constructor
            · intro heq; exact Fin.ext (congrArg (@Fin.val (n + 1)) heq)
            · intro heq; rw [heq, hk_eq]
          by_cases hi : i = k'
          · simp [hi, hk_eq]
          · have : i.castSucc ≠ k := fun h => hi (hiff.mp h)
            simp [hi, this]
      simp [hne_last, hsub]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have e : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [e]; exact Int.mul_nonneg h' h'

theorem int_two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have e : (a - b) * (a - b) = a * a + b * b - 2 * a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : b * a = a * b := Int.mul_comm b a
    have c2 : 2 * a * b = a * b + a * b := by
      have : (2 : Int) * a = a + a := by omega
      rw [this, Int.add_mul]
    omega
  omega

/-- Exact `Int` Cauchy–Schwarz on `Fin n`: `(∑ f i)^2 ≤ n * ∑ (f i)^2`. -/
theorem finSumInt_sq_le_mul_finSumInt_sq {n : Nat} (f : Fin n → Int) :
    finSumInt f * finSumInt f ≤ (n : Int) * finSumInt (fun i => f i * f i) := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    let S := finSumInt (fun i : Fin n => f i.castSucc)
    let Q := finSumInt (fun i : Fin n => f i.castSucc * f i.castSucc)
    let x := f (Fin.last n)
    show (S + x) * (S + x) ≤ ((n + 1 : Nat) : Int) * (Q + x * x)
    have ih' : S * S ≤ (n : Int) * Q := ih (fun i => f i.castSucc)
    -- Step: (S + x)^2 = S^2 + 2 S x + x^2, and
    -- (n + 1)(Q + x^2) - (S + x)^2 = (n Q - S^2) + (Q - 2 S x + n x^2)
    -- where Q - 2 S x + n x^2 = ∑_{i < n} (f i - x)^2 ≥ 0!
    have hsum_sq : 0 ≤ finSumInt (fun i : Fin n => (f i.castSucc - x) * (f i.castSucc - x)) :=
      finSumInt_nonneg _ (fun i => int_sq_nonneg _)
    have hexp : finSumInt (fun i : Fin n => (f i.castSucc - x) * (f i.castSucc - x)) =
        Q - 2 * S * x + (n : Int) * (x * x) := by
      have hterm : ∀ i : Fin n,
          (f i.castSucc - x) * (f i.castSucc - x) =
          f i.castSucc * f i.castSucc + (-(2 * x) * f i.castSucc + x * x) := by
        intro i
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have c1 : x * f i.castSucc = f i.castSucc * x := Int.mul_comm _ _
        have c2 : -(2 * x) * f i.castSucc = -(f i.castSucc * x + f i.castSucc * x) := by
          have : 2 * x = x + x := by omega
          rw [this, Int.neg_mul, Int.add_mul, c1]
        omega
      rw [finSumInt_congr hterm, finSumInt_add, finSumInt_add, finSumInt_mul_left, finSumInt_const]
      have c3 : -(2 * x) * S = -(2 * S * x) := by
        rw [Int.neg_mul]
        have e1 : (2 * x) * S = 2 * S * x := by
          rw [Int.mul_assoc, Int.mul_comm x S, ← Int.mul_assoc]
        rw [e1]
      rw [c3]
      omega
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
    have hL : (S + x) * (S + x) = S * S + 2 * S * x + x * x := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : x * S = S * x := Int.mul_comm x S
      have c2 : 2 * S * x = S * x + S * x := by
        have : (2 : Int) * S = S + S := by omega
        rw [this, Int.add_mul]
      omega
    have hR : ((n + 1 : Nat) : Int) * (Q + x * x) = (n : Int) * Q + Q + (n : Int) * (x * x) + x * x := by
      rw [hcast, Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hL, hR]
    omega

theorem finSumInt_single_le_sum_sq {n : Nat} (f : Fin n → Int) (k : Fin n) :
    f k * f k ≤ finSumInt (fun i => f i * f i) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumInt]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : 0 ≤ finSumInt (fun i : Fin n => f i.castSucc * f i.castSucc) :=
        finSumInt_nonneg _ (fun i => int_sq_nonneg _)
      omega
    · have hlt : k.val < n := by
        have hk2 : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have h1 : f k * f k ≤ finSumInt (fun i : Fin n => f i.castSucc * f i.castSucc) := by
        rw [hk_eq]; exact ih (fun i => f i.castSucc) k'
      have h2 : 0 ≤ f (Fin.last n) * f (Fin.last n) := int_sq_nonneg _
      omega

theorem finSumNat_toInt {n : Nat} (f : Fin n → Nat) :
    ((finSumNat f : Nat) : Int) = finSumInt (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, finSumInt, Int.natCast_add, ih]

/-- Exact `Nat` Cauchy–Schwarz on `Fin n`: `(∑ f i)^2 ≤ n * ∑ (f i)^2`. -/
theorem finSumNat_sq_le_mul_finSumNat_sq {n : Nat} (f : Fin n → Nat) :
    finSumNat f * finSumNat f ≤ n * finSumNat (fun i => f i * f i) := by
  have h := finSumInt_sq_le_mul_finSumInt_sq (fun i : Fin n => (f i : Int))
  rw [← finSumNat_toInt] at h
  have hsq : finSumInt (fun i : Fin n => (f i : Int) * (f i : Int)) =
      ((finSumNat (fun i => f i * f i) : Nat) : Int) := by
    rw [finSumNat_toInt]
    exact finSumInt_congr (fun i => (Int.natCast_mul (f i) (f i)).symm)
  rw [hsq, ← Int.natCast_mul, ← Int.natCast_mul] at h
  exact Int.ofNat_le.mp h

theorem finSumNat_le_of_pointwise {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat (fun i => c * f i) = c * finSumNat f := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih => simp only [finSumNat, ih, Nat.mul_add]

theorem finSumNat_const (n c : Nat) :
    finSumNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih, Nat.succ_mul]

/-! ## 2. Exact Nonnegative Rationals (`NNRat`) -/

/-- Exact nonnegative rational number `num / den` with `den > 0`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

def ofNat (n : Nat) : NNRat := ⟨n, 1, Nat.zero_lt_one⟩
def mkDiv (a b : Nat) (hb : 0 < b := by decide) : NNRat := ⟨a, b, hb⟩
def twoPow (k : Nat) : NNRat := ⟨2 ^ k, 1, Nat.zero_lt_one⟩
def invTwoPow (k : Nat) : NNRat := ⟨1, 2 ^ k, Nat.two_pow_pos k⟩

def add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : NNRat) : NNRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def div (a b : NNRat) (hb : 0 < b.num) : NNRat :=
  ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.den_pos hb⟩

instance : OfNat NNRat n where ofNat := ofNat n
instance : Add NNRat where add := add
instance : Mul NNRat where mul := mul

def le (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : NNRat) : Prop := a.num * b.den < b.num * a.den

instance : LE NNRat where le := le
instance : LT NNRat where lt := lt

instance (a b : NNRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance (a b : NNRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem le_refl (a : NNRat) : a ≤ a := Nat.le_refl _
theorem le_of_lt {a b : NNRat} (h : a < b) : a ≤ b := Nat.le_of_lt h

theorem le_trans {a b c : NNRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  show a.num * c.den ≤ c.num * a.den
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have e1 : (a.num * c.den) * b.den = a.num * b.den * c.den := by ac_rfl
    have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have e3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_right h3 b.den_pos

theorem lt_of_le_of_lt {a b c : NNRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den < c.num * b.den * a.den := Nat.mul_lt_mul_of_pos_right h2 a.den_pos
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have e1 : (a.num * c.den) * b.den = a.num * b.den * c.den := by ac_rfl
    have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have e3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_right h3

theorem lt_of_lt_of_le {a b c : NNRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1' : a.num * b.den * c.den < b.num * a.den * c.den := Nat.mul_lt_mul_of_pos_right h1 c.den_pos
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have e1 : (a.num * c.den) * b.den = a.num * b.den * c.den := by ac_rfl
    have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have e3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_right h3

instance : Trans (α := NNRat) LE.le LE.le LE.le where trans := le_trans
instance : Trans (α := NNRat) LE.le LT.lt LT.lt where trans := lt_of_le_of_lt
instance : Trans (α := NNRat) LT.lt LE.le LT.lt where trans := lt_of_lt_of_le
instance : Trans (α := NNRat) LT.lt LT.lt LT.lt where
  trans h1 h2 := lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
       (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have m1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Nat.mul_le_mul_right _ h1
  have m2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Nat.mul_le_mul_right _ h2
  have lhs_eq : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  have rhs_eq : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  rw [lhs_eq, rhs_eq]
  exact Nat.add_le_add m1 m2

theorem mul_le_mul {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  show (a.num * c.num) * (b.den * d.den) ≤ (b.num * d.num) * (a.den * c.den)
  have m := Nat.mul_le_mul h1 h2
  have e1 : (a.num * c.num) * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by ac_rfl
  have e2 : (b.num * d.num) * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by ac_rfl
  rw [e1, e2]; exact m

theorem mul_le_mul_left (c : NNRat) {a b : NNRat} (h : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul (le_refl c) h

theorem mul_le_mul_right (c : NNRat) {a b : NNRat} (h : a ≤ b) : a * c ≤ b * c :=
  mul_le_mul h (le_refl c)

theorem sq_le_sq {a b : NNRat} (h : a ≤ b) : a * a ≤ b * b := mul_le_mul h h

theorem twoPow_mul_le (a b : Nat) : twoPow a * twoPow b ≤ twoPow (a + b) := by
  show 2 ^ a * 2 ^ b * 1 ≤ 2 ^ (a + b) * (1 * 1)
  rw [Nat.pow_add]; omega

theorem twoPow_num_pos (k : Nat) : 0 < (twoPow k).num := Nat.two_pow_pos k

end NNRat
end AdaptiveO2H

/-!
# Exact Nonnegative Rational Arithmetic, Combinatorics & Discrete Cauchy–Schwarz (`RatMath`)

Zero-Mathlib, zero-axiom kernel foundations for Moonshot Theta-NIST (`track4-nist-qrom`):
1. Exact finite sums over `Fin n` (`finSumInt`, `finSumNat`, `finSumNNRat`) with linearity
   and exact discrete Cauchy–Schwarz over `Int` and `Nat`.
2. Exact binomial coefficients (`binom`), factorials (`fact`), falling factorials (`fall`),
   the exact Hockey-Stick identity `∑_{t=0}^{q-1} C(t, m-1) = C(q, m)`, and the general upper
   bound `C(n, k) * k! ≤ n^k`.
3. Exact nonnegative rationals `NNRat` (`add`, `mul`, `div`, `pow`, `twoPow`, `invTwoPow`)
   with algebraic order lemmas and rational square-root envelope lemmas (zero `native_decide`).
-/

namespace NistQrom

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

theorem finSumInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih, Int.mul_add]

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
    have hR : ((n + 1 : Nat) : Int) * (Q + x * x) =
        (n : Int) * Q + Q + (n : Int) * (x * x) + x * x := by
      rw [hcast, Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hL, hR]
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

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumNat_le_of_pointwise {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

/-! ## 2. Exact Binomial Coefficients, Factorials & Hockey-Stick Identity -/

/-- Exact binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact falling factorial `n * (n - 1) * ... * (n - k + 1)`. -/
def fall : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * fall n k

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem fall_eq_zero_of_lt {n k : Nat} (h : n < k) : fall n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [fall, ih (by omega : n < k), Nat.mul_zero]

theorem fall_succ_right (n k : Nat) : fall n (k + 1) = (n - k) * fall n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fall]
    | succ k => simp [fall]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [fall, Nat.sub_zero, Nat.mul_one]
    | succ k =>
      simp only [fall, ih k]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]
      rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) (n - k), Nat.mul_assoc]

/-- Fundamental identity `C(n, k) * k! = n * (n - 1) * ... * (n - k + 1)`. -/
theorem binom_mul_fact_eq_fall (n k : Nat) : binom n k * fact k = fall n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom, fall]
  | succ n ih =>
    cases k with
    | zero => simp [binom, fact, fall]
    | succ k =>
      simp only [binom, fall]
      rw [Nat.add_mul]
      have h1 : binom n k * fact (k + 1) = (k + 1) * (binom n k * fact k) := by
        simp only [fact]
        rw [← Nat.mul_assoc, Nat.mul_comm (binom n k) (k + 1), Nat.mul_assoc]
      rw [h1, ih k, ih (k + 1)]
      by_cases hkn : k ≤ n
      · rw [fall_succ_right n k]
        rw [← Nat.add_mul]
        have hadd : k + 1 + (n - k) = n + 1 := by omega
        rw [hadd]
      · have hlt1 : n < k := by omega
        have hlt2 : n < k + 1 := by omega
        rw [fall_eq_zero_of_lt hlt1, fall_eq_zero_of_lt hlt2]
        simp

theorem fall_le_pow (n k : Nat) : fall n k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fall]
    | succ k => simp [fall]
  | succ n ih =>
    cases k with
    | zero => simp [fall]
    | succ k =>
      simp only [fall, Nat.pow_succ]
      rw [Nat.mul_comm ((n + 1) ^ k) (n + 1)]
      apply Nat.mul_le_mul_left
      exact Nat.le_trans (ih k) (Nat.pow_le_pow_left (Nat.le_succ n) k)

/-- General upper bound `C(n, k) * k! ≤ n^k` for all `n, k : Nat`. -/
theorem binom_mul_fact_le_pow (n k : Nat) : binom n k * fact k ≤ n ^ k := by
  rw [binom_mul_fact_eq_fall]
  exact fall_le_pow n k

/-- Exact Hockey-Stick identity: `∑_{t=0}^{q-1} C(t, m - 1) = C(q, m)` for all `m ≥ 1`. -/
theorem hockey_stick_identity (q m : Nat) (hm : 1 ≤ m) :
    finSumNat (fun t : Fin q => binom t.val (m - 1)) = binom q m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction q with
  | zero =>
    simp [finSumNat, binom]
  | succ q ih =>
    simp only [finSumNat, Fin.val_castSucc, Fin.val_last]
    rw [ih, binom_succ_succ, Nat.add_comm]

/-! ## 3. Exact Nonnegative Rationals (`NNRat`) -/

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

def pow (a : NNRat) : Nat → NNRat
  | 0 => ofNat 1
  | k + 1 => mul a (pow a k)

instance : OfNat NNRat n where ofNat := ofNat n
instance : Add NNRat where add := add
instance : Mul NNRat where mul := mul

def le (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : NNRat) : Prop := a.num * b.den < b.num * a.den
def eqv (a b : NNRat) : Prop := a.num * b.den = b.num * a.den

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
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hrhs : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  have hlhs : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have htot : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    rw [← hlhs, ← hrhs]; exact Nat.le_trans h1' (hmid ▸ h2')
  exact Nat.le_of_mul_le_mul_right htot b.den_pos

theorem lt_of_le_of_lt {a b c : NNRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.den_pos
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hrhs : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  have hlhs : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have htot : a.num * c.den * b.den < c.num * a.den * b.den := by
    rw [← hlhs, ← hrhs]; exact Nat.lt_of_le_of_lt h1' (hmid ▸ h2')
  exact Nat.lt_of_mul_lt_mul_right htot

theorem lt_of_lt_of_le {a b c : NNRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1' : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.den_pos
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hrhs : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  have hlhs : a.num * b.den * c.den = a.num * c.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have htot : a.num * c.den * b.den < c.num * a.den * b.den := by
    rw [← hlhs, ← hrhs]; exact Nat.lt_of_lt_of_le h1' (hmid ▸ h2')
  exact Nat.lt_of_mul_lt_mul_right htot

theorem add_le_add {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
       (b.num * d.den + d.num * b.den) * (a.den * c.den)
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · have t1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have t2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [t1, t2]; exact Nat.mul_le_mul_right _ h1
  · have t1 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have t2 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    rw [t1, t2]; exact Nat.mul_le_mul_right _ h2

theorem mul_le_mul {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  show (a.num * c.num) * (b.den * d.den) ≤ (b.num * d.num) * (a.den * c.den)
  have t1 : (a.num * c.num) * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have t2 : (b.num * d.num) * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [t1, t2]
  exact Nat.mul_le_mul h1 h2

theorem add_mul_right_le (a b c : NNRat) : (a + b) * c ≤ a * c + b * c := by
  show ((a.num * b.den + b.num * a.den) * c.num) * (a.den * c.den * (b.den * c.den)) ≤
       (a.num * c.num * (b.den * c.den) + b.num * c.num * (a.den * c.den)) * (a.den * b.den * c.den)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.le_of_eq; simp only [Nat.mul_left_comm, Nat.mul_comm]
  · apply Nat.le_of_eq; simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem mul_add_right_le (a b c : NNRat) : a * c + b * c ≤ (a + b) * c := by
  show (a.num * c.num * (b.den * c.den) + b.num * c.num * (a.den * c.den)) * (a.den * b.den * c.den) ≤
       ((a.num * b.den + b.num * a.den) * c.num) * (a.den * c.den * (b.den * c.den))
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.le_of_eq; simp only [Nat.mul_left_comm, Nat.mul_comm]
  · apply Nat.le_of_eq; simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem ofNat_add_le (m n : Nat) : ofNat m + ofNat n ≤ ofNat (m + n) := by
  show (m * 1 + n * 1) * 1 ≤ (m + n) * (1 * 1)
  simp

theorem ofNat_mul_le (m n : Nat) : ofNat m * ofNat n ≤ ofNat (m * n) := by
  show (m * n) * 1 ≤ (m * n) * (1 * 1)
  simp

theorem zero_le (a : NNRat) : (0 : NNRat) ≤ a := by
  show 0 * a.den ≤ a.num * 1
  simp

theorem le_zero_iff {a : NNRat} : a ≤ 0 ↔ a.num = 0 := by
  show a.num * 1 ≤ 0 * a.den ↔ a.num = 0
  simp

theorem mul_comm_le (a b : NNRat) : a * b ≤ b * a := by
  show (a.num * b.num) * (b.den * a.den) ≤ (b.num * a.num) * (a.den * b.den)
  apply Nat.le_of_eq
  simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem mul_assoc_le (a b c : NNRat) : (a * b) * c ≤ a * (b * c) := by
  show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) ≤
       (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  apply Nat.le_of_eq
  simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem mul_assoc_ge (a b c : NNRat) : a * (b * c) ≤ (a * b) * c := by
  show (a.num * (b.num * c.num)) * (a.den * b.den * c.den) ≤
       (a.num * b.num * c.num) * (a.den * (b.den * c.den))
  apply Nat.le_of_eq
  simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem one_mul_le (a : NNRat) : (1 : NNRat) * a ≤ a := by
  show (1 * a.num) * a.den ≤ a.num * (1 * a.den)
  simp

theorem mul_one_le (a : NNRat) : a * (1 : NNRat) ≤ a := by
  show (a.num * 1) * a.den ≤ a.num * (a.den * 1)
  simp

theorem le_mul_one (a : NNRat) : a ≤ a * (1 : NNRat) := by
  show a.num * (a.den * 1) ≤ (a.num * 1) * a.den
  simp

theorem pow_succ_comm_le (c : NNRat) (k : Nat) :
    c * pow c k ≤ pow c (k + 1) := le_refl _

theorem pow_mul_le (c : NNRat) (k : Nat) :
    pow c k * c ≤ pow c (k + 1) := by
  exact le_trans (mul_comm_le (pow c k) c) (le_refl _)

theorem pow_num (a : NNRat) (k : Nat) : (pow a k).num = a.num ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow, mul, ih, Nat.pow_succ, Nat.mul_comm]

theorem pow_den (a : NNRat) (k : Nat) : (pow a k).den = a.den ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow, mul, ih, Nat.pow_succ, Nat.mul_comm]

theorem pow_le_pow {a b : NNRat} (h : a ≤ b) (k : Nat) : pow a k ≤ pow b k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact mul_le_mul h ih

/-- Exact finite sum `∑_{i : Fin n} f i` in `NNRat`. -/
def finSum : {n : Nat} → (Fin n → NNRat) → NNRat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_le_of_pointwise {n : Nat} {f g : Fin n → NNRat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_ofNat_le {n : Nat} (f : Fin n → Nat) :
    finSum (fun i => ofNat (f i)) ≤ ofNat (finSumNat f) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [finSum, finSumNat]
    exact le_trans (add_le_add (ih (fun i => f i.castSucc)) (le_refl _))
      (ofNat_add_le _ _)

theorem finSum_mul_right_le {n : Nat} (f : Fin n → NNRat) (c : NNRat) :
    finSum (fun i => f i * c) ≤ finSum f * c := by
  induction n with
  | zero =>
    show (0 : NNRat) ≤ 0 * c
    exact zero_le _
  | succ n ih =>
    simp only [finSum]
    exact le_trans (add_le_add (ih (fun i => f i.castSucc)) (le_refl _))
      (mul_add_right_le _ _ c)

/-- Exact rational square-root envelope: if `s^2 ≤ A` and `A ≤ 1`, then `(s + B)^2 ≤ A + 2B + B^2`.
    Avoids irrational square roots and avoids any factor-of-2 loss! -/
theorem sqrt_add_sq_le_of_le_one {s A B : NNRat} (hs : s * s ≤ A) (hA : A ≤ 1) :
    (s + B) * (s + B) ≤ A + (2 : NNRat) * B + B * B := by
  have hs1 : s ≤ 1 := by
    have hss : s * s ≤ 1 := le_trans hs hA
    show s.num * 1 ≤ 1 * s.den
    have hsq : s.num * s.num ≤ s.den * s.den := by
      have : (s.num * s.num) * 1 ≤ 1 * (s.den * s.den) := hss
      omega
    by_cases h : s.num ≤ s.den
    · omega
    · have hgt : s.den < s.num := by omega
      have hgt2 : s.den * s.den < s.num * s.num := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
  have hexp : (s + B) * (s + B) ≤ s * s + (2 : NNRat) * (s * B) + B * B := by
    -- Direct cross-multiplication in Nat
    show ((s.num * B.den + B.num * s.den) * (s.num * B.den + B.num * s.den)) *
           ((s.den * s.den * (1 * (s.den * B.den))) * (B.den * B.den)) ≤
         (((s.num * s.num * (1 * (s.den * B.den)) + 2 * (s.num * B.num) * (s.den * s.den)) *
           (B.den * B.den)) +
           (B.num * B.num) * (s.den * s.den * (1 * (s.den * B.den)))) *
           ((s.den * B.den) * (s.den * B.den))
    have hL : (s.num * B.den + B.num * s.den) * (s.num * B.den + B.num * s.den) =
        s.num * s.num * (B.den * B.den) + 2 * (s.num * B.num) * (s.den * B.den) +
        B.num * B.num * (s.den * s.den) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : s.num * B.den * (s.num * B.den) = s.num * s.num * (B.den * B.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have c2 : s.num * B.den * (B.num * s.den) = s.num * B.num * (s.den * B.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have c3 : B.num * s.den * (s.num * B.den) = s.num * B.num * (s.den * B.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have c4 : B.num * s.den * (B.num * s.den) = B.num * B.num * (s.den * s.den) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      have c5 : 2 * (s.num * B.num) * (s.den * B.den) =
          s.num * B.num * (s.den * B.den) + s.num * B.num * (s.den * B.den) := by
        rw [Nat.two_mul, Nat.add_mul]
      rw [c1, c2, c3, c4, c5]
      omega
    rw [hL]
    apply Nat.le_of_eq
    simp only [Nat.one_mul, Nat.add_mul]
    congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  have hsb : s * B ≤ B := le_trans (mul_le_mul hs1 (le_refl B)) (one_mul_le B)
  have h2sb : (2 : NNRat) * (s * B) ≤ (2 : NNRat) * B := mul_le_mul (le_refl 2) hsb
  exact le_trans hexp (add_le_add (add_le_add hs h2sb) (le_refl _))

end NNRat

end NistQrom

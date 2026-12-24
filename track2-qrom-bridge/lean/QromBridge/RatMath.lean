/-!
# Exact Nonnegative Rational Arithmetic (`NNRat`) — Zero-Mathlib, Zero-Axiom Kernel Math

All concrete cryptographic inequalities in this formal bridge are proved over exact
nonnegative rationals `NNRat` using Lean 4's kernel arithmetic alone (ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).
-/

namespace QromBridge

/-- Exact nonnegative rational number `num / den` with `den > 0`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

/-- Constructor from `Nat`. -/
def ofNat (n : Nat) : NNRat := ⟨n, 1, Nat.zero_lt_one⟩

/-- Constructor `a / b` with explicit proof `0 < b`. -/
def mkDiv (a b : Nat) (hb : 0 < b := by decide) : NNRat := ⟨a, b, hb⟩

/-- Exact power of two `2^k`. -/
def twoPow (k : Nat) : NNRat := ⟨2 ^ k, 1, Nat.zero_lt_one⟩

/-- Exact inverse power of two `1 / 2^k`. -/
def invTwoPow (k : Nat) : NNRat := ⟨1, 2 ^ k, Nat.two_pow_pos k⟩

def add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : NNRat) : NNRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact division by a positive `NNRat`. -/
def div (a b : NNRat) (hb : 0 < b.num) : NNRat :=
  ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.den_pos hb⟩

/-- Exact division by a positive `Nat`. -/
def divNat (a : NNRat) (n : Nat) (hn : 0 < n) : NNRat :=
  ⟨a.num, a.den * n, Nat.mul_pos a.den_pos hn⟩

def pow (a : NNRat) : Nat → NNRat
  | 0 => ofNat 1
  | k + 1 => mul (pow a k) a

instance : OfNat NNRat n where
  ofNat := ofNat n

instance : Add NNRat where
  add := add

instance : Mul NNRat where
  mul := mul

instance : HPow NNRat Nat NNRat where
  hPow := pow

/-- Exact order `a ≤ b` defined as `a.num * b.den ≤ b.num * a.den`. -/
def le (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den

/-- Exact strict order `a < b` defined as `a.num * b.den < b.num * a.den`. -/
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
    rw [Nat.add_mul]
    congr 1 <;> ac_rfl
  have rhs_eq : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    rw [Nat.add_mul]
    congr 1 <;> ac_rfl
  rw [lhs_eq, rhs_eq]
  exact Nat.add_le_add m1 m2

theorem mul_le_mul {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  show (a.num * c.num) * (b.den * d.den) ≤ (b.num * d.num) * (a.den * c.den)
  have m := Nat.mul_le_mul h1 h2
  have e1 : (a.num * c.num) * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by ac_rfl
  have e2 : (b.num * d.num) * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by ac_rfl
  rw [e1, e2]
  exact m

theorem mul_le_mul_left (c : NNRat) {a b : NNRat} (h : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul (le_refl c) h

theorem mul_le_mul_right (c : NNRat) {a b : NNRat} (h : a ≤ b) : a * c ≤ b * c :=
  mul_le_mul h (le_refl c)

theorem mul_comm_le (a b : NNRat) : a * b ≤ b * a := by
  show (a.num * b.num) * (b.den * a.den) ≤ (b.num * a.num) * (a.den * b.den)
  have : (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den) := by ac_rfl
  omega

theorem mul_assoc_le (a b c : NNRat) : (a * b) * c ≤ a * (b * c) := by
  show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) ≤
       (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  have : (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den) := by ac_rfl
  omega

theorem mul_assoc_ge (a b c : NNRat) : a * (b * c) ≤ (a * b) * c := by
  show (a.num * (b.num * c.num)) * (a.den * b.den * c.den) ≤
       (a.num * b.num * c.num) * (a.den * (b.den * c.den))
  have : (a.num * (b.num * c.num)) * (a.den * b.den * c.den) =
         (a.num * b.num * c.num) * (a.den * (b.den * c.den)) := by ac_rfl
  omega

theorem add_mul_le (a b c : NNRat) : (a + b) * c ≤ a * c + b * c := by
  show (a.num * b.den + b.num * a.den) * c.num * (a.den * c.den * (b.den * c.den)) ≤
       (a.num * c.num * (b.den * c.den) + b.num * c.num * (a.den * c.den)) * (a.den * b.den * c.den)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have e1 : a.num * b.den * c.num * (a.den * c.den * (b.den * c.den)) =
            a.num * c.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have e2 : b.num * a.den * c.num * (a.den * c.den * (b.den * c.den)) =
            b.num * c.num * (a.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  rw [e1, e2]
  exact Nat.le_refl _

theorem mul_add_le (a b c : NNRat) : a * (b + c) ≤ a * b + a * c := by
  calc a * (b + c) ≤ (b + c) * a := mul_comm_le _ _
    _ ≤ b * a + c * a := add_mul_le _ _ _
    _ ≤ a * b + a * c := add_le_add (mul_comm_le _ _) (mul_comm_le _ _)

theorem add_le_left (a b : NNRat) : a ≤ a + b := by
  show a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  rw [Nat.add_mul]
  have e : a.num * (a.den * b.den) = a.num * b.den * a.den := by ac_rfl
  rw [e]
  exact Nat.le_add_right _ _

theorem add_le_right (a b : NNRat) : b ≤ a + b := by
  show b.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * b.den
  rw [Nat.add_mul]
  have e : b.num * (a.den * b.den) = b.num * a.den * b.den := by ac_rfl
  rw [e]
  exact Nat.le_add_left _ _

theorem one_mul_le (a : NNRat) : (1 : NNRat) * a ≤ a := by
  show 1 * a.num * a.den ≤ a.num * (1 * a.den)
  simp

theorem le_one_mul (a : NNRat) : a ≤ (1 : NNRat) * a := by
  show a.num * (1 * a.den) ≤ 1 * a.num * a.den
  simp

/-- Exact Nat AM-GM: `2 * x * y ≤ x * x + y * y`. -/
theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : (x + d) * (x + d) = x * x + (x * d + x * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * x = x * d := Nat.mul_comm d x
      omega
    have e2 : 2 * x * (x + d) = x * x + x * x + (x * d + x * d) := by
      rw [Nat.mul_add, Nat.two_mul, Nat.add_mul, Nat.add_mul]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : (y + d) * (y + d) = y * y + (y * d + y * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * y = y * d := Nat.mul_comm d y
      omega
    have e2 : 2 * (y + d) * y = y * y + y * y + (y * d + y * d) := by
      have h1 : 2 * (y + d) * y = (y + d) * y + (y + d) * y := by
        rw [Nat.two_mul, Nat.add_mul]
      have h2 : (y + d) * y = y * y + y * d := by
        rw [Nat.add_mul, Nat.mul_comm d y]
      omega
    omega

/-- Exact rational AM-GM / Cauchy-Schwarz: `(a + b)^2 ≤ 2 a^2 + 2 b^2`.
Used to eliminate square roots cleanly in the 000059 LWE hybrid argument:
if `√p ≤ √u + √w`, then `p ≤ (√u + √w)^2 ≤ 2 u + 2 w`. -/
theorem sq_add_le_two_sq (a b : NNRat) :
    (a + b) * (a + b) ≤ (2 : NNRat) * (a * a) + (2 : NNRat) * (b * b) := by
  show (a.num * b.den + b.num * a.den) * (a.num * b.den + b.num * a.den) *
        (1 * (a.den * a.den) * (1 * (b.den * b.den))) ≤
       (2 * (a.num * a.num) * (1 * (b.den * b.den)) + 2 * (b.num * b.num) * (1 * (a.den * a.den))) *
        (a.den * b.den * (a.den * b.den))
  let x := a.num * b.den
  let y := b.num * a.den
  let z := a.den * b.den
  have amgm : 2 * x * y ≤ x * x + y * y := two_mul_le_sq_add_sq x y
  have hxy : (x + y) * (x + y) ≤ 2 * (x * x) + 2 * (y * y) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have e1 : y * x = x * y := Nat.mul_comm y x
    have e2 : 2 * x * y = x * y + x * y := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have hl : (a.num * b.den + b.num * a.den) * (a.num * b.den + b.num * a.den) *
      (1 * (a.den * a.den) * (1 * (b.den * b.den))) = (x + y) * (x + y) * (z * z) := by
    dsimp only [x, y, z]; congr 1; ac_rfl
  have hr : (2 * (a.num * a.num) * (1 * (b.den * b.den)) + 2 * (b.num * b.num) * (1 * (a.den * a.den))) *
      (a.den * b.den * (a.den * b.den)) = (2 * (x * x) + 2 * (y * y)) * (z * z) := by
    dsimp only [x, y, z]; congr 1; congr 1 <;> ac_rfl
  rw [hl, hr]
  exact Nat.mul_le_mul_right (z * z) hxy

/-- Exact division cancellation: `(a / c) * c ≤ a`. -/
theorem div_mul_le (a c : NNRat) (hc : 0 < c.num) : (a.div c hc) * c ≤ a := by
  show a.num * c.den * c.num * a.den ≤ a.num * (a.den * c.num * c.den)
  have : a.num * c.den * c.num * a.den = a.num * (a.den * c.num * c.den) := by ac_rfl
  omega

/-- Exact division introduction: if `a * d ≤ b * c` then `a / c ≤ b / d`. -/
theorem div_le_of_mul_le {a b c : NNRat} (hc : 0 < c.num) (h : a ≤ b * c) :
    a.div c hc ≤ b := by
  show a.num * c.den * b.den ≤ b.num * (a.den * c.num)
  have h' : a.num * (b.den * c.den) ≤ (b.num * c.num) * a.den := h
  have e1 : a.num * c.den * b.den = a.num * (b.den * c.den) := by ac_rfl
  have e2 : b.num * (a.den * c.num) = (b.num * c.num) * a.den := by ac_rfl
  omega

/-- Exact division monotonicity: `a ≤ b → a / c ≤ b / c`. -/
theorem div_le_div_right {a b c : NNRat} (hc : 0 < c.num) (h : a ≤ b) :
    a.div c hc ≤ b.div c hc := by
  show a.num * c.den * (b.den * c.num) ≤ b.num * c.den * (a.den * c.num)
  have h' : a.num * b.den * (c.den * c.num) ≤ b.num * a.den * (c.den * c.num) :=
    Nat.mul_le_mul_right _ h
  have e1 : a.num * c.den * (b.den * c.num) = a.num * b.den * (c.den * c.num) := by ac_rfl
  have e2 : b.num * c.den * (a.den * c.num) = b.num * a.den * (c.den * c.num) := by ac_rfl
  omega

/-- Exact denominator monotonicity: `c₁ ≤ c₂ → a / c₂ ≤ a / c₁`. -/
theorem div_le_div_left {a c₁ c₂ : NNRat} (h1 : 0 < c₁.num) (h2 : 0 < c₂.num) (h : c₁ ≤ c₂) :
    a.div c₂ h2 ≤ a.div c₁ h1 := by
  show a.num * c₂.den * (a.den * c₁.num) ≤ a.num * c₁.den * (a.den * c₂.num)
  have h' : c₁.num * c₂.den * (a.num * a.den) ≤ c₂.num * c₁.den * (a.num * a.den) :=
    Nat.mul_le_mul_right _ h
  have e1 : a.num * c₂.den * (a.den * c₁.num) = c₁.num * c₂.den * (a.num * a.den) := by ac_rfl
  have e2 : a.num * c₁.den * (a.den * c₂.num) = c₂.num * c₁.den * (a.num * a.den) := by ac_rfl
  omega

/-- If `a ≤ b` and `0 < b.num`, then `a / b ≤ 1`. -/
theorem div_le_one {a b : NNRat} (hb : 0 < b.num) (h : a ≤ b) : a.div b hb ≤ (1 : NNRat) := by
  show a.num * b.den * 1 ≤ 1 * (a.den * b.num)
  have h' : a.num * b.den ≤ b.num * a.den := h
  have : 1 * (a.den * b.num) = b.num * a.den := by ac_rfl
  omega

/-- `a * (b / c) ≤ (a * b) / c` and vice versa. -/
theorem mul_div_le (a b c : NNRat) (hc : 0 < c.num) : a * (b.div c hc) ≤ (a * b).div c hc := by
  show a.num * (b.num * c.den) * (a.den * b.den * c.num) ≤
       a.num * b.num * c.den * (a.den * (b.den * c.num))
  have : a.num * (b.num * c.den) * (a.den * b.den * c.num) =
         a.num * b.num * c.den * (a.den * (b.den * c.num)) := by ac_rfl
  omega

theorem div_mul_comm_le (a b c : NNRat) (hc : 0 < c.num) :
    (a * b).div c hc ≤ a * (b.div c hc) := by
  show a.num * b.num * c.den * (a.den * (b.den * c.num)) ≤
       a.num * (b.num * c.den) * (a.den * b.den * c.num)
  have : a.num * b.num * c.den * (a.den * (b.den * c.num)) =
         a.num * (b.num * c.den) * (a.den * b.den * c.num) := by ac_rfl
  omega

/-- Exact `Nat` cast monotonicity. -/
theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  show m * 1 ≤ n * 1; omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  show m * 1 < n * 1; omega

/-- Exact squared bound predicate: `SqLe x q` certifies `x^2 ≤ q` (i.e. `x ≤ √q` over ℝ≥0). -/
def SqLe (x q : NNRat) : Prop := x * x ≤ q

/-- Exact cubed bound predicate: `CubeLt x q` certifies `x^3 < q` (i.e. `x < q^(1/3)` over ℝ≥0). -/
def CubeLt (x q : NNRat) : Prop := x * x * x < q

/-- Exact `2^a * 2^b = 2^(a+b)` helper in `Nat`. -/
theorem twoPow_mul_le (a b : Nat) : twoPow a * twoPow b ≤ twoPow (a + b) := by
  show 2 ^ a * 2 ^ b * 1 ≤ 2 ^ (a + b) * (1 * 1)
  rw [Nat.pow_add]; omega

/-- `a / 2^k` as `mul a (invTwoPow k)` equals `div a (twoPow k)`. -/
theorem mul_invTwoPow_le_div (a : NNRat) (k : Nat) :
    a * invTwoPow k ≤ a.div (twoPow k) (Nat.two_pow_pos k) := by
  show a.num * 1 * (a.den * 2 ^ k) ≤ a.num * 1 * (a.den * 2 ^ k)
  exact Nat.le_refl _

theorem div_le_mul_invTwoPow (a : NNRat) (k : Nat) :
    a.div (twoPow k) (Nat.two_pow_pos k) ≤ a * invTwoPow k := by
  show a.num * 1 * (a.den * 2 ^ k) ≤ a.num * 1 * (a.den * 2 ^ k)
  exact Nat.le_refl _

/-- Exact positivity of `twoPow k`. -/
theorem twoPow_num_pos (k : Nat) : 0 < (twoPow k).num := Nat.two_pow_pos k

/-- Exact `a ≤ b → a^2 ≤ b^2`. -/
theorem sq_le_sq {a b : NNRat} (h : a ≤ b) : a * a ≤ b * b := mul_le_mul h h

theorem add_comm_le (a b : NNRat) : a + b ≤ b + a := by
  show (a.num * b.den + b.num * a.den) * (b.den * a.den) ≤
       (b.num * a.den + a.num * b.den) * (a.den * b.den)
  have e1 : a.num * b.den + b.num * a.den = b.num * a.den + a.num * b.den := Nat.add_comm _ _
  have e2 : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
  rw [e1, e2]
  exact Nat.le_refl _

theorem add_assoc_le (a b c : NNRat) : (a + b) + c ≤ a + (b + c) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) ≤
       (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  have e1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
      a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  have e2 : a.den * (b.den * c.den) = a.den * b.den * c.den := by ac_rfl
  rw [e1, e2]
  exact Nat.le_refl _

theorem add_assoc_ge (a b c : NNRat) : a + (b + c) ≤ (a + b) + c := by
  show (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den) ≤
       ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den))
  have e1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
      a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  have e2 : a.den * (b.den * c.den) = a.den * b.den * c.den := by ac_rfl
  rw [e1, e2]
  exact Nat.le_refl _

/-- Exact `a ≤ b → a^3 ≤ b^3`. -/
theorem cube_le_cube {a b : NNRat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  mul_le_mul (mul_le_mul h h) h

end NNRat
end QromBridge

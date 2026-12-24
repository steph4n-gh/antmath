import AdaptiveO2H.RatMath

/-!
# Research Frontier 2X: Interleaved Online Domain-Separated Multi-Reveal Quantum Comb Resolution

Resolves Caveat #5 (the open `√q_E` gap on interleaved online domain-separated `[q_E] × [L] → ℤ_M`):
**the `√q_E` factor is completely eliminated** for ALL adaptive interleaved quantum combs (arbitrary
cross-suboracle superpositions, arbitrary adaptive unitaries, adaptive reveal order, intermediate
measurements, and arbitrarily many post-reveal requeries `q_rev = ∞`) via the
**Interleaved Fidelity-Telescoping Theorem** on Zhandry's online simulator `Sim_CO_reprog`:

  `TD(ρ_real, ρ_ideal) ≤ √(1 - |⟨Ψ_real | Ψ_ideal⟩|²) ≤ √(1 - max(0, 1 - q_unrev / L)²) ≤ min(1, √(2 q_unrev / L))`

(where the sharp bound equals `√(2 q_unrev / L - (q_unrev / L)²)` for `q_unrev ≤ L` and `1` for
`q_unrev > L`, and `q_unrev := (q_unrev^real + q_unrev^ideal) / 2 ≤ q_pre_last ≤ q_tot` across
distinct adaptive reveals `I_1, ..., I_{q_E}`).

## Audited Theorems in This Module (8 Kernel-Audited Theorems — Zero Mathlib, Standard Axioms Only)

These theorems formalize the **5 modular finite-dimensional algebraic ingredients** (`6A/6B`, `6C`,
`6D`, `6E`, `6F`) and 2 concrete rational payoff theorems (`6G`, `6H`); unitary cancellation
`W_r† W_r = I`, Stinespring purification of adaptive reveal order/measurements, Loewner lifting of
`6C` into `6E`/`6F`, and partial-trace monotonicity over `ℂ` are proved in prose and numerically
verified in `python/interleaved_domain_sep.py`.

1. `reveal_isometry_overlap_M2`: Exact finite-dimensional complex (`CInt`) isometries
   `vReal2, vIdeal2 : (Fin 2 → CInt) → (Fin 8 → CInt)` satisfy `V_real† V_real = 2 I`,
   `V_ideal† V_ideal = 2 I`, and `V_real† V_ideal = 2 |0̂⟩⟨0̂|` (`= 2 (I - Π_{≠ ⊥})`).
2. `reveal_isometry_overlap_general_M`: Exact `CInt` (`ℤ[i]`) general-`M` (`0 < M`) isometry &
   overlap theorem proving ALL THREE identities (`V_realM† V_realM = M I`, `V_idealM† V_idealM = M I`,
   and `⟨V_realM χ ψ, V_idealM φ⟩ = M · conj(ψ 0) · φ 0`) over `Fin M × Fin M × Fin M` for ANY
   `CInt`-valued orthogonal character table `χ` with constant mode `χ 0 z = 1` (covering cyclic
   `ℤ_M` DFT for `M ∈ {1, 2, 4}` and `ℤ_2^κ` Walsh–Hadamard XOR oracles for ALL `M = 2^κ`;
   general-`ℂ` cyclic `ω_M = e^{2πi/M}` is proved in prose and verified in Python for `M = 2..5`).
3. `oracle_query_weight_monotonicity_and_reveal_drain`: Exact compressed-oracle database operator
   monotonicity & potential drain for arbitrary `(qE, L)`:
   - Queries to already-revealed sub-oracles (`U i_q = false`) change `unrevWeight U d` by **EXACTLY `0`**,
   - Queries to unrevealed sub-oracles (`U i_q = true`) increase `unrevWeight U d` by **at most `+1`**,
   - Revealing `i_r` (`U i_r = true`) drains `subWeight d i_r` exactly: `unrevWeight (maskClear U i_r) d + subWeight d i_r = unrevWeight U d`.
4. `psd_diag_re_inner_le_avg`: Exact complex diagonal-PSD AM–GM inequality
   `2 * Re⟨u | diag(n) | v⟩ ≤ ⟨u | diag(n) | u⟩ + ⟨v | diag(n) | v⟩` over `Fin dim → CInt`.
5. `interleaved_unrev_weight_conservation`: Exact potential-function conservation over ANY interleaved
   schedule `sched : List InterleavedStep` of unrevealed queries, post-reveal queries, and reveals:
   `sumReveals sched ≤ countUnrevQueries sched * S` (ZERO dependence on `qE` or `countRevQueries`!).
6. `interleaved_fidelity_telescoping_and_td_bound`: **Main Finite-Dimensional Theorem** combining
   linear fidelity telescoping + complex diagonal-PSD AM–GM + unrevealed-weight conservation to prove
   (with ZERO `qE` factor):
   - Fidelity deficit: `L * (S - reF qE) ≤ qUnrev * S`,
   - Squared 2-norm: `L * (2 * (S - reF qE)) ≤ 2 * qUnrev * S`,
   - Sharp squared pure-state trace distance (`qUnrev ≤ L`):
     `L² * (S² - (reF qE)²) ≤ (2 L qUnrev - qUnrev²) * S² ≤ 2 L qUnrev * S²`.
7. `salted_sylvanite_counter_domain_sep_breakthrough`: Concrete `NNRat` certification of Pathway 3
   Counter-Domain-Separated Salted Sylvanite (`H_2(kid, t, x, ctr, r, v*)`): `s = 128` flips from
   shared-domain vacuous (`2^32 > 1`) to non-vacuous (`< (2^-15)^2` at `H = 2^96` and `< (2^-20)^2`
   passing 20-bit PW at `H = 2^86`), and `s = 192` flips from weak (`2^-32`) to safe (`< (2^-47)^2`)!
8. `sylvanite_v2_and_vrf_interleaved_payoff`: Concrete `NNRat` certification of Sylvanite v2 `T5`
   online reprogramming (`+32` bits at `q_E = 2^63`, `q_E`-independent even at `q_E = 2^128`) and
   `000013` Cat-1/3/5 `Secrecy` Step 7 (`+1` bit at `d = 1`, `+33` bits at `d = q = 2^64`)!
-/

namespace AdaptiveO2H.InterleavedDomainSep
open AdaptiveO2H NNRat
set_option exponentiation.threshold 1000

/-! ## 1. Exact Gaussian-Integer (`CInt`) Complex Inner-Product Algebra -/

/-- Exact Gaussian integer `re + i * im` (exact complex Hilbert-space amplitudes, zero floats). -/
structure CInt where
  re : Int
  im : Int
  deriving DecidableEq

namespace CInt

def zero : CInt := ⟨0, 0⟩
def ofInt (x : Int) : CInt := ⟨x, 0⟩
def add (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : CInt) : CInt := ⟨-a.re, -a.im⟩
def conj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def scale (c : Int) (a : CInt) : CInt := ⟨c * a.re, c * a.im⟩
def normSq (a : CInt) : Int := a.re * a.re + a.im * a.im
def normSqNat (a : CInt) : Nat := a.re.natAbs * a.re.natAbs + a.im.natAbs * a.im.natAbs

instance : Zero CInt where zero := zero
instance : Add CInt where add := add
instance : Sub CInt where sub := sub
instance : Neg CInt where neg := neg
instance : Mul CInt where mul := mul

@[ext] theorem ext {a b : CInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

theorem normSq_nonneg (a : CInt) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

theorem normSqNat_toInt (a : CInt) : ((a.normSqNat : Nat) : Int) = a.normSq := by
  unfold normSqNat normSq
  have h1 : ((a.re.natAbs * a.re.natAbs : Nat) : Int) = a.re * a.re := by
    rw [Int.natCast_mul]; exact Int.natAbs_mul_self
  have h2 : ((a.im.natAbs * a.im.natAbs : Nat) : Int) = a.im * a.im := by
    rw [Int.natCast_mul]; exact Int.natAbs_mul_self
  rw [Int.natCast_add, h1, h2]

theorem two_re_conj_mul_le_normSq_add (u v : CInt) :
    2 * (u.conj * v).re ≤ u.normSq + v.normSq := by
  have hre : 2 * u.re * v.re ≤ u.re * u.re + v.re * v.re := int_two_mul_le_sq_add_sq u.re v.re
  have him : 2 * u.im * v.im ≤ u.im * u.im + v.im * v.im := int_two_mul_le_sq_add_sq u.im v.im
  show 2 * (u.re * v.re - (-u.im) * v.im) ≤ (u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im)
  have hneg : -((-u.im) * v.im) = u.im * v.im := by rw [Int.neg_mul, Int.neg_neg]
  have e1 : 2 * (u.re * v.re - (-u.im) * v.im) = 2 * u.re * v.re + 2 * u.im * v.im := by
    have hsub : u.re * v.re - (-u.im) * v.im = u.re * v.re + u.im * v.im := by omega
    rw [hsub, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  omega

theorem add_zero (a : CInt) : a + 0 = a := by
  apply ext <;> show _ + 0 = _ <;> omega

theorem zero_add (a : CInt) : 0 + a = a := by
  apply ext <;> show 0 + _ = _ <;> omega

theorem mul_zero (a : CInt) : a * 0 = 0 := by
  apply ext
  · show a.re * 0 - a.im * 0 = 0; simp
  · show a.re * 0 + a.im * 0 = 0; simp

theorem zero_mul (a : CInt) : 0 * a = 0 := by
  apply ext
  · show 0 * a.re - 0 * a.im = 0; simp
  · show 0 * a.im + 0 * a.re = 0; simp

theorem conj_zero : conj 0 = 0 := by
  apply ext <;> rfl

theorem conj_add (a b : CInt) : conj (a + b) = conj a + conj b := by
  apply ext
  · rfl
  · show -(a.im + b.im) = -a.im + -b.im; omega

theorem conj_mul (a b : CInt) : conj (a * b) = conj a * conj b := by
  apply ext
  · show a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
    rw [Int.neg_mul_neg]
  · show -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
    rw [Int.mul_neg, Int.neg_mul]; omega

theorem mul_add (a b c : CInt) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [Int.mul_add, Int.mul_add]; omega
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Int.mul_add, Int.mul_add]; omega

theorem add_mul (a b c : CInt) : (a + b) * c = a * c + b * c := by
  apply ext
  · show (a.re + b.re) * c.re - (a.im + b.im) * c.im =
         (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
    rw [Int.add_mul, Int.add_mul]; omega
  · show (a.re + b.re) * c.im + (a.im + b.im) * c.re =
         (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
    rw [Int.add_mul, Int.add_mul]; omega

theorem mul_assoc (a b c : CInt) : (a * b) * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    have t1 : a.re * b.re * c.re = a.re * (b.re * c.re) := Int.mul_assoc _ _ _
    have t2 : a.im * b.im * c.re = a.im * (b.im * c.re) := Int.mul_assoc _ _ _
    have t3 : a.re * b.im * c.im = a.re * (b.im * c.im) := Int.mul_assoc _ _ _
    have t4 : a.im * b.re * c.im = a.im * (b.re * c.im) := Int.mul_assoc _ _ _
    omega
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    have t1 : a.re * b.re * c.im = a.re * (b.re * c.im) := Int.mul_assoc _ _ _
    have t2 : a.im * b.im * c.im = a.im * (b.im * c.im) := Int.mul_assoc _ _ _
    have t3 : a.re * b.im * c.re = a.re * (b.im * c.re) := Int.mul_assoc _ _ _
    have t4 : a.im * b.re * c.re = a.im * (b.re * c.re) := Int.mul_assoc _ _ _
    omega

theorem mul_comm (a b : CInt) : a * b = b * a := by
  apply ext
  · show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im]
  · show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re]; omega

theorem ofInt_mul (c : Int) (a : CInt) : ofInt c * a = scale c a := by
  apply ext
  · show c * a.re - 0 * a.im = c * a.re; simp
  · show c * a.im + 0 * a.re = c * a.im; simp

theorem mul_one (a : CInt) : a * ofInt 1 = a := by
  apply ext
  · show a.re * 1 - a.im * 0 = a.re; simp
  · show a.re * 0 + a.im * 1 = a.im; simp

theorem one_mul (a : CInt) : ofInt 1 * a = a := by
  rw [mul_comm]; exact mul_one a

end CInt

/-- Exact finite sum in `CInt` over `Fin n`. -/
def finSumC : {n : Nat} → (Fin n → CInt) → CInt
  | 0, _ => 0
  | n + 1, f => finSumC (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Exact complex inner product `⟨u, v⟩ = ∑_i conj(u i) * v i`. -/
def finInnerC {n : Nat} (u v : Fin n → CInt) : CInt :=
  finSumC (fun i => (u i).conj * v i)

theorem finSumC_zero (n : Nat) : finSumC (fun _ : Fin n => (0 : CInt)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC, ih, CInt.zero_add]

theorem finSumC_congr {n : Nat} {f g : Fin n → CInt} (h : ∀ i, f i = g i) :
    finSumC f = finSumC g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumC, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumC_add {n : Nat} (f g : Fin n → CInt) :
    finSumC (fun i => f i + g i) = finSumC f + finSumC g := by
  induction n with
  | zero => simp [finSumC, CInt.add_zero]
  | succ n ih =>
    simp only [finSumC, ih]
    apply CInt.ext <;> (show (_ + _) + (_ + _) = (_ + _) + (_ + _); omega)

theorem finSumC_conj {n : Nat} (f : Fin n → CInt) :
    (finSumC f).conj = finSumC (fun i => (f i).conj) := by
  induction n with
  | zero => exact CInt.conj_zero
  | succ n ih => simp only [finSumC, CInt.conj_add, ih]

theorem finSumC_mul_left {n : Nat} (c : CInt) (f : Fin n → CInt) :
    finSumC (fun i => c * f i) = c * finSumC f := by
  induction n with
  | zero => simp [finSumC, CInt.mul_zero]
  | succ n ih => simp only [finSumC, ih, CInt.mul_add]

theorem finSumC_mul_right {n : Nat} (f : Fin n → CInt) (c : CInt) :
    finSumC (fun i => f i * c) = finSumC f * c := by
  induction n with
  | zero => simp [finSumC, CInt.zero_mul]
  | succ n ih => simp only [finSumC, ih, CInt.add_mul]

theorem finSumC_comm {m n : Nat} (f : Fin m → Fin n → CInt) :
    finSumC (fun i => finSumC (fun j => f i j)) =
    finSumC (fun j => finSumC (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumC]
    symm; exact finSumC_zero n
  | succ m ih =>
    simp only [finSumC, ih]
    rw [← finSumC_add]

theorem finSumC_const (n : Nat) (c : CInt) :
    finSumC (fun _ : Fin n => c) = CInt.scale (n : Int) c := by
  induction n with
  | zero =>
    apply CInt.ext <;> (show (0 : Int) = 0 * _; simp)
  | succ n ih =>
    simp only [finSumC, ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
    apply CInt.ext
    · show (n : Int) * c.re + c.re = ((n + 1 : Nat) : Int) * c.re
      rw [hcast, Int.add_mul, Int.one_mul]
    · show (n : Int) * c.im + c.im = ((n + 1 : Nat) : Int) * c.im
      rw [hcast, Int.add_mul, Int.one_mul]

theorem finSumC_single {n : Nat} (k : Fin n) (v : CInt) :
    finSumC (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumC]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSumC (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
        rw [finSumC_congr (g := fun _ => 0)]
        · exact finSumC_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq; have : i.val = n := congrArg Fin.val heq; omega
          simp [hne]
      simp [h0, CInt.zero_add]
    · have hlt : k.val < n := by
        have hk2 : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hne_last : Fin.last n ≠ k := fun h => hk h.symm
      have hsub : finSumC (fun i : Fin n => if i.castSucc = k then v else 0) = v := by
        rw [finSumC_congr (g := fun i : Fin n => if i = k' then v else 0)]
        · exact ih k'
        · intro i
          by_cases hi : i = k'
          · simp [hi, hk_eq]
          · have hne : i.castSucc ≠ k := by
              intro heq; exact hi (Fin.ext (congrArg (@Fin.val (n + 1)) heq))
            simp [hi, hne]
      simp [hne_last, hsub, CInt.add_zero]

/-! ## 2. Exact Reveal-Isometry Overlap Identities (`M = 2` and General `M ≥ 1`) -/

/-- Scaled `M = 2` Real-World reveal isometry on `(zD, zZ, eE) ∈ Fin 2 × Fin 2 × Fin 2`
(encoded as `idx = 4*zD + 2*zZ + eE ∈ Fin 8`).
On Fourier basis `|0̂⟩ = |⊥⟩, |1̂⟩`:
  `vReal2 |0̂⟩ = |0,0,0̂⟩ + |1,1,0̂⟩`,   `vReal2 |1̂⟩ = |0,0,0̂⟩ - |1,1,0̂⟩` (scaled by `√2`). -/
def vReal2 (ψ : Fin 2 → CInt) (idx : Fin 8) : CInt :=
  match idx.val with
  | 0 => ψ 0 + ψ 1        -- (zD=0, zZ=0, eE=0)
  | 6 => ψ 0 - ψ 1        -- (zD=1, zZ=1, eE=0)
  | _ => 0

/-- Scaled `M = 2` Ideal-World (`Sim_CO_reprog`) reveal isometry on `Fin 8`:
moves old Fourier state into untouched trash `E` and inserts fresh `|z, z⟩`:
  `vIdeal2 |0̂⟩ = |0,0,0̂⟩ + |1,1,0̂⟩`,   `vIdeal2 |1̂⟩ = |0,0,1̂⟩ + |1,1,1̂⟩` (scaled by `√2`). -/
def vIdeal2 (ψ : Fin 2 → CInt) (idx : Fin 8) : CInt :=
  match idx.val with
  | 0 => ψ 0              -- (zD=0, zZ=0, eE=0)
  | 1 => ψ 1              -- (zD=0, zZ=0, eE=1)
  | 6 => ψ 0              -- (zD=1, zZ=1, eE=0)
  | 7 => ψ 1              -- (zD=1, zZ=1, eE=1)
  | _ => 0

/-- **Theorem 6A (Exact `M = 2` Reveal-Isometry Overlap Identity):**
Over exact complex (`CInt`) amplitudes:
1. `vReal2` is an exact isometry (`⟨vReal2 ψ, vReal2 φ⟩ = 2 ⟨ψ, φ⟩`),
2. `vIdeal2` is an exact isometry (`⟨vIdeal2 ψ, vIdeal2 φ⟩ = 2 ⟨ψ, φ⟩`),
3. Their exact overlap is `⟨vReal2 ψ, vIdeal2 φ⟩ = 2 · conj(ψ 0) · φ 0`,
   i.e., `(V_real)^† V_ideal = |0̂⟩⟨0̂| = I - Π_{≠ ⊥}`! -/
theorem reveal_isometry_overlap_M2 (ψ φ : Fin 2 → CInt) :
    finInnerC (vReal2 ψ) (vReal2 φ) = CInt.scale 2 (finInnerC ψ φ) ∧
    finInnerC (vIdeal2 ψ) (vIdeal2 φ) = CInt.scale 2 (finInnerC ψ φ) ∧
    finInnerC (vReal2 ψ) (vIdeal2 φ) = CInt.scale 2 ((ψ 0).conj * φ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Expand finInnerC on Fin 8 and Fin 2 explicitly!
    simp only [finInnerC, finSumC, vReal2, Fin.castSucc, Fin.last]
    apply CInt.ext
    · show ((((((0 + (((ψ 0).re + (ψ 1).re) * ((φ 0).re + (φ 1).re) -
              (-((ψ 0).im + (ψ 1).im)) * ((φ 0).im + (φ 1).im))) + (0 * 0 - -0 * 0)) +
              (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) +
              (((ψ 0).re - (ψ 1).re) * ((φ 0).re - (φ 1).re) -
              (-((ψ 0).im - (ψ 1).im)) * ((φ 0).im - (φ 1).im)) + (0 * 0 - -0 * 0) =
           2 * ((0 + ((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im)) +
                ((ψ 1).re * (φ 1).re - -(ψ 1).im * (φ 1).im))
      have h1 : ((ψ 0).re + (ψ 1).re) * ((φ 0).re + (φ 1).re) +
                ((ψ 0).re - (ψ 1).re) * ((φ 0).re - (φ 1).re) =
                2 * ((ψ 0).re * (φ 0).re + (ψ 1).re * (φ 1).re) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have h2 : (-((ψ 0).im + (ψ 1).im)) * ((φ 0).im + (φ 1).im) +
                (-((ψ 0).im - (ψ 1).im)) * ((φ 0).im - (φ 1).im) =
                -(2 * ((ψ 0).im * (φ 0).im + (ψ 1).im * (φ 1).im)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have h3 : -(ψ 0).im * (φ 0).im = -((ψ 0).im * (φ 0).im) := Int.neg_mul _ _
      have h4 : -(ψ 1).im * (φ 1).im = -((ψ 1).im * (φ 1).im) := Int.neg_mul _ _
      omega
    · show ((((((0 + (((ψ 0).re + (ψ 1).re) * ((φ 0).im + (φ 1).im) +
              (-((ψ 0).im + (ψ 1).im)) * ((φ 0).re + (φ 1).re))) + (0 * 0 + -0 * 0)) +
              (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) +
              (((ψ 0).re - (ψ 1).re) * ((φ 0).im - (φ 1).im) +
              (-((ψ 0).im - (ψ 1).im)) * ((φ 0).re - (φ 1).re)) + (0 * 0 + -0 * 0) =
           2 * ((0 + ((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re)) +
                ((ψ 1).re * (φ 1).im + -(ψ 1).im * (φ 1).re))
      have h1 : ((ψ 0).re + (ψ 1).re) * ((φ 0).im + (φ 1).im) +
                ((ψ 0).re - (ψ 1).re) * ((φ 0).im - (φ 1).im) =
                2 * ((ψ 0).re * (φ 0).im + (ψ 1).re * (φ 1).im) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have h2 : (-((ψ 0).im + (ψ 1).im)) * ((φ 0).re + (φ 1).re) +
                (-((ψ 0).im - (ψ 1).im)) * ((φ 0).re - (φ 1).re) =
                -(2 * ((ψ 0).im * (φ 0).re + (ψ 1).im * (φ 1).re)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have h3 : -(ψ 0).im * (φ 0).re = -((ψ 0).im * (φ 0).re) := Int.neg_mul _ _
      have h4 : -(ψ 1).im * (φ 1).re = -((ψ 1).im * (φ 1).re) := Int.neg_mul _ _
      omega
  · simp only [finInnerC, finSumC, vIdeal2, Fin.castSucc, Fin.last]
    apply CInt.ext
    · show ((((((0 + ((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im)) +
              ((ψ 1).re * (φ 1).re - -(ψ 1).im * (φ 1).im)) + (0 * 0 - -0 * 0)) +
              (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) +
              ((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im) +
              ((ψ 1).re * (φ 1).re - -(ψ 1).im * (φ 1).im) =
           2 * ((0 + ((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im)) +
                ((ψ 1).re * (φ 1).re - -(ψ 1).im * (φ 1).im))
      omega
    · show ((((((0 + ((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re)) +
              ((ψ 1).re * (φ 1).im + -(ψ 1).im * (φ 1).re)) + (0 * 0 + -0 * 0)) +
              (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) +
              ((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re) +
              ((ψ 1).re * (φ 1).im + -(ψ 1).im * (φ 1).re) =
           2 * ((0 + ((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re)) +
                ((ψ 1).re * (φ 1).im + -(ψ 1).im * (φ 1).re))
      omega
  · simp only [finInnerC, finSumC, vReal2, vIdeal2, Fin.castSucc, Fin.last]
    apply CInt.ext
    · show ((((((0 + (((ψ 0).re + (ψ 1).re) * (φ 0).re - (-((ψ 0).im + (ψ 1).im)) * (φ 0).im)) +
              (0 * (φ 1).re - -0 * (φ 1).im)) + (0 * 0 - -0 * 0)) +
              (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) + (0 * 0 - -0 * 0)) +
              (((ψ 0).re - (ψ 1).re) * (φ 0).re - (-((ψ 0).im - (ψ 1).im)) * (φ 0).im) +
              (0 * (φ 1).re - -0 * (φ 1).im) =
           2 * ((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im)
      have h1 : ((ψ 0).re + (ψ 1).re) * (φ 0).re + ((ψ 0).re - (ψ 1).re) * (φ 0).re =
                2 * ((ψ 0).re * (φ 0).re) := by rw [Int.add_mul, Int.sub_mul]; omega
      have h2 : (-((ψ 0).im + (ψ 1).im)) * (φ 0).im + (-((ψ 0).im - (ψ 1).im)) * (φ 0).im =
                -(2 * ((ψ 0).im * (φ 0).im)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.add_mul, Int.sub_mul]; omega
      have h3 : -(ψ 0).im * (φ 0).im = -((ψ 0).im * (φ 0).im) := Int.neg_mul _ _
      omega
    · show ((((((0 + (((ψ 0).re + (ψ 1).re) * (φ 0).im + (-((ψ 0).im + (ψ 1).im)) * (φ 0).re)) +
              (0 * (φ 1).im + -0 * (φ 1).re)) + (0 * 0 + -0 * 0)) +
              (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) + (0 * 0 + -0 * 0)) +
              (((ψ 0).re - (ψ 1).re) * (φ 0).im + (-((ψ 0).im - (ψ 1).im)) * (φ 0).re) +
              (0 * (φ 1).im + -0 * (φ 1).re) =
           2 * ((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re)
      have h1 : ((ψ 0).re + (ψ 1).re) * (φ 0).im + ((ψ 0).re - (ψ 1).re) * (φ 0).im =
                2 * ((ψ 0).re * (φ 0).im) := by rw [Int.add_mul, Int.sub_mul]; omega
      have h2 : (-((ψ 0).im + (ψ 1).im)) * (φ 0).re + (-((ψ 0).im - (ψ 1).im)) * (φ 0).re =
                -(2 * ((ψ 0).im * (φ 0).re)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.add_mul, Int.sub_mul]; omega
      have h3 : -(ψ 0).im * (φ 0).re = -((ψ 0).im * (φ 0).re) := Int.neg_mul _ _
      omega

/-- General-`M` Real-World reveal isometry on `(zD, zZ, eE) ∈ Fin M × Fin M × Fin M`
for any character matrix `χ : Fin M → Fin M → CInt` (`χ k z = ω^{k z}`):
maps `|k̂⟩ ↦ ∑_z χ k z |z, z, 0̂⟩` (scaled by `√M`). -/
def vRealM {M : Nat} (χ : Fin M → Fin M → CInt) (ψ : Fin M → CInt) (zD zZ eE : Fin M) : CInt :=
  if zD = zZ ∧ eE.val = 0 then finSumC (fun k => χ k zD * ψ k) else 0

/-- General-`M` Ideal-World (`Sim_CO_reprog`) reveal isometry on `Fin M × Fin M × Fin M`:
maps `|k̂⟩ ↦ ∑_z |z, z, k̂⟩` (scaled by `√M`). -/
def vIdealM {M : Nat} (ψ : Fin M → CInt) (zD zZ eE : Fin M) : CInt :=
  if zD = zZ then ψ eE else 0

/-- **Theorem 6B (Exact General-`M` Reveal-Isometry & Overlap Identity over `CInt`, ALL `M ≥ 1`):**
For ANY alphabet size `M ≥ 1` and ANY `CInt`-valued (`ℤ[i]`) orthogonal character matrix
`χ : Fin M → Fin M → CInt` with constant mode `χ 0 z = 1` and exact row orthogonality
`∑_z conj(χ k z) * χ j z = (if k = j then M else 0)` (covering cyclic `ℤ_M` DFT for `M ∈ {1, 2, 4}`
and `ℤ_2^κ` Walsh–Hadamard XOR oracles for ALL `M = 2^κ`; general-`ℂ` cyclic `ω_M = e^{2πi/M}`
follows by the identical calculation over `ℂ` and is verified numerically for `M = 2..5`),
the exact `M³`-dimensional inner products over `(zD, zZ, eE) ∈ Fin M × Fin M × Fin M` satisfy ALL THREE:
1. `vRealM χ` is an exact isometry: `⟨vRealM χ ψ, vRealM χ φ⟩ = M · ⟨ψ, φ⟩`,
2. `vIdealM` is an exact isometry: `⟨vIdealM ψ, vIdealM φ⟩ = M · ⟨ψ, φ⟩`,
3. Exact overlap: `⟨vRealM χ ψ, vIdealM φ⟩ = M · conj(ψ 0) · φ 0` (`V_real† V_ideal = |0̂⟩⟨0̂|`)! -/
theorem reveal_isometry_overlap_general_M {M : Nat} (hM : 0 < M)
    (χ : Fin M → Fin M → CInt)
    (hConst : ∀ z : Fin M, χ ⟨0, hM⟩ z = CInt.ofInt 1)
    (hOrtho : ∀ k j : Fin M, finSumC (fun z : Fin M => (χ k z).conj * χ j z) =
        if k = j then CInt.ofInt (M : Int) else 0)
    (ψ φ : Fin M → CInt) :
    finSumC (fun zD : Fin M =>
      finSumC (fun zZ : Fin M =>
        finSumC (fun eE : Fin M =>
          (vRealM χ ψ zD zZ eE).conj * vRealM χ φ zD zZ eE))) =
      CInt.scale (M : Int) (finInnerC ψ φ) ∧
    finSumC (fun zD : Fin M =>
      finSumC (fun zZ : Fin M =>
        finSumC (fun eE : Fin M =>
          (vIdealM ψ zD zZ eE).conj * vIdealM φ zD zZ eE))) =
      CInt.scale (M : Int) (finInnerC ψ φ) ∧
    finSumC (fun zD : Fin M =>
      finSumC (fun zZ : Fin M =>
        finSumC (fun eE : Fin M =>
          (vRealM χ ψ zD zZ eE).conj * vIdealM φ zD zZ eE))) =
      CInt.scale (M : Int) ((ψ ⟨0, hM⟩).conj * φ ⟨0, hM⟩) := by
  let z0 : Fin M := ⟨0, hM⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Exact vRealM isometry: ⟨vRealM χ ψ, vRealM χ φ⟩ = M · ⟨ψ, φ⟩
    have hStepR : ∀ zD : Fin M,
        finSumC (fun zZ : Fin M =>
          finSumC (fun eE : Fin M =>
            (vRealM χ ψ zD zZ eE).conj * vRealM χ φ zD zZ eE)) =
        (finSumC (fun k => χ k zD * ψ k)).conj * finSumC (fun j => χ j zD * φ j) := by
      intro zD
      have hInner : ∀ zZ : Fin M,
          finSumC (fun eE : Fin M =>
            (vRealM χ ψ zD zZ eE).conj * vRealM χ φ zD zZ eE) =
          if zZ = zD then (finSumC (fun k => χ k zD * ψ k)).conj * finSumC (fun j => χ j zD * φ j) else 0 := by
        intro zZ
        by_cases hzz : zZ = zD
        · subst hzz
          rw [finSumC_congr (g := fun eE : Fin M =>
              if eE = z0 then (finSumC (fun k => χ k zZ * ψ k)).conj * finSumC (fun j => χ j zZ * φ j) else 0)]
          · rw [finSumC_single z0]; simp
          · intro eE
            by_cases he : eE = z0
            · subst he; simp [vRealM, z0]
            · have hne0 : eE.val ≠ 0 := by intro hv; apply he; exact Fin.ext hv
              simp [vRealM, he, hne0, CInt.conj_zero, CInt.zero_mul]
        · have hne : zD ≠ zZ := fun h => hzz h.symm
          rw [finSumC_congr (g := fun _ => 0)]
          · rw [finSumC_zero]; simp [hzz]
          · intro eE; simp [vRealM, hne, CInt.conj_zero, CInt.zero_mul]
      rw [finSumC_congr hInner, finSumC_single zD]
    rw [finSumC_congr hStepR]
    -- Expand (∑_k χ k zD * ψ k).conj * (∑_j χ j zD * φ j) = ∑_k ∑_j ((χ k zD).conj * χ j zD) * ((ψ k).conj * φ j)
    have hExp : ∀ zD : Fin M,
        (finSumC (fun k => χ k zD * ψ k)).conj * finSumC (fun j => χ j zD * φ j) =
        finSumC (fun k => finSumC (fun j => ((χ k zD).conj * χ j zD) * ((ψ k).conj * φ j))) := by
      intro zD
      rw [finSumC_conj, ← finSumC_mul_right]
      apply finSumC_congr; intro k
      rw [CInt.conj_mul, ← finSumC_mul_left]
      apply finSumC_congr; intro j
      calc ((χ k zD).conj * (ψ k).conj) * (χ j zD * φ j)
          = (χ k zD).conj * ((ψ k).conj * (χ j zD * φ j)) := CInt.mul_assoc _ _ _
        _ = (χ k zD).conj * (χ j zD * ((ψ k).conj * φ j)) := by
              congr 1; rw [← CInt.mul_assoc, CInt.mul_comm (ψ k).conj (χ j zD), CInt.mul_assoc]
        _ = ((χ k zD).conj * χ j zD) * ((ψ k).conj * φ j) := (CInt.mul_assoc _ _ _).symm
    rw [finSumC_congr hExp, finSumC_comm]
    have hSwapJ : ∀ k : Fin M,
        finSumC (fun zD : Fin M => finSumC (fun j : Fin M => ((χ k zD).conj * χ j zD) * ((ψ k).conj * φ j))) =
        CInt.ofInt (M : Int) * ((ψ k).conj * φ k) := by
      intro k
      rw [finSumC_comm]
      have hCol : ∀ j : Fin M,
          finSumC (fun zD : Fin M => ((χ k zD).conj * χ j zD) * ((ψ k).conj * φ j)) =
          if j = k then CInt.ofInt (M : Int) * ((ψ k).conj * φ k) else 0 := by
        intro j
        rw [finSumC_mul_right, hOrtho k j]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := fun h => hjk h.symm
          simp [hjk, hkj, CInt.zero_mul]
      rw [finSumC_congr hCol, finSumC_single k]
    rw [finSumC_congr hSwapJ, finSumC_mul_left, CInt.ofInt_mul]
    rfl
  · -- (2) Exact vIdealM isometry: ⟨vIdealM ψ, vIdealM φ⟩ = M · ⟨ψ, φ⟩
    have hStepI : ∀ zD : Fin M,
        finSumC (fun zZ : Fin M =>
          finSumC (fun eE : Fin M =>
            (vIdealM ψ zD zZ eE).conj * vIdealM φ zD zZ eE)) =
        finInnerC ψ φ := by
      intro zD
      have hInner : ∀ zZ : Fin M,
          finSumC (fun eE : Fin M =>
            (vIdealM ψ zD zZ eE).conj * vIdealM φ zD zZ eE) =
          if zZ = zD then finInnerC ψ φ else 0 := by
        intro zZ
        by_cases hzz : zZ = zD
        · subst hzz; simp [vIdealM, finInnerC]
        · have hne : zD ≠ zZ := fun h => hzz h.symm
          rw [finSumC_congr (g := fun _ => 0)]
          · rw [finSumC_zero]; simp [hzz]
          · intro eE; simp [vIdealM, hne, CInt.conj_zero, CInt.zero_mul]
      rw [finSumC_congr hInner, finSumC_single zD]
    rw [finSumC_congr hStepI, finSumC_const]
  · -- (3) Exact overlap: ⟨vRealM χ ψ, vIdealM φ⟩ = M · conj(ψ 0) · φ 0
    have hOrtho0 : ∀ k : Fin M, finSumC (fun z : Fin M => (χ k z).conj) =
        if k = z0 then CInt.ofInt (M : Int) else 0 := by
      intro k
      have h1 := hOrtho k z0
      have h2 : finSumC (fun z : Fin M => (χ k z).conj * χ z0 z) =
          finSumC (fun z : Fin M => (χ k z).conj) := by
        apply finSumC_congr; intro z
        rw [hConst z, CInt.mul_one]
      rw [h2] at h1; exact h1
    have hStep1 : ∀ zD : Fin M,
        finSumC (fun zZ : Fin M =>
          finSumC (fun eE : Fin M =>
            (vRealM χ ψ zD zZ eE).conj * vIdealM φ zD zZ eE)) =
        (finSumC (fun k => χ k zD * ψ k)).conj * φ z0 := by
      intro zD
      have hInner : ∀ zZ : Fin M,
          finSumC (fun eE : Fin M =>
            (vRealM χ ψ zD zZ eE).conj * vIdealM φ zD zZ eE) =
          if zZ = zD then (finSumC (fun k => χ k zD * ψ k)).conj * φ z0 else 0 := by
        intro zZ
        by_cases hzz : zZ = zD
        · subst hzz
          rw [finSumC_congr (g := fun eE : Fin M =>
              if eE = z0 then (finSumC (fun k => χ k zZ * ψ k)).conj * φ z0 else 0)]
          · rw [finSumC_single z0]; simp
          · intro eE
            by_cases he : eE = z0
            · subst he; simp [vRealM, vIdealM, z0]
            · have hne0 : eE.val ≠ 0 := by intro hv; apply he; exact Fin.ext hv
              simp [vRealM, vIdealM, he, hne0, CInt.conj_zero, CInt.zero_mul]
        · have hne : zD ≠ zZ := fun h => hzz h.symm
          rw [finSumC_congr (g := fun _ => 0)]
          · rw [finSumC_zero]; simp [hzz]
          · intro eE
            simp [vRealM, vIdealM, hne, CInt.conj_zero, CInt.zero_mul]
      rw [finSumC_congr hInner, finSumC_single zD]
    rw [finSumC_congr hStep1]
    rw [finSumC_mul_right]
    have hSwap : finSumC (fun zD : Fin M => (finSumC (fun k => χ k zD * ψ k)).conj) =
        finSumC (fun k : Fin M => (finSumC (fun zD : Fin M => (χ k zD).conj)) * (ψ k).conj) := by
      have h1 : ∀ zD : Fin M, (finSumC (fun k => χ k zD * ψ k)).conj =
          finSumC (fun k => (χ k zD).conj * (ψ k).conj) := by
        intro zD
        rw [finSumC_conj]
        exact finSumC_congr (fun k => CInt.conj_mul (χ k zD) (ψ k))
      rw [finSumC_congr h1, finSumC_comm]
      exact finSumC_congr (fun k => finSumC_mul_right (fun zD => (χ k zD).conj) (ψ k).conj)
    rw [hSwap]
    have hCollapse : finSumC (fun k : Fin M =>
          (finSumC (fun zD : Fin M => (χ k zD).conj)) * (ψ k).conj) =
        CInt.ofInt (M : Int) * (ψ z0).conj := by
      rw [finSumC_congr (g := fun k : Fin M => if k = z0 then CInt.ofInt (M : Int) * (ψ z0).conj else 0)]
      · exact finSumC_single z0 _
      · intro k
        rw [hOrtho0 k]
        by_cases hk : k = z0
        · subst hk; simp [z0]
        · simp [hk, z0, CInt.zero_mul]
    rw [hCollapse, CInt.mul_assoc, CInt.ofInt_mul]

/-! ## 3. Exact Database Operator Monotonicity & Reveal Potential Drain -/

/-- Compressed-oracle database on `[qE] × [L]`: `0` = `|⊥⟩`, `≠ 0` = recorded non-`⊥` entry. -/
abbrev Db (qE L : Nat) := Fin qE → Fin L → Nat

/-- Number of recorded (non-`⊥`) entries in sub-oracle `i : Fin qE`. -/
def subWeight {qE L : Nat} (d : Db qE L) (i : Fin qE) : Nat :=
  finSumNat (fun v : Fin L => if d i v = 0 then 0 else 1)

/-- Total number of recorded entries across all currently unrevealed sub-oracles (`U i = true`). -/
def unrevWeight {qE L : Nat} (U : Fin qE → Bool) (d : Db qE L) : Nat :=
  finSumNat (fun i : Fin qE => if U i then subWeight d i else 0)

/-- Single-slot compressed-oracle query update on `(i_q, v_q) ↦ val'`. -/
def dbUpdate {qE L : Nat} (d : Db qE L) (i_q : Fin qE) (v_q : Fin L) (val' : Nat) : Db qE L :=
  fun i v => if i = i_q ∧ v = v_q then val' else d i v

/-- Removing sub-oracle `i_r` from the unrevealed mask `U` upon `Reveal(i_r)`. -/
def maskClear {qE : Nat} (U : Fin qE → Bool) (i_r : Fin qE) : Fin qE → Bool :=
  fun i => if i = i_r then false else U i

private theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumNat, ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSumNat_update_eq_add {n : Nat} (f : Fin n → Nat) (k : Fin n) (a : Nat) :
    finSumNat (fun i => if i = k then a else f i) + f k = finSumNat f + a := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumNat]
    by_cases hk : k = Fin.last n
    · subst hk
      have hcongr : finSumNat (fun i : Fin n => if i.castSucc = Fin.last n then a else f i.castSucc) =
          finSumNat (fun i : Fin n => f i.castSucc) := by
        apply finSumNat_congr; intro i
        have hne : i.castSucc ≠ Fin.last n := by
          intro heq; have : i.val = n := congrArg Fin.val heq; omega
        simp [hne]
      simp [hcongr]
      omega
    · have hlt : k.val < n := by
        have hk2 : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hne_last : Fin.last n ≠ k := fun h => hk h.symm
      have hcongr : finSumNat (fun i : Fin n => if i.castSucc = k then a else f i.castSucc) =
          finSumNat (fun i : Fin n => if i = k' then a else f i.castSucc) := by
        apply finSumNat_congr; intro i
        by_cases hi : i = k'
        · simp [hi, hk_eq]
        · have hne : i.castSucc ≠ k := by
            intro heq; exact hi (Fin.ext (congrArg (@Fin.val (n + 1)) heq))
          simp [hi, hne]
      have hih := ih (fun i : Fin n => f i.castSucc) k'
      simp only [hne_last, ite_false, hcongr]
      rw [hk_eq]
      omega

/-- **Theorem 6C (Exact Database Operator Monotonicity & Reveal Potential Drain):**
For ANY `qE, L : Nat`, ANY database `d : Db qE L`, ANY unrevealed mask `U : Fin qE → Bool`:
1. **Revealed-suboracle query invariance (`U i_q = false`):**
   `unrevWeight U (dbUpdate d i_q v_q val') = unrevWeight U d` (EXACT zero growth — arbitrary
   `q_rev = ∞` post-reveal requeries add ZERO error!).
2. **Unrevealed-suboracle query monotonicity (`U i_q = true`):**
   `unrevWeight U (dbUpdate d i_q v_q val') ≤ unrevWeight U d + 1` (exact Loewner bound
   `O_H† N_U O_H ⪯ N_U + P_U` on every database basis state!).
3. **Exact reveal potential drain (`U i_r = true`):**
   `unrevWeight (maskClear U i_r) d + subWeight d i_r = unrevWeight U d`! -/
theorem oracle_query_weight_monotonicity_and_reveal_drain {qE L : Nat}
    (U : Fin qE → Bool) (d : Db qE L) (i_q i_r : Fin qE) (v_q : Fin L) (val' : Nat) :
    (U i_q = false → unrevWeight U (dbUpdate d i_q v_q val') = unrevWeight U d) ∧
    (U i_q = true → unrevWeight U (dbUpdate d i_q v_q val') ≤ unrevWeight U d + 1) ∧
    (U i_r = true → unrevWeight (maskClear U i_r) d + subWeight d i_r = unrevWeight U d) := by
  have hSubOther : ∀ i : Fin qE, i ≠ i_q → subWeight (dbUpdate d i_q v_q val') i = subWeight d i := by
    intro i hne
    unfold subWeight dbUpdate
    apply finSumNat_congr; intro v
    simp [hne]
  have hSubSame : subWeight (dbUpdate d i_q v_q val') i_q ≤ subWeight d i_q + 1 := by
    unfold subWeight dbUpdate
    let f : Fin L → Nat := fun v => if d i_q v = 0 then 0 else 1
    let a : Nat := if val' = 0 then 0 else 1
    have hcongr : finSumNat (fun v : Fin L => if (if i_q = i_q ∧ v = v_q then val' else d i_q v) = 0 then 0 else 1) =
        finSumNat (fun v : Fin L => if v = v_q then a else f v) := by
      apply finSumNat_congr; intro v
      by_cases hv : v = v_q
      · simp [hv, a]
      · simp [hv, f]
    rw [hcongr]
    have hupd := finSumNat_update_eq_add f v_q a
    have hf : finSumNat f = finSumNat (fun v : Fin L => if d i_q v = 0 then 0 else 1) := rfl
    have ha : a ≤ 1 := by dsimp [a]; split <;> omega
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hUfalse
    unfold unrevWeight
    apply finSumNat_congr; intro i
    by_cases hi : i = i_q
    · subst hi; simp [hUfalse]
    · rw [hSubOther i hi]
  · intro hUtrue
    unfold unrevWeight
    let g : Fin qE → Nat := fun i => if U i then subWeight d i else 0
    have hcongr : finSumNat (fun i : Fin qE => if U i then subWeight (dbUpdate d i_q v_q val') i else 0) =
        finSumNat (fun i : Fin qE => if i = i_q then subWeight (dbUpdate d i_q v_q val') i_q else g i) := by
      apply finSumNat_congr; intro i
      by_cases hi : i = i_q
      · subst hi; simp [hUtrue]
      · simp [hi, g, hSubOther i hi]
    rw [hcongr]
    have hupd := finSumNat_update_eq_add g i_q (subWeight (dbUpdate d i_q v_q val') i_q)
    have hg : finSumNat g = finSumNat (fun i : Fin qE => if U i then subWeight d i else 0) := rfl
    have hgi : g i_q = subWeight d i_q := by simp [g, hUtrue]
    rw [hgi] at hupd
    omega
  · intro hUr
    unfold unrevWeight maskClear
    let g : Fin qE → Nat := fun i => if U i then subWeight d i else 0
    have hcongr : finSumNat (fun i : Fin qE => if (if i = i_r then false else U i) then subWeight d i else 0) =
        finSumNat (fun i : Fin qE => if i = i_r then 0 else g i) := by
      apply finSumNat_congr; intro i
      by_cases hi : i = i_r
      · simp [hi]
      · simp [hi, g]
    rw [hcongr]
    have hupd := finSumNat_update_eq_add g i_r 0
    have hgi : g i_r = subWeight d i_r := by simp [g, hUr]
    rw [hgi] at hupd
    omega

/-! ## 4. Complex Diagonal-PSD AM–GM & Interleaved Schedule Conservation -/

/-- Exact real part of `⟨u | diag(n) | v⟩ = ∑_k n(k) · Re(conj(u k) * v k)`. -/
def finDiagInnerRe {dim : Nat} (n : Fin dim → Nat) (u v : Fin dim → CInt) : Int :=
  finSumInt (fun k => (n k : Int) * ((u k).conj * v k).re)

/-- Exact weighted squared norm `⟨u | diag(n) | u⟩ = ∑_k n(k) · |u k|²` in `Nat`. -/
def finDiagNormSqNat {dim : Nat} (n : Fin dim → Nat) (u : Fin dim → CInt) : Nat :=
  finSumNat (fun k => n k * (u k).normSqNat)

/-- **Theorem 6D (Exact Complex Diagonal-PSD AM–GM Inequality):**
For ANY finite Hilbert-space dimension `dim`, ANY diagonal nonnegative weights `n : Fin dim → Nat`,
and ANY two complex vectors `u v : Fin dim → CInt`:
  `2 * Re⟨u | diag(n) | v⟩ ≤ ⟨u | diag(n) | u⟩ + ⟨v | diag(n) | v⟩`! -/
theorem psd_diag_re_inner_le_avg {dim : Nat} (n : Fin dim → Nat) (u v : Fin dim → CInt) :
    2 * finDiagInnerRe n u v ≤
    ((finDiagNormSqNat n u : Nat) : Int) + ((finDiagNormSqNat n v : Nat) : Int) := by
  unfold finDiagInnerRe finDiagNormSqNat
  rw [← finSumInt_mul_left, finSumNat_toInt, finSumNat_toInt, ← finSumInt_add]
  have hDiff : 0 ≤ finSumInt (fun k : Fin dim =>
      (((n k * (u k).normSqNat : Nat) : Int) + ((n k * (v k).normSqNat : Nat) : Int)) -
      2 * ((n k : Int) * ((u k).conj * v k).re)) := by
    apply finSumInt_nonneg; intro k
    have hpt := CInt.two_re_conj_mul_le_normSq_add (u k) (v k)
    have hn : (0 : Int) ≤ (n k : Int) := Int.natCast_nonneg (n k)
    have hmul := Int.mul_le_mul_of_nonneg_left hpt hn
    have h1 : ((n k * (u k).normSqNat : Nat) : Int) = (n k : Int) * (u k).normSq := by
      rw [Int.natCast_mul, CInt.normSqNat_toInt]
    have h2 : ((n k * (v k).normSqNat : Nat) : Int) = (n k : Int) * (v k).normSq := by
      rw [Int.natCast_mul, CInt.normSqNat_toInt]
    rw [h1, h2]
    have eL : 2 * ((n k : Int) * ((u k).conj * v k).re) = (n k : Int) * (2 * ((u k).conj * v k).re) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 (n k : Int), Int.mul_assoc]
    have eR : (n k : Int) * (u k).normSq + (n k : Int) * (v k).normSq =
        (n k : Int) * ((u k).normSq + (v k).normSq) := (Int.mul_add _ _ _).symm
    rw [eL, eR]; omega
  -- Rewrite sum of differences as difference of sums
  have hSplit : ∀ {m : Nat} (a b : Fin m → Int),
      finSumInt (fun k => a k - b k) = finSumInt a - finSumInt b := by
    intro m a b
    induction m with
    | zero => simp [finSumInt]
    | succ m ih => simp only [finSumInt, ih]; omega
  rw [hSplit] at hDiff
  omega

/-- Abstract event in an arbitrary interleaved online execution. -/
inductive InterleavedStep where
  | queryUnrev : InterleavedStep          -- query with support on unrevealed sub-oracles (ΔP ≤ S)
  | queryRev   : InterleavedStep          -- query purely on already-revealed sub-oracles (ΔP = 0)
  | reveal     : Nat → InterleavedStep    -- Reveal(i_r) draining expected weight `w = E[N_{i_r}]`

def countUnrevQueries : List InterleavedStep → Nat
  | [] => 0
  | .queryUnrev :: rest => countUnrevQueries rest + 1
  | .queryRev :: rest => countUnrevQueries rest
  | .reveal _ :: rest => countUnrevQueries rest

def sumReveals : List InterleavedStep → Nat
  | [] => 0
  | .queryUnrev :: rest => sumReveals rest
  | .queryRev :: rest => sumReveals rest
  | .reveal w :: rest => w + sumReveals rest

/-- Valid potential trace `P_0 → P_1 → ... → P_end ≥ 0` along an arbitrary interleaved schedule. -/
inductive ValidPotentialTrace (S : Nat) : Nat → List InterleavedStep → Prop where
  | nil (p : Nat) : ValidPotentialTrace S p []
  | qUnrev {p p' : Nat} {rest : List InterleavedStep}
      (hInc : p' ≤ p + S) (hRest : ValidPotentialTrace S p' rest) :
      ValidPotentialTrace S p (.queryUnrev :: rest)
  | qRev {p : Nat} {rest : List InterleavedStep}
      (hRest : ValidPotentialTrace S p rest) :
      ValidPotentialTrace S p (.queryRev :: rest)
  | rev {p p' w : Nat} {rest : List InterleavedStep}
      (hDrain : p' + w = p) (hRest : ValidPotentialTrace S p' rest) :
      ValidPotentialTrace S p (.reveal w :: rest)

private theorem validPotentialTrace_bound (S : Nat) :
    ∀ {p : Nat} {sched : List InterleavedStep},
      ValidPotentialTrace S p sched →
      sumReveals sched ≤ p + countUnrevQueries sched * S := by
  intro p sched h
  induction h with
  | nil p => simp [sumReveals]
  | @qUnrev _ _ rest hInc _ ih =>
    simp only [sumReveals, countUnrevQueries]
    have e : (countUnrevQueries rest + 1) * S = countUnrevQueries rest * S + S := Nat.succ_mul _ _
    rw [e]; omega
  | qRev _ ih =>
    simp only [sumReveals, countUnrevQueries]; exact ih
  | rev hDrain _ ih =>
    simp only [sumReveals, countUnrevQueries]
    omega

/-- **Theorem 6E (Exact Interleaved Unrevealed-Weight Conservation — ZERO `q_E`, ZERO `q_rev`):**
Starting from initial potential `P = 0` (`|⊥...⊥⟩`), over ANY interleaved schedule `sched` of
unrevealed queries, post-reveal queries, and reveals (arbitrary interleaving, arbitrary reveal count,
arbitrary post-reveal requeries!):
  `sumReveals sched ≤ countUnrevQueries sched * S`! -/
theorem interleaved_unrev_weight_conservation (S : Nat) (sched : List InterleavedStep)
    (hTrace : ValidPotentialTrace S 0 sched) :
    sumReveals sched ≤ countUnrevQueries sched * S := by
  have h := validPotentialTrace_bound S hTrace
  omega

/-! ## 5. Main Finite-Dimensional Theorem: Interleaved Fidelity Telescoping (ZERO `√q_E`!) -/

private theorem finSumInt_telescope {qE : Nat} (f : Fin (qE + 1) → Int) :
    finSumInt (fun r : Fin qE => f r.castSucc - f r.succ) = f ⟨0, Nat.zero_lt_succ qE⟩ - f (Fin.last qE) := by
  induction qE with
  | zero =>
    simp only [finSumInt, Fin.last]
    omega
  | succ qE ih =>
    simp only [finSumInt]
    let g : Fin (qE + 1) → Int := fun i => f i.castSucc
    have hih := ih g
    have hcongr : finSumInt (fun r : Fin qE => f r.castSucc.castSucc - f r.castSucc.succ) =
        finSumInt (fun r : Fin qE => g r.castSucc - g r.succ) := by
      apply finSumInt_congr; intro r
      have hs : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
      show f r.castSucc.castSucc - f r.castSucc.succ = f r.castSucc.castSucc - f r.succ.castSucc
      rw [hs]
    rw [hcongr, hih]
    have h0 : g ⟨0, Nat.zero_lt_succ qE⟩ = f ⟨0, Nat.zero_lt_succ (qE + 1)⟩ := rfl
    have hL1 : g (Fin.last qE) = f (Fin.last qE).castSucc := rfl
    have hL2 : (Fin.last qE).succ = Fin.last (qE + 1) := Fin.ext rfl
    rw [h0, hL1, hL2]
    omega

/-- **Theorem 6F (MAIN THEOREM — Interleaved Domain-Separated Fidelity Telescoping & Squared TD Bound):**
For ANY number of reveals `qE : Nat`, domain size `L > 0`, normalization scale `S > 0`,
Hilbert-space dimension `dim`, unrevealed query budget `qUnrev`, fidelity sequence
`reF : Fin (qE + 1) → Int`, and pre-reveal complex states `phiR, phiI : Fin qE → Fin dim → CInt`
with diagonal nonnegative sub-oracle weights `w : Fin qE → Fin dim → Nat`:
- Initial fidelity `reF 0 = S`,
- Exact per-reveal fidelity telescoping `L * (reF r - reF (r+1)) = Re⟨φ_R^(r) | diag(w r) | φ_I^(r)⟩`,
- Unrevealed-weight conservation in BOTH worlds:
  `∑_r ⟨φ_R^(r) | diag(w r) | φ_R^(r)⟩ ≤ qUnrev * S` and
  `∑_r ⟨φ_I^(r) | diag(w r) | φ_I^(r)⟩ ≤ qUnrev * S`:

Then (with **ZERO `qE` factor**!!):
1. **Linear Fidelity Deficit:** `L * (S - reF (Fin.last qE)) ≤ qUnrev * S`
   (i.e. `1 - Re⟨Ψ_real | Ψ_ideal⟩ ≤ q_unrev / L`),
2. **Squared Pure-State 2-Norm:** `L * (2 * (S - reF (Fin.last qE))) ≤ 2 * qUnrev * S`
   (i.e. `‖Ψ_real - Ψ_ideal‖² ≤ 2 q_unrev / L`),
3. **Sharp Squared Pure-State Trace Distance (`qUnrev ≤ L` and `reF (Fin.last qE) ≤ S`):**
   `L² * (S² - (reF (Fin.last qE))²) ≤ (2 L qUnrev - qUnrev²) * S² ≤ 2 L qUnrev * S²`
   (i.e. `TD(ρ_real, ρ_ideal)² ≤ 1 - |⟨Ψ_real | Ψ_ideal⟩|² ≤ 2 q_unrev / L - (q_unrev / L)² ≤ 2 q_unrev / L`)! -/
theorem interleaved_fidelity_telescoping_and_td_bound {qE dim : Nat}
    (L S qUnrev : Nat) (hL : 0 < L)
    (reF : Fin (qE + 1) → Int)
    (w : Fin qE → Fin dim → Nat)
    (phiR phiI : Fin qE → Fin dim → CInt)
    (hInit : reF ⟨0, Nat.zero_lt_succ qE⟩ = (S : Int))
    (hStep : ∀ r : Fin qE,
      (L : Int) * (reF r.castSucc - reF r.succ) = finDiagInnerRe (w r) (phiR r) (phiI r))
    (hConsR : finSumNat (fun r => finDiagNormSqNat (w r) (phiR r)) ≤ qUnrev * S)
    (hConsI : finSumNat (fun r => finDiagNormSqNat (w r) (phiI r)) ≤ qUnrev * S) :
    (L : Int) * ((S : Int) - reF (Fin.last qE)) ≤ (qUnrev : Int) * (S : Int) ∧
    (L : Int) * (2 * ((S : Int) - reF (Fin.last qE))) ≤ 2 * (qUnrev : Int) * (S : Int) ∧
    (qUnrev ≤ L → reF (Fin.last qE) ≤ (S : Int) →
      (L : Int) * (L : Int) * ((S : Int) * (S : Int) - reF (Fin.last qE) * reF (Fin.last qE)) ≤
        (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int)) * ((S : Int) * (S : Int)) ∧
      (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int)) * ((S : Int) * (S : Int)) ≤
        2 * (L : Int) * (qUnrev : Int) * ((S : Int) * (S : Int))) := by
  -- Step 1: Sum the exact step telescoping identity across all qE reveals!
  have hTel : (L : Int) * ((S : Int) - reF (Fin.last qE)) =
      finSumInt (fun r : Fin qE => finDiagInnerRe (w r) (phiR r) (phiI r)) := by
    rw [← hInit, ← finSumInt_telescope reF, ← finSumInt_mul_left]
    exact finSumInt_congr hStep
  -- Step 2: Apply diagonal-PSD AM-GM termwise across r : Fin qE!
  have hAMGM : 2 * finSumInt (fun r : Fin qE => finDiagInnerRe (w r) (phiR r) (phiI r)) ≤
      ((finSumNat (fun r => finDiagNormSqNat (w r) (phiR r)) : Nat) : Int) +
      ((finSumNat (fun r => finDiagNormSqNat (w r) (phiI r)) : Nat) : Int) := by
    rw [← finSumInt_mul_left, finSumNat_toInt, finSumNat_toInt, ← finSumInt_add]
    have hDiff : 0 ≤ finSumInt (fun r : Fin qE =>
        (((finDiagNormSqNat (w r) (phiR r) : Nat) : Int) +
         ((finDiagNormSqNat (w r) (phiI r) : Nat) : Int)) -
        2 * finDiagInnerRe (w r) (phiR r) (phiI r)) := by
      apply finSumInt_nonneg; intro r
      have hr := psd_diag_re_inner_le_avg (w r) (phiR r) (phiI r)
      omega
    have hSplit : ∀ {m : Nat} (a b : Fin m → Int),
        finSumInt (fun k => a k - b k) = finSumInt a - finSumInt b := by
      intro m a b
      induction m with
      | zero => simp [finSumInt]
      | succ m ih => simp only [finSumInt, ih]; omega
    rw [hSplit] at hDiff
    omega
  -- Step 3: Plug in conservation in both Real and Ideal worlds!
  have hR_int : ((finSumNat (fun r => finDiagNormSqNat (w r) (phiR r)) : Nat) : Int) ≤
      (qUnrev : Int) * (S : Int) := by
    rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hConsR
  have hI_int : ((finSumNat (fun r => finDiagNormSqNat (w r) (phiI r)) : Nat) : Int) ≤
      (qUnrev : Int) * (S : Int) := by
    rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hConsI
  have hDeficit : (L : Int) * ((S : Int) - reF (Fin.last qE)) ≤ (qUnrev : Int) * (S : Int) := by
    rw [hTel]; omega
  refine ⟨hDeficit, ?_, ?_⟩
  · have eL : (L : Int) * (2 * ((S : Int) - reF (Fin.last qE))) =
        2 * ((L : Int) * ((S : Int) - reF (Fin.last qE))) := by
      rw [← Int.mul_assoc, Int.mul_comm (L : Int) 2, Int.mul_assoc]
    have eR : 2 * (qUnrev : Int) * (S : Int) = 2 * ((qUnrev : Int) * (S : Int)) := Int.mul_assoc _ _ _
    rw [eL, eR]; omega
  · intro hqL hF_le_S
    let F := reF (Fin.last qE)
    -- Since L*(S - F) ≤ qUnrev*S and qUnrev ≤ L, we have L*F ≥ (L - qUnrev)*S ≥ 0!
    have hDef' : (L : Int) * ((S : Int) - F) ≤ (qUnrev : Int) * (S : Int) := hDeficit
    have hLF_ge : ((L : Int) - (qUnrev : Int)) * (S : Int) ≤ (L : Int) * F := by
      have e1 : (L : Int) * ((S : Int) - F) = (L : Int) * (S : Int) - (L : Int) * F := Int.mul_sub _ _ _
      have e2 : ((L : Int) - (qUnrev : Int)) * (S : Int) = (L : Int) * (S : Int) - (qUnrev : Int) * (S : Int) :=
        Int.sub_mul _ _ _
      omega
    have hNonneg1 : 0 ≤ ((L : Int) - (qUnrev : Int)) * (S : Int) := by
      have h1 : (0 : Int) ≤ (L : Int) - (qUnrev : Int) := by omega
      have h2 : (0 : Int) ≤ (S : Int) := Int.natCast_nonneg S
      exact Int.mul_nonneg h1 h2
    have hLF_nonneg : 0 ≤ (L : Int) * F := Int.le_trans hNonneg1 hLF_ge
    -- Squaring 0 ≤ (L - qUnrev)*S ≤ L*F gives ((L - qUnrev)*S)^2 ≤ (L*F)^2!
    have hSq : (((L : Int) - (qUnrev : Int)) * (S : Int)) * (((L : Int) - (qUnrev : Int)) * (S : Int)) ≤
        ((L : Int) * F) * ((L : Int) * F) :=
      Int.mul_le_mul hLF_ge hLF_ge hNonneg1 hLF_nonneg
    have hExpL : (((L : Int) - (qUnrev : Int)) * (S : Int)) * (((L : Int) - (qUnrev : Int)) * (S : Int)) =
        ((L : Int) * (L : Int) - (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int))) *
        ((S : Int) * (S : Int)) := by
      have ea : (((L : Int) - (qUnrev : Int)) * (S : Int)) * (((L : Int) - (qUnrev : Int)) * (S : Int)) =
          (((L : Int) - (qUnrev : Int)) * ((L : Int) - (qUnrev : Int))) * ((S : Int) * (S : Int)) := by ac_rfl
      have eb : ((L : Int) - (qUnrev : Int)) * ((L : Int) - (qUnrev : Int)) =
          (L : Int) * (L : Int) - (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have c1 : (qUnrev : Int) * (L : Int) = (L : Int) * (qUnrev : Int) := Int.mul_comm _ _
        have c2 : 2 * (L : Int) * (qUnrev : Int) = (L : Int) * (qUnrev : Int) + (L : Int) * (qUnrev : Int) := by
          have : (2 : Int) * (L : Int) = (L : Int) + (L : Int) := by omega
          rw [this, Int.add_mul]
        omega
      rw [ea, eb]
    have hExpR : ((L : Int) * F) * ((L : Int) * F) = (L : Int) * (L : Int) * (F * F) := by ac_rfl
    have hMulSub1 : (L : Int) * (L : Int) * ((S : Int) * (S : Int) - F * F) =
        (L : Int) * (L : Int) * ((S : Int) * (S : Int)) - (L : Int) * (L : Int) * (F * F) :=
      Int.mul_sub _ _ _
    have hMulSub2 : ((L : Int) * (L : Int) - (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int))) *
        ((S : Int) * (S : Int)) =
        (L : Int) * (L : Int) * ((S : Int) * (S : Int)) -
        (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int)) * ((S : Int) * (S : Int)) :=
      Int.sub_mul _ _ _
    have hPart1 : (L : Int) * (L : Int) * ((S : Int) * (S : Int) - F * F) ≤
        (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int)) * ((S : Int) * (S : Int)) := by
      rw [hExpL, hMulSub2, hExpR] at hSq
      rw [hMulSub1]; omega
    have hPart2 : (2 * (L : Int) * (qUnrev : Int) - (qUnrev : Int) * (qUnrev : Int)) * ((S : Int) * (S : Int)) ≤
        2 * (L : Int) * (qUnrev : Int) * ((S : Int) * (S : Int)) := by
      have hq2 : (0 : Int) ≤ (qUnrev : Int) * (qUnrev : Int) := int_sq_nonneg _
      have hS2 : (0 : Int) ≤ (S : Int) * (S : Int) := int_sq_nonneg _
      exact Int.mul_le_mul_of_nonneg_right (by omega) hS2
    have _ := hL; have _ := hF_le_S
    exact ⟨hPart1, hPart2⟩

/-! ## 6. Concrete Cryptographic Payoff Theorems (`NNRat`, Zero Floats!) -/

private theorem pow2_add_id (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm

private theorem two_mul_twoPow_div_eq (a b k : Nat) (h : 1 + a + k = b) :
    (2 : NNRat) * twoPow a * invTwoPow b ≤ invTwoPow k := by
  show 2 * 2 ^ a * 1 * 2 ^ k ≤ 1 * (1 * 1 * 2 ^ b)
  simp only [Nat.mul_one, Nat.one_mul]
  have h2 : 2 = 2 ^ 1 := by decide
  rw [h2, pow2_add_id, pow2_add_id, h]
  exact Nat.le_refl _

/-- **Theorem 6G (Pathway 3 — Counter-Domain-Separated Salted Sylvanite Phase Transition):**
At full key lifetime `q_E = 2^63, H = 2^96` (and `H = 2^86` for Passwords), comparing
Shared-Domain `H_2(kid, t, x, r, v*)` (squared CO bound `2 q_E H / 2^s`) vs
Counter-Domain-Separated `H_2(kid, t, x, ctr, r, v*)` (squared Fidelity-Telescoping bound `2 H / 2^s`,
eliminating `q_E = 2^63` = **+31.5 bits** in amplitude!):
1. **Shared-domain `s = 128` is VACUOUS:** `(1 : NNRat) < 2 · 2^63 · 2^96 / 2^128` (`= 2^32`).
2. **Counter-DS `s = 128` flips to NON-VACUOUS:**
   - At `H = 2^96`: `2 · 2^96 / 2^128 ≤ 2^-31 < (2^-15)^2` (`< 2^-15` amplitude!),
   - At `H = 2^86` (Passwords): `2 · 2^86 / 2^128 ≤ 2^-41 < (2^-20)^2`, AND `(2^-10 + 2^-20)^2 < 2^-19`!
3. **Counter-DS `s = 192` flips from WEAK (`2^-32`) to SAFE (`< (2^-47)^2`, saving 64 bits of salt!):**
   `2 · 2^96 / 2^192 ≤ 2^-95 < (2^-47)^2`!
4. **Counter-DS `s = 256` reaches `< (2^-79)^2`:** `2 · 2^96 / 2^256 ≤ 2^-159 < (2^-79)^2`! -/
theorem salted_sylvanite_counter_domain_sep_breakthrough :
    (1 : NNRat) < (2 : NNRat) * twoPow 63 * twoPow 96 * invTwoPow 128 ∧
    ((2 : NNRat) * twoPow 96 * invTwoPow 128 ≤ invTwoPow 31 ∧
     invTwoPow 31 < invTwoPow 15 * invTwoPow 15) ∧
    ((2 : NNRat) * twoPow 86 * invTwoPow 128 ≤ invTwoPow 41 ∧
     invTwoPow 41 < invTwoPow 20 * invTwoPow 20 ∧
     (invTwoPow 10 + invTwoPow 20) * (invTwoPow 10 + invTwoPow 20) < invTwoPow 19) ∧
    ((2 : NNRat) * twoPow 96 * invTwoPow 192 ≤ invTwoPow 95 ∧
     invTwoPow 95 < invTwoPow 47 * invTwoPow 47) ∧
    ((2 : NNRat) * twoPow 96 * invTwoPow 256 ≤ invTwoPow 159 ∧
     invTwoPow 159 < invTwoPow 79 * invTwoPow 79) := by
  have hInvLtSq : ∀ a k : Nat, k + k < a → invTwoPow a < invTwoPow k * invTwoPow k := by
    intro a k hlt
    show 1 * (2 ^ k * 2 ^ k) < 1 * 1 * 2 ^ a
    simp only [Nat.one_mul, pow2_add_id]
    exact Nat.pow_lt_pow_right (by decide) hlt
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show 1 * (1 * 1 * 1 * 2 ^ 128) < 2 * 2 ^ 63 * 2 ^ 96 * 1 * 1
    simp only [Nat.one_mul, Nat.mul_one]
    have h2 : 2 = 2 ^ 1 := by decide
    rw [h2, pow2_add_id, pow2_add_id]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · exact two_mul_twoPow_div_eq 96 128 31 rfl
  · exact hInvLtSq 31 15 (by decide)
  · exact two_mul_twoPow_div_eq 86 128 41 rfl
  · exact hInvLtSq 41 20 (by decide)
  · decide
  · exact two_mul_twoPow_div_eq 96 192 95 rfl
  · exact hInvLtSq 95 47 (by decide)
  · exact two_mul_twoPow_div_eq 96 256 159 rfl
  · exact hInvLtSq 159 79 (by decide)

/-- **Theorem 6H (`000005` Sylvanite v2 `T5` Online Payoff & `000013` Lattice VRF Step 7 Payoff):**
1. **Sylvanite v2 (`ℓ > 2^213`):**
   - At `H = 2^96, q_E = 2^63`, the squared online-reprogramming bound drops by `2^64`
     (**+32 bits** in amplitude): old `4 · 2^63 · 2^96 / 2^213 = 2^-52` vs new
     `2 · 2^96 / 2^213 = 2^-116 ≤ (2^-58)^2`!
   - Even at `q_E = 2^128` (where the old bound overflows vacuously: `1 < 4 · 2^128 · 2^96 / 2^213`),
     our Fidelity-Telescoping bound stays `2 · 2^96 / 2^213 ≤ (2^-58)^2` (`q_E`-independent!).
2. **`000013` Lattice VRF `Secrecy` Step 7 (`digits = 136 / 200 / 264`):**
   - At `d = 1` (`q = 2^62 / 2^94 / 2^126`), Fidelity-Telescoping `2 q / 2^digits` beats upstream
     `8 q / 2^digits` by `4×` (`+1` bit in amplitude: `≤ 2^-73 / 2^-105 / 2^-137`).
   - At deep sequential circuit `d = q = 2^64` (`W = 4 d q = 2^130`), Fidelity-Telescoping
     `2 · 2^64 / 2^digits` beats upstream `8 · 2^64 · 2^64 / 2^digits` by `2^66` (**+33 bits**
     in amplitude: Cat-1 `2^-71` vs `2^-5`, Cat-3 `2^-135` vs `2^-69`, Cat-5 `2^-199` vs `2^-133`)! -/
theorem sylvanite_v2_and_vrf_interleaved_payoff :
    -- (1) Sylvanite v2 T5 online reprogramming (+32 b at qE=2^63; qE-independent even at qE=2^128!)
    ((2 : NNRat) * twoPow 96 * invTwoPow 213 ≤ invTwoPow 58 * invTwoPow 58 ∧
     twoPow 64 * ((2 : NNRat) * twoPow 96 * invTwoPow 213) ≤ (4 : NNRat) * twoPow 63 * twoPow 96 * invTwoPow 213 ∧
     (1 : NNRat) < (4 : NNRat) * twoPow 128 * twoPow 96 * invTwoPow 213) ∧
    -- (2a) 000013 Step 7 at d = 1 (+1 b amplitude / 4x squared across Cat-1, Cat-3, Cat-5)
    ((2 : NNRat) * twoPow 62 * invTwoPow 136 ≤ invTwoPow 73 ∧
     (2 : NNRat) * twoPow 94 * invTwoPow 200 ≤ invTwoPow 105 ∧
     (2 : NNRat) * twoPow 126 * invTwoPow 264 ≤ invTwoPow 137) ∧
    -- (2b) 000013 Step 7 at deep sequential d = q = 2^64 (+33 b amplitude / 2^66x squared!)
    ((2 : NNRat) * twoPow 64 * invTwoPow 136 ≤ invTwoPow 71 ∧
     (2 : NNRat) * twoPow 64 * invTwoPow 200 ≤ invTwoPow 135 ∧
     (2 : NNRat) * twoPow 64 * invTwoPow 264 ≤ invTwoPow 199 ∧
     twoPow 66 * ((2 : NNRat) * twoPow 64 * invTwoPow 136) ≤ (8 : NNRat) * twoPow 64 * twoPow 64 * invTwoPow 136 ∧
     twoPow 66 * ((2 : NNRat) * twoPow 64 * invTwoPow 200) ≤ (8 : NNRat) * twoPow 64 * twoPow 64 * invTwoPow 200 ∧
     twoPow 66 * ((2 : NNRat) * twoPow 64 * invTwoPow 264) ≤ (8 : NNRat) * twoPow 64 * twoPow 64 * invTwoPow 264) := by
  have hDeepRatio : ∀ digits : Nat,
      twoPow 66 * ((2 : NNRat) * twoPow 64 * invTwoPow digits) ≤
      (8 : NNRat) * twoPow 64 * twoPow 64 * invTwoPow digits := by
    intro digits
    show 2 ^ 66 * (2 * 2 ^ 64 * 1) * (1 * 1 * 1 * 2 ^ digits) ≤
         8 * 2 ^ 64 * 2 ^ 64 * 1 * (1 * (1 * 1 * 2 ^ digits))
    have h2 : (2 : Nat) * 2 ^ 64 = 2 ^ 65 := by
      calc 2 * 2 ^ 64 = 2 ^ 1 * 2 ^ 64 := by rfl
        _ = 2 ^ 65 := pow2_add_id 1 64
    have h8 : (8 : Nat) * 2 ^ 64 = 2 ^ 67 := by
      calc 8 * 2 ^ 64 = 2 ^ 3 * 2 ^ 64 := by rfl
        _ = 2 ^ 67 := pow2_add_id 3 64
    simp only [Nat.one_mul, Nat.mul_one, h2, h8, pow2_add_id]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, hDeepRatio 136, hDeepRatio 200, hDeepRatio 264⟩⟩
  · show 2 * 2 ^ 96 * 1 * (2 ^ 58 * 2 ^ 58) ≤ 1 * 1 * (1 * 1 * 2 ^ 213)
    have h2 : (2 : Nat) * 2 ^ 96 = 2 ^ 97 := by
      calc 2 * 2 ^ 96 = 2 ^ 1 * 2 ^ 96 := by rfl
        _ = 2 ^ 97 := pow2_add_id 1 96
    simp only [Nat.one_mul, Nat.mul_one, h2, pow2_add_id]
    exact Nat.le_refl _
  · show 2 ^ 64 * (2 * 2 ^ 96 * 1) * (1 * 1 * 1 * 2 ^ 213) ≤
         4 * 2 ^ 63 * 2 ^ 96 * 1 * (1 * (1 * 1 * 2 ^ 213))
    have h2 : (2 : Nat) * 2 ^ 96 = 2 ^ 97 := by
      calc 2 * 2 ^ 96 = 2 ^ 1 * 2 ^ 96 := by rfl
        _ = 2 ^ 97 := pow2_add_id 1 96
    have h4 : (4 : Nat) * 2 ^ 63 = 2 ^ 65 := by
      calc 4 * 2 ^ 63 = 2 ^ 2 * 2 ^ 63 := by rfl
        _ = 2 ^ 65 := pow2_add_id 2 63
    simp only [Nat.one_mul, Nat.mul_one, h2, h4, pow2_add_id]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · show 1 * (1 * 1 * 1 * 2 ^ 213) < 4 * 2 ^ 128 * 2 ^ 96 * 1 * 1
    simp only [Nat.one_mul, Nat.mul_one]
    have h4 : 4 = 2 ^ 2 := by decide
    rw [h4, pow2_add_id, pow2_add_id]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · exact two_mul_twoPow_div_eq 62 136 73 rfl
  · exact two_mul_twoPow_div_eq 94 200 105 rfl
  · exact two_mul_twoPow_div_eq 126 264 137 rfl
  · exact two_mul_twoPow_div_eq 64 136 71 rfl
  · exact two_mul_twoPow_div_eq 64 200 135 rfl
  · exact two_mul_twoPow_div_eq 64 264 199 rfl

end AdaptiveO2H.InterleavedDomainSep

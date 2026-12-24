import NistQrom.RatMath

/-!
# Breakthrough 1A — Tight QROM Security for `000008` Threshold MQOM 3.0 & SDitH 3.0
# + Deterministic FAEST Backward-Teleportation Counterexample (`SelectionQrom`)

Formalizes the algebraic, linear-algebraic, Hilbert-space, and concrete-certificate theorems for:
1. **Form-(T) Zero-Algebra Decoy Invariance (`formT_decoy_bijection_and_pub_invariance`):**
   Exact XOR-shift bijection `(v_{e,i*}, v_{e,i**}) ↦ (v_{e,i*} ⊕ ξ, v_{e,i**} ⊕ ξ)` over
   `BitVec κ` for MQOM 3.0 (`κ = 256`), Mirath (`κ = 256, 264`), and RYDE (`κ = 318`)
   (pinned upstream: `000008-threshold-mpc-in-the-head/tex/app-simulators.tex:44-52, 89-93`).
2. **Form-(V) SDitH 3.0 Kernel Decoy (`formV_sditH_kernel_dimension_lower_bound`,
   `formV_sditH_pub_invariance`):**
   Constructive rank-nullity lower bound over `F_2` proving that EVERY binary matrix
   `M_rnd ∈ F_2^{144 × 384}` admits an injective `F_2`-linear embedding `F_2^{240} ↪ ker(M_rnd)`
   and hence `≥ 2^240` distinct `pub`-invariant decoy shifts
   (pinned upstream: `000008-threshold-mpc-in-the-head/tex/app-simulators.tex:54-64, 91-93`).
3. **Exact Sharp Reprogramming (`phi_sharp_le_two_div_sqrt3`), Rational Geometric-Rate
   Inspection Step (`geometric_inspection_step_bound`), Parameterized Selection-Signature
   Master Sandwich (`selection_qrom_master_algebraic_param`,
   `selection_qrom_master_algebraic`), & `Φ_sharp` Tightened Comparison
   (`selection_qrom_sharp_reprog_comparison`):**
   - Proves `Φ_sharp(α) = (α + √(4α - 3α²))/2 ≤ (2/√3)√α` via `(2 + 3α)^2 - 9(4α - 3α^2) = 4(1 - 3α)^2 ≥ 0`
     (tight at `α = 1/3`), and explicitly wires it into the Test 1 ↔ Test 2 ideal-world adaptive
     reprogramming hop (removing the `1.1×` inflation on `Id_2` to tighten `20(K+3)^2 → 18(K+3)^2`
     when trading `11 β` for `(2/√3)√α_dec`).
   - Proves the cleared-denominator **rational** `lem:q-inspect` quadratic step over ALL fractional
     inspection rates `θ = p / q ∈ [0, 1]` (including every `2^{-k}`).
   - Proves the parameterized Test 1–3 real/ideal decoy sandwich for arbitrary symmetry ratio `r_sym`,
     instantiated at FAEST' (`1001/1000`), Form-(T) `N = 256` (`256^2 / 255^2 ≤ 1.008`, `≤ 4.31 α + 14 β`),
     and Form-(T) `N = 32` (`32^2 / 31^2 ≤ 1.066`, `≤ 4.38 α + 14 β`), all satisfying `2 Rl_1 ≤ 9 α + 28 β`.
4. **Concrete Rational QROM Presignature-Reduction (`ε_pre`) Certificates (`λ = 128`, `q_p ∈ {2^20, 2^32, 2^64}`):**
   All certificates use `(q + q_p)^2` consistently in decoy/oracle terms AND include the honest
   quantum multi-session 3-oracle `(g_1, g_2, H)` factor `(q_p + 3) · 16(q + q_p)^2 / 2^256` for MQOM (`d = 2`).
   - `sdith3_qrom_safe_cert`: `ε_pre < 1/2` at `2^54 / 2^53 / 2^52` (apples-to-apples with FAEST' `ε_pre`:
     `2^54 / 2^53 / 2^52` under `c_q = 33`, `2^53 / 2^53 / 2^52` under `c_q = 64`).
   - `mqom3_onetree_qrom_safe_cert`: `ε_pre < 1/2` at `2^53 / 2^53 / 2^52` (including MQOM `d = 2` term).
   - `mqom3_corrtrees_naive_ahu_collapse`: naive AHU O2H `> 1` at `2^24` (`2^20`) & `2^22` (`2^64`).
   - **All four honest `000103` MQOM 3.0 correlated-trees regimes** (exact `2ν = 8` QPGOW calls per
     cipher query, `8^2 = 64×` quadratic scaling, and `31×` / `25 q^{2/3}` stream inverse clashes):
     - `mqom3_corrtrees_clock_o2h_detection_cert` (`l:walk` `31`, Decision-QPGOW, `8q`, QRAM): `< 1/2` at `2^48 / 2^47 / 2^46`.
     - `mqom3_corrtrees_clock_o2h_search_cert` (`thm:find` `12⌈lg q⌉ + 50`, Search-QPGOW verbatim, `8q`, QRAM): `< 1/2` at `2^46 / 2^45 / 2^44`.
     - `mqom3_corrtrees_amplified_segment_detection_cert` (zero-QRAM `cor:segments`, `24q`, full budget): `< 1/2` at `2^35 / 2^34 / 2^34`.
     - `mqom3_corrtrees_amplified_segment_extraction_cert` (zero-QRAM `rem:extract`, `48q`, full budget): `< 1/2` at `2^34 / 2^33 / 2^33`.
   - `mpc_stream_aes_ctr_vs_shake256_000094_cert`: AES-CTR `2^44` (3-party) / `2^38` (15–63 party)
     ceilings vs `000094` SHAKE256 (`30θ` distinguishing advantage + ideal-world QROM seed search
     `8(3T)^2 / 2^{|seed|}`) under BOTH joint Keccak-`f[1600]` (`c = 256`, `cor:multirate`, showing
     128-bit seeds fail by `2^61` while 256-bit seeds stay `< 2^-40` at `2^55` and `< 2^-7` at `2^77`)
     AND independent permutation (`c = 512`, `< 2^-168` at `2^55` and `< 2^-135` at `2^77`).
5. **Exact 2×2 Backward-Teleportation Unitary Inversion Kernel on Deterministic FAEST
   (`deterministic_faest_backward_teleportation_exact`, `faest_secret_rho_lifts_to_2_50`):**
   Exact integer proof of `H̃_2 · Z_win · H̃_2 |0⟩ = 2 |1⟩` (paired with the adaptive second-message
   64-dim complex statevector simulation in Python), certifying the barrier against composing a
   backward-running `000103` extractor for `G_0 → G_1` (`H_3`) with adaptive-message reprogramming
   of `H_2^3` in `G_1 → G_2`, while `000006` `thm:secret-rho` lifts cleanly to `2^50`.

## What Is NOT Formalized in Lean (Anti-Verification Theatre)
- Full QROM game-hop composition across `000008`'s Lean `Selection` monads, `000103`'s
  `OneWayToHiding` quantum walk circuit compiler, and `000094`'s sponge indifferentiability
  simulator are NOT imported here (this is a zero-Mathlib standalone Lean `v4.37.1` package).
  All game-hop reductions and QPGOW/QICM modeling assumptions are detailed in
  `NIST_R3_QROM_REPORT.md` and numerically checked in `python/nist_r3_qrom_verify.py`.
-/

namespace NistQrom

/-! ## 1. Form-(T) Zero-Algebra Decoy Invariance (MQOM 3.0, Mirath, RYDE) -/

/-- The Form-(T) decoy XOR shift acting on the pair `(v_{e,i*}, v_{e,i**})` of hidden-repetition
    masking streams over `BitVec κ` (with `κ = 256` for MQOM 3.0 / Mirath fast, `264` for
    Mirath short, `318` for RYDE). -/
def formTDecoyShift {κ : Nat} (ξ : BitVec κ) (leaves : BitVec κ × BitVec κ) :
    BitVec κ × BitVec κ :=
  (leaves.1 ^^^ ξ, leaves.2 ^^^ ξ)

/-- Abstract Form-(T) transcript summary:
    - `pub` depends ONLY on `(w_leaves, nonHiddenV)` (independent of hidden-repetition `v`),
    - `alpha1` is the XOR sum `v_{i*} ⊕ v_{i**} ⊕ rest1`,
    - `alpha0` is `base0 ⊕ mulDelta v_{i*}` where `mulDelta` is the invertible field
      multiplication by `ω_{i*} ⊕ ω_{i**} ≠ 0`. -/
structure FormTView (κ : Nat) (PubType : Type) where
  pubFn : PubType
  rest1 : BitVec κ
  base0 : BitVec κ

/-- **Theorem (Form-(T) Zero-Algebra Decoy Bijection & `pub` Invariance):**
    For any bit-width `κ` (e.g. `κ = 256` for MQOM 3.0), any fixed `ξ : BitVec κ`, and any
    bijective field-difference map `mulDelta : BitVec κ → BitVec κ` (with inverse `invDelta`):
    (i)   `formTDecoyShift ξ` is an exact involution (hence collision-free bijection) on
          `BitVec κ × BitVec κ`;
    (ii)  It preserves the XOR sum `v_{i*} ⊕ v_{i**}` (hence `α_1` AND `pub` are 100% invariant
          with ZERO linear algebra / Gaussian elimination);
    (iii) As `ξ` varies over `BitVec κ`, the induced shift on `α_0` (`base0 ⊕ mulDelta ξ`) is
          a bijection onto `BitVec κ` (giving exact uniform decoy distribution over all `2^κ`
          values, i.e., `κ_dec = κ = 256` bits for MQOM 3.0). -/
theorem formT_decoy_bijection_and_pub_invariance {κ : Nat} {PubType : Type}
    (view : FormTView κ PubType)
    (mulDelta invDelta : BitVec κ → BitVec κ)
    (hleft : ∀ x, invDelta (mulDelta x) = x)
    (hright : ∀ y, mulDelta (invDelta y) = y) :
    -- (i) Exact involution / bijection on leaf pairs
    (∀ (ξ : BitVec κ) (p : BitVec κ × BitVec κ),
      formTDecoyShift ξ (formTDecoyShift ξ p) = p) ∧
    (∀ (ξ : BitVec κ) (p1 p2 : BitVec κ × BitVec κ),
      formTDecoyShift ξ p1 = formTDecoyShift ξ p2 → p1 = p2) ∧
    -- (ii) Exact preservation of `v_{i*} ⊕ v_{i**}` (hence `α_1` and `pub` invariant)
    (∀ (ξ : BitVec κ) (p : BitVec κ × BitVec κ),
      (formTDecoyShift ξ p).1 ^^^ (formTDecoyShift ξ p).2 = p.1 ^^^ p.2) ∧
    (∀ (ξ : BitVec κ) (p : BitVec κ × BitVec κ),
      ((formTDecoyShift ξ p).1 ^^^ (formTDecoyShift ξ p).2) ^^^ view.rest1 =
      (p.1 ^^^ p.2) ^^^ view.rest1) ∧
    -- (iii) Exact bijection of decoy shift `ξ ↦ base0 ⊕ mulDelta ξ` onto `BitVec κ`
    (∀ ξ1 ξ2, view.base0 ^^^ mulDelta ξ1 = view.base0 ^^^ mulDelta ξ2 → ξ1 = ξ2) ∧
    (∀ target : BitVec κ, ∃ ξ : BitVec κ, view.base0 ^^^ mulDelta ξ = target) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ ⟨v1, v2⟩
    simp only [formTDecoyShift, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro ξ p1 p2 heq
    have h1 := congrArg (formTDecoyShift ξ) heq
    simp only [formTDecoyShift, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h1
    exact h1
  · intro ξ ⟨v1, v2⟩
    simp only [formTDecoyShift]
    -- (v1 ^^^ ξ) ^^^ (v2 ^^^ ξ) = v1 ^^^ v2
    rw [BitVec.xor_assoc v1 ξ (v2 ^^^ ξ),
        BitVec.xor_comm ξ (v2 ^^^ ξ),
        BitVec.xor_assoc v2 ξ ξ,
        BitVec.xor_self,
        BitVec.xor_zero]
  · intro ξ ⟨v1, v2⟩
    simp only [formTDecoyShift]
    rw [BitVec.xor_assoc v1 ξ (v2 ^^^ ξ),
        BitVec.xor_comm ξ (v2 ^^^ ξ),
        BitVec.xor_assoc v2 ξ ξ,
        BitVec.xor_self,
        BitVec.xor_zero]
  · intro ξ1 ξ2 heq
    have h1 : mulDelta ξ1 = mulDelta ξ2 := by
      have h2 := congrArg (fun z => view.base0 ^^^ z) heq
      simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h2
      exact h2
    have h3 := congrArg invDelta h1
    rw [hleft, hleft] at h3
    exact h3
  · intro target
    refine ⟨invDelta (view.base0 ^^^ target), ?_⟩
    rw [hright, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-! ## 2. Form-(V) SDitH 3.0 Constructive Rank-Nullity Kernel Decoy (`dim ker ≥ 240`) -/

/-- Binary vector space `F_2^n`. -/
abbrev F2Vec (n : Nat) := Fin n → Bool

def f2Zero (n : Nat) : F2Vec n := fun _ => false

def f2Xor {n : Nat} (x y : F2Vec n) : F2Vec n := fun i => xor (x i) (y i)

def f2Dot {n : Nat} (a x : F2Vec n) : Bool :=
  match n with
  | 0 => false
  | n + 1 => xor (f2Dot (fun i : Fin n => a i.castSucc) (fun i : Fin n => x i.castSucc))
                 (and (a (Fin.last n)) (x (Fin.last n)))

def f2MatMul {m n : Nat} (M : Fin m → F2Vec n) (x : F2Vec n) : F2Vec m :=
  fun r => f2Dot (M r) x

def f2Basis {n : Nat} (j : Fin n) : F2Vec n := fun i => decide (i = j)

/-- An `F_2`-linear map preserves vector XOR. -/
def IsF2Linear {d n : Nat} (f : F2Vec d → F2Vec n) : Prop :=
  ∀ x y, f (f2Xor x y) = f2Xor (f x) (f y)

theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem bool_and_xor_distrib_left (a b c : Bool) :
    and a (xor b c) = xor (and a b) (and a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem f2Dot_xor_right {n : Nat} (a x y : F2Vec n) :
    f2Dot a (f2Xor x y) = xor (f2Dot a x) (f2Dot a y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Dot]
    have hsub : (fun i : Fin n => f2Xor x y i.castSucc) =
        f2Xor (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) := rfl
    rw [hsub, ih (fun i => a i.castSucc) (fun i => x i.castSucc) (fun i => y i.castSucc)]
    simp only [f2Xor]
    rw [bool_and_xor_distrib_left]
    rw [bool_xor_assoc, ← bool_xor_assoc (f2Dot _ (fun i => y i.castSucc)),
        bool_xor_comm (f2Dot _ (fun i => y i.castSucc)),
        bool_xor_assoc, ← bool_xor_assoc]

theorem f2Dot_zero_right {n : Nat} (a : F2Vec n) : f2Dot a (f2Zero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Dot, f2Zero, Bool.and_false, bool_xor_false]
    exact ih (fun i => a i.castSucc)

theorem f2MatMul_xor {m n : Nat} (M : Fin m → F2Vec n) (x y : F2Vec n) :
    f2MatMul M (f2Xor x y) = f2Xor (f2MatMul M x) (f2MatMul M y) := by
  funext r
  exact f2Dot_xor_right (M r) x y

theorem f2Linear_zero {d n : Nat} (f : F2Vec d → F2Vec n) (hf : IsF2Linear f) :
    f (f2Zero d) = f2Zero n := by
  have h := hf (f2Zero d) (f2Zero d)
  have hz : f2Xor (f2Zero d) (f2Zero d) = f2Zero d := by
    funext i; rfl
  rw [hz] at h
  funext i
  have hi := congrFun h i
  simp only [f2Xor, bool_xor_self] at hi
  exact hi

/-- Express any `x : F2Vec d` as linear combination of basis vectors: if a linear functional
    `ℓ : F2Vec d → Bool` vanishes on all basis vectors, it vanishes everywhere. -/
theorem f2Linear_functional_eq_zero_of_basis {d : Nat} (ℓ : F2Vec d → Bool)
    (hlin : ∀ x y, ℓ (f2Xor x y) = xor (ℓ x) (ℓ y))
    (hbasis : ∀ j : Fin d, ℓ (f2Basis j) = false) :
    ∀ x : F2Vec d, ℓ x = false := by
  have h0 : ℓ (f2Zero d) = false := by
    have h := hlin (f2Zero d) (f2Zero d)
    have hz : f2Xor (f2Zero d) (f2Zero d) = f2Zero d := by funext i; rfl
    rw [hz, bool_xor_self] at h
    exact h
  -- Prove by induction on prefix length `k ≤ d` that any vector supported on `< k` has `ℓ v = false`.
  have hpref : ∀ (k : Nat), k ≤ d →
      ∀ v : F2Vec d, (∀ i : Fin d, k ≤ i.val → v i = false) → ℓ v = false := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      have hv0 : v = f2Zero d := by
        funext i; exact hv i (Nat.zero_le _)
      rw [hv0]; exact h0
    | succ k ih =>
      intro hk v hv
      let jk : Fin d := ⟨k, hk⟩
      by_cases hvk : v jk = false
      · apply ih (by omega) v
        intro i hi
        by_cases hik : i.val = k
        · have heq : i = jk := Fin.ext hik
          rw [heq]; exact hvk
        · exact hv i (by omega)
      · have hvkt : v jk = true := by cases hv' : v jk <;> simp_all
        let v' : F2Vec d := f2Xor v (f2Basis jk)
        have hv'supp : ∀ i : Fin d, k ≤ i.val → v' i = false := by
          intro i hi
          simp only [v', f2Xor, f2Basis]
          by_cases hik : i = jk
          · subst hik; simp [hvkt]
          · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
            have hge : k + 1 ≤ i.val := by omega
            simp [hik, hv i hge]
        have hv_eq : v = f2Xor v' (f2Basis jk) := by
          funext i
          simp only [v', f2Xor, bool_xor_assoc, bool_xor_self, bool_xor_false]
        rw [hv_eq, hlin, ih (by omega) v' hv'supp, hbasis jk]
        rfl
  intro x
  exact hpref d (Nat.le_refl d) x (fun i hi => absurd hi (Nat.not_le.mpr i.isLt))

/-- Helper: drop index `j0 : Fin (d + 1)` by inserting a gap from `Fin d` into `Fin (d + 1)`. -/
def skipIdx {d : Nat} (j0 : Fin (d + 1)) (i : Fin d) : Fin (d + 1) :=
  if h : i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipIdx_ne {d : Nat} (j0 : Fin (d + 1)) (i : Fin d) : skipIdx j0 i ≠ j0 := by
  unfold skipIdx
  split <;> intro h <;> have hv := congrArg Fin.val h <;> simp only at hv <;> omega

theorem skipIdx_inj {d : Nat} (j0 : Fin (d + 1)) (i1 i2 : Fin d)
    (h : skipIdx j0 i1 = skipIdx j0 i2) : i1 = i2 := by
  unfold skipIdx at h
  split at h <;> split at h <;> have hv := congrArg Fin.val h <;> simp only at hv <;>
    exact Fin.ext (by omega)

/-- **One-Step Hyperplane Kernel Lemma over `F_2`:**
    Intersecting `F_2^{d+1}` with the kernel of ANY linear functional `ℓ : F_2^{d+1} → F_2`
    always contains an injective `F_2`-linear copy of `F_2^d`. -/
theorem f2_hyperplane_kernel_embedding {d : Nat} (ℓ : F2Vec (d + 1) → Bool)
    (hlin : ∀ x y, ℓ (f2Xor x y) = xor (ℓ x) (ℓ y)) :
    ∃ ι : F2Vec d → F2Vec (d + 1),
      IsF2Linear ι ∧
      (∀ x y, ι x = ι y → x = y) ∧
      (∀ x, ℓ (ι x) = false) := by
  by_cases hall : ∀ j : Fin (d + 1), ℓ (f2Basis j) = false
  · -- `ℓ ≡ 0`, so embed `F_2^d` into the first `d` coordinates!
    refine ⟨fun x i => if h : i.val < d then x ⟨i.val, h⟩ else false, ?_, ?_, ?_⟩
    · intro x y; funext i; simp only [f2Xor]; split <;> rfl
    · intro x y hxy; funext i
      have hi := congrFun hxy i.castSucc
      simp only [Fin.val_castSucc, i.isLt, dite_true] at hi
      exact hi
    · intro x
      exact f2Linear_functional_eq_zero_of_basis ℓ hlin hall _
  · -- Pick a pivot `j0 : Fin (d + 1)` with `ℓ (f2Basis j0) = true`!
    have hex : ∃ j0 : Fin (d + 1), ℓ (f2Basis j0) = true :=
      Classical.byContradiction fun hnone => hall fun j => by
        cases hv : ℓ (f2Basis j)
        · rfl
        · exact absurd ⟨j, hv⟩ hnone
    obtain ⟨j0, hj0⟩ := hex
    -- Define `embed0 : F2Vec d → F2Vec (d + 1)` placing `x` on coordinates `≠ j0` and `0` on `j0`.
    let embed0 : F2Vec d → F2Vec (d + 1) := fun x k =>
      if hk : k.val < j0.val then x ⟨k.val, by omega⟩
      else if hk2 : k.val = j0.val then false
      else x ⟨k.val - 1, by omega⟩
    have hembed0_lin : IsF2Linear embed0 := by
      intro x y; funext k; simp only [embed0, f2Xor]
      split
      · rfl
      · split
        · rfl
        · rfl
    have hembed0_skip : ∀ x (i : Fin d), embed0 x (skipIdx j0 i) = x i := by
      intro x i
      simp only [embed0, skipIdx]
      split
      · rfl
      · rename_i hge
        have hnotlt : ¬ (i.val + 1 < j0.val) := by omega
        have hnoteq : ¬ (i.val + 1 = j0.val) := by omega
        simp only [hnotlt, hnoteq, dite_false, Nat.add_sub_cancel]
    -- Adjust coordinate `j0` by `ℓ (embed0 x)` so `ℓ (ι x) = 0`!
    let ι : F2Vec d → F2Vec (d + 1) := fun x =>
      f2Xor (embed0 x) (if ℓ (embed0 x) then f2Basis j0 else f2Zero (d + 1))
    refine ⟨ι, ?_, ?_, ?_⟩
    · -- Linearity of `ι`
      intro x y
      simp only [ι, hembed0_lin x y, hlin (embed0 x) (embed0 y)]
      funext k
      simp only [f2Xor]
      cases ℓ (embed0 x) <;> cases ℓ (embed0 y) <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte, f2Basis, f2Zero] <;>
        cases decide (k = j0) <;> cases embed0 x k <;> cases embed0 y k <;> rfl
    · -- Injectivity of `ι` (read off at `skipIdx j0 i ≠ j0`!)
      intro x y hxy
      funext i
      have hi := congrFun hxy (skipIdx j0 i)
      have hne : skipIdx j0 i ≠ j0 := skipIdx_ne j0 i
      simp only [ι, f2Xor, hembed0_skip] at hi
      have hdec : decide (skipIdx j0 i = j0) = false := decide_eq_false hne
      cases hx : ℓ (embed0 x) <;> cases hy : ℓ (embed0 y) <;>
        simp [hx, hy, f2Basis, f2Zero, hdec] at hi <;> exact hi
    · -- Kernel membership `ℓ (ι x) = false`
      intro x
      simp only [ι, hlin]
      cases hx : ℓ (embed0 x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : ℓ (f2Zero (d + 1)) = false := by
          have h := hlin (f2Zero (d + 1)) (f2Zero (d + 1))
          have hz : f2Xor (f2Zero (d + 1)) (f2Zero (d + 1)) = f2Zero (d + 1) := by funext i; rfl
          rw [hz, bool_xor_self] at h; exact h
        rw [h0]; rfl
      · simp only [↓reduceIte, hj0]; rfl

/-- **General Constructive Rank-Nullity Lower Bound over `F_2`:**
    For EVERY binary matrix `M ∈ F_2^{m × n}` with `m ≤ n`, there exists an injective
    `F_2`-linear embedding `ι : F_2^{n - m} ↪ ker(M)`. -/
theorem f2_kernel_embedding_of_le (m n : Nat) (hmn : m ≤ n) (M : Fin m → F2Vec n) :
    ∃ ι : F2Vec (n - m) → F2Vec n,
      IsF2Linear ι ∧
      (∀ x y, ι x = ι y → x = y) ∧
      (∀ x, f2MatMul M (ι x) = f2Zero m) := by
  induction m generalizing n with
  | zero =>
    refine ⟨fun x => x, fun _ _ => rfl, fun _ _ h => h, fun _ => ?_⟩
    funext r; exact Fin.elim0 r
  | succ m ih =>
    have hmn' : m ≤ n := by omega
    obtain ⟨ι_prev, hlin_prev, hinj_prev, hker_prev⟩ :=
      ih n hmn' (fun r : Fin m => M r.castSucc)
    have hdim : n - m = (n - (m + 1)) + 1 := by omega
    -- Transport `ι_prev` along `hdim : n - m = (n - (m + 1)) + 1`
    let castVec : F2Vec ((n - (m + 1)) + 1) → F2Vec (n - m) :=
      fun x i => x ⟨i.val, by omega⟩
    have hcast_lin : IsF2Linear castVec := fun _ _ => rfl
    have hcast_inj : ∀ x y, castVec x = castVec y → x = y := by
      intro x y hxy; funext i
      exact congrFun hxy ⟨i.val, by omega⟩
    let ℓ : F2Vec ((n - (m + 1)) + 1) → Bool :=
      fun x => f2Dot (M (Fin.last m)) (ι_prev (castVec x))
    have hℓ_lin : ∀ x y, ℓ (f2Xor x y) = xor (ℓ x) (ℓ y) := by
      intro x y
      dsimp only [ℓ]
      rw [hcast_lin, hlin_prev, f2Dot_xor_right]
    obtain ⟨ι_step, hlin_step, hinj_step, hker_step⟩ :=
      f2_hyperplane_kernel_embedding ℓ hℓ_lin
    refine ⟨fun x => ι_prev (castVec (ι_step x)), ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      rw [hlin_step, hcast_lin, hlin_prev]
    · intro x y hxy
      exact hinj_step x y (hcast_inj _ _ (hinj_prev _ _ hxy))
    · intro x
      funext r
      by_cases hrl : r = Fin.last m
      · subst hrl; exact hker_step x
      · have hlt : r.val < m := by
          have : r.val ≠ m := fun hv => hrl (Fin.ext hv)
          omega
        let r' : Fin m := ⟨r.val, hlt⟩
        have hr_eq : r = r'.castSucc := Fin.ext rfl
        rw [hr_eq]
        exact congrFun (hker_prev (castVec (ι_step x))) r'

/-- Explicit binary bijection `Fin (2^d) → F2Vec d` proving `|F_2^d| ≥ 2^d`. -/
def natToF2Vec (d : Nat) (k : Fin (2 ^ d)) : F2Vec d :=
  fun i => k.val.testBit i.val

theorem natToF2Vec_inj (d : Nat) (k1 k2 : Fin (2 ^ d))
    (h : natToF2Vec d k1 = natToF2Vec d k2) : k1 = k2 := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact congrFun h ⟨i, hi⟩
  · have hge : d ≤ i := by omega
    have hpow : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have h1 : k1.val < 2 ^ i := Nat.lt_of_lt_of_le k1.isLt hpow
    have h2 : k2.val < 2 ^ i := Nat.lt_of_lt_of_le k2.isLt hpow
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- **Theorem (Form-(V) SDitH 3.0 Kernel Decoy Dimension & Cardinality Lower Bound):**
    For EVERY binary check-matrix block `M_rnd : F_2^{144 × 384}` of SDitH 3.0
    (`λ + B = 128 + 16 = 144` rows, `(d - 1)λ = 3 * 128 = 384` columns;
    pinned upstream `000008/tex/app-simulators.tex:54-64`),
    `dim ker(M_rnd) ≥ 384 - 144 = 240`, witnessed by BOTH:
    (i)  an injective `F_2`-linear embedding `F_2^240 ↪ ker(M_rnd)`, AND
    (ii) an explicit injection `Fin (2^240) ↪ { ξ : F2Vec 384 // f2MatMul M_rnd ξ = 0 }`,
    guaranteeing `|ker(M_rnd)| ≥ 2^240` distinct `pub`-invariant decoy shifts! -/
theorem formV_sditH_kernel_dimension_lower_bound (M_rnd : Fin 144 → F2Vec 384) :
    (∃ ι : F2Vec 240 → F2Vec 384,
      IsF2Linear ι ∧
      (∀ x y, ι x = ι y → x = y) ∧
      (∀ x, f2MatMul M_rnd (ι x) = f2Zero 144)) ∧
    (∃ enc : Fin (2 ^ 240) → { ξ : F2Vec 384 // f2MatMul M_rnd ξ = f2Zero 144 },
      ∀ a b, enc a = enc b → a = b) := by
  obtain ⟨ι, hlin, hinj, hker⟩ := f2_kernel_embedding_of_le 144 384 (by omega) M_rnd
  refine ⟨⟨ι, hlin, hinj, hker⟩, ?_⟩
  refine ⟨fun k => ⟨ι (natToF2Vec 240 k), hker (natToF2Vec 240 k)⟩, ?_⟩
  intro a b hab
  have hval : ι (natToF2Vec 240 a) = ι (natToF2Vec 240 b) := congrArg Subtype.val hab
  exact natToF2Vec_inj 240 a b (hinj _ _ hval)

/-- **Theorem (Form-(V) SDitH 3.0 `pub` Invariance for Kernel Decoys):**
    For any `ξ ∈ ker(M_rnd)`, adding `ξ` to the `rnd` coordinates of the hidden leaf
    in every repetition leaves BOTH `α'_plain = [I | M] u` AND `α'_base = [I | M] V`
    (componentwise over any extension-field scalar `δ = Δ* ⊕ Δ**`, since `M_rnd` is
    `F_2`-linear and acts independently on each bit-plane of `F_{2^128}`!) strictly invariant. -/
theorem formV_sditH_pub_invariance (M_rnd : Fin 144 → F2Vec 384)
    (ξ : F2Vec 384) (hξ : f2MatMul M_rnd ξ = f2Zero 144)
    (u_rnd : F2Vec 384) (V_rnd_planes : Fin 128 → F2Vec 384)
    (δ_bits : Fin 128 → Bool) :
    (f2MatMul M_rnd (f2Xor u_rnd ξ) = f2MatMul M_rnd u_rnd) ∧
    (∀ b : Fin 128,
      f2MatMul M_rnd (f2Xor (V_rnd_planes b) (if δ_bits b then ξ else f2Zero 384)) =
      f2MatMul M_rnd (V_rnd_planes b)) := by
  constructor
  · rw [f2MatMul_xor, hξ]
    funext r; exact bool_xor_false _
  · intro b
    cases δ_bits b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [f2MatMul_xor]
      have hz : f2MatMul M_rnd (f2Zero 384) = f2Zero 144 := by
        funext r; exact f2Dot_zero_right (M_rnd r)
      rw [hz]; funext r; exact bool_xor_false _
    · rw [f2MatMul_xor, hξ]
      funext r; exact bool_xor_false _

/-! ## 3. Exact Sharp Reprogramming `Φ_sharp` & Geometric-Rate Inspection Reduction -/

/-- **Theorem (Sharp Reprogramming Envelope `Φ_sharp(α) ≤ (2/√3)√α`):**
    For any rational `α = a / d ∈ [0, 1]` and any `y ≥ 0` with `y^2 ≤ 4α - 3α^2`
    (exact squared form of `y = √(4α - 3α^2)`), we have
    `((α + y) / 2)^2 ≤ (4 / 3) * α`, i.e., `Φ_sharp(α) ≤ (2/√3)√α`.
    Proved via the exact perfect-square identity `(2 + 3α)^2 - 9(4α - 3α^2) = 4(1 - 3α)^2 ≥ 0`. -/
theorem phi_sharp_le_two_div_sqrt3 (a d y_num y_den : Nat)
    (hle : a ≤ d)
    -- `y^2 ≤ 4*α - 3*α^2`, cleared of denominators: `y_num^2 * d^2 ≤ y_den^2 * (4*a*d - 3*a^2)`
    (hy : y_num * y_num * (d * d) ≤ y_den * y_den * (4 * a * d - 3 * a * a)) :
    -- `((α + y)/2)^2 ≤ (4/3)*α`, cleared of denominators:
    -- `3 * (a * y_den + y_num * d)^2 ≤ 16 * a * d * y_den^2`
    3 * (a * y_den + y_num * d) * (a * y_den + y_num * d) ≤ 16 * a * d * (y_den * y_den) := by
  -- Step 1: Exact perfect-square identity `(2d + 3a)^2 ≥ 9(4ad - 3a^2)` via `4(d - 3a)^2 ≥ 0`
  have hsq_int : ((2 * (d : Int) + 3 * (a : Int)) * (2 * (d : Int) + 3 * (a : Int))) -
      9 * (4 * (a : Int) * (d : Int) - 3 * (a : Int) * (a : Int)) =
      4 * ((d : Int) - 3 * (a : Int)) * ((d : Int) - 3 * (a : Int)) := by
    have hL : (2 * (d : Int) + 3 * (a : Int)) * (2 * (d : Int) + 3 * (a : Int)) =
        4 * ((d : Int) * (d : Int)) + 12 * ((d : Int) * (a : Int)) + 9 * ((a : Int) * (a : Int)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : 2 * (d : Int) * (2 * (d : Int)) = 4 * ((d : Int) * (d : Int)) := by
        calc 2 * (d : Int) * (2 * (d : Int)) = (2 * 2) * ((d : Int) * (d : Int)) := by ac_rfl
          _ = 4 * ((d : Int) * (d : Int)) := rfl
      have c2 : 2 * (d : Int) * (3 * (a : Int)) = 6 * ((d : Int) * (a : Int)) := by
        calc 2 * (d : Int) * (3 * (a : Int)) = (2 * 3) * ((d : Int) * (a : Int)) := by ac_rfl
          _ = 6 * ((d : Int) * (a : Int)) := rfl
      have c3 : 3 * (a : Int) * (2 * (d : Int)) = 6 * ((d : Int) * (a : Int)) := by
        calc 3 * (a : Int) * (2 * (d : Int)) = (3 * 2) * ((d : Int) * (a : Int)) := by ac_rfl
          _ = 6 * ((d : Int) * (a : Int)) := rfl
      have c4 : 3 * (a : Int) * (3 * (a : Int)) = 9 * ((a : Int) * (a : Int)) := by
        calc 3 * (a : Int) * (3 * (a : Int)) = (3 * 3) * ((a : Int) * (a : Int)) := by ac_rfl
          _ = 9 * ((a : Int) * (a : Int)) := rfl
      rw [c1, c2, c3, c4]; omega
    have hM : 9 * (4 * (a : Int) * (d : Int) - 3 * (a : Int) * (a : Int)) =
        36 * ((d : Int) * (a : Int)) - 27 * ((a : Int) * (a : Int)) := by
      rw [Int.mul_sub]
      have c1 : 9 * (4 * (a : Int) * (d : Int)) = 36 * ((d : Int) * (a : Int)) := by
        calc 9 * (4 * (a : Int) * (d : Int)) = (9 * 4) * ((d : Int) * (a : Int)) := by ac_rfl
          _ = 36 * ((d : Int) * (a : Int)) := rfl
      have c2 : 9 * (3 * (a : Int) * (a : Int)) = 27 * ((a : Int) * (a : Int)) := by
        calc 9 * (3 * (a : Int) * (a : Int)) = (9 * 3) * ((a : Int) * (a : Int)) := by ac_rfl
          _ = 27 * ((a : Int) * (a : Int)) := rfl
      rw [c1, c2]
    have hR : 4 * ((d : Int) - 3 * (a : Int)) * ((d : Int) - 3 * (a : Int)) =
        4 * ((d : Int) * (d : Int)) - 24 * ((d : Int) * (a : Int)) + 36 * ((a : Int) * (a : Int)) := by
      rw [Int.mul_assoc, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have c1 : 4 * ((d : Int) * (d : Int)) = 4 * ((d : Int) * (d : Int)) := rfl
      have c2 : 4 * ((d : Int) * (3 * (a : Int))) = 12 * ((d : Int) * (a : Int)) := by
        calc 4 * ((d : Int) * (3 * (a : Int))) = (4 * 3) * ((d : Int) * (a : Int)) := by ac_rfl
          _ = 12 * ((d : Int) * (a : Int)) := rfl
      have c3 : 4 * (3 * (a : Int) * (d : Int)) = 12 * ((d : Int) * (a : Int)) := by
        calc 4 * (3 * (a : Int) * (d : Int)) = (4 * 3) * ((d : Int) * (a : Int)) := by ac_rfl
          _ = 12 * ((d : Int) * (a : Int)) := rfl
      have c4 : 4 * (3 * (a : Int) * (3 * (a : Int))) = 36 * ((a : Int) * (a : Int)) := by
        calc 4 * (3 * (a : Int) * (3 * (a : Int))) = (4 * 3 * 3) * ((a : Int) * (a : Int)) := by ac_rfl
          _ = 36 * ((a : Int) * (a : Int)) := rfl
      rw [c2, c3, c4]; omega
    rw [hL, hM, hR]; omega
  have h4nonneg : 0 ≤ 4 * ((d : Int) - 3 * (a : Int)) * ((d : Int) - 3 * (a : Int)) := by
    have hs := int_sq_nonneg ((d : Int) - 3 * (a : Int))
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by omega) hs
  have h3a_le : 3 * a * a ≤ 4 * a * d := by
    have h1 : 3 * a * a ≤ 3 * a * d := Nat.mul_le_mul_left (3 * a) hle
    have h2 : 3 * a * d ≤ 4 * a * d := Nat.mul_le_mul_right d (by omega)
    exact Nat.le_trans h1 h2
  have h9le : 9 * (4 * a * d - 3 * a * a) ≤ (2 * d + 3 * a) * (2 * d + 3 * a) := by
    have hcast : ((4 * a * d - 3 * a * a : Nat) : Int) =
        4 * (a : Int) * (d : Int) - 3 * (a : Int) * (a : Int) := by
      rw [Int.ofNat_sub h3a_le]
      simp only [Int.natCast_mul]
      rfl
    have hI : ((9 * (4 * a * d - 3 * a * a) : Nat) : Int) ≤
        (((2 * d + 3 * a) * (2 * d + 3 * a) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_add, hcast]
      change 9 * (4 * (a : Int) * (d : Int) - 3 * (a : Int) * (a : Int)) ≤
             (2 * (d : Int) + 3 * (a : Int)) * (2 * (d : Int) + 3 * (a : Int))
      omega
    exact Int.ofNat_le.mp hI
  -- Step 2: Deduce `3 * y_num * d ≤ (2*d + 3*a) * y_den` from squaring both sides
  have h3yd_sq : (3 * y_num * d) * (3 * y_num * d) ≤
      ((2 * d + 3 * a) * y_den) * ((2 * d + 3 * a) * y_den) := by
    have hL : (3 * y_num * d) * (3 * y_num * d) = 9 * (y_num * y_num * (d * d)) := by
      calc (3 * y_num * d) * (3 * y_num * d) = (3 * 3) * (y_num * y_num * (d * d)) := by ac_rfl
        _ = 9 * (y_num * y_num * (d * d)) := rfl
    have hR : ((2 * d + 3 * a) * y_den) * ((2 * d + 3 * a) * y_den) =
        y_den * y_den * ((2 * d + 3 * a) * (2 * d + 3 * a)) := by ac_rfl
    rw [hL, hR]
    calc 9 * (y_num * y_num * (d * d))
        ≤ 9 * (y_den * y_den * (4 * a * d - 3 * a * a)) := Nat.mul_le_mul_left 9 hy
      _ = y_den * y_den * (9 * (4 * a * d - 3 * a * a)) := by ac_rfl
      _ ≤ y_den * y_den * ((2 * d + 3 * a) * (2 * d + 3 * a)) :=
            Nat.mul_le_mul_left _ h9le
  have h3yd : 3 * y_num * d ≤ (2 * d + 3 * a) * y_den :=
    Nat.le_of_not_lt fun hlt => by
      have hsqlt := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
  -- Step 3: Expand `3 * (a * y_den + y_num * d)^2 = 3a^2 y_den^2 + 6 a y_den (y_num d) + 3 (y_num d)^2`
  --         and substitute `3(y_num d)^2 ≤ 3 y_den^2 (4ad - 3a^2)` and `6a y_den (y_num d) ≤ 2a y_den^2 (2d + 3a)`!
  have h6ay : 6 * a * y_den * (y_num * d) ≤ 2 * a * (2 * d + 3 * a) * (y_den * y_den) := by
    have h1 : 6 * a * y_den * (y_num * d) = 2 * a * y_den * (3 * y_num * d) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h2 : 2 * a * y_den * ((2 * d + 3 * a) * y_den) =
        2 * a * (2 * d + 3 * a) * (y_den * y_den) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, ← h2]
    exact Nat.mul_le_mul_left _ h3yd
  have h3y2 : 3 * (y_num * d) * (y_num * d) ≤ 3 * (4 * a * d - 3 * a * a) * (y_den * y_den) := by
    have h1 : 3 * (y_num * d) * (y_num * d) = 3 * (y_num * y_num * (d * d)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h2 : 3 * (4 * a * d - 3 * a * a) * (y_den * y_den) =
        3 * (y_den * y_den * (4 * a * d - 3 * a * a)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [h1, h2]
    exact Nat.mul_le_mul_left 3 hy
  have hexp : 3 * (a * y_den + y_num * d) * (a * y_den + y_num * d) =
      3 * (a * a) * (y_den * y_den) + 6 * a * y_den * (y_num * d) +
      3 * (y_num * d) * (y_num * d) := by
    simp only [Nat.add_mul, Nat.mul_add]
    have c1 : 3 * (a * y_den) * (a * y_den) = 3 * (a * a) * (y_den * y_den) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have c2 : 3 * (a * y_den) * (y_num * d) = 3 * a * y_den * (y_num * d) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have c3 : 3 * (y_num * d) * (a * y_den) = 3 * a * y_den * (y_num * d) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have c4 : 3 * a * y_den * (y_num * d) + 3 * a * y_den * (y_num * d) =
        6 * a * y_den * (y_num * d) := by
      have : (6 : Nat) * a * y_den * (y_num * d) =
          (3 + 3) * (a * y_den * (y_num * d)) := by
        simp only [Nat.mul_assoc]
      rw [this, Nat.add_mul]; simp only [Nat.mul_assoc]
    rw [c1, c2, c3, Nat.add_assoc (3 * (a * a) * (y_den * y_den)),
        ← Nat.add_assoc (3 * a * y_den * (y_num * d)), c4, ← Nat.add_assoc]
  rw [hexp]
  have hsum : 3 * (a * a) * (y_den * y_den) +
      2 * a * (2 * d + 3 * a) * (y_den * y_den) +
      3 * (4 * a * d - 3 * a * a) * (y_den * y_den) =
      16 * a * d * (y_den * y_den) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1
    have hsub : 3 * (4 * a * d - 3 * a * a) = 12 * (a * d) - 9 * (a * a) := by
      rw [Nat.mul_sub]
      congr 1
      · calc 3 * (4 * a * d) = (3 * 4) * (a * d) := by ac_rfl
          _ = 12 * (a * d) := rfl
      · calc 3 * (3 * a * a) = (3 * 3) * (a * a) := by ac_rfl
          _ = 9 * (a * a) := rfl
    have hmid : 2 * a * (2 * d + 3 * a) = 4 * (a * d) + 6 * (a * a) := by
      rw [Nat.mul_add]
      congr 1
      · calc 2 * a * (2 * d) = (2 * 2) * (a * d) := by ac_rfl
          _ = 4 * (a * d) := rfl
      · calc 2 * a * (3 * a) = (2 * 3) * (a * a) := by ac_rfl
          _ = 6 * (a * a) := rfl
    have h16 : 16 * a * d = 16 * (a * d) := Nat.mul_assoc 16 a d
    rw [hsub, hmid, h16]
    have h9le12 : 9 * (a * a) ≤ 12 * (a * d) := by
      have h1 : 9 * (a * a) = 3 * (3 * a * a) := by
        calc 9 * (a * a) = (3 * 3) * (a * a) := rfl
          _ = 3 * (3 * a * a) := by ac_rfl
      have h2 : 12 * (a * d) = 3 * (4 * a * d) := by
        calc 12 * (a * d) = (3 * 4) * (a * d) := rfl
          _ = 3 * (4 * a * d) := by ac_rfl
      rw [h1, h2]; exact Nat.mul_le_mul_left 3 h3a_le
    omega
  calc 3 * (a * a) * (y_den * y_den) + 6 * a * y_den * (y_num * d) +
        3 * (y_num * d) * (y_num * d)
      ≤ 3 * (a * a) * (y_den * y_den) + 2 * a * (2 * d + 3 * a) * (y_den * y_den) +
        3 * (4 * a * d - 3 * a * a) * (y_den * y_den) :=
        Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) h6ay) h3y2
    _ = 16 * a * d * (y_den * y_den) := hsum

/-- Exact tightness witness for `Φ_sharp(1/3) = 2/3 = (2/√3)√(1/3)`! -/
theorem phi_sharp_sharp_at_one_third :
    let a := 1; let d := 3; let y_num := 1; let y_den := 1
    y_num * y_num * (d * d) = y_den * y_den * (4 * a * d - 3 * a * a) ∧
    3 * (a * y_den + y_num * d) * (a * y_den + y_num * d) = 16 * a * d * (y_den * y_den) := by
  decide

/-- **Theorem (Rational Geometric-Rate Inspection Exact Step Identity, `000006` `lem:q-inspect`):**
    For EVERY rational inspection rate `θ = p / q ∈ [0, 1]` (with `0 ≤ p ≤ q`, `0 < q`,
    including every dyadic rate `θ = 2^{-k}`) and any `x, y : Int`, the cleared-denominator
    form of `(4 - θ) * (((2 - θ) * x + θ * y)^2 - 4 * x^2) ≤ 4 * θ * y^2` holds:
    `(4*q - p) * (((2*q - p) * x + p * y)^2 - 4 * q^2 * x^2) ≤ 4 * p * q^2 * y^2`,
    with strictly positive leading multiplier `0 < 4 * q - p`, proved via the exact square identity
    `4*p*q^2*y^2 - (4*q - p)*(((2*q - p)*x + p*y)^2 - 4*q^2*x^2) = p * ((2*q - p)*y - (4*q - p)*x)^2 ≥ 0`. -/
theorem geometric_inspection_step_bound (p q x y : Int) (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) :
    (0 < 4 * q - p) ∧
    (4 * q - p) * (((2 * q - p) * x + p * y) * ((2 * q - p) * x + p * y) - 4 * (q * q) * (x * x)) ≤
      4 * p * (q * q) * (y * y) := by
  refine ⟨by omega, ?_⟩
  have hsq : 0 ≤ p * (((2 * q - p) * y - (4 * q - p) * x) * ((2 * q - p) * y - (4 * q - p) * x)) :=
    Int.mul_nonneg hp (int_sq_nonneg _)
  have hid : 4 * p * (q * q) * (y * y) -
      (4 * q - p) * (((2 * q - p) * x + p * y) * ((2 * q - p) * x + p * y) - 4 * (q * q) * (x * x)) =
      p * (((2 * q - p) * y - (4 * q - p) * x) * ((2 * q - p) * y - (4 * q - p) * x)) := by
    have e1 : ((2 * q - p) * x + p * y) * ((2 * q - p) * x + p * y) - 4 * (q * q) * (x * x) =
        p * (p - 4 * q) * (x * x) + 2 * p * (2 * q - p) * (x * y) + p * p * (y * y) := by
      have hsq1 : (2 * q - p) * (2 * q - p) - 4 * (q * q) = p * (p - 4 * q) := by
        simp only [Int.sub_mul, Int.mul_sub]
        have c1 : 2 * q * (2 * q) = 4 * (q * q) := by
          calc 2 * q * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
            _ = 4 * (q * q) := rfl
        have c2 : 2 * q * p = 2 * (p * q) := by ac_rfl
        have c3 : p * (2 * q) = 2 * (p * q) := by ac_rfl
        have c4 : p * (4 * q) = 4 * (p * q) := by ac_rfl
        rw [c1, c2, c3, c4]; omega
      simp only [Int.add_mul, Int.mul_add]
      have c1 : (2 * q - p) * x * ((2 * q - p) * x) = ((2 * q - p) * (2 * q - p)) * (x * x) := by ac_rfl
      have c2 : (2 * q - p) * x * (p * y) = p * (2 * q - p) * (x * y) := by ac_rfl
      have c3 : p * y * ((2 * q - p) * x) = p * (2 * q - p) * (x * y) := by ac_rfl
      have c4 : p * y * (p * y) = (p * p) * (y * y) := by ac_rfl
      rw [c1, c2, c3, c4]
      have c5 : (2 * q - p) * (2 * q - p) * (x * x) - 4 * (q * q) * (x * x) =
          p * (p - 4 * q) * (x * x) := by
        rw [← Int.sub_mul, hsq1]
      have c6 : p * (2 * q - p) * (x * y) + p * (2 * q - p) * (x * y) =
          2 * p * (2 * q - p) * (x * y) := by
        have : (2 : Int) * p * (2 * q - p) = p * (2 * q - p) + p * (2 * q - p) := by
          have : (2 : Int) * p = p + p := by omega
          rw [this, Int.add_mul]
        rw [this, Int.add_mul]
      omega
    have e2 : ((2 * q - p) * y - (4 * q - p) * x) * ((2 * q - p) * y - (4 * q - p) * x) =
        (2 * q - p) * (2 * q - p) * (y * y) - 2 * (4 * q - p) * (2 * q - p) * (x * y) +
        (4 * q - p) * (4 * q - p) * (x * x) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : (2 * q - p) * y * ((2 * q - p) * y) = (2 * q - p) * (2 * q - p) * (y * y) := by ac_rfl
      have c2 : (2 * q - p) * y * ((4 * q - p) * x) = (4 * q - p) * (2 * q - p) * (x * y) := by ac_rfl
      have c3 : (4 * q - p) * x * ((2 * q - p) * y) = (4 * q - p) * (2 * q - p) * (x * y) := by ac_rfl
      have c4 : (4 * q - p) * x * ((4 * q - p) * x) = (4 * q - p) * (4 * q - p) * (x * x) := by ac_rfl
      have c5 : (4 * q - p) * (2 * q - p) * (x * y) + (4 * q - p) * (2 * q - p) * (x * y) =
          2 * (4 * q - p) * (2 * q - p) * (x * y) := by
        have : (2 : Int) * (4 * q - p) = (4 * q - p) + (4 * q - p) := by omega
        rw [this, Int.add_mul, Int.add_mul]
      rw [c1, c2, c3, c4]
      omega
    rw [e1, e2]
    have hcoeff_y : 4 * p * (q * q) - (4 * q - p) * (p * p) = p * ((2 * q - p) * (2 * q - p)) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have h1 : p * (2 * q * (2 * q)) = 4 * p * (q * q) := by
        calc p * (2 * q * (2 * q)) = (2 * 2) * p * (q * q) := by ac_rfl
          _ = 4 * p * (q * q) := rfl
      have h2 : p * (2 * q * p) = 2 * (p * p * q) := by ac_rfl
      have h3 : p * (p * (2 * q)) = 2 * (p * p * q) := by ac_rfl
      have h4 : 4 * q * (p * p) = 4 * (p * p * q) := by ac_rfl
      have h5 : p * (p * p) = p * p * p := (Int.mul_assoc p p p).symm
      rw [h1, h2, h3, h4, h5]; omega
    have hcoeff_x : -((4 * q - p) * (p * (p - 4 * q))) = p * ((4 * q - p) * (4 * q - p)) := by
      have hneg : p - 4 * q = -(4 * q - p) := by omega
      rw [hneg, Int.mul_neg, Int.mul_neg, Int.neg_neg]
      ac_rfl
    have hcoeff_xy : (4 * q - p) * (2 * p * (2 * q - p)) = p * (2 * (4 * q - p) * (2 * q - p)) := by ac_rfl
    have hL1 : (4 * q - p) * (p * (p - 4 * q) * (x * x) + 2 * p * (2 * q - p) * (x * y) + p * p * (y * y)) =
        (4 * q - p) * (p * (p - 4 * q) * (x * x)) + (4 * q - p) * (2 * p * (2 * q - p) * (x * y)) +
        (4 * q - p) * (p * p * (y * y)) := by
      rw [Int.mul_add, Int.mul_add]
    have hR1 : p * ((2 * q - p) * (2 * q - p) * (y * y) - 2 * (4 * q - p) * (2 * q - p) * (x * y) +
        (4 * q - p) * (4 * q - p) * (x * x)) =
        p * ((2 * q - p) * (2 * q - p) * (y * y)) - p * (2 * (4 * q - p) * (2 * q - p) * (x * y)) +
        p * ((4 * q - p) * (4 * q - p) * (x * x)) := by
      rw [Int.mul_add, Int.mul_sub]
    rw [hL1, hR1]
    have hA : (4 * q - p) * (p * (p - 4 * q) * (x * x)) = ((4 * q - p) * (p * (p - 4 * q))) * (x * x) := by ac_rfl
    have hB : (4 * q - p) * (2 * p * (2 * q - p) * (x * y)) = ((4 * q - p) * (2 * p * (2 * q - p))) * (x * y) := by ac_rfl
    have hC : (4 * q - p) * (p * p * (y * y)) = ((4 * q - p) * (p * p)) * (y * y) := by ac_rfl
    have hD : p * ((2 * q - p) * (2 * q - p) * (y * y)) = (p * ((2 * q - p) * (2 * q - p))) * (y * y) := by ac_rfl
    have hE : p * (2 * (4 * q - p) * (2 * q - p) * (x * y)) = (p * (2 * (4 * q - p) * (2 * q - p))) * (x * y) := by ac_rfl
    have hF : p * ((4 * q - p) * (4 * q - p) * (x * x)) = (p * ((4 * q - p) * (4 * q - p))) * (x * x) := by ac_rfl
    rw [hA, hB, hC, hD, hE, hF, hcoeff_xy]
    have hy_term : 4 * p * (q * q) * (y * y) - (4 * q - p) * (p * p) * (y * y) =
        p * ((2 * q - p) * (2 * q - p)) * (y * y) := by
      rw [← Int.sub_mul, hcoeff_y]
    have hx_term : -((4 * q - p) * (p * (p - 4 * q)) * (x * x)) =
        p * ((4 * q - p) * (4 * q - p)) * (x * x) := by
      rw [← Int.neg_mul, hcoeff_x]
    omega
  omega

/-- Helper: general exact `NNRat` distributivity `(a + b) + (c + d) ≤ (a + c) + (b + d)`. -/
private theorem nnrat_add_rearr (u v w z : NNRat) : (u + v) + (w + z) ≤ (u + w) + (v + z) := by
  show ((u.num * v.den + v.num * u.den) * (w.den * z.den) +
        (w.num * z.den + z.num * w.den) * (u.den * v.den)) *
       ((u.den * w.den) * (v.den * z.den)) ≤
       ((u.num * w.den + w.num * u.den) * (v.den * z.den) +
        (v.num * z.den + z.num * v.den) * (u.den * w.den)) *
       ((u.den * v.den) * (w.den * z.den))
  apply Nat.le_of_eq
  simp only [Nat.add_mul]
  have t1 : u.num * v.den * (w.den * z.den) * (u.den * w.den * (v.den * z.den)) =
      u.num * w.den * (v.den * z.den) * (u.den * v.den * (w.den * z.den)) := by ac_rfl
  have t2 : v.num * u.den * (w.den * z.den) * (u.den * w.den * (v.den * z.den)) =
      v.num * z.den * (u.den * w.den) * (u.den * v.den * (w.den * z.den)) := by ac_rfl
  have t3 : w.num * z.den * (u.den * v.den) * (u.den * w.den * (v.den * z.den)) =
      w.num * u.den * (v.den * z.den) * (u.den * v.den * (w.den * z.den)) := by ac_rfl
  have t4 : z.num * w.den * (u.den * v.den) * (u.den * w.den * (v.den * z.den)) =
      z.num * v.den * (u.den * w.den) * (u.den * v.den * (w.den * z.den)) := by ac_rfl
  rw [t1, t2, t3, t4]; omega

/-- Helper: exact `NNRat` left distributivity `c * (x + y) ≤ c * x + c * y`. -/
private theorem nnrat_mul_add_left_le (c x y : NNRat) : c * (x + y) ≤ c * x + c * y := by
  show (c.num * (x.num * y.den + y.num * x.den)) * ((c.den * x.den) * (c.den * y.den)) ≤
       (c.num * x.num * (c.den * y.den) + c.num * y.num * (c.den * x.den)) *
       (c.den * (x.den * y.den))
  apply Nat.le_of_eq
  simp only [Nat.mul_add, Nat.add_mul]
  congr 1 <;> ac_rfl

/-- Helper: exact `NNRat` addition associativity `a + (b + c) ≤ (a + b) + c`. -/
private theorem nnrat_add_assoc_le (a b c : NNRat) : a + (b + c) ≤ (a + b) + c := by
  show (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
       ((a.den * b.den) * c.den) ≤
       ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
       (a.den * (b.den * c.den))
  apply Nat.le_of_eq
  simp only [Nat.add_mul]
  rw [Nat.add_assoc]; congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

/-- **Theorem (Parameterized Selection-Signature Master Sandwich for Arbitrary Symmetry Ratio `r_sym`):**
    For ANY decoy symmetry ratio `r_sym : NNRat` (where `Pr[F_j ∩ X_j] ≤ r_sym · Pr[F_j ∩ X*_j]`,
    so `Rl_2 ≤ (1 + r_sym) · Rl_3`), chaining Test 1–Test 3 with `Id_1 ≤ 1.1 · Id_2 + 11 · β` gives:
    `Rl_1 ≤ (1 + 11/10 + (11/10) * (1 + r_sym)) * α + (11 + (11/10) * (1 + r_sym)) * β`. -/
theorem selection_qrom_master_algebraic_param (r_sym α β : NNRat) :
    α + NNRat.ofNat 11 * β +
      NNRat.mkDiv 11 10 * (α + ((1 : NNRat) + r_sym) * (α + β)) ≤
    ((1 : NNRat) + (NNRat.mkDiv 11 10 + NNRat.mkDiv 11 10 * ((1 : NNRat) + r_sym))) * α +
    (NNRat.ofNat 11 + NNRat.mkDiv 11 10 * ((1 : NNRat) + r_sym)) * β := by
  let s := (1 : NNRat) + r_sym
  let c11 := NNRat.mkDiv 11 10
  have hdist1 : s * (α + β) ≤ s * α + s * β := nnrat_mul_add_left_le s α β
  have hinner : c11 * (α + s * (α + β)) ≤ c11 * α + (c11 * (s * α) + c11 * (s * β)) := by
    have h1 := NNRat.mul_le_mul (NNRat.le_refl c11) (NNRat.add_le_add (NNRat.le_refl α) hdist1)
    have h2 := nnrat_mul_add_left_le c11 α (s * α + s * β)
    have h3 := NNRat.add_le_add (NNRat.le_refl (c11 * α)) (nnrat_mul_add_left_le c11 (s * α) (s * β))
    exact NNRat.le_trans h1 (NNRat.le_trans h2 h3)
  have hassoc_α : c11 * (s * α) ≤ (c11 * s) * α := NNRat.mul_assoc_ge c11 s α
  have hassoc_β : c11 * (s * β) ≤ (c11 * s) * β := NNRat.mul_assoc_ge c11 s β
  have hreassoc_in : c11 * α + ((c11 * s) * α + (c11 * s) * β) ≤
      (c11 + c11 * s) * α + (c11 * s) * β :=
    NNRat.le_trans (nnrat_add_assoc_le (c11 * α) ((c11 * s) * α) ((c11 * s) * β))
      (NNRat.add_le_add (NNRat.mul_add_right_le c11 (c11 * s) α) (NNRat.le_refl _))
  have hpart2 : c11 * (α + s * (α + β)) ≤ (c11 + c11 * s) * α + (c11 * s) * β :=
    NNRat.le_trans hinner (NNRat.le_trans
      (NNRat.add_le_add (NNRat.le_refl _) (NNRat.add_le_add hassoc_α hassoc_β)) hreassoc_in)
  have h1α : α ≤ (1 : NNRat) * α := by
    show α.num * (1 * α.den) ≤ (1 * α.num) * α.den; simp
  have hcomb := NNRat.add_le_add (NNRat.add_le_add h1α (NNRat.le_refl (NNRat.ofNat 11 * β))) hpart2
  have hswap := nnrat_add_rearr ((1 : NNRat) * α) (NNRat.ofNat 11 * β) ((c11 + c11 * s) * α) ((c11 * s) * β)
  exact NNRat.le_trans hcomb (NNRat.le_trans hswap
    (NNRat.add_le_add (NNRat.mul_add_right_le _ _ α) (NNRat.mul_add_right_le _ _ β)))

/-- **Theorem (Concrete Instantiations of the Parameterized Decoy Sandwich):**
    Instantiates `selection_qrom_master_algebraic_param` at ALL exact Form-(T) symmetry ratios:
    (1) Form-(T) `N = 256` (MQOM 3.0, Mirath fast, RYDE fast — forbidden fraction `1 - (255/256)^2`,
        exact `r_sym = 256^2 / 255^2 = 65536 / 65025 ≈ 1.0079`): `Rl_1 ≤ 4.31 α + 14 β` and `2 Rl_1 ≤ 9 α + 28 β`;
    (2) Form-(T) `N = 32` (RYDE faster — forbidden fraction `1 - (31/32)^2`,
        exact `r_sym = 32^2 / 31^2 = 1024 / 961 ≈ 1.0656`): `Rl_1 ≤ 4.38 α + 14 β` and STILL `2 Rl_1 ≤ 9 α + 28 β`
        (and `2.12 * 8.76 + 1.4 < 20`, so `20 (K + 3)^2` holds uniformly across all `N ≥ 32`!). -/
theorem selection_qrom_master_algebraic (α β : NNRat) :
    -- (1) Form-(T) N = 256 (MQOM / Mirath / RYDE fast): exact r_sym = 65536 / 65025
    (α + NNRat.ofNat 11 * β +
      NNRat.mkDiv 11 10 * (α + ((1 : NNRat) + NNRat.mkDiv 65536 65025) * (α + β)) ≤
      NNRat.mkDiv 431 100 * α + NNRat.ofNat 14 * β) ∧
    -- (2) Form-(T) N = 32 (RYDE faster): exact r_sym = 1024 / 961
    (α + NNRat.ofNat 11 * β +
      NNRat.mkDiv 11 10 * (α + ((1 : NNRat) + NNRat.mkDiv 1024 961) * (α + β)) ≤
      NNRat.mkDiv 438 100 * α + NNRat.ofNat 14 * β) ∧
    -- (3) Both yield `h = 2 * Rl_1 ≤ 9 * α + 28 * β` and `20 * (K + 3)^2` inspection constant!
    (NNRat.ofNat 2 * (NNRat.mkDiv 438 100 * α + NNRat.ofNat 14 * β) ≤
      NNRat.ofNat 9 * α + NNRat.ofNat 28 * β) ∧
    (NNRat.mkDiv 212 100 * (NNRat.ofNat 2 * NNRat.mkDiv 438 100) + NNRat.mkDiv 14 10 ≤
      NNRat.ofNat 20) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · have h := selection_qrom_master_algebraic_param (NNRat.mkDiv 65536 65025) α β
    have hα : (1 : NNRat) + (NNRat.mkDiv 11 10 + NNRat.mkDiv 11 10 * ((1 : NNRat) + NNRat.mkDiv 65536 65025)) ≤
        NNRat.mkDiv 431 100 := by decide
    have hβ : NNRat.ofNat 11 + NNRat.mkDiv 11 10 * ((1 : NNRat) + NNRat.mkDiv 65536 65025) ≤
        NNRat.ofNat 14 := by decide
    exact NNRat.le_trans h (NNRat.add_le_add (NNRat.mul_le_mul hα (NNRat.le_refl α))
      (NNRat.mul_le_mul hβ (NNRat.le_refl β)))
  · have h := selection_qrom_master_algebraic_param (NNRat.mkDiv 1024 961) α β
    have hα : (1 : NNRat) + (NNRat.mkDiv 11 10 + NNRat.mkDiv 11 10 * ((1 : NNRat) + NNRat.mkDiv 1024 961)) ≤
        NNRat.mkDiv 438 100 := by decide
    have hβ : NNRat.ofNat 11 + NNRat.mkDiv 11 10 * ((1 : NNRat) + NNRat.mkDiv 1024 961) ≤
        NNRat.ofNat 14 := by decide
    exact NNRat.le_trans h (NNRat.add_le_add (NNRat.mul_le_mul hα (NNRat.le_refl α))
      (NNRat.mul_le_mul hβ (NNRat.le_refl β)))
  · have hdist := nnrat_mul_add_left_le (NNRat.ofNat 2) (NNRat.mkDiv 438 100 * α) (NNRat.ofNat 14 * β)
    have ha := NNRat.mul_assoc_ge (NNRat.ofNat 2) (NNRat.mkDiv 438 100) α
    have hb := NNRat.mul_assoc_ge (NNRat.ofNat 2) (NNRat.ofNat 14) β
    have h1 : NNRat.ofNat 2 * NNRat.mkDiv 438 100 ≤ NNRat.ofNat 9 := by decide
    have h2 : NNRat.ofNat 2 * NNRat.ofNat 14 ≤ NNRat.ofNat 28 := by decide
    exact NNRat.le_trans hdist (NNRat.add_le_add
      (NNRat.le_trans ha (NNRat.mul_le_mul h1 (NNRat.le_refl α)))
      (NNRat.le_trans hb (NNRat.mul_le_mul h2 (NNRat.le_refl β))))

/-- **Theorem (Explicit Role of `Φ_sharp` in the Decoy Reprogramming Comparison):**
    Clarifies the exact role of `phi_sharp_le_two_div_sqrt3` relative to the `20 (K + 3)^2`
    baseline:
    - Baseline `000006` uses squared-amplitude O2H `Id_1 ≤ (√Id_2 + √β)^2 ≤ 1.1 Id_2 + 11 β`
      (which keeps `β` linear at the cost of a `1.1×` multiplier on `Id_2`, giving `4.31 α`
      at `N = 256`, `4.38 α` at `N = 32`, and `20 (K + 3)^2`).
    - Replacing that single-step ideal-world reprogramming hop with the sharp additive adaptive-comb
      bound `|Id_1 - Id_2| ≤ Φ_sharp(α_dec) ≤ (2/√3)√α_dec` removes the `1.1×` inflation on `Id_2`,
      tightening the `α = ε_zk^Q` coefficient from `1 + 1.1(2 + r_sym)` down to **`3 + r_sym`**:
      `≤ 4.01 α` (`N = 256`) and `≤ 4.07 α` (`N = 32`), tightening the inspection leading constant
      from `20 (K + 3)^2` down to **`18 (K + 3)^2`** while trading `11 β` for `(2/√3)√α_dec`
      (certified via `phi_sharp_le_two_div_sqrt3`). -/
theorem selection_qrom_sharp_reprog_comparison (α β phi_dec : NNRat)
    (a d y_num y_den : Nat) (hle : a ≤ d)
    (hy : y_num * y_num * (d * d) ≤ y_den * y_den * (4 * a * d - 3 * a * a)) :
    -- (1) Sharp additive bound `Φ_sharp(a/d)^2 ≤ (4/3)(a/d)` from `phi_sharp_le_two_div_sqrt3`
    (3 * (a * y_den + y_num * d) * (a * y_den + y_num * d) ≤ 16 * a * d * (y_den * y_den)) ∧
    -- (2) Eliminating the 1.1x multiplier at N = 256 (`r_sym = 65536/65025`): `Rl_1 ≤ 4.01 α + 2.01 β + Φ`
    (α + (α + ((1 : NNRat) + NNRat.mkDiv 65536 65025) * (α + β)) + phi_dec ≤
      NNRat.mkDiv 401 100 * α + NNRat.mkDiv 201 100 * β + phi_dec) ∧
    -- (3) Tightened inspection leading constant: `2.12 * (2 * 4.07) + 0.7 < 18` (vs 20 baseline) even at N = 32!
    ((1 : NNRat) + ((1 : NNRat) + ((1 : NNRat) + NNRat.mkDiv 1024 961)) ≤ NNRat.mkDiv 407 100) ∧
    (NNRat.mkDiv 212 100 * (NNRat.ofNat 2 * NNRat.mkDiv 407 100) + NNRat.mkDiv 7 10 ≤ NNRat.ofNat 18) := by
  refine ⟨phi_sharp_le_two_div_sqrt3 a d y_num y_den hle hy, ?_, by decide, by decide⟩
  apply NNRat.add_le_add _ (NNRat.le_refl phi_dec)
  let s := (1 : NNRat) + NNRat.mkDiv 65536 65025
  have hdist := nnrat_mul_add_left_le s α β
  have h1 : α ≤ (1 : NNRat) * α := by show α.num * (1 * α.den) ≤ (1 * α.num) * α.den; simp
  have h2 : α + (α + s * (α + β)) ≤ ((1 : NNRat) * α + (1 : NNRat) * α) + (s * α + s * β) :=
    NNRat.le_trans (NNRat.add_le_add h1 (NNRat.add_le_add h1 hdist))
      (nnrat_add_assoc_le ((1 : NNRat) * α) ((1 : NNRat) * α) (s * α + s * β))
  have h3 : ((1 : NNRat) * α + (1 : NNRat) * α) + (s * α + s * β) ≤
      (((1 : NNRat) + (1 : NNRat)) + s) * α + s * β :=
    NNRat.le_trans (NNRat.add_le_add (NNRat.mul_add_right_le (1 : NNRat) (1 : NNRat) α) (NNRat.le_refl _))
      (NNRat.le_trans (nnrat_add_assoc_le (((1 : NNRat) + (1 : NNRat)) * α) (s * α) (s * β))
        (NNRat.add_le_add (NNRat.mul_add_right_le _ s α) (NNRat.le_refl _)))
  have hαc : ((1 : NNRat) + (1 : NNRat)) + s ≤ NNRat.mkDiv 401 100 := by decide
  have hβc : s ≤ NNRat.mkDiv 201 100 := by decide
  exact NNRat.le_trans h2 (NNRat.le_trans h3
    (NNRat.add_le_add (NNRat.mul_le_mul hαc (NNRat.le_refl α))
      (NNRat.mul_le_mul hβc (NNRat.le_refl β))))

/-! ## 4. Concrete Rational QROM Presignature-Reduction (`ε_pre`) Certificates (`λ = 128`) -/

/-- Exact rational evaluation of the `000008` QROM presignature-to-key-only reduction ceiling `ε_pre`
    (keeping `2 * Adv^{euf-nma-Q}` symbolic, exactly as in `000008` Theorem 2):
    `20 * (K + 3)^2 * (c_q * (2^e)^2 / 2^128 + c_add * 2^K / 2^add_exp)
     + 20 * (K + 3)^2 * (d_mult * 16 * (2^e + 2^K)^2 / 2^k_dec)`.
    Note:
    - Uses `(q + q_p)^2 = (2^e + 2^K)^2` consistently in the decoy/hash O2H term!
    - For SDitH 3.0 (`d = 0`): `d_mult = 1`, `k_dec = 240`.
    - For MQOM 3.0 (`d = 2`, 3-oracle `(g_1, g_2, H)` hybrid where `ι` does not name a session
      in the clear in `H(ι, μ)`): `d_mult = 2^K + 3` (`q_p` multi-session factor on `H` + `g_1, g_2`
      + decoy), `k_dec = 256`! -/
def selectionQromBound (K e c_q c_add add_exp d_mult k_dec : Nat) : NNRat :=
  let pref := NNRat.ofNat (20 * (K + 3) * (K + 3))
  pref * (NNRat.mkDiv (c_q * (2 ^ e) ^ 2) (2 ^ 128) (Nat.two_pow_pos 128) +
          NNRat.mkDiv (c_add * 2 ^ K) (2 ^ add_exp) (Nat.two_pow_pos add_exp)) +
  pref * NNRat.mkDiv (d_mult * 16 * (2 ^ e + 2 ^ K) ^ 2) (2 ^ k_dec) (Nat.two_pow_pos k_dec)

/-- Helper bounding `d_mult * 16 * (2^e + 2^K)^2 / 2^k_dec ≤ 16 / 2^(k_dec - d_exp - 2*m - 2)`
    using `m = max e K` (`2^e + 2^K ≤ 2^(m + 1)`) and `d_mult ≤ 2^d_exp` (never reduces `2^256`!). -/
theorem decoy_q_plus_qp_term_le (K e d_mult d_exp m k_dec : Nat)
    (he : e ≤ m) (hK : K ≤ m) (hd : d_mult ≤ 2 ^ d_exp)
    (hfit : d_exp + 2 * m + 2 ≤ k_dec) :
    NNRat.mkDiv (d_mult * 16 * (2 ^ e + 2 ^ K) ^ 2) (2 ^ k_dec) (Nat.two_pow_pos k_dec) ≤
    NNRat.mkDiv 16 (2 ^ (k_dec - (d_exp + 2 * m + 2))) (Nat.two_pow_pos _) := by
  show (d_mult * 16 * (2 ^ e + 2 ^ K) ^ 2) * 2 ^ (k_dec - (d_exp + 2 * m + 2)) ≤ 16 * 2 ^ k_dec
  have hsum : 2 ^ e + 2 ^ K ≤ 2 ^ (m + 1) := by
    have h1 : 2 ^ e ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) he
    have h2 : 2 ^ K ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hK
    rw [Nat.pow_succ]; omega
  have hsq : (2 ^ e + 2 ^ K) ^ 2 ≤ 2 ^ (2 * m + 2) := by
    have h1 : (2 ^ e + 2 ^ K) ^ 2 ≤ (2 ^ (m + 1)) ^ 2 := by
      simp only [Nat.pow_two]; exact Nat.mul_le_mul hsum hsum
    have h2 : (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 2) := by
      rw [← Nat.pow_mul]; congr 1; omega
    rwa [h2] at h1
  have hmul : d_mult * (2 ^ e + 2 ^ K) ^ 2 ≤ 2 ^ (d_exp + 2 * m + 2) := by
    have h1 := Nat.mul_le_mul hd hsq
    have h2 : 2 ^ d_exp * 2 ^ (2 * m + 2) = 2 ^ (d_exp + (2 * m + 2)) := (Nat.pow_add 2 d_exp (2 * m + 2)).symm
    have h3 : d_exp + (2 * m + 2) = d_exp + 2 * m + 2 := by omega
    rw [h3] at h2
    rwa [h2] at h1
  have hL : (d_mult * 16 * (2 ^ e + 2 ^ K) ^ 2) * 2 ^ (k_dec - (d_exp + 2 * m + 2)) =
      16 * ((d_mult * (2 ^ e + 2 ^ K) ^ 2) * 2 ^ (k_dec - (d_exp + 2 * m + 2))) := by ac_rfl
  rw [hL]
  apply Nat.mul_le_mul_left 16
  calc (d_mult * (2 ^ e + 2 ^ K) ^ 2) * 2 ^ (k_dec - (d_exp + 2 * m + 2))
      ≤ 2 ^ (d_exp + 2 * m + 2) * 2 ^ (k_dec - (d_exp + 2 * m + 2)) :=
        Nat.mul_le_mul_right _ hmul
    _ = 2 ^ k_dec := by rw [← Nat.pow_add, Nat.add_sub_cancel' hfit]

/-- Helper to certify `selectionQromBound K e c_q c_add add_exp d_mult k_dec < num / den` via tiny
    power-of-two exponent reduction (milliseconds in Lean kernel, zero `native_decide`!). -/
theorem selectionQromBound_lt (K e c_q c_add add_exp d_mult d_exp m k_dec num den : Nat)
    (hden : 0 < den)
    (h1 : 2 * e ≤ 128) (h2 : K ≤ add_exp)
    (he : e ≤ m) (hK : K ≤ m) (hd : d_mult ≤ 2 ^ d_exp)
    (hfit : d_exp + 2 * m + 2 ≤ k_dec)
    (hAC : 128 - 2 * e ≤ k_dec - (d_exp + 2 * m + 2))
    (hcheck :
      20 * (K + 3) * (K + 3) *
        (c_q * 2 ^ ((k_dec - (d_exp + 2 * m + 2)) - (128 - 2 * e)) * 2 ^ (add_exp - K) +
         c_add * 2 ^ (k_dec - (d_exp + 2 * m + 2)) +
         16 * 2 ^ (add_exp - K)) * den <
      num * 2 ^ (k_dec - (d_exp + 2 * m + 2)) * 2 ^ (add_exp - K)) :
    selectionQromBound K e c_q c_add add_exp d_mult k_dec < NNRat.mkDiv num den hden := by
  have hterm1 : NNRat.mkDiv (c_q * (2 ^ e) ^ 2) (2 ^ 128) (Nat.two_pow_pos 128) ≤
      NNRat.mkDiv c_q (2 ^ (128 - 2 * e)) (Nat.two_pow_pos _) := by
    show (c_q * (2 ^ e) ^ 2) * 2 ^ (128 - 2 * e) ≤ c_q * 2 ^ 128
    have h2e : (2 ^ e) ^ 2 = 2 ^ (2 * e) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h2e, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' h1]
    exact Nat.le_refl _
  have hterm2 : NNRat.mkDiv (c_add * 2 ^ K) (2 ^ add_exp) (Nat.two_pow_pos add_exp) ≤
      NNRat.mkDiv c_add (2 ^ (add_exp - K)) (Nat.two_pow_pos _) := by
    show (c_add * 2 ^ K) * 2 ^ (add_exp - K) ≤ c_add * 2 ^ add_exp
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' h2]
    exact Nat.le_refl _
  have hterm3 := decoy_q_plus_qp_term_le K e d_mult d_exp m k_dec he hK hd hfit
  let pref := NNRat.ofNat (20 * (K + 3) * (K + 3))
  let A := 128 - 2 * e
  let B := add_exp - K
  let C := k_dec - (d_exp + 2 * m + 2)
  have hle_red : selectionQromBound K e c_q c_add add_exp d_mult k_dec ≤
      pref * (NNRat.mkDiv c_q (2 ^ A) (Nat.two_pow_pos _) +
              NNRat.mkDiv c_add (2 ^ B) (Nat.two_pow_pos _)) +
      pref * NNRat.mkDiv 16 (2 ^ C) (Nat.two_pow_pos _) :=
    NNRat.add_le_add
      (NNRat.mul_le_mul (NNRat.le_refl _) (NNRat.add_le_add hterm1 hterm2))
      (NNRat.mul_le_mul (NNRat.le_refl _) hterm3)
  apply NNRat.lt_of_le_of_lt hle_red
  let P := 20 * (K + 3) * (K + 3)
  have hpowC : 2 ^ C = 2 ^ (C - A) * 2 ^ A := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hAC]
  show ((P * (c_q * 2 ^ B + c_add * 2 ^ A)) * (1 * 2 ^ C) +
        (P * 16) * (1 * (2 ^ A * 2 ^ B))) * den <
       num * (1 * (2 ^ A * 2 ^ B) * (1 * 2 ^ C))
  simp only [Nat.one_mul]
  have hLHS :
      (P * (c_q * 2 ^ B + c_add * 2 ^ A) * 2 ^ C + P * 16 * (2 ^ A * 2 ^ B)) * den =
      (P * (c_q * 2 ^ (C - A) * 2 ^ B + c_add * 2 ^ C + 16 * 2 ^ B) * den) * 2 ^ A := by
    have t1 : P * (c_q * 2 ^ B) * 2 ^ C = (P * (c_q * 2 ^ (C - A) * 2 ^ B)) * 2 ^ A := by
      rw [hpowC]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have t2 : P * (c_add * 2 ^ A) * 2 ^ C = (P * (c_add * 2 ^ C)) * 2 ^ A := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have t3 : P * 16 * (2 ^ A * 2 ^ B) = (P * (16 * 2 ^ B)) * 2 ^ A := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    simp only [Nat.mul_add, Nat.add_mul]
    rw [t1, t2, t3]
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    congr 1
    simp only [Nat.add_mul]
    congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  have hRHS : num * (2 ^ A * 2 ^ B * 2 ^ C) = (num * 2 ^ C * 2 ^ B) * 2 ^ A := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hLHS, hRHS]
  exact Nat.mul_lt_mul_of_pos_right hcheck (Nat.two_pow_pos A)

/-- **Concrete Certificate (SDitH 3.0 Fast QROM `ε_pre`, `λ = 128`, `d = 0`, `κ_dec = 240`):**
    Presignature-to-key-only reduction ceiling `ε_pre` (with `2 * Adv^{euf-nma-Q}` symbolic,
    apples-to-apples with FAEST' `ε_pre`, which is `2^54 / 2^53 / 2^52` under `c_q = 33` and
    `2^53 / 2^53 / 2^52` under `c_q = 64`), using `(q + q_p)^2` in the decoy term:
    strictly `< 1/2` at `q = 2^54` (`q_p = 2^20`), `q = 2^53` (`q_p = 2^32`), `q = 2^52` (`q_p = 2^64`). -/
theorem sdith3_qrom_safe_cert :
    (selectionQromBound 20 54 33 1 109 1 240 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 32 53 33 1 109 1 240 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 64 52 33 1 109 1 240 < NNRat.mkDiv 1 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact selectionQromBound_lt 20 54 33 1 109 1 0 54 240 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 32 53 33 1 109 1 0 53 240 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 64 52 33 1 109 1 0 64 240 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by decide)

/-- Helper: `2^K + 3 ≤ 2^(K + 1)` for all `K ≥ 2`. -/
private theorem two_pow_add_three_le (K : Nat) (hK : 2 ≤ K) : 2 ^ K + 3 ≤ 2 ^ (K + 1) := by
  have h4 : 2 ^ 2 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  rw [Nat.pow_succ]; omega

/-- **Concrete Certificate (MQOM 3.0 One-Tree QROM `ε_pre`, `λ = 128`, `d = 2`, `κ_dec = 256`):**
    Includes the FULL 3-oracle `(g_1, g_2, H)` multi-session factor `(q_p + 3) * 16 * (q + q_p)^2 / 2^256`:
    strictly `< 1/2` at `q = 2^53` (`q_p = 2^20`), `q = 2^53` (`q_p = 2^32`), `q = 2^52` (`q_p = 2^64`). -/
theorem mqom3_onetree_qrom_safe_cert :
    (selectionQromBound 20 53 64 1 110 (2 ^ 20 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 32 53 64 1 110 (2 ^ 32 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 64 52 64 1 110 (2 ^ 64 + 3) 256 < NNRat.mkDiv 1 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact selectionQromBound_lt 20 53 64 1 110 (2 ^ 20 + 3) 21 53 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 20 (by omega))
      (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 32 53 64 1 110 (2 ^ 32 + 3) 33 53 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 32 (by omega))
      (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 64 52 64 1 110 (2 ^ 64 + 3) 65 64 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 64 (by omega))
      (by omega) (by omega) (by decide)

/-- **Concrete Certificate (MQOM 3.0 Correlated-Trees Naive AHU O2H Collapse):**
    Under naive AHU O2H (`2 q √(64 q^2 / 2^128) = 16 q^2 / 2^64`), the bound
    `20 * (K + 3)^2 * (16 q^2 / 2^64)` ALREADY exceeds `1` at `q = 2^24` (`q_p = 2^20`)
    and at `q = 2^22` (`q_p = 2^64`)! -/
theorem mqom3_corrtrees_naive_ahu_collapse :
    (NNRat.ofNat 1 <
      NNRat.ofNat (20 * (20 + 3) * (20 + 3)) *
        NNRat.mkDiv (16 * (2 ^ 24) ^ 2) (2 ^ 64) (Nat.two_pow_pos 64)) ∧
    (NNRat.ofNat 1 <
      NNRat.ofNat (20 * (64 + 3) * (64 + 3)) *
        NNRat.mkDiv (16 * (2 ^ 22) ^ 2) (2 ^ 64) (Nat.two_pow_pos 64)) := by
  constructor
  · show 1 * (1 * 2 ^ 64) < (20 * 23 * 23 * (16 * (2 ^ 24) ^ 2)) * 1
    rw [Nat.one_mul, Nat.one_mul, Nat.mul_one]
    have h24 : (2 ^ 24) ^ 2 = 2 ^ 48 := by rw [← Nat.pow_mul]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← Nat.pow_add]
    rw [h24, h64]
    have hL : 20 * 23 * 23 * (16 * 2 ^ 48) = (20 * 23 * 23 * 16) * 2 ^ 48 := by
      simp only [Nat.mul_assoc]
    rw [hL]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 48)
  · show 1 * (1 * 2 ^ 64) < (20 * 67 * 67 * (16 * (2 ^ 22) ^ 2)) * 1
    rw [Nat.one_mul, Nat.one_mul, Nat.mul_one]
    have h22 : (2 ^ 22) ^ 2 = 2 ^ 44 := by rw [← Nat.pow_mul]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 20 * 2 ^ 44 := by rw [← Nat.pow_add]
    rw [h22, h64]
    have hL : 20 * 67 * 67 * (16 * 2 ^ 44) = (20 * 67 * 67 * 16) * 2 ^ 44 := by
      simp only [Nat.mul_assoc]
    rw [hL]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 44)

/-- **Concrete Certificate (MQOM 3.0 Correlated-Trees Regime 1 — `000103` Clock O2H Detection):**
    - Uses `000103` Theorem `l:walk` (`walk.tex:19`, constant `30.7 < 31`, **Decision-QPGOW**, QRAM).
    - Exact query cost with `ν = 4` salt-prefix collisions (`000008/tex/app-simulators.tex:178-179`):
      `2ν = 8` QPGOW calls per cipher query ⇒ `8^2 = 64×` quadratic scaling (`64 * 64 = 4096`)
      PLUS stream inverse clashes inside `S` (`32`), both multiplied by the walk loss `31`:
      `c_q = 31 * (4096 + 32) = 127,968`, `c_add = 31`, plus full MQOM `d = 2` term `(q_p + 3) * 16(q + q_p)^2 / 2^256`.
    - Strictly `< 1/2` at **`2^48` (`q_p = 2^20`), `2^47` (`q_p = 2^32`), `2^46` (`q_p = 2^64`)**
      (`~+25.5` bits over naive AHU `2^23.3 / 2^22.7 / 2^21.8`)! -/
theorem mqom3_corrtrees_clock_o2h_detection_cert :
    (selectionQromBound 20 48 127968 31 109 (2 ^ 20 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 32 47 127968 31 109 (2 ^ 32 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 64 46 127968 31 109 (2 ^ 64 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (2 ^ 48 = 2 ^ 24 * 2 ^ 24) ∧
    (2 ^ 46 = 2 ^ 22 * 2 ^ 24) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · exact selectionQromBound_lt 20 48 127968 31 109 (2 ^ 20 + 3) 21 48 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 20 (by omega))
      (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 32 47 127968 31 109 (2 ^ 32 + 3) 33 47 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 32 (by omega))
      (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 64 46 127968 31 109 (2 ^ 64 + 3) 65 64 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 64 (by omega))
      (by omega) (by omega) (by decide)

/-- **Concrete Certificate (MQOM 3.0 Correlated-Trees Regime 2 — `000103` Clock O2H Search `thm:find`):**
    - Matches `000008`'s original **Search-QPGOW** game verbatim via `000103` Theorem `thm:find`
      (`walk.tex:42`, loss `L(e) = 12 * e + 50`, QRAM) with exact `2ν = 8` (`64×` in `Q^2`) + stream
      inverse clashes: `c_q(e) = (12*e + 50) * 4128`, `c_add(e) = 12*e + 50`, plus full MQOM `d = 2` term.
    - Strictly `< 1/2` at **`2^46` (`q_p = 2^20`), `2^45` (`q_p = 2^32`), `2^44` (`q_p = 2^64`)**
      (`~+23.4` bits over naive AHU)! -/
theorem mqom3_corrtrees_clock_o2h_search_cert :
    (selectionQromBound 20 46 ((12 * 46 + 50) * 4128) (12 * 46 + 50) 109 (2 ^ 20 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 32 45 ((12 * 45 + 50) * 4128) (12 * 45 + 50) 109 (2 ^ 32 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (selectionQromBound 64 44 ((12 * 44 + 50) * 4128) (12 * 44 + 50) 109 (2 ^ 64 + 3) 256 < NNRat.mkDiv 1 2) ∧
    (2 ^ 46 = 2 ^ 24 * 2 ^ 22) ∧
    (2 ^ 44 = 2 ^ 22 * 2 ^ 22) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · exact selectionQromBound_lt 20 46 ((12 * 46 + 50) * 4128) (12 * 46 + 50) 109 (2 ^ 20 + 3) 21 46 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 20 (by omega))
      (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 32 45 ((12 * 45 + 50) * 4128) (12 * 45 + 50) 109 (2 ^ 32 + 3) 33 45 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 32 (by omega))
      (by omega) (by omega) (by decide)
  · exact selectionQromBound_lt 64 44 ((12 * 44 + 50) * 4128) (12 * 44 + 50) 109 (2 ^ 64 + 3) 65 64 256 1 2 (by decide)
      (by omega) (by omega) (by omega) (by omega) (two_pow_add_three_le 64 (by omega))
      (by omega) (by omega) (by decide)

/-- Full zero-QRAM `000103` `AmplifiedSegment` bound with rational cube upper bound
    `q^{2/3} ≤ (cnum / cden) * 2^cpow`, INCLUDING `25 * q_p * 2^-109` AND the full MQOM `d = 2`
    3-oracle `(g_1, g_2, H)` decoy term `(2^K + 3) * 16 * (2^e + 2^K)^2 / 2^256`! -/
def ampSegQromBound (K e c_q cnum cden cpow : Nat) (hcden : 0 < cden) : NNRat :=
  let pref := NNRat.ofNat (20 * (K + 3) * (K + 3))
  pref * (NNRat.mkDiv (25 * cnum * 2 ^ cpow * c_q * (2 ^ e) ^ 2) (cden * 2 ^ 128)
            (Nat.mul_pos hcden (Nat.two_pow_pos 128)) +
          NNRat.mkDiv (25 * 2 ^ K) (2 ^ 109) (Nat.two_pow_pos 109)) +
  pref * NNRat.mkDiv ((2 ^ K + 3) * 16 * (2 ^ e + 2 ^ K) ^ 2) (2 ^ 256) (Nat.two_pow_pos 256)

/-- Helper certifying `ampSegQromBound K e c_q cnum cden cpow < 1/2` by exponent cancellation. -/
theorem ampSegQromBound_lt_half (K e c_q cnum cden cpow m : Nat) (hcden : 0 < cden)
    (hK2 : 2 ≤ K) (he : e ≤ m) (hK : K ≤ m)
    (h1 : 2 * e + cpow ≤ 128) (h2 : K ≤ 109) (hfit : (K + 1) + 2 * m + 2 ≤ 256)
    (hAC : 128 - (2 * e + cpow) ≤ 256 - ((K + 1) + 2 * m + 2))
    (hcheck :
      20 * (K + 3) * (K + 3) *
        (25 * cnum * c_q * 2 ^ ((256 - ((K + 1) + 2 * m + 2)) - (128 - (2 * e + cpow))) * 2 ^ (109 - K) +
         25 * cden * 2 ^ (256 - ((K + 1) + 2 * m + 2)) +
         16 * cden * 2 ^ (109 - K)) * 2 <
      cden * 2 ^ (256 - ((K + 1) + 2 * m + 2)) * 2 ^ (109 - K)) :
    ampSegQromBound K e c_q cnum cden cpow hcden < NNRat.mkDiv 1 2 := by
  let A := 128 - (2 * e + cpow)
  let B := 109 - K
  let C := 256 - ((K + 1) + 2 * m + 2)
  have ht1 : NNRat.mkDiv (25 * cnum * 2 ^ cpow * c_q * (2 ^ e) ^ 2) (cden * 2 ^ 128)
        (Nat.mul_pos hcden (Nat.two_pow_pos 128)) ≤
      NNRat.mkDiv (25 * cnum * c_q) (cden * 2 ^ A)
        (Nat.mul_pos hcden (Nat.two_pow_pos A)) := by
    show (25 * cnum * 2 ^ cpow * c_q * (2 ^ e) ^ 2) * (cden * 2 ^ A) ≤
         (25 * cnum * c_q) * (cden * 2 ^ 128)
    have h2e : (2 ^ e) ^ 2 = 2 ^ (2 * e) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h2e]
    have h128 : 2 ^ cpow * 2 ^ (2 * e) * 2 ^ A = 2 ^ 128 := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have hL : (25 * cnum * 2 ^ cpow * c_q * 2 ^ (2 * e)) * (cden * 2 ^ A) =
        (25 * cnum * c_q) * (cden * (2 ^ cpow * 2 ^ (2 * e) * 2 ^ A)) := by ac_rfl
    rw [hL, h128]; exact Nat.le_refl _
  have ht2 : NNRat.mkDiv (25 * 2 ^ K) (2 ^ 109) (Nat.two_pow_pos 109) ≤
      NNRat.mkDiv 25 (2 ^ B) (Nat.two_pow_pos B) := by
    show (25 * 2 ^ K) * 2 ^ B ≤ 25 * 2 ^ 109
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' h2]
    exact Nat.le_refl _
  have ht3 := decoy_q_plus_qp_term_le K e (2 ^ K + 3) (K + 1) m 256 he hK
    (two_pow_add_three_le K hK2) hfit
  let pref := NNRat.ofNat (20 * (K + 3) * (K + 3))
  have hle_red : ampSegQromBound K e c_q cnum cden cpow hcden ≤
      pref * (NNRat.mkDiv (25 * cnum * c_q) (cden * 2 ^ A) (Nat.mul_pos hcden (Nat.two_pow_pos A)) +
              NNRat.mkDiv 25 (2 ^ B) (Nat.two_pow_pos B)) +
      pref * NNRat.mkDiv 16 (2 ^ C) (Nat.two_pow_pos C) :=
    NNRat.add_le_add
      (NNRat.mul_le_mul (NNRat.le_refl _) (NNRat.add_le_add ht1 ht2))
      (NNRat.mul_le_mul (NNRat.le_refl _) ht3)
  apply NNRat.lt_of_le_of_lt hle_red
  let P := 20 * (K + 3) * (K + 3)
  have hpowC : 2 ^ C = 2 ^ (C - A) * 2 ^ A := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hAC]
  show ((P * (25 * cnum * c_q * 2 ^ B + 25 * (cden * 2 ^ A))) * (1 * 2 ^ C) +
        (P * 16) * (1 * (cden * 2 ^ A * 2 ^ B))) * 2 <
       1 * (1 * (cden * 2 ^ A * 2 ^ B) * (1 * 2 ^ C))
  simp only [Nat.one_mul]
  have hLHS :
      (P * (25 * cnum * c_q * 2 ^ B + 25 * (cden * 2 ^ A)) * 2 ^ C +
       P * 16 * (cden * 2 ^ A * 2 ^ B)) * 2 =
      (P * (25 * cnum * c_q * 2 ^ (C - A) * 2 ^ B + 25 * cden * 2 ^ C + 16 * cden * 2 ^ B) * 2) *
      2 ^ A := by
    have t1 : P * (25 * cnum * c_q * 2 ^ B) * 2 ^ C =
        (P * (25 * cnum * c_q * 2 ^ (C - A) * 2 ^ B)) * 2 ^ A := by
      rw [hpowC]; ac_rfl
    have t2 : P * (25 * (cden * 2 ^ A)) * 2 ^ C = (P * (25 * cden * 2 ^ C)) * 2 ^ A := by ac_rfl
    have t3 : P * 16 * (cden * 2 ^ A * 2 ^ B) = (P * (16 * cden * 2 ^ B)) * 2 ^ A := by ac_rfl
    simp only [Nat.mul_add, Nat.add_mul]
    rw [t1, t2, t3]
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    congr 1
    simp only [Nat.add_mul]
    congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  have hRHS : cden * 2 ^ A * 2 ^ B * 2 ^ C = (cden * 2 ^ C * 2 ^ B) * 2 ^ A := by ac_rfl
  rw [hLHS, hRHS]
  exact Nat.mul_lt_mul_of_pos_right hcheck (Nat.two_pow_pos A)

/-- **Concrete Certificate (MQOM 3.0 Correlated-Trees Regime 3 — Zero-QRAM `000103` `AmplifiedSegment` Detection):**
    - Uses `000103` `cor:segments`(3) (`segments.tex:31`, **Decision-QPGOW**, **zero QRAM**, `3q` oracle
      queries × `2ν = 8` = **`24q` QPGOW calls**, `24^2 = 576×` in `Q^2` + `3^2 = 9×` stream clashes:
      `c_q = 64 * 576 + 32 * 9 = 37,152`), INCLUDING `25 * q_p * 2^-109` AND full MQOM `d = 2` decoy term!
    - Certifies exact rational cube bounds `(2^35)^2 * 100^3 < (126 * 2^23)^3` and `(2^34)^2 * 100^3 < (159 * 2^22)^3`.
    - Strictly `< 1/2` at **`2^35` (`q_p = 2^20`), `2^34` (`q_p = 2^32`), `2^34` (`q_p = 2^64`)**
      (`~+12.2–12.6` bits over naive AHU, ZERO QRAM)! -/
theorem mqom3_corrtrees_amplified_segment_detection_cert :
    ((2 ^ 35) ^ 2 * 100 ^ 3 < (126 * 2 ^ 23) ^ 3) ∧
    ((2 ^ 34) ^ 2 * 100 ^ 3 < (159 * 2 ^ 22) ^ 3) ∧
    (ampSegQromBound 20 35 37152 126 100 23 (by decide) < NNRat.mkDiv 1 2) ∧
    (ampSegQromBound 32 34 37152 159 100 22 (by decide) < NNRat.mkDiv 1 2) ∧
    (ampSegQromBound 64 34 37152 159 100 22 (by decide) < NNRat.mkDiv 1 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hL : (2 ^ 35) ^ 2 * 100 ^ 3 = (2 * 100 ^ 3) * 2 ^ 69 := by
      have h1 : (2 ^ 35) ^ 2 = 2 ^ 70 := by rw [← Nat.pow_mul]
      have h2 : (2 : Nat) ^ 70 = 2 * 2 ^ 69 := by rw [← Nat.pow_succ']
      rw [h1, h2]
    have hR : (126 * 2 ^ 23) ^ 3 = 126 ^ 3 * 2 ^ 69 := by
      rw [Nat.mul_pow]
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 69)
  · have hL : (2 ^ 34) ^ 2 * 100 ^ 3 = (4 * 100 ^ 3) * 2 ^ 66 := by
      have h1 : (2 ^ 34) ^ 2 = 2 ^ 68 := by rw [← Nat.pow_mul]
      have h2 : (2 : Nat) ^ 68 = 4 * 2 ^ 66 := by
        have : (4 : Nat) = 2 ^ 2 := rfl
        rw [this, ← Nat.pow_add]
      rw [h1, h2]
    have hR : (159 * 2 ^ 22) ^ 3 = 159 ^ 3 * 2 ^ 66 := by
      rw [Nat.mul_pow]
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 66)
  · exact ampSegQromBound_lt_half 20 35 37152 126 100 23 35 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact ampSegQromBound_lt_half 32 34 37152 159 100 22 34 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact ampSegQromBound_lt_half 64 34 37152 159 100 22 64 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

/-- **Concrete Certificate (MQOM 3.0 Correlated-Trees Regime 4 — Zero-QRAM `000103` `AmplifiedSegment` Extraction):**
    - Matches `000008`'s original **Search-QPGOW** game verbatim via `000103` `rem:extract`
      (`segments.tex:35`, **zero QRAM**, `6q` membership queries × `2ν = 8` = **`48q` QPGOW calls**,
      `48^2 = 2304×` in `Q^2` + `6^2 = 36×` stream clashes: `c_q = 64 * 2304 + 32 * 36 = 148,608`),
      INCLUDING `25 * q_p * 2^-109` AND full MQOM `d = 2` decoy term!
    - Certifies exact cube identities `(2^34)^2 * 100^3 < (159 * 2^22)^3` and exact `(2^33)^2 = (2^22)^3`.
    - Strictly `< 1/2` at **`2^34` (`q_p = 2^20`), `2^33` (`q_p = 2^32`), `2^33` (`q_p = 2^64`)**
      (`~+11.5–11.9` bits over naive AHU, ZERO QRAM, Search-QPGOW verbatim)! -/
theorem mqom3_corrtrees_amplified_segment_extraction_cert :
    ((2 ^ 34) ^ 2 * 100 ^ 3 < (159 * 2 ^ 22) ^ 3) ∧
    ((2 ^ 33) ^ 2 = (2 ^ 22) ^ 3) ∧
    (ampSegQromBound 20 34 148608 159 100 22 (by decide) < NNRat.mkDiv 1 2) ∧
    (ampSegQromBound 32 33 148608 1 1 22 (by decide) < NNRat.mkDiv 1 2) ∧
    (ampSegQromBound 64 33 148608 1 1 22 (by decide) < NNRat.mkDiv 1 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hL : (2 ^ 34) ^ 2 * 100 ^ 3 = (4 * 100 ^ 3) * 2 ^ 66 := by
      have h1 : (2 ^ 34) ^ 2 = 2 ^ 68 := by rw [← Nat.pow_mul]
      have h2 : (2 : Nat) ^ 68 = 4 * 2 ^ 66 := by
        have : (4 : Nat) = 2 ^ 2 := rfl
        rw [this, ← Nat.pow_add]
      rw [h1, h2]
    have hR : (159 * 2 ^ 22) ^ 3 = 159 ^ 3 * 2 ^ 66 := by
      rw [Nat.mul_pow]
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 66)
  · rw [← Nat.pow_mul]
  · exact ampSegQromBound_lt_half 20 34 148608 159 100 22 34 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact ampSegQromBound_lt_half 32 33 148608 1 1 22 33 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  · exact ampSegQromBound_lt_half 64 33 148608 1 1 22 64 (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)

/-- Helper proving `(30 * 2^q)^2 * (2^q + 4) / 2^c < 1 / 2^(2*T)` symbolically (never reduces `2^c`!),
    using the exact `30 * θ` distinguishing-advantage constant of `000094/tex/hashing.tex:44` (`cor:comp`). -/
theorem shake256_000094_sq_lt_invTwoPow (c q T : Nat)
    (hq : 3 ≤ q) (hc : 3 * q + 2 * T + 11 ≤ c) :
    NNRat.mkDiv ((30 * 2 ^ q) ^ 2 * (2 ^ q + 4)) (2 ^ c) (Nat.two_pow_pos c) <
      NNRat.invTwoPow (2 * T) := by
  show ((30 * 2 ^ q) ^ 2 * (2 ^ q + 4)) * 2 ^ (2 * T) < 1 * 2 ^ c
  rw [Nat.one_mul]
  have h1 : (30 * 2 ^ q) ^ 2 = 900 * 2 ^ (2 * q) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q 2]
  have h4lt : 4 < 2 ^ q := by
    have h8 : 4 < 2 ^ 3 := by decide
    exact Nat.lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by decide) hq)
  have h2 : 2 ^ q + 4 < 2 ^ (q + 1) := by
    rw [Nat.pow_succ]; omega
  have h3 : (900 * 2 ^ (2 * q) * (2 ^ q + 4)) * 2 ^ (2 * T) <
      (900 * 2 ^ (2 * q) * 2 ^ (q + 1)) * 2 ^ (2 * T) := by
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.two_pow_pos (2 * T))
    exact Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos (by decide) (Nat.two_pow_pos (2 * q)))
  rw [h1]
  apply Nat.lt_of_lt_of_le h3
  have hL : 900 * 2 ^ (2 * q) * 2 ^ (q + 1) * 2 ^ (2 * T) =
      900 * 2 ^ (3 * q + 1 + 2 * T) := by
    have hpow : 2 ^ (2 * q) * 2 ^ (q + 1) * 2 ^ (2 * T) = 2 ^ (3 * q + 1 + 2 * T) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc 900 * 2 ^ (2 * q) * 2 ^ (q + 1) * 2 ^ (2 * T)
        = 900 * (2 ^ (2 * q) * 2 ^ (q + 1) * 2 ^ (2 * T)) := by ac_rfl
      _ = 900 * 2 ^ (3 * q + 1 + 2 * T) := by rw [hpow]
  rw [hL]
  have h900 : 900 ≤ 2 ^ 10 := by decide
  calc 900 * 2 ^ (3 * q + 1 + 2 * T)
      ≤ 2 ^ 10 * 2 ^ (3 * q + 1 + 2 * T) := Nat.mul_le_mul_right _ h900
    _ = 2 ^ (10 + (3 * q + 1 + 2 * T)) := (Nat.pow_add 2 10 _).symm
    _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)

/-- Helper proving ideal-world QROM seed search `8 * (3 * 2^t)^2 / 2^s < 2^-B` symbolically. -/
theorem seed_search_lt_invTwoPow (s t B : Nat) (h : 2 * t + B + 7 ≤ s) :
    NNRat.mkDiv (8 * (3 * 2 ^ t) ^ 2) (2 ^ s) (Nat.two_pow_pos s) < NNRat.invTwoPow B := by
  show (8 * (3 * 2 ^ t) ^ 2) * 2 ^ B < 1 * 2 ^ s
  rw [Nat.one_mul]
  have h1 : 8 * (3 * 2 ^ t) ^ 2 = 72 * 2 ^ (2 * t) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm t 2]
    have h72 : 8 * 3 ^ 2 = 72 := rfl
    calc 8 * (3 ^ 2 * 2 ^ (2 * t)) = (8 * 3 ^ 2) * 2 ^ (2 * t) := (Nat.mul_assoc _ _ _).symm
      _ = 72 * 2 ^ (2 * t) := by rw [h72]
  rw [h1, Nat.mul_assoc, ← Nat.pow_add]
  have h72 : 72 < 2 ^ 7 := by decide
  calc 72 * 2 ^ (2 * t + B)
      < 2 ^ 7 * 2 ^ (2 * t + B) := Nat.mul_lt_mul_of_pos_right h72 (Nat.two_pow_pos _)
    _ = 2 ^ (7 + (2 * t + B)) := (Nat.pow_add 2 7 _).symm
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)

/-- Helper proving 128-bit Potluck seeds become vacuous (`8 * (3 * 2^61)^2 / 2^128 > 1`). -/
theorem seed_search_128_vacuous_at_2_61 :
    NNRat.ofNat 1 < NNRat.mkDiv (8 * (3 * 2 ^ 61) ^ 2) (2 ^ 128) (Nat.two_pow_pos 128) := by
  show 1 * 2 ^ 128 < (8 * (3 * 2 ^ 61) ^ 2) * 1
  rw [Nat.one_mul, Nat.mul_one]
  have hL : (2 : Nat) ^ 128 = 64 * 2 ^ 122 := by
    have : (64 : Nat) = 2 ^ 6 := rfl
    rw [this, ← Nat.pow_add]
  have hR : 8 * (3 * 2 ^ 61) ^ 2 = 72 * 2 ^ 122 := by
    have hpow : (2 ^ 61) ^ 2 = 2 ^ 122 := by rw [← Nat.pow_mul]
    rw [Nat.mul_pow, hpow]
  rw [hL, hR]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 122)

/-- **Concrete Certificate (`000094` SHAKE256/KMAC MPC Stream Upgrade — Both Regimes `c = 256` & `c = 512`):**
    Compares Potluck's AES-CTR MPC stream ceiling (`000006/potluck/tex/app-mpc.tex:189` &
    `app-mpc-shamir.tex:111`, `q_p = 2^32`, `runs = 2^32 + 1`) against `000094` (`hashing.tex:44,72`)
    with exact `30 * θ` distinguishing advantage AND ideal-world QROM seed search `8 * (3T)^2 / 2^{|seed|}`:
    (1) AES-CTR ceilings: 3-party at `2^44` (fails `2^45`), 15-seeded & 63-dealt at `2^38` (fail `2^39`).
    (2) **Seed-width requirement:** 128-bit Potluck seeds hit `8(3·2^55)^2 / 2^128 = 2^-11.83` and go
        **vacuous (`> 1`) at `T = 2^61`**! Widening MPC stream seeds to **256 bits** keeps ideal-world
        seed search `< 2^-139` at `T = 2^55` and `< 2^-95` at `T = 2^77`.
    (3) **Regime A — Joint Keccak-`f[1600]` with SHAKE128 (`c = 256`, `cor:multirate`):**
        `30 * θ < 2^-40` at `q = 2^55` (`2^-40.59`) and `< 2^-7` at `q_tot = 2^77` (`2^-7.59`) —
        already breaking the `2^44 / 2^38` AES-CTR wall cleanly once seeds are 256 bits!
    (4) **Regime B — Independent permutation / SHAKE256-only (`c = 512`):**
        `30 * θ < 2^-168` at `q = 2^55` (`2^-168.59`) and `< 2^-135` at `q_tot = 2^77` (`2^-135.59`)! -/
theorem mpc_stream_aes_ctr_vs_shake256_000094_cert :
    -- (1) AES-CTR ceilings: 3-party (2^44), 15-seeded (2^38), 63-dealt (2^38)
    (NNRat.mkDiv ((2 ^ 32 + 1) * (64 * (2 ^ 44) ^ 2 + 8 * 2 ^ 55)) (2 ^ 128)
      (Nat.two_pow_pos 128) < NNRat.mkDiv 1 2) ∧
    (NNRat.mkDiv 1 2 <
      NNRat.mkDiv ((2 ^ 32 + 1) * (64 * (2 ^ 45) ^ 2 + 8 * 2 ^ 55)) (2 ^ 128)
        (Nat.two_pow_pos 128)) ∧
    (NNRat.mkDiv (6870 * (2 ^ 32 + 1) * (64 * (2 ^ 38) ^ 2 + 8 * 6870 * (2 ^ 32 + 1) * 2 ^ 23))
      (2 ^ 128) (Nat.two_pow_pos 128) < NNRat.mkDiv 1 2) ∧
    (NNRat.mkDiv 1 2 <
      NNRat.mkDiv (6870 * (2 ^ 32 + 1) * (64 * (2 ^ 39) ^ 2 + 8 * 6870 * (2 ^ 32 + 1) * 2 ^ 23))
        (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (NNRat.mkDiv (7875 * (2 ^ 32 + 1) * (64 * (2 ^ 38) ^ 2 + 8 * 7875 * (2 ^ 32 + 1) * 2 ^ 23))
      (2 ^ 128) (Nat.two_pow_pos 128) < NNRat.mkDiv 1 2) ∧
    (NNRat.mkDiv 1 2 <
      NNRat.mkDiv (7875 * (2 ^ 32 + 1) * (64 * (2 ^ 39) ^ 2 + 8 * 7875 * (2 ^ 32 + 1) * 2 ^ 23))
        (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    -- (2) Ideal-world seed search: 128-bit seeds vacuous at 2^61; widened 256-bit seeds < 2^-139 (2^55) & < 2^-95 (2^77)
    (NNRat.ofNat 1 < NNRat.mkDiv (8 * (3 * 2 ^ 61) ^ 2) (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (NNRat.mkDiv (8 * (3 * 2 ^ 55) ^ 2) (2 ^ 256) (Nat.two_pow_pos 256) < NNRat.invTwoPow 139) ∧
    (NNRat.mkDiv (8 * (3 * 2 ^ 77) ^ 2) (2 ^ 256) (Nat.two_pow_pos 256) < NNRat.invTwoPow 95) ∧
    -- (3) Regime A: Joint Keccak-f[1600] with SHAKE128 (c = 256, 30*theta): < 2^-40 at 2^55, < 2^-7 at 2^77
    (NNRat.mkDiv ((30 * 2 ^ 55) ^ 2 * (2 ^ 55 + 4)) (2 ^ 256) (Nat.two_pow_pos 256) <
      NNRat.invTwoPow (2 * 40)) ∧
    (NNRat.mkDiv ((30 * 2 ^ 77) ^ 2 * (2 ^ 77 + 4)) (2 ^ 256) (Nat.two_pow_pos 256) <
      NNRat.invTwoPow (2 * 7)) ∧
    -- (4) Regime B: Independent permutation / SHAKE256-only (c = 512, 30*theta): < 2^-168 at 2^55, < 2^-135 at 2^77
    (NNRat.mkDiv ((30 * 2 ^ 55) ^ 2 * (2 ^ 55 + 4)) (2 ^ 512) (Nat.two_pow_pos 512) <
      NNRat.invTwoPow (2 * 168)) ∧
    (NNRat.mkDiv ((30 * 2 ^ 77) ^ 2 * (2 ^ 77 + 4)) (2 ^ 512) (Nat.two_pow_pos 512) <
      NNRat.invTwoPow (2 * 135)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((2 ^ 32 + 1) * (64 * (2 ^ 44) ^ 2 + 8 * 2 ^ 55)) * 2 < 1 * 2 ^ 128
    decide
  · show 1 * 2 ^ 128 < ((2 ^ 32 + 1) * (64 * (2 ^ 45) ^ 2 + 8 * 2 ^ 55)) * 2
    decide
  · show (6870 * (2 ^ 32 + 1) * (64 * (2 ^ 38) ^ 2 + 8 * 6870 * (2 ^ 32 + 1) * 2 ^ 23)) * 2 <
         1 * 2 ^ 128
    decide
  · show 1 * 2 ^ 128 <
         (6870 * (2 ^ 32 + 1) * (64 * (2 ^ 39) ^ 2 + 8 * 6870 * (2 ^ 32 + 1) * 2 ^ 23)) * 2
    decide
  · show (7875 * (2 ^ 32 + 1) * (64 * (2 ^ 38) ^ 2 + 8 * 7875 * (2 ^ 32 + 1) * 2 ^ 23)) * 2 <
         1 * 2 ^ 128
    decide
  · show 1 * 2 ^ 128 <
         (7875 * (2 ^ 32 + 1) * (64 * (2 ^ 39) ^ 2 + 8 * 7875 * (2 ^ 32 + 1) * 2 ^ 23)) * 2
    decide
  · exact seed_search_128_vacuous_at_2_61
  · exact seed_search_lt_invTwoPow 256 55 139 (by omega)
  · exact seed_search_lt_invTwoPow 256 77 95 (by omega)
  · exact shake256_000094_sq_lt_invTwoPow 256 55 40 (by omega) (by omega)
  · exact shake256_000094_sq_lt_invTwoPow 256 77 7 (by omega) (by omega)
  · exact shake256_000094_sq_lt_invTwoPow 512 55 168 (by omega) (by omega)
  · exact shake256_000094_sq_lt_invTwoPow 512 77 135 (by omega) (by omega)

/-! ## 5. Adaptive Backward-Teleportation Unitary Kernel on Deterministic FAEST (`ρ = 0^λ`) -/

/-- Exact 2-dimensional integer Hilbert-space vector `(a, b)` representing `(a |0⟩ + b |B_2⟩) / scale`. -/
structure Vec2Int where
  v0 : Int
  v1 : Int
deriving DecidableEq

/-- Exact 2×2 integer matrix acting on `Vec2Int`. -/
structure Mat2Int where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
deriving DecidableEq

def Mat2Int.mulVec (M : Mat2Int) (v : Vec2Int) : Vec2Int :=
  ⟨M.m00 * v.v0 + M.m01 * v.v1, M.m10 * v.v0 + M.m11 * v.v1⟩

def Mat2Int.mul (A B : Mat2Int) : Mat2Int :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

/-- Unnormalized integer Hadamard `H̃_2 = [[1, 1], [1, -1]] = √2 · H_2`. -/
def H2_scaled : Mat2Int := ⟨1, 1, 1, -1⟩

/-- Winning-state phase flip `Z_win = diag(1, -1) = I - 2 |1⟩⟨1|`. -/
def Z_win : Mat2Int := ⟨1, 0, 0, -1⟩

/-- Initial `t = 0` forward state `|0⟩ = (1, 0)` (zero amplitude on adaptive post-signing block `|B_2⟩`). -/
def ket0 : Vec2Int := ⟨1, 0⟩

/-- Adaptive post-signing block state `|B_2⟩ = |1⟩ = (0, 1)` (from `σ_2 = O_Sign(msg_2)` where `msg_2` is
    chosen adaptively after observing `σ_1 = O_Sign(msg_1)`). -/
def ketB2 : Vec2Int := ⟨0, 1⟩

/-- **Theorem (2×2 Unitary Inversion Kernel for Adaptive Backward-Teleportation on Deterministic FAEST):**
    Certifies in exact integer arithmetic (0 axioms!) the 2×2 unitary inversion kernel
    `H̃_2 · Z_win · H̃_2 |0⟩ = 2 |1⟩`:
    (1) `H̃_2 · H̃_2 = 2 · I_2` (unitarity of `H_2 = H̃_2 / √2`),
    (2) `Z_win · Z_win = I_2` (unitarity of `Z_win`),
    (3) On the forward pass at `t = 0` (before `msg_2` is adaptively chosen from `σ_1 = O_Sign(msg_1)`),
        the amplitude on `|B_2⟩` is `0` (`Pr_fwd[query B_2 at t = 0] = 0`),
    (4) After `U_2 = H_2`, the forward winning probability is `1^2 / 2 = 1/2`,
    (5) On the backward pass (`U_2† Z_win U_2 |0⟩ = (1/2) H̃_2 Z_win H̃_2 |0⟩`), the unnormalized
        state is `(0, 2) = 2 |B_2⟩`, giving `Pr_bwd[H_2^3(B_2) queried at t = 0] = 2^2 / 2^2 = 1`!
    Scope note (Anti-Verification Theatre): This Lean theorem proves the exact 2×2 unitary kernel;
    the full adaptive-message (`msg_2 = f(σ_1)`) 64-dim complex Hilbert-space statevector simulation
    is verified in `python/nist_r3_qrom_verify.py`. Together they show why composing a backward-running
    `000103` extractor for `G_0 → G_1` (`H_3`) with adaptive-message reprogramming of `H_2^3` in the
    subsequent hop `G_1 → G_2` breaks: pre-programming `H_2^3(B_2)` at `t = 0` is impossible because
    `msg_2` does not exist until after `σ_1 = O_Sign(msg_1)` (even though `G_5` simulates `O_Sign`
    reversibly via deferred measurement!). -/
theorem deterministic_faest_backward_teleportation_exact :
    (Mat2Int.mul H2_scaled H2_scaled = ⟨2, 0, 0, 2⟩) ∧
    (Mat2Int.mul Z_win Z_win = ⟨1, 0, 0, 1⟩) ∧
    (ket0.v1 = 0) ∧
    (let fwdEnd := Mat2Int.mulVec H2_scaled ket0
     fwdEnd = ⟨1, 1⟩ ∧ fwdEnd.v1 * fwdEnd.v1 = 1 ∧ fwdEnd.v0 * fwdEnd.v0 + fwdEnd.v1 * fwdEnd.v1 = 2) ∧
    (let bwdT0 := Mat2Int.mulVec H2_scaled (Mat2Int.mulVec Z_win (Mat2Int.mulVec H2_scaled ket0))
     bwdT0 = ⟨0, 2⟩ ∧ bwdT0.v0 = 0 ∧ bwdT0.v1 * bwdT0.v1 = 4 ∧
     bwdT0.v0 * bwdT0.v0 + bwdT0.v1 * bwdT0.v1 = 4) := by
  decide

/-- **Corollary (`000006` `thm:secret-rho` Clean Lift to `q_3 = 2^50`):**
    Replacing `ρ = 0^λ` with an independent stored `λ`-bit secret `s` (`000006/faest-v3-security/tex/qrom.tex:233-243`,
    Lean `QEufCmaSecret`) replaces the circular `G_0 → G_1` hop with averaged O2H `8 q_3^2 / 2^λ`,
    which at `λ = 128, q_3 = 2^50` contributes only `8 * (2^50)^2 / 2^128 = 2^-25 < 2^-24`! -/
theorem faest_secret_rho_lifts_to_2_50 :
    NNRat.mkDiv (8 * (2 ^ 50) ^ 2) (2 ^ 128) (Nat.two_pow_pos 128) < NNRat.invTwoPow 24 := by
  show (8 * (2 ^ 50) ^ 2) * 2 ^ 24 < 1 * 2 ^ 128
  rw [Nat.one_mul]
  have hL : (8 * (2 ^ 50) ^ 2) * 2 ^ 24 = 2 ^ 127 := by
    have h8 : (8 : Nat) = 2 ^ 3 := rfl
    have h100 : (2 ^ 50) ^ 2 = 2 ^ 100 := by rw [← Nat.pow_mul]
    rw [h8, h100, ← Nat.pow_add, ← Nat.pow_add]
  rw [hL]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end NistQrom

import Bridges.EitherKEMLevel1Linear

/-!
# General Multi-Measurement, Adaptive & Multi-Phase `EitherKEM-1` Zero-Floor Linear Quantum Security

This module lifts zero-floor linear-in-`γ` quantum security on `EitherKEM.level1` (`1.45 MB`,
`W_LWE = 2^241 / 2^259`, ZERO QRAM, ZERO `SegmentTestBudget`, ZERO additive floor) **strictly
beyond `IsOneCircuit`** via an exact, kernel-verified **SSA Deferred-Measurement Purification
Compiler** (`purify_isPurifiable`):

1. **Part 1 — Reversible Basis Gates & Controlled `arity ≤ 2` Gates (`basisGate`, `pauliXGate`,
   `cnotGate`, `opGate2`, `opGate3`, `fredkinGate`, `ctrlGateLe2`, `ctrl00Gate3`):**
   Unified reversible basis-permutation gate constructor + exact single-gate controlled lifts
   for all `g.arity ≤ 2`.
2. **Part 2 — Exact Two-Level Givens Decomposition & Controlled `arity = 3` Compilation
   (`exists_twoLevel_decomp`, `compileCtrlGate3`):**
   Proves that EVERY unitary matrix `U : Op (Fin n)` (`2 ≤ n`) decomposes into at most
   `n * (n - 1) / 2 + 1` two-level unitaries (`≤ 29` for `n = 8`), and compiles ANY 1-controlled
   3-qubit unitary gate `(c, g)` into at most `145` (`5 * 29`) `arity = 3` gates using a single
   reusable clean ancilla `anc` (`z anc = 0`).
3. **Part 3 — Universal SSA Deferred-Measurement Purification (`IsPurifiable`,
   `IsMultiMeasureOnePhase`, `purify_isPurifiable`, `purify_multiMeasureOnePhase`):**
   Compiles ANY `E : QuantumProgram I In Unit` whose instructions split as
   `prelude.map .classical ++ body` — where `prelude` may use UNRESTRICTED classical RAM
   (`.load`/`.store`) and classical oracles (`.ask .hash`, `.ask .decaps`), and `body` may use
   ARBITRARY intermediate `.measure n` (any widths, even non-injective), `.gates` (any arity `≤ 3`,
   any prelude or measured/computed controls), `.queries`, `.rename` (prelude or measured control),
   `.classical (.gate ...)` (arbitrary Boolean feedback / post-processing),
   `.classical (.ask I.hash ...)`, and `.restart` (multi-phase qubit resets) — into an exact
   `IsOneCircuit` program `E'` with `∀ O x, E'.accepts O x = E.accepts O x` and ZERO QRAM.
4. **Part 4 — End-to-End Zero-Floor `EitherKEM-1` General Security & Strict Separation Witnesses:**
   - `eitherKEM1_multiMeasure_linear_quantum_security`: zero-overhead (`≤ 2.38 * γ`, zero floor)
     for arbitrary intermediate measurements + prelude-controlled circuits.
   - `eitherKEM1_postProc_multiMeasure_linear_quantum_security`: arbitrary intermediate measurements
     + up to `2^26` post-measurement classical Boolean gates (`≤ 2.38 * γ`, zero floor).
   - `eitherKEM1_purifiable_linear_quantum_security`: universal zero-floor linear-in-`γ_p` theorem
     for ALL `IsPurifiable` attackers (`g_p ≤ D`).
   - `exists_multiMeasure_not_oneCircuit` & `exists_purifiable_not_multiMeasure`: formal strict
     inclusion `IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable`.
-/

noncomputable section
namespace Bridges.EitherKEMLevel1General
open Classical Function Sum Matrix Shared.Quantum ShannonKEM.KEM EitherKEM EitherKEM.Numbers
open Bridges.EitherKEMLevel1Linear
open ShannonKEM (Bit Bits)
set_option exponentiation.threshold 800

/-! ## Part 1: Reversible Basis Gates & Controlled `arity ≤ 2` Gates -/

section GatePrimitives
variable {Q : Type}

/-- Embed a `Gate Q` along a qubit injection `e : Q ↪ Q'`. -/
def Gate.mapQubits {Q' : Type} (e : Q ↪ Q') (g : Gate Q) : Gate Q' where
  arity := g.arity
  arity_le := g.arity_le
  qubits := g.qubits.trans e
  matrix := g.matrix
  unitary := g.unitary

/-- Build a `Gate Q` from any bijection `f : Bits (Fin k) ≃ Bits (Fin k)` (`k ≤ 3`). -/
def basisGate {k : ℕ} (hk : k ≤ 3) (q : Fin k ↪ Q) (f : Bits (Fin k) ≃ Bits (Fin k)) : Gate Q where
  arity := k
  arity_le := hk
  qubits := q
  matrix := Matrix.of fun y x => if y = f x then 1 else 0
  unitary := by
    rw [IsUnitary, IsIsometry]
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f x)]
    · by_cases h : x = y
      · subst h; simp
      · have hne : f x ≠ f y := fun h' => h (f.injective h')
        simp [h, hne]
    · intro z _ hne
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem basisGate_apply {k : ℕ} (hk : k ≤ 3) (q : Fin k ↪ Q) (f : Bits (Fin k) ≃ Bits (Fin k))
    (ψ : Ket (Bits Q)) (z : Bits Q) :
    (basisGate hk q f).apply ψ z = ψ (Function.extend q (f.symm (z ∘ q)) z) := by
  unfold Gate.apply basisGate
  simp only [of_apply]
  rw [Finset.sum_eq_single (f.symm (z ∘ q))]
  · simp
  · intro x _ hne
    have hne' : z ∘ q ≠ f x := fun h => hne (by rw [h, Equiv.symm_apply_apply])
    simp [hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: `Fin 1 ↪ Q` from a single qubit. -/
def emb1 (a : Q) : Fin 1 ↪ Q := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem emb1_apply (a : Q) (i : Fin 1) : emb1 a i = a := rfl

/-- Helper: `Fin 2 ↪ Q` from two distinct qubits. -/
def emb2 (a b : Q) (hab : a ≠ b) : Fin 2 ↪ Q :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem emb2_zero (a b : Q) (hab : a ≠ b) : emb2 a b hab 0 = a := rfl
@[simp] theorem emb2_one (a b : Q) (hab : a ≠ b) : emb2 a b hab 1 = b := by
  change (if (1 : Fin 2) = 0 then a else b) = b; simp

/-- Helper: `Fin 3 ↪ Q` from three pairwise distinct qubits. -/
def emb3 (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Q :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c, by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem emb3_zero (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 0 = a := rfl
@[simp] theorem emb3_one (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 1 = b := by
  change (if (1 : Fin 3) = 0 then a else if (1 : Fin 3) = 1 then b else c) = b; simp
@[simp] theorem emb3_two (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 2 = c := by
  change (if (2 : Fin 3) = 0 then a else if (2 : Fin 3) = 1 then b else c) = c; simp

private theorem extend_emb1_self {β : Type} (a : Q) (f : Fin 1 → β) (g : Q → β) :
    Function.extend (emb1 a) f g a = f 0 := by
  have h := (emb1 a).injective.extend_apply f g 0; simpa using h

private theorem extend_emb2_zero {β : Type} (a b : Q) (hab : a ≠ b) (f : Fin 2 → β) (g : Q → β) :
    Function.extend (emb2 a b hab) f g a = f 0 := by
  have h := (emb2 a b hab).injective.extend_apply f g 0; simpa using h

private theorem extend_emb2_one {β : Type} (a b : Q) (hab : a ≠ b) (f : Fin 2 → β) (g : Q → β) :
    Function.extend (emb2 a b hab) f g b = f 1 := by
  have h := (emb2 a b hab).injective.extend_apply f g 1; simpa using h

private theorem extend_emb3_zero {β : Type} (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin 3 → β) (g : Q → β) :
    Function.extend (emb3 a b c hab hac hbc) f g a = f 0 := by
  have h := (emb3 a b c hab hac hbc).injective.extend_apply f g 0; simpa using h

private theorem extend_emb3_one {β : Type} (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin 3 → β) (g : Q → β) :
    Function.extend (emb3 a b c hab hac hbc) f g b = f 1 := by
  have h := (emb3 a b c hab hac hbc).injective.extend_apply f g 1; simpa using h

private theorem extend_emb3_two {β : Type} (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin 3 → β) (g : Q → β) :
    Function.extend (emb3 a b c hab hac hbc) f g c = f 2 := by
  have h := (emb3 a b c hab hac hbc).injective.extend_apply f g 2; simpa using h

/-- Pauli-`X` gate on qubit `a`: `|x⟩ ↦ |x + 1⟩`. -/
def pauliXGate (a : Q) : Gate Q :=
  basisGate (by decide) (emb1 a)
    { toFun := fun x i => x i + 1
      invFun := fun x i => x i + 1
      left_inv := fun x => funext fun i => by dsimp only; rw [add_assoc, ZModModule.add_self, add_zero]
      right_inv := fun x => funext fun i => by dsimp only; rw [add_assoc, ZModModule.add_self, add_zero] }

theorem pauliXGate_apply [DecidableEq Q] (a : Q) (ψ : Ket (Bits Q)) (z : Bits Q) :
    (pauliXGate a).apply ψ z = ψ (Function.update z a (z a + 1)) := by
  rw [pauliXGate, basisGate_apply]
  congr 1; funext q
  by_cases hq : q = a
  · subst hq
    rw [extend_emb1_self]; simp
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hq hi.symm),
      Function.update_of_ne hq]

/-- CNOT gate `|c, t⟩ ↦ |c, t + c⟩`. -/
def cnotGate (c t : Q) (hne : c ≠ t) : Gate Q :=
  basisGate (by decide) (emb2 c t hne)
    { toFun := fun x i => if i = 0 then x 0 else x 1 + x 0
      invFun := fun x i => if i = 0 then x 0 else x 1 + x 0
      left_inv := fun x => funext fun i => by
        fin_cases i <;> simp [add_assoc, ZModModule.add_self]
      right_inv := fun x => funext fun i => by
        fin_cases i <;> simp [add_assoc, ZModModule.add_self] }

theorem cnotGate_apply [DecidableEq Q] (c t : Q) (hne : c ≠ t) (ψ : Ket (Bits Q)) (z : Bits Q) :
    (cnotGate c t hne).apply ψ z = ψ (Function.update z t (z t + z c)) := by
  rw [cnotGate, basisGate_apply]
  congr 1; funext q
  by_cases hqt : q = t
  · subst hqt; rw [extend_emb2_one]; simp
  · by_cases hqc : q = c
    · subst hqc; rw [extend_emb2_zero]; simp [hqt]
    · rw [Function.extend_apply' _ _ _ (by
          rintro ⟨i, hi⟩; fin_cases i <;> simp at hi <;> exact absurd hi.symm (by assumption)),
        Function.update_of_ne hqt]

/-- 2-qubit Boolean oracle gate `|a, t⟩ ↦ |a, t + op a a⟩`. -/
def opGate2 (op : Bit → Bit → Bit) (a t : Q) (hne : a ≠ t) : Gate Q :=
  basisGate (by decide) (emb2 a t hne)
    { toFun := fun x i => if i = 0 then x 0 else x 1 + op (x 0) (x 0)
      invFun := fun x i => if i = 0 then x 0 else x 1 + op (x 0) (x 0)
      left_inv := fun x => funext fun i => by
        fin_cases i <;> simp [add_assoc, ZModModule.add_self]
      right_inv := fun x => funext fun i => by
        fin_cases i <;> simp [add_assoc, ZModModule.add_self] }

theorem opGate2_apply [DecidableEq Q] (op : Bit → Bit → Bit) (a t : Q) (hne : a ≠ t)
    (ψ : Ket (Bits Q)) (z : Bits Q) :
    (opGate2 op a t hne).apply ψ z = ψ (Function.update z t (z t + op (z a) (z a))) := by
  rw [opGate2, basisGate_apply]
  congr 1; funext q
  by_cases hqt : q = t
  · subst hqt; rw [extend_emb2_one]; simp
  · by_cases hqa : q = a
    · subst hqa; rw [extend_emb2_zero]; simp [hqt]
    · rw [Function.extend_apply' _ _ _ (by
          rintro ⟨i, hi⟩; fin_cases i <;> simp at hi <;> exact absurd hi.symm (by assumption)),
        Function.update_of_ne hqt]

/-- 3-qubit Boolean oracle gate `|a, b, t⟩ ↦ |a, b, t + op a b⟩`. -/
def opGate3 (op : Bit → Bit → Bit) (a b t : Q) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Gate Q :=
  basisGate (by decide) (emb3 a b t hab hat hbt)
    { toFun := fun x i => if i = 0 then x 0 else if i = 1 then x 1 else x 2 + op (x 0) (x 1)
      invFun := fun x i => if i = 0 then x 0 else if i = 1 then x 1 else x 2 + op (x 0) (x 1)
      left_inv := fun x => funext fun i => by
        fin_cases i <;> simp [add_assoc, ZModModule.add_self]
      right_inv := fun x => funext fun i => by
        fin_cases i <;> simp [add_assoc, ZModModule.add_self] }

theorem opGate3_apply [DecidableEq Q] (op : Bit → Bit → Bit) (a b t : Q)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (ψ : Ket (Bits Q)) (z : Bits Q) :
    (opGate3 op a b t hab hat hbt).apply ψ z = ψ (Function.update z t (z t + op (z a) (z b))) := by
  rw [opGate3, basisGate_apply]
  congr 1; funext q
  by_cases hqt : q = t
  · subst hqt; rw [extend_emb3_two]; simp
  · by_cases hqa : q = a
    · subst hqa; rw [extend_emb3_zero]; simp [hqt]
    · by_cases hqb : q = b
      · subst hqb; rw [extend_emb3_one]; simp [hqt]
      · rw [Function.extend_apply' _ _ _ (by
            rintro ⟨i, hi⟩; fin_cases i <;> simp at hi <;> exact absurd hi.symm (by assumption)),
          Function.update_of_ne hqt]

/-- 3-qubit Fredkin (controlled-SWAP) gate: if `c = 1`, swap qubits `a` and `b`. -/
def fredkinGate (c a b : Q) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Gate Q :=
  basisGate (by decide) (emb3 c a b hca hcb hab)
    { toFun := fun x i =>
        if x 0 = 1 then (if i = 0 then x 0 else if i = 1 then x 2 else x 1) else x i
      invFun := fun x i =>
        if x 0 = 1 then (if i = 0 then x 0 else if i = 1 then x 2 else x 1) else x i
      left_inv := fun x => funext fun i => by
        by_cases hx : x 0 = 1 <;> fin_cases i <;> simp [hx]
      right_inv := fun x => funext fun i => by
        by_cases hx : x 0 = 1 <;> fin_cases i <;> simp [hx] }

theorem fredkinGate_apply [DecidableEq Q] (c a b : Q) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (ψ : Ket (Bits Q)) (z : Bits Q) :
    (fredkinGate c a b hca hcb hab).apply ψ z =
      if z c = 1 then ψ (z ∘ Equiv.swap a b) else ψ z := by
  rw [fredkinGate, basisGate_apply]
  by_cases hzc : z c = 1
  · rw [ite_eq_left hzc]
    congr 1; funext q
    by_cases hqc : q = c
    · subst hqc; rw [extend_emb3_zero]
      simp [hzc, Equiv.swap_apply_of_ne_of_ne hca hcb]
    · by_cases hqa : q = a
      · subst hqa; rw [extend_emb3_one]; simp [hzc]
      · by_cases hqb : q = b
        · subst hqb; rw [extend_emb3_two]; simp [hzc]
        · rw [Function.extend_apply' _ _ _ (by
              rintro ⟨i, hi⟩; fin_cases i <;> simp at hi <;> exact absurd hi.symm (by assumption))]
          simp [Equiv.swap_apply_of_ne_of_ne hqa hqb]
  · rw [ite_eq_right hzc]
    congr 1; funext q
    by_cases hmem : ∃ i, emb3 c a b hca hcb hab i = q
    · obtain ⟨i, rfl⟩ := hmem
      rw [(emb3 c a b hca hcb hab).injective.extend_apply]
      simp [hzc]
    · exact Function.extend_apply' _ _ _ hmem

/-- Embedding prepending control qubit `c` before `g.qubits`. -/
def ctrlQubits (c : Q) (g : Gate Q) (hc : ∀ i, c ≠ g.qubits i) : Fin (g.arity + 1) ↪ Q :=
  ⟨Fin.cases c g.qubits, by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact (hc j' hij).elim
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (hc i' hij.symm).elim
      | succ j' => exact congrArg Fin.succ (g.qubits.injective hij)⟩

@[simp] theorem ctrlQubits_zero (c : Q) (g : Gate Q) (hc : ∀ i, c ≠ g.qubits i) :
    ctrlQubits c g hc 0 = c := rfl

@[simp] theorem ctrlQubits_succ (c : Q) (g : Gate Q) (hc : ∀ i, c ≠ g.qubits i) (i : Fin g.arity) :
    ctrlQubits c g hc i.succ = g.qubits i := rfl

/-- Single-gate controlled version of any gate `g` with `g.arity ≤ 2` (`arity = g.arity + 1 ≤ 3`). -/
def ctrlGateLe2 (c : Q) (g : Gate Q) (har : g.arity ≤ 2) (hc : ∀ i, c ≠ g.qubits i) : Gate Q where
  arity := g.arity + 1
  arity_le := by omega
  qubits := ctrlQubits c g hc
  matrix := Matrix.of fun y x =>
    if y 0 = x 0 then
      if x 0 = 1 then g.matrix (y ∘ Fin.succ) (x ∘ Fin.succ)
      else if y = x then 1 else 0
    else 0
  unitary := by
    rw [IsUnitary, IsIsometry]
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    by_cases hxy0 : x 0 = y 0
    · by_cases hx1 : x 0 = 1
      · have hy1 : y 0 = 1 := hxy0.symm.trans hx1
        let e : Bits (Fin (g.arity + 1)) ≃ Bit × Bits (Fin g.arity) :=
          { toFun := fun z => (z 0, z ∘ Fin.succ)
            invFun := fun p => Fin.cases p.1 p.2
            left_inv := fun z => funext fun i => Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
        have hsum : (∑ z : Bits (Fin (g.arity + 1)),
            star (if z 0 = x 0 then if x 0 = 1 then g.matrix (z ∘ Fin.succ) (x ∘ Fin.succ)
              else if z = x then 1 else 0 else 0) *
            (if z 0 = y 0 then if y 0 = 1 then g.matrix (z ∘ Fin.succ) (y ∘ Fin.succ)
              else if z = y then 1 else 0 else 0)) =
            ∑ w : Bits (Fin g.arity),
              star (g.matrix w (x ∘ Fin.succ)) * g.matrix w (y ∘ Fin.succ) := by
          rw [Fintype.sum_equiv e _ (fun p =>
            star (if p.1 = x 0 then if x 0 = 1 then g.matrix p.2 (x ∘ Fin.succ)
              else if e.symm p = x then 1 else 0 else 0) *
            (if p.1 = y 0 then if y 0 = 1 then g.matrix p.2 (y ∘ Fin.succ)
              else if e.symm p = y then 1 else 0 else 0)) (fun z => by
                have hz : e.symm (e z) = z := e.left_inv z
                rw [hz]; rfl)]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Bit)]
          · refine Finset.sum_congr rfl fun w _ => by simp [hx1, hy1]
          · intro b _ hb; simp [hx1, hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        have hu := congrFun (congrFun g.unitary (x ∘ Fin.succ)) (y ∘ Fin.succ)
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hu
        rw [hu]
        have hiff : (x ∘ Fin.succ = y ∘ Fin.succ) ↔ x = y := by
          constructor
          · intro h; funext i; exact Fin.cases hxy0 (fun j => congrFun h j) i
          · intro h; rw [h]
        simp [hiff]
      · have hy1 : y 0 ≠ 1 := fun h => hx1 (hxy0.trans h)
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy; simp [hx1]
          · simp [hy1, hxy0, hxy]
        · intro z _ hzx; by_cases hz0 : z 0 = x 0 <;> simp [hx1, hz0, hzx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rw [ite_eq_right fun h => hxy0 (congrFun h 0)]
      · intro z _
        by_cases hz : z 0 = x 0
        · have hzy : z 0 ≠ y 0 := fun h => hxy0 (hz.symm.trans h)
          rw [ite_eq_right hzy, mul_zero]
        · rw [ite_eq_right hz, star_zero, zero_mul]

theorem ctrlGateLe2_apply (c : Q) (g : Gate Q) (har : g.arity ≤ 2) (hc : ∀ i, c ≠ g.qubits i)
    (ψ : Ket (Bits Q)) (z : Bits Q) :
    (ctrlGateLe2 c g har hc).apply ψ z = if z c = 1 then g.apply ψ z else ψ z := by
  unfold Gate.apply ctrlGateLe2
  simp only [of_apply]
  have hz0 : (z ∘ ctrlQubits c g hc) 0 = z c := rfl
  have hz_succ : (z ∘ ctrlQubits c g hc) ∘ Fin.succ = z ∘ g.qubits := rfl
  by_cases hzc : z c = 1
  · rw [ite_eq_left hzc]
    let e : Bits (Fin (g.arity + 1)) ≃ Bit × Bits (Fin g.arity) :=
      { toFun := fun x => (x 0, x ∘ Fin.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
      (if z c = p.1 then if p.1 = 1 then g.matrix (z ∘ g.qubits) p.2
        else if z ∘ ctrlQubits c g hc = e.symm p then 1 else 0 else 0) *
      ψ (Function.extend (ctrlQubits c g hc) (e.symm p) z))
      (fun x => by have hx : e.symm (e x) = x := e.left_inv x; rw [hz0, hz_succ, hx]; rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : Bit)]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hzc, ite_true]
      congr 2; funext q
      by_cases hqc : q = c
      · subst hqc
        have h0 : ctrlQubits q g hc 0 = q := rfl
        have hext := (ctrlQubits q g hc).injective.extend_apply (e.symm (1, w)) z 0
        rw [h0] at hext; rw [hext]
        rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hc i hi.symm), hzc]; rfl
      · by_cases hqg : ∃ i, g.qubits i = q
        · obtain ⟨i, rfl⟩ := hqg
          have hi : ctrlQubits c g hc i.succ = g.qubits i := rfl
          have hext := (ctrlQubits c g hc).injective.extend_apply (e.symm (1, w)) z i.succ
          rw [hi] at hext; rw [hext, g.qubits.injective.extend_apply]; rfl
        · rw [Function.extend_apply' _ _ _ (by
              rintro ⟨i, hi⟩; cases i using Fin.cases with
              | zero => exact hqc hi.symm
              | succ j => exact hqg ⟨j, hi⟩),
            Function.extend_apply' _ _ _ hqg]
    · intro b _ hb
      refine Finset.sum_eq_zero fun w _ => by simp [hzc, Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hzc]
    rw [Finset.sum_eq_single (z ∘ ctrlQubits c g hc)]
    · simp [hzc, extend_comp_self]
    · intro x _ hne
      by_cases hx0 : z c = x 0
      · have hx1 : x 0 ≠ 1 := fun h => hzc (hx0.trans h)
        simp [hx0, hx1, Ne.symm hne]
      · simp [hx0]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Bijection between `Bit` (`ZMod 2`) and `Fin 2`. -/
def bitToFin2 : Bit ≃ Fin 2 where
  toFun b := ⟨b.val, b.val_lt⟩
  invFun i := (i.val : Bit)
  left_inv b := by rcases b with ⟨v, hv⟩; interval_cases v <;> rfl
  right_inv i := by rcases i with ⟨v, hv⟩; interval_cases v <;> rfl

@[simp] theorem bitToFin2_zero : bitToFin2 0 = 0 := rfl
@[simp] theorem bitToFin2_one : bitToFin2 1 = 1 := rfl

/-- 3-qubit gate applying a `2 × 2` unitary `V : Op (Fin 2)` to qubit `q2` iff `a = 1 ∧ q1 = 0`. -/
def ctrl00Gate3 (V : Op (Fin 2)) (hV : IsUnitary V) (a q1 q2 : Q)
    (ha1 : a ≠ q1) (ha2 : a ≠ q2) (h12 : q1 ≠ q2) : Gate Q where
  arity := 3
  arity_le := le_rfl
  qubits := emb3 a q1 q2 ha1 ha2 h12
  matrix := Matrix.of fun y x =>
    if y 0 = x 0 ∧ y 1 = x 1 then
      if x 0 = 1 ∧ x 1 = 0 then V (bitToFin2 (y 2)) (bitToFin2 (x 2))
      else if y 2 = x 2 then 1 else 0
    else 0
  unitary := by
    rw [IsUnitary, IsIsometry]
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    by_cases h01 : x 0 = y 0 ∧ x 1 = y 1
    · by_cases hact : x 0 = 1 ∧ x 1 = 0
      · have hyact : y 0 = 1 ∧ y 1 = 0 := ⟨h01.1.symm.trans hact.1, h01.2.symm.trans hact.2⟩
        let e : Bits (Fin 3) ≃ (Bit × Bit) × Bit :=
          { toFun := fun z => ((z 0, z 1), z 2)
            invFun := fun p i => if i = 0 then p.1.1 else if i = 1 then p.1.2 else p.2
            left_inv := fun z => funext fun i => by fin_cases i <;> rfl
            right_inv := fun ⟨⟨b0, b1⟩, b2⟩ => rfl }
        trans (∑ p : (Bit × Bit) × Bit,
          star (if p.1.1 = x 0 ∧ p.1.2 = x 1 then
            if x 0 = 1 ∧ x 1 = 0 then V (bitToFin2 p.2) (bitToFin2 (x 2))
            else if p.2 = x 2 then 1 else 0 else 0) *
          (if p.1.1 = y 0 ∧ p.1.2 = y 1 then
            if y 0 = 1 ∧ y 1 = 0 then V (bitToFin2 p.2) (bitToFin2 (y 2))
            else if p.2 = y 2 then 1 else 0 else 0))
        · exact Fintype.sum_equiv e _ _ (fun z => rfl)
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (1, 0)]
        · have hstep : (∑ b : Bit,
              star (if (1 : Bit) = x 0 ∧ (0 : Bit) = x 1 then
                if x 0 = 1 ∧ x 1 = 0 then V (bitToFin2 b) (bitToFin2 (x 2))
                else if b = x 2 then 1 else 0 else 0) *
              (if (1 : Bit) = y 0 ∧ (0 : Bit) = y 1 then
                if y 0 = 1 ∧ y 1 = 0 then V (bitToFin2 b) (bitToFin2 (y 2))
                else if b = y 2 then 1 else 0 else 0)) =
              ∑ b : Bit, star (V (bitToFin2 b) (bitToFin2 (x 2))) * V (bitToFin2 b) (bitToFin2 (y 2)) := by
            refine Finset.sum_congr rfl fun b _ => by simp [hact.1, hact.2, hyact.1, hyact.2]
          have hsum : (∑ b : Bit,
              star (V (bitToFin2 b) (bitToFin2 (x 2))) * V (bitToFin2 b) (bitToFin2 (y 2))) =
              ∑ i : Fin 2, star (V i (bitToFin2 (x 2))) * V i (bitToFin2 (y 2)) :=
            bitToFin2.sum_comp (fun i => star (V i (bitToFin2 (x 2))) * V i (bitToFin2 (y 2)))
          rw [hstep, hsum]
          have hu := congrFun (congrFun hV (bitToFin2 (x 2))) (bitToFin2 (y 2))
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hu
          rw [hu]
          have hiff : bitToFin2 (x 2) = bitToFin2 (y 2) ↔ x = y := by
            rw [bitToFin2.injective.eq_iff]
            constructor
            · intro h2; funext i; fin_cases i; exact h01.1; exact h01.2; exact h2
            · intro h; rw [h]
          simp [hiff]
        · intro p _ hp
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : ¬ (p.1 = 1 ∧ p.2 = 0) := fun h => hp (Prod.ext h.1 h.2)
          simp [hact.1, hact.2, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hyact : ¬ (y 0 = 1 ∧ y 1 = 0) := fun h => hact ⟨h01.1.trans h.1, h01.2.trans h.2⟩
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy; simp [hact]
          · have h2 : x 2 ≠ y 2 := fun h => hxy (funext fun i => by fin_cases i; exact h01.1; exact h01.2; exact h)
            simp [hyact, h01.1, h01.2, hxy, h2]
        · intro z _ hzx
          by_cases hz : z 0 = x 0 ∧ z 1 = x 1
          · have h2 : z 2 ≠ x 2 := fun h => hzx (funext fun i => by fin_cases i; exact hz.1; exact hz.2; exact h)
            simp [hact, hz.1, hz.2, h2]
          · simp [hz]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rw [ite_eq_right fun h => h01 ⟨congrFun h 0, congrFun h 1⟩]
      · intro z _
        by_cases hz : z 0 = x 0 ∧ z 1 = x 1
        · have hzy : ¬ (z 0 = y 0 ∧ z 1 = y 1) := fun h => h01 ⟨hz.1.symm.trans h.1, hz.2.symm.trans h.2⟩
          rw [ite_eq_right hzy, mul_zero]
        · rw [ite_eq_right hz, star_zero, zero_mul]

theorem ctrl00Gate3_apply [DecidableEq Q] (V : Op (Fin 2)) (hV : IsUnitary V) (a q1 q2 : Q)
    (ha1 : a ≠ q1) (ha2 : a ≠ q2) (h12 : q1 ≠ q2) (ψ : Ket (Bits Q)) (z : Bits Q) :
    (ctrl00Gate3 V hV a q1 q2 ha1 ha2 h12).apply ψ z =
      if z a = 1 ∧ z q1 = 0 then
        ∑ b : Bit, V (bitToFin2 (z q2)) (bitToFin2 b) * ψ (Function.update z q2 b)
      else ψ z := by
  unfold Gate.apply ctrl00Gate3
  simp only [of_apply, Function.comp_apply, emb3_zero, emb3_one, emb3_two]
  by_cases hact : z a = 1 ∧ z q1 = 0
  · rw [ite_eq_left hact]
    let e : Bits (Fin 3) ≃ (Bit × Bit) × Bit :=
      { toFun := fun x => ((x 0, x 1), x 2)
        invFun := fun p i => if i = 0 then p.1.1 else if i = 1 then p.1.2 else p.2
        left_inv := fun x => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨⟨b0, b1⟩, b2⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
      (if z a = p.1.1 ∧ z q1 = p.1.2 then
        if p.1.1 = 1 ∧ p.1.2 = 0 then V (bitToFin2 (z q2)) (bitToFin2 p.2)
        else if z q2 = p.2 then 1 else 0 else 0) *
      ψ (Function.extend (emb3 a q1 q2 ha1 ha2 h12) (e.symm p) z))
      (fun x => by have hx : e.symm (e x) = x := e.left_inv x; rw [hx]; rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (1, 0)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hact.1, hact.2, and_self, ite_true]
      congr 2; funext q
      by_cases hq2 : q = q2
      · subst hq2; rw [extend_emb3_two, Function.update_self]; rfl
      · by_cases hqa : q = a
        · subst hqa; rw [extend_emb3_zero, Function.update_of_ne hq2, hact.1]; rfl
        · by_cases hq1 : q = q1
          · subst hq1; rw [extend_emb3_one, Function.update_of_ne hq2, hact.2]; rfl
          · rw [Function.extend_apply' _ _ _ (by
                rintro ⟨i, hi⟩; fin_cases i <;> simp at hi <;> exact absurd hi.symm (by assumption)),
              Function.update_of_ne hq2]
    · intro p _ hp
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : ¬ (1 = p.1 ∧ 0 = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
      simp [hact.1, hact.2, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hact]
    rw [Finset.sum_eq_single (z ∘ emb3 a q1 q2 ha1 ha2 h12)]
    · simp [hact, extend_comp_self]
    · intro x _ hne
      by_cases hx01 : z a = x 0 ∧ z q1 = x 1
      · have hxact : ¬ (x 0 = 1 ∧ x 1 = 0) := fun h => hact ⟨hx01.1.trans h.1, hx01.2.trans h.2⟩
        have hx2 : z q2 ≠ x 2 := fun h => hne (funext fun i => by
          fin_cases i
          · exact hx01.1.symm
          · exact hx01.2.symm
          · exact h.symm)
        simp [hx01.1, hx01.2, hxact, hx2]
      · simp [hx01]
    · intro h; exact (h (Finset.mem_univ _)).elim

end GatePrimitives

/-! ## Part 2: Exact Two-Level Givens Decomposition & Controlled 3-Qubit Gate Compiler -/

section TwoLevelGivens

/-- A two-level matrix on `ι` acting as `V : Op (Fin 2)` on `{p, q}` and as `1` elsewhere. -/
def twoLevelMat {ι : Type} [DecidableEq ι] (p q : ι) (_ : p ≠ q) (V : Op (Fin 2)) : Op ι :=
  Matrix.of fun i j =>
    if i = p then
      if j = p then V 0 0 else if j = q then V 0 1 else 0
    else if i = q then
      if j = p then V 1 0 else if j = q then V 1 1 else 0
    else if i = j then 1 else 0

theorem twoLevelMat_conjTranspose {ι : Type} [DecidableEq ι] (p q : ι) (hpq : p ≠ q) (V : Op (Fin 2)) :
    (twoLevelMat p q hpq V)ᴴ = twoLevelMat p q hpq Vᴴ := by
  ext i j
  simp only [twoLevelMat, conjTranspose_apply, of_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q <;>
    simp_all [eq_comm]

theorem isUnitary_twoLevelMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (p q : ι) (hpq : p ≠ q) {V : Op (Fin 2)} (hV : IsUnitary V) :
    IsUnitary (twoLevelMat p q hpq V) := by
  rw [IsUnitary, IsIsometry]
  have hv (a b : Fin 2) : star (V 0 a) * V 0 b + star (V 1 a) * V 1 b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun hV a) b
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two] using h
  ext i j
  simp only [Matrix.mul_apply, twoLevelMat, of_apply,
    conjTranspose_apply, Matrix.one_apply]
  by_cases hip : i = p
  · subst i
    rw [Finset.sum_eq_add p q hpq]
    · by_cases hjp : j = p
      · subst j; simpa [hpq, hpq.symm] using hv 0 0
      · by_cases hjq : j = q
        · subst j; simpa [hpq, hpq.symm] using hv 0 1
        · simp [hpq.symm, hjp, hjq, Ne.symm hjp]
    · intro r _ hne; simp [hne.1, hne.2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hiq : i = q
    · subst i
      rw [Finset.sum_eq_add p q hpq]
      · by_cases hjp : j = p
        · subst j; simpa [hpq, hpq.symm] using hv 1 0
        · by_cases hjq : j = q
          · subst j; simpa [hpq, hpq.symm] using hv 1 1
          · simp [hpq.symm, hjp, hjq, Ne.symm hjq]
      · intro r _ hne; simp [hne.1, hne.2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single i]
      · by_cases hjp : j = p
        · subst j; simp [hip, hiq]
        · by_cases hjq : j = q
          · subst j; simp [hip, hiq]
          · by_cases hij : i = j <;> simp [hip, hiq, hjp, hjq, hij]
      · intro r _ hri
        by_cases hrp : r = p
        · subst r; simp [hip, hiq]
        · by_cases hrq : r = q
          · subst r; simp [hip, hiq]
          · simp [hrp, hrq, hri]
      · intro h; exact (h (Finset.mem_univ _)).elim

theorem twoLevelMat_mul_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (p q : ι) (hpq : p ≠ q) (V : Op (Fin 2)) (U : Op ι) (i j : ι) :
    (twoLevelMat p q hpq V * U) i j =
      if i = p then V 0 0 * U p j + V 0 1 * U q j
      else if i = q then V 1 0 * U p j + V 1 1 * U q j
      else U i j := by
  simp only [Matrix.mul_apply, twoLevelMat, of_apply]
  by_cases hip : i = p
  · subst i
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq.symm]
    · intro r _ hne; simp [hne.1, hne.2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hiq : i = q
    · subst i
      rw [Finset.sum_eq_add p q hpq]
      · simp [hpq.symm]
      · intro r _ hne; simp [hne.1, hne.2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hip, ite_eq_right hiq]
      rw [Finset.sum_eq_single i]
      · simp [hip, hiq]
      · intro r _ hri; simp [hip, hiq, Ne.symm hri]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Givens `2 × 2` unitary rotation sending `(x, y) ↦ (√(‖x‖² + ‖y‖²), 0)`. -/
def givensMat (x y : ℂ) : Op (Fin 2) :=
  let r : ℝ := √(‖x‖ ^ 2 + ‖y‖ ^ 2)
  if r = 0 then 1
  else Matrix.of fun i j =>
    ((r⁻¹ : ℝ) : ℂ) * match i, j with
      | 0, 0 => star x
      | 0, 1 => star y
      | 1, 0 => -y
      | 1, 1 => x

theorem isUnitary_givensMat (x y : ℂ) : IsUnitary (givensMat x y) := by
  unfold givensMat
  set r : ℝ := √(‖x‖ ^ 2 + ‖y‖ ^ 2)
  by_cases hr : r = 0
  · rw [ite_eq_left hr]; exact isUnitary_one
  · rw [ite_eq_right hr, IsUnitary, IsIsometry]
    have hr2 : r ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hrC : ((r : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have hnorm : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm' : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_comm, hnorm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, zero_ne_one, one_ne_zero,
        Complex.ofReal_inv, Complex.star_def, map_mul, map_inv₀, map_neg, Complex.conj_ofReal,
        starRingEnd_self_apply]
    · have h1 : (r : ℂ)⁻¹ * x * ((r : ℂ)⁻¹ * (starRingEnd ℂ) x) +
          (r : ℂ)⁻¹ * -(starRingEnd ℂ) y * ((r : ℂ)⁻¹ * -y) =
          (r : ℂ)⁻¹ ^ 2 * (x * (starRingEnd ℂ) x + (starRingEnd ℂ) y * y) := by ring
      rw [h1, hnorm, hnorm', ← Complex.ofReal_add, ← hr2]
      push_cast; field_simp [hrC]
    · ring
    · ring
    · have h1 : (r : ℂ)⁻¹ * y * ((r : ℂ)⁻¹ * (starRingEnd ℂ) y) +
          (r : ℂ)⁻¹ * (starRingEnd ℂ) x * ((r : ℂ)⁻¹ * x) =
          (r : ℂ)⁻¹ ^ 2 * (y * (starRingEnd ℂ) y + (starRingEnd ℂ) x * x) := by ring
      rw [h1, hnorm, hnorm', ← Complex.ofReal_add, add_comm (‖y‖ ^ 2), ← hr2]
      push_cast; field_simp [hrC]

theorem givensMat_mul (x y : ℂ) :
    givensMat x y 0 0 * x + givensMat x y 0 1 * y = ((√(‖x‖ ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ) ∧
    givensMat x y 1 0 * x + givensMat x y 1 1 * y = 0 := by
  unfold givensMat
  set r : ℝ := √(‖x‖ ^ 2 + ‖y‖ ^ 2)
  by_cases hr : r = 0
  · rw [ite_eq_left hr]
    have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := by
      have h := Real.sq_sqrt (show 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 by positivity)
      change r ^ 2 = _ at h
      rw [hr] at h; linarith
    have hx : x = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hy : y = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg x, norm_nonneg y])
    simp [hx, hy, hr]
  · rw [ite_eq_right hr]
    have hr2 : r ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hrC : ((r : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    have hnorm' : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    constructor
    · simp only [of_apply, Complex.ofReal_inv, Complex.star_def]
      calc (r : ℂ)⁻¹ * (starRingEnd ℂ) x * x + (r : ℂ)⁻¹ * (starRingEnd ℂ) y * y
          = (r : ℂ)⁻¹ * ((starRingEnd ℂ) x * x + (starRingEnd ℂ) y * y) := by ring
        _ = (r : ℂ)⁻¹ * ((r ^ 2 : ℝ) : ℂ) := by rw [hnorm', hnorm', ← Complex.ofReal_add, ← hr2]
        _ = (r : ℂ) := by push_cast; field_simp [hrC]
    · simp only [of_apply]; ring

/-- A concrete two-level unitary factor on `ι`. -/
structure TwoLevelFactor (ι : Type) where
  p : ι
  q : ι
  hpq : p ≠ q
  V : Op (Fin 2)
  hV : IsUnitary V

def TwoLevelFactor.toMat {ι : Type} [DecidableEq ι] (F : TwoLevelFactor ι) : Op ι :=
  twoLevelMat F.p F.q F.hpq F.V

def TwoLevelFactor.inv {ι : Type} (F : TwoLevelFactor ι) : TwoLevelFactor ι where
  p := F.p
  q := F.q
  hpq := F.hpq
  V := F.Vᴴ
  hV := IsIsometry.conjTranspose F.hV

theorem TwoLevelFactor.toMat_inv {ι : Type} [DecidableEq ι] (F : TwoLevelFactor ι) :
    F.inv.toMat = F.toMatᴴ := (twoLevelMat_conjTranspose F.p F.q F.hpq F.V).symm

theorem TwoLevelFactor.isUnitary {ι : Type} [Fintype ι] [DecidableEq ι] (F : TwoLevelFactor ι) :
    IsUnitary F.toMat := isUnitary_twoLevelMat F.p F.q F.hpq F.hV

private theorem isUnitary_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Op ι} (hU : IsUnitary U) : U * Uᴴ = 1 :=
  mul_eq_one_comm.1 hU

private theorem isUnitary_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U V : Op ι} (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U * V) := by
  rw [IsUnitary, IsIsometry, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
    hU, Matrix.one_mul, hV]

/-- Exact Givens two-level decomposition: EVERY `n × n` unitary (`2 ≤ n`) is a product of at most
`n * (n - 1) / 2 + 1` two-level unitaries! -/
theorem exists_twoLevel_decomp {n : ℕ} (hn : 2 ≤ n) (U : Op (Fin n)) (hU : IsUnitary U) :
    ∃ L : List (TwoLevelFactor (Fin n)),
      L.length ≤ n * (n - 1) / 2 + 1 ∧ U = (L.map TwoLevelFactor.toMat).prod := by
  -- Prove by downward induction on `k` (number of already-fixed leading coordinates `0..k-1`).
  suffices hstep : ∀ (rem : ℕ) (k : ℕ) (hk : k + rem = n) (M : Op (Fin n)),
      IsUnitary M →
      (∀ i : Fin n, i.val < k → ∀ j : Fin n, M i j = (1 : Op (Fin n)) i j ∧ M j i = (1 : Op (Fin n)) j i) →
      ∃ L : List (TwoLevelFactor (Fin n)),
        L.length ≤ rem * (rem - 1) / 2 + 1 ∧ M = (L.map TwoLevelFactor.toMat).prod by
    obtain ⟨L, hlen, heq⟩ := hstep n 0 (Nat.zero_add n) U hU (fun i hi => absurd hi (Nat.not_lt_zero _))
    exact ⟨L, hlen, heq⟩
  intro rem
  induction rem with
  | zero =>
    intro k hk M _ hfix
    refine ⟨[], by simp, ?_⟩
    ext i j
    exact (hfix i (by omega) j).1
  | succ rem ih =>
    intro k hk M hM hfix
    cases rem with
    | zero =>
      -- `k = n - 1`: `M` is identity except possibly at `(n-1, n-1)`!
      let p : Fin n := ⟨0, by omega⟩
      let q : Fin n := ⟨k, by omega⟩
      have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; dsimp [p, q] at this; omega
      have hnorm : star (M q q) * M q q = 1 := by
        have hu := congrFun (congrFun hM q) q
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hu
        rw [Finset.sum_eq_single q] at hu
        · exact hu
        · intro r _ hrq
          have hrlt : r.val < k := by have := r.isLt; have : r.val ≠ k := fun h => hrq (Fin.ext h); omega
          have h0 : M r q = 0 := by simpa [Matrix.one_apply, hrq] using (hfix r hrlt q).1
          simp [h0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      let V : Op (Fin 2) := Matrix.of fun a b =>
        if a = 0 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then M q q else 0
      have hV : IsUnitary V := by
        have hnorm' : (starRingEnd ℂ) (M q q) * M q q = 1 := hnorm
        rw [IsUnitary, IsIsometry]; ext a b
        fin_cases a <;> fin_cases b <;>
          simp [V, Matrix.mul_apply, conjTranspose_apply, hnorm']
      let F : TwoLevelFactor (Fin n) := ⟨p, q, hpq, V, hV⟩
      refine ⟨[F], by simp, ?_⟩
      simp only [List.map_singleton, List.prod_singleton]
      ext i j
      by_cases hi : i.val < k
      · rw [(hfix i hi j).1]
        have hiq : i ≠ q := fun h => by subst i; dsimp [q] at hi; omega
        by_cases hip : i = p
        · subst i
          by_cases hjp : j = p
          · subst j; simp [F, TwoLevelFactor.toMat, twoLevelMat, V]
          · by_cases hjq : j = q
            · subst j; simp [F, TwoLevelFactor.toMat, twoLevelMat, V, hpq, hpq.symm]
            · simp [F, TwoLevelFactor.toMat, twoLevelMat, V, hjp, Ne.symm hjp]
        · by_cases hjp : j = p
          · subst j; simp [F, TwoLevelFactor.toMat, twoLevelMat, hip, hiq]
          · by_cases hjq : j = q
            · subst j; simp [F, TwoLevelFactor.toMat, twoLevelMat, hip, hiq]
            · simp [F, TwoLevelFactor.toMat, twoLevelMat, hip, hiq, Matrix.one_apply]
      · have hiq : i = q := Fin.ext (by have := i.isLt; dsimp [q]; omega)
        subst i
        by_cases hj : j.val < k
        · rw [(hfix j hj q).2]
          have hjq : j ≠ q := fun h => by subst j; dsimp [q] at hj; omega
          by_cases hjp : j = p
          · subst j; simp [F, TwoLevelFactor.toMat, twoLevelMat, V, hpq.symm]
          · simp [F, TwoLevelFactor.toMat, twoLevelMat, V, hpq.symm, hjp, hjq, Ne.symm hjq]
        · have hjq : j = q := Fin.ext (by have := j.isLt; dsimp [q]; omega)
          subst j
          simp [F, TwoLevelFactor.toMat, twoLevelMat, V, hpq.symm]
    | succ rem' =>
      -- `k + 1 < n`: zero out `M j k` for all `j > k` using `rem' + 1` Givens two-level rotations!
      let pk : Fin n := ⟨k, by omega⟩
      -- Inner induction on `m ≤ rem' + 1`: eliminate rows `k + 1 .. k + m` in column `k`.
      have helim : ∀ (m : ℕ) (hm : m ≤ rem' + 1),
          ∃ (G : List (TwoLevelFactor (Fin n))) (M' : Op (Fin n)),
            G.length = m ∧
            IsUnitary M' ∧
            M = (G.map TwoLevelFactor.toMat).prod * M' ∧
            (∀ i : Fin n, i.val < k → ∀ j : Fin n, M' i j = (1 : Op (Fin n)) i j ∧ M' j i = (1 : Op (Fin n)) j i) ∧
            (∀ i : Fin n, k < i.val → i.val ≤ k + m → M' i pk = 0) ∧
            (0 < m → ∃ r : ℝ, 0 ≤ r ∧ M' pk pk = (r : ℂ)) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨[], M, rfl, hM, (Matrix.one_mul M).symm, hfix, fun i h1 h2 => by omega, fun h => by omega⟩
        | succ m' ihm =>
          intro hm
          obtain ⟨G, M₁, hlen, hM₁, hprod, hfix₁, hzero₁, _⟩ := ihm (by omega)
          let qm : Fin n := ⟨k + m' + 1, by omega⟩
          have hpq : pk ≠ qm := by intro h; have := congrArg Fin.val h; dsimp [pk, qm] at this; omega
          let V := givensMat (M₁ pk pk) (M₁ qm pk)
          let F : TwoLevelFactor (Fin n) := ⟨pk, qm, hpq, V, isUnitary_givensMat _ _⟩
          let M₂ : Op (Fin n) := F.toMat * M₁
          refine ⟨G ++ [F.inv], M₂, by simp [hlen], isUnitary_mul F.isUnitary hM₁, ?_, ?_, ?_, ?_⟩
          · rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
              Matrix.mul_assoc, F.toMat_inv]
            change M = (G.map TwoLevelFactor.toMat).prod * (F.toMatᴴ * (F.toMat * M₁))
            rw [← Matrix.mul_assoc F.toMatᴴ, F.isUnitary, Matrix.one_mul]
            exact hprod
          · intro i hilt j
            have hip : i ≠ pk := fun h => by subst i; dsimp [pk] at hilt; omega
            have hiq : i ≠ qm := fun h => by subst i; dsimp [qm] at hilt; omega
            constructor
            · change (twoLevelMat pk qm hpq V * M₁) i j = _
              rw [twoLevelMat_mul_apply, ite_eq_right hip, ite_eq_right hiq]
              exact (hfix₁ i hilt j).1
            · change (twoLevelMat pk qm hpq V * M₁) j i = _
              rw [twoLevelMat_mul_apply]
              have hpi : M₁ pk i = 0 := by
                have := (hfix₁ i hilt pk).2
                simpa [Matrix.one_apply, Ne.symm hip] using this
              have hqi : M₁ qm i = 0 := by
                have := (hfix₁ i hilt qm).2
                simpa [Matrix.one_apply, Ne.symm hiq] using this
              by_cases hjp : j = pk
              · subst j; simp [hpi, hqi, Ne.symm hip]
              · by_cases hjq : j = qm
                · subst j; simp [hpi, hqi, Ne.symm hiq]
                · rw [ite_eq_right hjp, ite_eq_right hjq]; exact (hfix₁ i hilt j).2
          · intro i h1 h2
            change (twoLevelMat pk qm hpq V * M₁) i pk = 0
            rw [twoLevelMat_mul_apply]
            have hip : i ≠ pk := fun h => by subst i; dsimp [pk] at h1; omega
            by_cases hiq : i = qm
            · subst i; rw [ite_eq_right hip, ite_eq_left rfl]; exact (givensMat_mul _ _).2
            · rw [ite_eq_right hip, ite_eq_right hiq]
              have hilt : i.val ≤ k + m' := by
                have : i.val ≠ k + m' + 1 := fun h => hiq (Fin.ext h); omega
              exact hzero₁ i h1 hilt
          · intro _
            refine ⟨√(‖M₁ pk pk‖ ^ 2 + ‖M₁ qm pk‖ ^ 2), Real.sqrt_nonneg _, ?_⟩
            change (twoLevelMat pk qm hpq V * M₁) pk pk = _
            rw [twoLevelMat_mul_apply, ite_eq_left rfl]
            exact (givensMat_mul _ _).1
      obtain ⟨G, M', hGlen, hM', hM_eq, hfix', hzero', hreal'⟩ := helim (rem' + 1) le_rfl
      obtain ⟨r, hr0, hMpk⟩ := hreal' (by omega)
      -- Column `pk` has norm 1 and every entry `i ≠ pk` is 0, so `r = 1`!
      have hcol_zero : ∀ i : Fin n, i ≠ pk → M' i pk = 0 := by
        intro i hip
        rcases Nat.lt_or_gt_of_ne (fun h => hip (Fin.ext h)) with hlt | hgt
        · simpa [Matrix.one_apply, hip] using (hfix' i hlt pk).1
        · exact hzero' i hgt (by have := i.isLt; omega)
      have hnorm_pk : star (M' pk pk) * M' pk pk = 1 := by
        have hu := congrFun (congrFun hM' pk) pk
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hu
        rw [Finset.sum_eq_single pk] at hu
        · exact hu
        · intro i _ hip; simp [hcol_zero i hip]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hr1 : r = 1 := by
        rw [hMpk, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] at hnorm_pk
        have hr2 : r * r = 1 := Complex.ofReal_injective (by simpa using hnorm_pk)
        nlinarith
      have hMpk1 : M' pk pk = 1 := by rw [hMpk, hr1]; simp
      -- Row `pk` also has norm 1 (since `M' * M'ᴴ = 1`), so `M' pk j = 0` for all `j ≠ pk`!
      have hrow_zero : ∀ j : Fin n, j ≠ pk → M' pk j = 0 := by
        intro j hjp
        have hu := congrFun (congrFun (isUnitary_mul_conjTranspose hM') pk) pk
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hu
        have hre : (∑ l : Fin n, ‖M' pk l‖ ^ 2) = 1 := by
          have h1 := congrArg Complex.re hu
          simp only [Complex.one_re, Complex.re_sum] at h1
          refine (Finset.sum_congr rfl fun l _ => ?_).symm.trans h1
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hsum_eq : ∑ l : Fin n, ‖M' pk l‖ ^ 2 =
            ‖M' pk pk‖ ^ 2 + ∑ l ∈ Finset.univ.erase pk, ‖M' pk l‖ ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ pk)).symm
        rw [hMpk1, norm_one, one_pow] at hsum_eq
        have hrest0 : ∑ l ∈ Finset.univ.erase pk, ‖M' pk l‖ ^ 2 = 0 := by linarith
        have hj0 : ‖M' pk j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 hrest0 j (Finset.mem_erase.2 ⟨hjp, Finset.mem_univ j⟩)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hj0)
      -- Now `M'` fixes `0..k`, so apply IH to `(rem' + 1, k + 1)`!
      have hfix_next : ∀ i : Fin n, i.val < k + 1 → ∀ j : Fin n,
          M' i j = (1 : Op (Fin n)) i j ∧ M' j i = (1 : Op (Fin n)) j i := by
        intro i hilt j
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hilt) with hlt | heq
        · exact hfix' i hlt j
        · have hip : i = pk := Fin.ext heq
          subst hip
          by_cases hjp : j = pk
          · subst hjp; simp [hMpk1]
          · simp [hrow_zero j hjp, hcol_zero j hjp, hjp, Ne.symm hjp]
      obtain ⟨L', hL'len, hM'_eq⟩ := ih (k + 1) (by omega) M' hM' hfix_next
      refine ⟨G ++ L', ?_, ?_⟩
      · rw [List.length_append, hGlen]
        have hs1 : rem' + 1 - 1 = rem' := by omega
        have hs2 : rem' + 1 + 1 - 1 = rem' + 1 := by omega
        have hs3 : rem' + 1 + 1 = rem' + 2 := by omega
        rw [hs1] at hL'len
        rw [hs2, hs3]
        have harith : rem' + 1 + ((rem' + 1) * rem' / 2 + 1) = (rem' + 2) * (rem' + 1) / 2 + 1 := by
          have h2 : 2 * (rem' + 1) + (rem' + 1) * rem' = (rem' + 2) * (rem' + 1) := by ring
          have hev : 2 ∣ (rem' + 1) * rem' := by
            rcases Nat.even_or_odd rem' with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(t + t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          omega
        omega
      · rw [List.map_append, List.prod_append, ← hM'_eq]; exact hM_eq

private theorem bit_eq_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by
  rcases b with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; rfl

/-- Explicit bijection `Bits (Fin 3) ≃ Fin 8`. -/
def equivBitsFin3 : Bits (Fin 3) ≃ Fin 8 where
  toFun x := ⟨(x 0).val + 2 * (x 1).val + 4 * (x 2).val, by
    have h0 := (x 0).val_lt; have h1 := (x 1).val_lt; have h2 := (x 2).val_lt; omega⟩
  invFun k i :=
    if i = 0 then (k.val % 2 : ℕ)
    else if i = 1 then ((k.val / 2) % 2 : ℕ)
    else ((k.val / 4) % 2 : ℕ)
  left_inv x := funext fun i => by
    rcases bit_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases bit_eq_zero_or_one (x 1) with h1 | h1 <;>
    rcases bit_eq_zero_or_one (x 2) with h2 | h2 <;>
      fin_cases i <;> simp [h0, h1, h2, ZMod.val_zero, ZMod.val_one]
  right_inv k := by
    fin_cases k <;> decide

/-- Transport `exists_twoLevel_decomp` to `Bits (Fin 3)` (`≤ 29` two-level factors). -/
theorem exists_twoLevel_decomp_bits3 (U : Op (Bits (Fin 3))) (hU : IsUnitary U) :
    ∃ L : List (TwoLevelFactor (Bits (Fin 3))),
      L.length ≤ 29 ∧ U = (L.map TwoLevelFactor.toMat).prod := by
  let U8 : Op (Fin 8) := Matrix.of fun i j => U (equivBitsFin3.symm i) (equivBitsFin3.symm j)
  have hU8 : IsUnitary U8 := by
    rw [IsUnitary, IsIsometry]; ext i j
    simp only [U8, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [equivBitsFin3.symm.sum_comp (fun x => star (U x (equivBitsFin3.symm i)) * U x (equivBitsFin3.symm j))]
    have hu := congrFun (congrFun hU (equivBitsFin3.symm i)) (equivBitsFin3.symm j)
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hu
  obtain ⟨L8, hlen, heq⟩ := exists_twoLevel_decomp (by decide : 2 ≤ 8) U8 hU8
  let liftF (F : TwoLevelFactor (Fin 8)) : TwoLevelFactor (Bits (Fin 3)) :=
    ⟨equivBitsFin3.symm F.p, equivBitsFin3.symm F.q, fun h => F.hpq (equivBitsFin3.symm.injective h), F.V, F.hV⟩
  have hprod : ∀ (M : List (TwoLevelFactor (Fin 8))) (x y : Bits (Fin 3)),
      ((M.map (fun F => (liftF F).toMat)).prod) x y =
      ((M.map TwoLevelFactor.toMat).prod) (equivBitsFin3 x) (equivBitsFin3 y) := by
    intro M
    induction M with
    | nil => intro x y; simp [Matrix.one_apply]
    | cons F rest ih =>
      intro x y
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, ih]
      rw [← equivBitsFin3.sum_comp (fun k =>
        F.toMat (equivBitsFin3 x) k * (rest.map TwoLevelFactor.toMat).prod k (equivBitsFin3 y))]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      simp only [liftF, TwoLevelFactor.toMat, twoLevelMat, of_apply, Equiv.eq_symm_apply]
      by_cases hx1 : equivBitsFin3 x = F.p <;> by_cases hx2 : equivBitsFin3 x = F.q <;>
        by_cases hz1 : equivBitsFin3 z = F.p <;> by_cases hz2 : equivBitsFin3 z = F.q <;>
        by_cases hxz : x = z <;>
        simp_all [F.hpq, F.hpq.symm, equivBitsFin3.injective.eq_iff]
  refine ⟨L8.map liftF, by simpa using hlen, ?_⟩
  ext x y
  rw [List.map_map, show (TwoLevelFactor.toMat ∘ liftF) = (fun F => (liftF F).toMat) from rfl, hprod, ← heq]
  simp [U8]

/-- Two canonical adjacent basis vectors `000` and `001` in `Bits (Fin 3)`. -/
def bits3Zero : Bits (Fin 3) := ![0, 0, 0]
def bits3One : Bits (Fin 3) := ![0, 0, 1]

theorem bits3Zero_ne_one : bits3Zero ≠ bits3One := by
  intro h; have := congrFun h 2; simp [bits3Zero, bits3One] at this

/-- Explicit bijection on `Bits (Fin 3)` sending `000 ↦ p` and `001 ↦ q` for any `p ≠ q`. -/
def moveZeroOne (p q : Bits (Fin 3)) (_ : p ≠ q) : Bits (Fin 3) ≃ Bits (Fin 3) :=
  (Equiv.swap bits3Zero p).trans (Equiv.swap (Equiv.swap bits3Zero p bits3One) q)

theorem moveZeroOne_zero (p q : Bits (Fin 3)) (hpq : p ≠ q) :
    moveZeroOne p q hpq bits3Zero = p := by
  unfold moveZeroOne
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  have h1 : p ≠ Equiv.swap bits3Zero p bits3One := by
    intro h
    have h2 : Equiv.swap bits3Zero p bits3Zero = Equiv.swap bits3Zero p bits3One := by
      rw [Equiv.swap_apply_left]; exact h
    exact bits3Zero_ne_one ((Equiv.swap bits3Zero p).injective h2)
  exact Equiv.swap_apply_of_ne_of_ne h1 hpq

theorem moveZeroOne_one (p q : Bits (Fin 3)) (hpq : p ≠ q) :
    moveZeroOne p q hpq bits3One = q := by
  unfold moveZeroOne
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Build a 3-qubit `Gate Q` from a `TwoLevelFactor (Bits (Fin 3))` on `q : Fin 3 ↪ Q`. -/
def twoLevelGate3 {Q : Type} (q : Fin 3 ↪ Q) (F : TwoLevelFactor (Bits (Fin 3))) : Gate Q where
  arity := 3
  arity_le := le_rfl
  qubits := q
  matrix := F.toMat
  unitary := F.isUnitary

/-- Compile ONE 1-controlled two-level unitary on `(c, q)` using clean ancilla `anc` into
EXACTLY 5 `arity = 3` gates! -/
def compileTwoLevel3 {Q : Type} (c anc : Q) (q : Fin 3 ↪ Q)
    (hc : ∀ i, c ≠ q i) (ha : ∀ i, anc ≠ q i) (hca : c ≠ anc)
    (F : TwoLevelFactor (Bits (Fin 3))) : List (Gate Q) :=
  let π := moveZeroOne F.p F.q F.hpq
  let gPermInv := basisGate (by decide) q π.symm
  let gComp := opGate3 (fun x b => if x = 1 ∧ b = 0 then 1 else 0) c (q 0) anc (hc 0) hca (ha 0).symm
  let gCtrlV := ctrl00Gate3 F.V F.hV anc (q 1) (q 2) (ha 1) (ha 2) (fun h => by have := q.injective h; omega)
  let gPerm := basisGate (by decide) q π
  [gPermInv, gComp, gCtrlV, gComp, gPerm]

theorem compileTwoLevel3_length {Q : Type} (c anc : Q) (q : Fin 3 ↪ Q)
    (hc : ∀ i, c ≠ q i) (ha : ∀ i, anc ≠ q i) (hca : c ≠ anc)
    (F : TwoLevelFactor (Bits (Fin 3))) :
    (compileTwoLevel3 c anc q hc ha hca F).length = 5 := rfl

private theorem foldl_gate_apply_eq {Q : Type} (gs : List (Gate Q)) (ψ : Ket (Bits Q)) :
    gs.foldl (fun φ g => g.apply φ) ψ = gs.foldl (fun φ g => g.apply φ) ψ := rfl

/-- Exact action of the 5-gate `compileTwoLevel3` sequence on any ket `ψ` with clean ancilla `z anc = 0`:
preserves cleanliness (`z anc = 0`) and acts as `if z c = 1 then (twoLevelGate3 q F).apply ψ z else ψ z`! -/
theorem foldl_compileTwoLevel3 {Q : Type} [DecidableEq Q] (c anc : Q) (q : Fin 3 ↪ Q)
    (hc : ∀ i, c ≠ q i) (ha : ∀ i, anc ≠ q i) (hca : c ≠ anc)
    (F : TwoLevelFactor (Bits (Fin 3))) (ψ : Ket (Bits Q))
    (hclean : ∀ z, ψ z ≠ 0 → z anc = 0) :
    let ψ' := (compileTwoLevel3 c anc q hc ha hca F).foldl (fun φ g => g.apply φ) ψ
    (∀ z, ψ' z ≠ 0 → z anc = 0) ∧
    (∀ z, ψ' z = if z c = 1 then (twoLevelGate3 q F).apply ψ z else ψ z) := by
  set π := moveZeroOne F.p F.q F.hpq
  have hπ0 : π bits3Zero = F.p := moveZeroOne_zero F.p F.q F.hpq
  have hπ1 : π bits3One = F.q := moveZeroOne_one F.p F.q F.hpq
  have hπs_p : π.symm F.p = bits3Zero := by rw [← hπ0, Equiv.symm_apply_apply]
  have hπs_q : π.symm F.q = bits3One := by rw [← hπ1, Equiv.symm_apply_apply]
  have hq01 : q 0 ≠ q 1 := fun h => by have := q.injective h; omega
  have hq02 : q 0 ≠ q 2 := fun h => by have := q.injective h; omega
  have hq12 : q 1 ≠ q 2 := fun h => by have := q.injective h; omega
  let step (z : Bits Q) :=
    (compileTwoLevel3 c anc q hc ha hca F).foldl (fun φ g => g.apply φ) ψ z
  -- Helper: applying `basisGate q f` doesn't change `c` or `anc`.
  have hext_c (x : Bits (Fin 3)) (z : Bits Q) : Function.extend q x z c = z c :=
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hc i hi.symm
  have hext_anc (x : Bits (Fin 3)) (z : Bits Q) : Function.extend q x z anc = z anc :=
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => ha i hi.symm
  -- Helper: compute the middle 3 gates `gComp ; gCtrlV ; gComp` on any ket `φ` clean on `anc`.
  have hmid : ∀ (φ : Ket (Bits Q)), (∀ z, φ z ≠ 0 → z anc = 0) →
      let gComp := opGate3 (fun x b => if x = 1 ∧ b = 0 then 1 else 0) c (q 0) anc (hc 0) hca (ha 0).symm
      let gCtrlV := ctrl00Gate3 F.V F.hV anc (q 1) (q 2) (ha 1) (ha 2) hq12
      ∀ z, gComp.apply (gCtrlV.apply (gComp.apply φ)) z =
        if z c = 1 ∧ z (q 0) = 0 ∧ z (q 1) = 0 then
          ∑ b : Bit, F.V (bitToFin2 (z (q 2))) (bitToFin2 b) * φ (Function.update z (q 2) b)
        else φ z := by
    intro φ hφ gComp gCtrlV z
    have hcomp_eval (χ : Ket (Bits Q)) (w : Bits Q) :
        gComp.apply χ w = χ (Function.update w anc (w anc + if w c = 1 ∧ w (q 0) = 0 then 1 else 0)) :=
      opGate3_apply ..
    rw [hcomp_eval, ctrl00Gate3_apply]
    set z₁ := Function.update z anc (z anc + if z c = 1 ∧ z (q 0) = 0 then 1 else 0)
    have hz1_c : z₁ c = z c := Function.update_of_ne hca _ _
    have hz1_q0 : z₁ (q 0) = z (q 0) := Function.update_of_ne (ha 0).symm _ _
    have hz1_q1 : z₁ (q 1) = z (q 1) := Function.update_of_ne (ha 1).symm _ _
    have hz1_q2 : z₁ (q 2) = z (q 2) := Function.update_of_ne (ha 2).symm _ _
    have hz1_anc : z₁ anc = z anc + if z c = 1 ∧ z (q 0) = 0 then 1 else 0 := Function.update_self ..
    by_cases hzanc : z anc = 0
    · by_cases hcond : z c = 1 ∧ z (q 0) = 0
      · have hz1a : z₁ anc = 1 := by rw [hz1_anc, hzanc, ite_eq_left hcond, zero_add]
        by_cases hq1 : z (q 1) = 0
        · rw [ite_eq_left ⟨hz1a, by rw [hz1_q1, hq1]⟩, ite_eq_left ⟨hcond.1, hcond.2, hq1⟩]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hcomp_eval, hz1_q2]
          congr 2; funext u
          by_cases hua : u = anc
          · subst hua
            rw [Function.update_self, Function.update_of_ne (ha 2) b z₁, hz1a,
              Function.update_of_ne (ha 2) b z, hzanc, Function.update_of_ne (hc 2) b z₁, hz1_c,
              Function.update_of_ne hq02 b z₁, hz1_q0, ite_eq_left hcond]
            exact ZModModule.add_self 1
          · by_cases hu2 : u = q 2
            · subst hu2; simp [Function.update_of_ne hua]
            · simp [Function.update_of_ne hua, Function.update_of_ne hu2, z₁]
        · rw [ite_eq_right (fun h => hq1 (hz1_q1 ▸ h.2)), ite_eq_right (fun h => hq1 h.2.2), hcomp_eval]
          congr 1; funext u
          by_cases hua : u = anc
          · subst hua; rw [Function.update_self, hz1a, hz1_c, hz1_q0, ite_eq_left hcond, hzanc]
            exact ZModModule.add_self 1
          · simp [Function.update_of_ne hua, z₁]
      · have hz1a : z₁ anc = 0 := by rw [hz1_anc, hzanc, ite_eq_right hcond, add_zero]
        rw [ite_eq_right (fun h => one_ne_zero (h.1.symm.trans hz1a)),
          ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), hcomp_eval]
        congr 1; funext u
        by_cases hua : u = anc
        · subst hua; rw [Function.update_self, hz1a, hz1_c, hz1_q0, ite_eq_right hcond, add_zero, hzanc]
        · simp [Function.update_of_ne hua, z₁]
    · -- `z anc ≠ 0`: every `φ` evaluation has ancilla `z anc ≠ 0`, so BOTH sides are `0`!
      have hφz : φ z = 0 := by_contra fun hne => hzanc (hφ z hne)
      have hφ_upd (b : Bit) : φ (Function.update z (q 2) b) = 0 := by
        by_contra hne
        have := hφ _ hne
        rw [Function.update_of_ne (ha 2)] at this
        exact hzanc this
      have hrhs : (if z c = 1 ∧ z (q 0) = 0 ∧ z (q 1) = 0 then
          ∑ b : Bit, F.V (bitToFin2 (z (q 2))) (bitToFin2 b) * φ (Function.update z (q 2) b) else φ z) = 0 := by
        split_ifs <;> simp [hφz, hφ_upd]
      rw [hrhs]
      have hzanc1 : z anc = 1 := (bit_eq_zero_or_one (z anc)).resolve_left hzanc
      by_cases hcond : z c = 1 ∧ z (q 0) = 0
      · have hz1a : z₁ anc = 0 := by rw [hz1_anc, hzanc1, ite_eq_left hcond]; exact ZModModule.add_self 1
        rw [ite_eq_right (fun h => one_ne_zero (h.1.symm.trans hz1a)), hcomp_eval]
        apply by_contra; intro hne
        have ha0 := hφ _ hne
        rw [Function.update_self, hz1a, hz1_c, hz1_q0, ite_eq_left hcond, zero_add] at ha0
        exact one_ne_zero ha0
      · have hz1a : z₁ anc = 1 := by rw [hz1_anc, hzanc1, ite_eq_right hcond, add_zero]
        by_cases hq1 : z (q 1) = 0
        · rw [ite_eq_left ⟨hz1a, by rw [hz1_q1, hq1]⟩]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hcomp_eval]
          have h0 : φ (Function.update (Function.update z₁ (q 2) b) anc
              (Function.update z₁ (q 2) b anc +
                if Function.update z₁ (q 2) b c = 1 ∧ Function.update z₁ (q 2) b (q 0) = 0 then 1 else 0)) = 0 := by
            by_contra hne
            have ha0 := hφ _ hne
            rw [Function.update_self, Function.update_of_ne (ha 2), hz1a,
              Function.update_of_ne (hc 2), hz1_c, Function.update_of_ne hq02, hz1_q0,
              ite_eq_right hcond, add_zero] at ha0
            exact one_ne_zero ha0
          rw [h0, mul_zero]
        · rw [ite_eq_right (fun h => hq1 (hz1_q1 ▸ h.2)), hcomp_eval]
          by_contra hne
          have ha0 := hφ _ hne
          rw [Function.update_self, hz1a, hz1_c, hz1_q0, ite_eq_right hcond, add_zero] at ha0
          exact one_ne_zero ha0
  -- Now wrap `hmid` with `gPermInv` before and `gPerm` after!
  have hmain : ∀ z, step z = if z c = 1 then (twoLevelGate3 q F).apply ψ z else ψ z := by
    intro z
    simp only [step, compileTwoLevel3, List.foldl_cons, List.foldl_nil]
    rw [basisGate_apply]
    set z_pre := Function.extend q (π.symm (z ∘ q)) z
    have hz_pre_c : z_pre c = z c := hext_c ..
    have hz_pre_q : z_pre ∘ q = π.symm (z ∘ q) := funext fun i => q.injective.extend_apply ..
    have hclean_perm : ∀ w, (basisGate (by decide) q π.symm).apply ψ w ≠ 0 → w anc = 0 := by
      intro w hw
      rw [basisGate_apply] at hw
      have := hclean _ hw
      rwa [hext_anc] at this
    rw [hmid _ hclean_perm z_pre, hz_pre_c]
    have hcond_iff : (z_pre (q 0) = 0 ∧ z_pre (q 1) = 0) ↔ (z ∘ q = F.p ∨ z ∘ q = F.q) := by
      have h01 : (z_pre (q 0) = 0 ∧ z_pre (q 1) = 0) ↔ (z_pre ∘ q = bits3Zero ∨ z_pre ∘ q = bits3One) := by
        constructor
        · rintro ⟨h0', h1'⟩
          rcases bit_eq_zero_or_one (z_pre (q 2)) with h2' | h2'
          · left; funext i; fin_cases i <;> simp [bits3Zero, h0', h1', h2']
          · right; funext i; fin_cases i <;> simp [bits3One, h0', h1', h2']
        · rintro (h | h)
          · exact ⟨by simpa [bits3Zero] using congrFun h 0, by simpa [bits3Zero] using congrFun h 1⟩
          · exact ⟨by simpa [bits3One] using congrFun h 0, by simpa [bits3One] using congrFun h 1⟩
      rw [h01, hz_pre_q]
      constructor
      · rintro (h | h)
        · left; exact ((Equiv.symm_apply_eq π).1 h).trans hπ0
        · right; exact ((Equiv.symm_apply_eq π).1 h).trans hπ1
      · rintro (h | h)
        · left; rw [h, hπs_p]
        · right; rw [h, hπs_q]
    have hback_id : (basisGate (by decide) q π.symm).apply ψ z_pre = ψ z := by
      rw [basisGate_apply]
      congr 1; simp only [z_pre, extend_extend, hz_pre_q, Equiv.symm_symm, Equiv.apply_symm_apply, extend_comp_self]
    by_cases hzc : z c = 1
    · rw [ite_eq_left hzc]
      by_cases hpq_mem : z ∘ q = F.p ∨ z ∘ q = F.q
      · have h01 := hcond_iff.2 hpq_mem
        rw [ite_eq_left ⟨hzc, h01.1, h01.2⟩]
        -- Compare the 2-term sum over `b : Bit` with `(twoLevelGate3 q F).apply ψ z`!
        have hsum_upd (b : Bit) :
            (basisGate (by decide) q π.symm).apply ψ (Function.update z_pre (q 2) b) =
              ψ (Function.extend q (if b = 0 then F.p else F.q) z) := by
          rw [basisGate_apply]
          congr 1
          have hcomp : Function.update z_pre (q 2) b ∘ q = if b = 0 then bits3Zero else bits3One := by
            funext i
            fin_cases i
            · simp [h01.1, bits3Zero, bits3One]; split_ifs <;> rfl
            · simp [h01.2, bits3Zero, bits3One]; split_ifs <;> rfl
            · simp [Function.update_self, bits3Zero, bits3One]
              fin_cases b <;> rfl
          rw [hcomp, Equiv.symm_symm]
          have hπb : π (if b = 0 then bits3Zero else bits3One) = if b = 0 then F.p else F.q := by
            split_ifs <;> simp [hπ0, hπ1]
          rw [hπb]
          funext u
          by_cases hu : ∃ i, q i = u
          · obtain ⟨i, rfl⟩ := hu
            rw [q.injective.extend_apply, q.injective.extend_apply]
          · rw [Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu,
              Function.update_of_ne (fun h => hu ⟨2, h.symm⟩)]
            exact Function.extend_apply' _ _ _ hu
        simp only [hsum_upd]
        unfold Gate.apply twoLevelGate3 TwoLevelFactor.toMat twoLevelMat
        simp only [of_apply]
        rw [Finset.sum_eq_add F.p F.q F.hpq]
        · have hbit : (∑ b : Bit, F.V (bitToFin2 (z_pre (q 2))) (bitToFin2 b) *
              ψ (Function.extend q (if b = 0 then F.p else F.q) z)) =
              F.V (bitToFin2 (z_pre (q 2))) 0 * ψ (Function.extend q F.p z) +
              F.V (bitToFin2 (z_pre (q 2))) 1 * ψ (Function.extend q F.q z) := by
            have : (Finset.univ : Finset Bit) = {0, 1} := by decide
            rw [this, Finset.sum_pair (by decide : (0 : Bit) ≠ 1)]
            simp
          rw [hbit]
          rcases hpq_mem with hp | hq
          · have hz2 : z_pre (q 2) = 0 := by
              have := congrFun hz_pre_q 2; rw [hp, hπs_p] at this; exact this
            simp [hp, F.hpq.symm, hz2]
          · have hz2 : z_pre (q 2) = 1 := by
              have := congrFun hz_pre_q 2; rw [hq, hπs_q] at this; exact this
            simp [hq, F.hpq.symm, hz2]
        · intro x _ hne
          rcases hpq_mem with hp | hq
          · simp [hp, hne.1, hne.2]
          · simp [hq, F.hpq.symm, hne.1, hne.2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right (fun h => hpq_mem (hcond_iff.1 ⟨h.2.1, h.2.2⟩)), hback_id]
        unfold Gate.apply twoLevelGate3 TwoLevelFactor.toMat twoLevelMat
        simp only [of_apply]
        have hnp : z ∘ q ≠ F.p := fun h => hpq_mem (.inl h)
        have hnq : z ∘ q ≠ F.q := fun h => hpq_mem (.inr h)
        rw [Finset.sum_eq_single (z ∘ q)]
        · simp [hnp, hnq, extend_comp_self]
        · intro x _ hne; simp [hnp, hnq, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right (fun h => hzc h.1), ite_eq_right hzc, hback_id]
  refine ⟨fun z hne => ?_, hmain⟩
  change step z ≠ 0 at hne
  rw [hmain z] at hne
  by_cases hzc : z c = 1
  · rw [ite_eq_left hzc] at hne
    unfold Gate.apply twoLevelGate3 at hne
    by_contra hzanc
    apply hne
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : ψ (Function.extend q x z) = 0 := by_contra fun h => hzanc (by have := hclean _ h; rwa [hext_anc] at this)
    rw [h0, mul_zero]
  · rw [ite_eq_right hzc] at hne
    exact hclean z hne

/-- **Controlled 3-qubit unitary gate compiler (`compileCtrlGate3`):**
Compiles ANY 1-controlled 3-qubit unitary gate `(c, g)` into at most `145` (`5 * 29`)
uncontrolled `arity = 3` gates using ONE reusable clean ancilla `anc` (`z anc = 0`). -/
theorem exists_compileCtrlGate3 {Q : Type} [DecidableEq Q] (c anc : Q) (g : Gate Q) (har : g.arity = 3)
    (hc : ∀ i, c ≠ g.qubits i) (ha : ∀ i, anc ≠ g.qubits i) (hca : c ≠ anc) :
    ∃ gs : List (Gate Q), gs.length ≤ 145 ∧
      ∀ (ψ : Ket (Bits Q)), (∀ z, ψ z ≠ 0 → z anc = 0) →
        let ψ' := gs.foldl (fun φ g' => g'.apply φ) ψ
        (∀ z, ψ' z ≠ 0 → z anc = 0) ∧
        (∀ z, ψ' z = if z c = 1 then g.apply ψ z else ψ z) := by
  cases g with
  | mk arity arity_le qubits matrix unitary =>
    dsimp only at har hc ha
    subst har
    obtain ⟨L, hlen, hmat⟩ := exists_twoLevel_decomp_bits3 matrix unitary
    let gs : List (Gate Q) := L.reverse.flatMap (compileTwoLevel3 c anc qubits hc ha hca)
    refine ⟨gs, ?_, ?_⟩
    · have hlen_flat : gs.length = 5 * L.length := by
        dsimp only [gs]
        rw [List.length_flatMap]
        have hmap : L.reverse.map (fun F => (compileTwoLevel3 c anc qubits hc ha hca F).length) =
            List.replicate L.length 5 := by
          refine List.ext_getElem (by simp) fun i hi _ => by simp [compileTwoLevel3_length]
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
      omega
    · -- Prove by induction on `L` that `L.reverse.flatMap ...` applies `(L.map TwoLevelFactor.toMat).prod`!
      have hind : ∀ (M : List (TwoLevelFactor (Bits (Fin 3)))) (ψ : Ket (Bits Q)),
          (∀ z, ψ z ≠ 0 → z anc = 0) →
          let ψ' := (M.reverse.flatMap (compileTwoLevel3 c anc qubits hc ha hca)).foldl (fun φ g' => g'.apply φ) ψ
          (∀ z, ψ' z ≠ 0 → z anc = 0) ∧
          (∀ z, ψ' z = if z c = 1 then
            (∑ x : Bits (Fin 3), (M.map TwoLevelFactor.toMat).prod (z ∘ qubits) x * ψ (Function.extend qubits x z))
            else ψ z) := by
        intro M
        induction M with
        | nil =>
          intro ψ hclean
          refine ⟨hclean, fun z => ?_⟩
          simp only [List.reverse_nil, List.flatMap_nil, List.foldl_nil, List.map_nil, List.prod_nil,
            Matrix.one_apply]
          rw [Finset.sum_eq_single (z ∘ qubits)]
          · simp [extend_comp_self]
          · intro x _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        | cons F rest ih =>
          intro ψ hclean
          simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
          obtain ⟨hclean1, hact1⟩ := ih ψ hclean
          set ψ₁ := (rest.reverse.flatMap (compileTwoLevel3 c anc qubits hc ha hca)).foldl (fun φ g' => g'.apply φ) ψ
          obtain ⟨hclean2, hact2⟩ := foldl_compileTwoLevel3 c anc qubits hc ha hca F ψ₁ hclean1
          refine ⟨hclean2, fun z => ?_⟩
          rw [hact2 z]
          by_cases hzc : z c = 1
          · rw [ite_eq_left hzc, ite_eq_left hzc]
            unfold Gate.apply twoLevelGate3
            simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hyc : Function.extend qubits y z c = 1 := by
              rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hc i hi.symm]; exact hzc
            rw [hact1 _, ite_eq_left hyc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hyq : Function.extend qubits y z ∘ qubits = y := funext fun i => qubits.injective.extend_apply ..
            rw [hyq, extend_extend, mul_assoc]
          · rw [ite_eq_right hzc, ite_eq_right hzc, hact1 z, ite_eq_right hzc]
      intro ψ hclean
      obtain ⟨hc', ha'⟩ := hind L ψ hclean
      refine ⟨hc', fun z => (ha' z).trans ?_⟩
      rw [← hmat]; rfl

end TwoLevelGivens

/-! ## Part 3: Universal SSA Deferred-Measurement Purification Compiler -/

section AttackerHierarchy
variable {I : QuantumInterface} {W Q In : Type}

/-- An instruction in the post-prelude body that can be deferred / purified coherently with ZERO QRAM:
every constructor of `Instruction` EXCEPT classical RAM (`.load`, `.store`) and non-hash classical
oracles (`.ask k` for `k ≠ I.hash`, e.g. classical `.decaps`). -/
def IsPurifiableInst : Instruction I W Q → Prop
  | .classical (.gate ..) => True
  | .classical (.ask k ..) => k = I.hash
  | .classical (.load ..) | .classical (.store ..) => False
  | .gates .. | .queries .. | .measure .. | .rename .. | .restart => True

/-- General purifiable quantum program: an UNRESTRICTED classical prelude (arbitrary RAM `.load`/`.store`,
classical `.hash`, and classical `.decaps`), followed by an arbitrary body of `.gates` (any arity `≤ 3`,
any prelude/measured/computed controls), `.queries`, `.measure` (any widths, non-injective allowed),
`.rename` (prelude or measured control), `.classical (.gate ...)` (arbitrary Boolean feedback),
`.classical (.ask I.hash ...)` (adaptive classical hash queries), and `.restart` (multi-phase resets). -/
def IsPurifiable (E : QuantumProgram I In Unit) : Prop :=
  ∃ (prelude : List (Step I.toInterface (In ⊕ E.Wire)))
    (body : List (Instruction I (In ⊕ E.Wire) E.Qubit)),
    (∀ i ∈ body, IsPurifiableInst i) ∧
    E.instructions = prelude.map .classical ++ body

/-- One-phase non-adaptive body with arbitrary intermediate `.measure` instructions and at most `K`
post-prelude `.classical (.gate ...)` Boolean gates, where `.gates` / `.rename` control wires depend
only on prelude wires (not on `tainted` wires written by `.measure` or post-prelude `.classical (.gate)`). -/
def NonAdaptiveBodyK (tainted : W → Prop) : List (Instruction I W Q) → ℕ → Prop
  | [], _ => True
  | .gates layer _ :: rest, K =>
      (∀ g ∈ layer, ∀ w ∈ g.1, ¬ tainted w) ∧ NonAdaptiveBodyK tainted rest K
  | .queries _ _ :: rest, K => NonAdaptiveBodyK tainted rest K
  | .rename w _ _ :: rest, K => ¬ tainted w ∧ NonAdaptiveBodyK tainted rest K
  | .measure _ _ outcomes :: rest, K =>
      NonAdaptiveBodyK (fun w => tainted w ∨ ∃ i, outcomes i = w) rest K
  | .classical (.gate _ _ _ res) :: rest, K + 1 =>
      NonAdaptiveBodyK (fun w => tainted w ∨ w = res) rest K
  | _, _ => False

/-- Multi-measurement one-phase program with up to `K` post-measurement classical Boolean gates. -/
def IsMultiMeasurePostProc (E : QuantumProgram I In Unit) (K : ℕ) : Prop :=
  ∃ (prelude : List (Step I.toInterface (In ⊕ E.Wire)))
    (body : List (Instruction I (In ⊕ E.Wire) E.Qubit)),
    NonAdaptiveBodyK (fun _ => False) body K ∧
    E.instructions = prelude.map .classical ++ body

/-- Multi-measurement one-phase program (arbitrary intermediate `.measure`, prelude-controlled `.gates`/`.rename`). -/
def IsMultiMeasureOnePhase (E : QuantumProgram I In Unit) : Prop :=
  IsMultiMeasurePostProc E 0

theorem NonAdaptiveBodyK.isPurifiable {tainted : W → Prop} {body : List (Instruction I W Q)} {K : ℕ}
    (h : NonAdaptiveBodyK tainted body K) : ∀ i ∈ body, IsPurifiableInst i := by
  induction body generalizing tainted K with
  | nil => intro _ hi; cases hi
  | cons i rest ih =>
    cases i with
    | classical s =>
      cases s with
      | gate op a b res =>
        cases K with
        | zero => exact False.elim h
        | succ K' =>
          intro j hj; rcases List.mem_cons.1 hj with rfl | hj
          · trivial
          · exact ih h j hj
      | load _ _ _ => exact False.elim h
      | store _ _ _ => exact False.elim h
      | ask _ _ _ => exact False.elim h
    | gates _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · trivial
      · exact ih h.2 j hj
    | queries _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · trivial
      · exact ih h j hj
    | measure _ _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · trivial
      · exact ih h j hj
    | rename _ _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · trivial
      · exact ih h.2 j hj
    | restart => exact False.elim h

theorem NonAdaptiveBodyK.noRestart {tainted : W → Prop} {body : List (Instruction I W Q)} {K : ℕ}
    (h : NonAdaptiveBodyK tainted body K) : ∀ i ∈ body, i ≠ .restart := by
  induction body generalizing tainted K with
  | nil => intro _ hi; cases hi
  | cons i rest ih =>
    cases i with
    | classical s =>
      cases s with
      | gate op a b res =>
        cases K with
        | zero => exact False.elim h
        | succ K' =>
          intro j hj; rcases List.mem_cons.1 hj with rfl | hj
          · intro h'; cases h'
          · exact ih h j hj
      | load _ _ _ => exact False.elim h
      | store _ _ _ => exact False.elim h
      | ask _ _ _ => exact False.elim h
    | gates _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · intro h'; cases h'
      · exact ih h.2 j hj
    | queries _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · intro h'; cases h'
      · exact ih h j hj
    | measure _ _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · intro h'; cases h'
      · exact ih h j hj
    | rename _ _ _ =>
      intro j hj; rcases List.mem_cons.1 hj with rfl | hj
      · intro h'; cases h'
      · exact ih h.2 j hj
    | restart => exact False.elim h

theorem IsMultiMeasurePostProc.isPurifiable {E : QuantumProgram I In Unit} {K : ℕ}
    (h : IsMultiMeasurePostProc E K) : IsPurifiable E := by
  obtain ⟨prelude, body, hna, heq⟩ := h
  exact ⟨prelude, body, hna.isPurifiable, heq⟩

theorem isOneCircuit_isMultiMeasureOnePhase {E : QuantumProgram I In Unit}
    (h : E.IsOneCircuit) : IsMultiMeasureOnePhase E := by
  obtain ⟨steps, circuit, answer, hrev, heq⟩ := h
  refine ⟨steps, circuit ++ [.measure 1 (fun _ => answer) (fun _ => E.output ())], ?_, ?_⟩
  · clear heq
    induction circuit with
    | nil => trivial
    | cons i rest ih =>
      have hi := hrev i List.mem_cons_self
      have hrest : ∀ j ∈ rest, j.Reversible := fun j hj => hrev j (List.mem_cons_of_mem _ hj)
      cases i with
      | gates _ _ => exact ⟨fun _ _ _ _ => not_false, ih hrest⟩
      | queries _ _ => exact ih hrest
      | rename _ _ _ => exact ⟨not_false, ih hrest⟩
      | classical _ => exact False.elim hi
      | measure _ _ _ => exact False.elim hi
      | restart => exact False.elim hi
  · rw [heq, List.append_assoc]

end AttackerHierarchy

section SSAPurification
variable {I : QuantumInterface} {W Q : Type} [Fintype Q] [DecidableEq Q]

/-- Deterministic unitary evaluation of a list of reversible instructions. -/
def evalCirc {Q' : Type} [DecidableEq Q'] (O : I.Oracles) (wires : Bits W) :
    List (Instruction I W Q') → Ket (Bits Q') → Ket (Bits Q')
  | [], Φ => Φ
  | .gates layer _ :: rest, Φ => evalCirc O wires rest (applyGates wires layer Φ)
  | .queries _ reg :: rest, Φ => evalCirc O wires rest (applyQueries (O I.hash) reg Φ)
  | .rename w a b :: rest, Φ => evalCirc O wires rest (applyRename (wires w) a b Φ)
  | _ :: rest, Φ => evalCirc O wires rest Φ

theorem evalCirc_append {Q' : Type} [DecidableEq Q'] (O : I.Oracles) (wires : Bits W)
    (c₁ c₂ : List (Instruction I W Q')) (Φ : Ket (Bits Q')) :
    evalCirc O wires (c₁ ++ c₂) Φ = evalCirc O wires c₂ (evalCirc O wires c₁ Φ) := by
  induction c₁ generalizing Φ with
  | nil => rfl
  | cons i rest ih => cases i <;> exact ih _

theorem mean_reversible_append {Q' : Type} [Fintype Q'] [DecidableEq Q']
    (O : I.Oracles) (f : State W → ℝ) {circ rest : List (Instruction I W Q')}
    (hrev : ∀ i ∈ circ, i.Reversible) (s : State W) (Φ : Ket (Bits Q')) :
    mean O f (circ ++ rest) s Φ = mean O f rest s (evalCirc O s.wires circ Φ) := by
  induction circ generalizing Φ with
  | nil => rfl
  | cons i l ih =>
    have hi := hrev i List.mem_cons_self
    have hl : ∀ j ∈ l, j.Reversible := fun j hj => hrev j (List.mem_cons_of_mem _ hj)
    cases i with
    | gates _ _ => exact ih hl _
    | queries _ _ => exact ih hl _
    | rename _ _ _ => exact ih hl _
    | classical _ => exact False.elim hi
    | measure _ _ _ => exact False.elim hi
    | restart => exact False.elim hi

theorem mean_prelude_append {Q' : Type} [Fintype Q'] [DecidableEq Q']
    (O : I.Oracles) (f : State W → ℝ) (prelude : List (Step I.toInterface W))
    (rest : List (Instruction I W Q')) (s : State W) (Φ : Ket (Bits Q')) :
    mean O f (prelude.map .classical ++ rest) s Φ =
      mean O f rest (prelude.foldl (Step.run O) s) Φ := by
  induction prelude generalizing s with
  | nil => rfl
  | cons step l ih => exact ih (step.run O s)

theorem longestPhase_noRestart {Q' : Type} (weight : Instruction I W Q' → ℕ) (d : ℕ)
    {l : List (Instruction I W Q')} (hno : ∀ i ∈ l, i ≠ .restart) :
    longestPhase weight d l = d + (l.map weight).sum := by
  induction l generalizing d with
  | nil => simp [longestPhase]
  | cons i rest ih =>
    have hi := hno i List.mem_cons_self
    have hrest : ∀ j ∈ rest, j ≠ .restart := fun j hj => hno j (List.mem_cons_of_mem _ hj)
    cases i with
    | restart => exact (hi rfl).elim
    | classical _ => simp only [longestPhase, List.map_cons, List.sum_cons]; rw [ih _ hrest]; omega
    | gates _ _ => simp only [longestPhase, List.map_cons, List.sum_cons]; rw [ih _ hrest]; omega
    | queries _ _ => simp only [longestPhase, List.map_cons, List.sum_cons]; rw [ih _ hrest]; omega
    | measure _ _ _ => simp only [longestPhase, List.map_cons, List.sum_cons]; rw [ih _ hrest]; omega
    | rename _ _ _ => simp only [longestPhase, List.map_cons, List.sum_cons]; rw [ih _ hrest]; omega

theorem longestPhase_oneCircuit {Q' : Type} (prelude : List (Step I.toInterface W))
    {circ : List (Instruction I W Q')} (hrev : ∀ i ∈ circ, i.Reversible)
    (q : Fin 1 → Q') (out : Fin 1 → W) :
    longestPhase Instruction.layers 0 (prelude.map .classical ++ circ ++ [.measure 1 q out]) =
      (circ.map Instruction.layers).sum + 1 := by
  have hno : ∀ i ∈ prelude.map .classical ++ circ ++ [.measure 1 q out], i ≠ .restart := by
    intro i hi
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi
    rcases hi with (⟨s, _, rfl⟩ | hi) | rfl
    · intro h; cases h
    · intro h; subst h; exact hrev .restart hi
    · intro h; cases h
  rw [longestPhase_noRestart _ _ hno, zero_add]
  simp only [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
  have hpre : (prelude.map (Instruction.layers (Q := Q') ∘ Instruction.classical)).sum = 0 := by
    clear hno
    induction prelude with
    | nil => rfl
    | cons _ _ ih => simp [Instruction.layers, ih]
  rw [hpre, zero_add]; rfl

/-- Purified qubit space: `B` banks of original qubits `Q`, plus `A` ancilla qubits
(ancilla `0` is reserved as the reusable clean scratch qubit for `exists_compileCtrlGate3`). -/
abbrev PQ (Q : Type) (B A : ℕ) : Type := (Fin B × Q) ⊕ Fin A

/-- Embed original qubits `Q` into bank `b : Fin B`. -/
def bankEmb {B A : ℕ} (b : Fin B) : Q ↪ PQ Q B A :=
  ⟨fun q => inl (b, q), fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').2⟩

/-- All purified qubits outside bank `b`. -/
abbrev Rest (Q : Type) (B A : ℕ) (b : Fin B) : Type :=
  { p : PQ Q B A // ∀ q : Q, p ≠ inl (b, q) }

/-- Combine bank-`b` basis state `x : Bits Q` with `r : Bits (Rest Q B A b)`. -/
def joinBank {B A : ℕ} (b : Fin B) (x : Bits Q) (r : Bits (Rest Q B A b)) : Bits (PQ Q B A)
  | inl (b', q) => if h : b' = b then x q else r ⟨inl (b', q), fun _ h' => h (Prod.mk.inj (inl.inj h')).1⟩
  | inr a => r ⟨inr a, fun _ h' => by cases h'⟩

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem joinBank_inl_eq {B A : ℕ} (b : Fin B) (x : Bits Q) (r : Bits (Rest Q B A b)) (q : Q) :
    joinBank b x r (inl (b, q)) = x q := by simp [joinBank]

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem joinBank_inl_ne {B A : ℕ} {b b' : Fin B} (hb : b' ≠ b) (x : Bits Q)
    (r : Bits (Rest Q B A b)) (q : Q) :
    joinBank b x r (inl (b', q)) = r ⟨inl (b', q), fun _ h' => hb (Prod.mk.inj (inl.inj h')).1⟩ := by
  simp [joinBank, hb]

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem joinBank_inr {B A : ℕ} (b : Fin B) (x : Bits Q) (r : Bits (Rest Q B A b)) (a : Fin A) :
    joinBank b x r (inr a) = r ⟨inr a, fun _ h' => by cases h'⟩ := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem joinBank_comp_bankEmb {B A : ℕ} (b : Fin B) (x : Bits Q) (r : Bits (Rest Q B A b)) :
    joinBank b x r ∘ bankEmb b = x := funext fun q => joinBank_inl_eq b x r q

/-- Canonical bijection splitting `Bits (PQ Q B A)` into bank `b` and `Rest b`. -/
def splitBank {B A : ℕ} (b : Fin B) : Bits (PQ Q B A) ≃ Bits Q × Bits (Rest Q B A b) where
  toFun z := (fun q => z (inl (b, q)), fun p => z p.1)
  invFun p := joinBank b p.1 p.2
  left_inv z := funext fun p => by
    rcases p with ⟨b', q⟩ | a
    · by_cases h : b' = b
      · subst h; simp
      · simp [h]
    · rfl
  right_inv p := by
    rcases p with ⟨x, r⟩
    ext q
    · simp
    · rcases q with ⟨⟨b', q'⟩ | a, hq⟩
      · have hb : b' ≠ b := fun h => hq q' (by rw [h])
        simp [hb]
      · rfl

omit [Fintype Q] [DecidableEq Q] in
theorem extend_bankEmb_joinBank {B A : ℕ} (b : Fin B) (y x : Bits Q) (r : Bits (Rest Q B A b)) :
    Function.extend (bankEmb b) y (joinBank b x r) = joinBank b y r := by
  funext p
  rcases p with ⟨b', q⟩ | a
  · by_cases h : b' = b
    · subst h
      have hq : (inl (b', q) : PQ Q B A) = bankEmb b' q := rfl
      rw [hq, (bankEmb b').injective.extend_apply, ← hq, joinBank_inl_eq]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨q', hq'⟩; exact h (Prod.mk.inj (inl.inj hq')).1.symm),
        joinBank_inl_ne h, joinBank_inl_ne h]
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨q', hq'⟩; cases hq'),
      joinBank_inr, joinBank_inr]

omit [Fintype Q] in
theorem update_inr_joinBank {B A : ℕ} (b : Fin B) (x : Bits Q) (r : Bits (Rest Q B A b))
    (a : Fin A) (v : Bit) :
    Function.update (joinBank b x r) (inr a) v =
      joinBank b x (Function.update r ⟨inr a, fun _ h => by cases h⟩ v) := by
  funext p
  rcases p with ⟨b', q⟩ | a'
  · by_cases h : b' = b
    · subst h; rw [Function.update_of_ne (by simp), joinBank_inl_eq, joinBank_inl_eq]
    · rw [Function.update_of_ne (by simp), joinBank_inl_ne h, joinBank_inl_ne h,
        Function.update_of_ne (by intro heq; cases congrArg Subtype.val heq)]
  · by_cases ha : a' = a
    · subst ha; rw [Function.update_self, joinBank_inr, Function.update_self]
    · rw [Function.update_of_ne (by intro h; exact ha (inr.inj h)), joinBank_inr, joinBank_inr,
        Function.update_of_ne (by intro h; exact ha (inr.inj (congrArg Subtype.val h)))]

/-- Bank-`b` slice of a purified ket `Φ` at fixed outside basis state `r : Bits (Rest Q B A b)`. -/
def slice {B A : ℕ} (b : Fin B) (r : Bits (Rest Q B A b)) (Φ : Ket (Bits (PQ Q B A))) : Ket (Bits Q) :=
  fun x => Φ (joinBank b x r)

/-- Classical wire value induced by prelude state `s₀`, SSA map `env`, and purified basis string `z`. -/
def wireOf {B A : ℕ} (s₀ : State W) (env : W → Option (Fin A)) (z : Bits (PQ Q B A)) (w : W) : Bit :=
  match env w with
  | none => s₀.wires w
  | some a => z (inr a)

/-- Classical state induced at outside configuration `r : Bits (Rest Q B A b)`. -/
def stateAt {B A : ℕ} (s₀ : State W) (env : W → Option (Fin A)) (b : Fin B)
    (r : Bits (Rest Q B A b)) : State W :=
  { s₀ with wires := fun w =>
      match env w with
      | none => s₀.wires w
      | some a => r ⟨inr a, fun _ h => by cases h⟩ }

omit [Fintype Q] [DecidableEq Q] in
theorem wireOf_joinBank {B A : ℕ} (s₀ : State W) (env : W → Option (Fin A)) (b : Fin B)
    (x : Bits Q) (r : Bits (Rest Q B A b)) (w : W) :
    wireOf s₀ env (joinBank b x r) w = (stateAt s₀ env b r).wires w := by
  unfold wireOf stateAt; dsimp only
  cases env w <;> rfl

/-- All SSA-allocated ancillas in `env` lie strictly in `[1, next)`. -/
def EnvBound {A : ℕ} (next : ℕ) (env : W → Option (Fin A)) : Prop :=
  ∀ w a, env w = some a → 1 ≤ a.val ∧ a.val < next

theorem EnvBound.mono {A : ℕ} {n₁ n₂ : ℕ} {env : W → Option (Fin A)} (hle : n₁ ≤ n₂)
    (h : EnvBound n₁ env) : EnvBound n₂ env :=
  fun w a hw => ⟨(h w a hw).1, lt_of_lt_of_le (h w a hw).2 hle⟩

/-- Cleanliness invariant on purified ket `Φ`: scratch ancilla `0`, all unallocated ancillas `≥ next`,
and all future banks `> bank` are `0` throughout the support of `Φ`. -/
def Clean {B A : ℕ} (bank next : ℕ) (Φ : Ket (Bits (PQ Q B A))) : Prop :=
  ∀ z : Bits (PQ Q B A), Φ z ≠ 0 →
    (∀ h0 : 0 < A, z (inr ⟨0, h0⟩) = 0) ∧
    (∀ a : Fin A, next ≤ a.val → z (inr a) = 0) ∧
    (∀ (b' : Fin B) (q : Q), bank < b'.val → z (inl (b', q)) = 0)

omit [Fintype Q] [DecidableEq Q] in
theorem Clean.mono_next {B A : ℕ} {bank n₁ n₂ : ℕ} {Φ : Ket (Bits (PQ Q B A))}
    (hle : n₁ ≤ n₂) (h : Clean bank n₁ Φ) : Clean bank n₂ Φ :=
  fun z hz => ⟨(h z hz).1, fun a ha => (h z hz).2.1 a (le_trans hle ha), (h z hz).2.2⟩

omit [Fintype Q] [DecidableEq Q] in
theorem Clean.mono_bank {B A : ℕ} {b₁ b₂ next : ℕ} {Φ : Ket (Bits (PQ Q B A))}
    (hle : b₁ ≤ b₂) (h : Clean b₁ next Φ) : Clean b₂ next Φ :=
  fun z hz => ⟨(h z hz).1, (h z hz).2.1, fun b' q hb => (h z hz).2.2 b' q (lt_of_le_of_lt hle hb)⟩

omit [Fintype Q] [DecidableEq Q] in
theorem clean_zeroState {B A : ℕ} : Clean (Q := Q) (B := B) (A := A) 0 1 zeroState := by
  intro z hz
  have hz0 : z = 0 := by_contra fun h => hz (ite_eq_right h)
  subst hz0
  exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **Universal Fresh-Ancilla Write Lemma (`sum_slice_fresh_write`):**
Writing ANY `Rest b`-dependent bit `h_dep r` (independent of `a`) onto a clean ancilla `a` (`1 ≤ a`,
`next ≤ a`) preserves `Clean` (advancing `next` to `max next (a.val + 1)`), sets `z (inr a) = h_dep r`
on the entire support of `Φ₁`, and leaves `∑ r, G (stateAt s₀ env b r) (slice b r Φ)` INVARIANT! -/
theorem sum_slice_fresh_write {B A : ℕ} {bank next : ℕ} (b : Fin B) (a : Fin A)
    (ha1 : 1 ≤ a.val) (hanext : next ≤ a.val)
    (h_dep : Bits (Rest Q B A b) → Bit)
    (hindep : ∀ r v, h_dep (Function.update r ⟨inr a, fun _ h => by cases h⟩ v) = h_dep r)
    (s₀ : State W) (env : W → Option (Fin A)) (henv : EnvBound next env)
    (Φ Φ₁ : Ket (Bits (PQ Q B A))) (hclean : Clean bank next Φ)
    (hΦ₁ : ∀ z, Φ₁ z = Φ (Function.update z (inr a) (z (inr a) + h_dep (splitBank b z).2))) :
    Clean bank (max next (a.val + 1)) Φ₁ ∧
    (∀ z, Φ₁ z ≠ 0 → z (inr a) = h_dep (splitBank b z).2) ∧
    (∀ G : State W → Ket (Bits Q) → ℝ,
      ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ₁) =
      ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ)) := by
  let ra : Rest Q B A b := ⟨inr a, fun _ h => by cases h⟩
  have hclean₁ : Clean bank (max next (a.val + 1)) Φ₁ := by
    intro z hz
    rw [hΦ₁] at hz
    obtain ⟨h0, hge, hbk⟩ := hclean _ hz
    refine ⟨fun hA => ?_, fun a' ha' => ?_, fun b' q hb' => ?_⟩
    · have hne : (inr ⟨0, hA⟩ : PQ Q B A) ≠ inr a := fun h => by
        have := congrArg Fin.val (inr.inj h); dsimp at this; omega
      simpa [Function.update_of_ne hne] using h0 hA
    · have hne : (inr a' : PQ Q B A) ≠ inr a := fun h => by
        have := congrArg Fin.val (inr.inj h); omega
      have hge' : next ≤ a'.val := le_trans (le_max_left _ _) ha'
      simpa [Function.update_of_ne hne] using hge a' hge'
    · simpa [Function.update_of_ne (by simp : (inl (b', q) : PQ Q B A) ≠ inr a)] using hbk b' q hb'
  have hval₁ : ∀ z, Φ₁ z ≠ 0 → z (inr a) = h_dep (splitBank b z).2 := by
    intro z hz
    rw [hΦ₁] at hz
    have h0 := (hclean _ hz).2.1 a hanext
    rw [Function.update_self] at h0
    have hadd := congrArg (· + h_dep (splitBank b z).2) h0
    rwa [add_assoc, ZModModule.add_self, add_zero, zero_add] at hadd
  refine ⟨hclean₁, hval₁, fun G => ?_⟩
  let τ : Bits (Rest Q B A b) ≃ Bits (Rest Q B A b) :=
    { toFun := fun r => Function.update r ra (r ra + h_dep r)
      invFun := fun r => Function.update r ra (r ra + h_dep r)
      left_inv := fun r => funext fun p => by
        by_cases hp : p = ra
        · subst hp; simp [ra, hindep, add_assoc, ZModModule.add_self]
        · simp [Function.update_of_ne hp]
      right_inv := fun r => funext fun p => by
        by_cases hp : p = ra
        · subst hp; simp [ra, hindep, add_assoc, ZModModule.add_self]
        · simp [Function.update_of_ne hp] }
  have hslice (r : Bits (Rest Q B A b)) : slice b r Φ₁ = slice b (τ r) Φ := by
    funext x
    unfold slice
    rw [hΦ₁]
    have hsp : (splitBank b (joinBank b x r)).2 = r := congrArg Prod.snd ((splitBank b).right_inv (x, r))
    rw [hsp, joinBank_inr, update_inr_joinBank]
    rfl
  have hstate (r : Bits (Rest Q B A b)) : stateAt s₀ env b (τ r) = stateAt s₀ env b r := by
    unfold stateAt
    congr 1; funext w
    cases hw : env w with
    | none => rfl
    | some a' =>
      have hne : (⟨inr a', fun _ h => by cases h⟩ : Rest Q B A b) ≠ ra := fun h => by
        have := congrArg Fin.val (inr.inj (congrArg Subtype.val h))
        have := (henv w a' hw).2; omega
      exact Function.update_of_ne hne ..
  calc ∑ r, G (stateAt s₀ env b r) (slice b r Φ₁)
      = ∑ r, G (stateAt s₀ env b (τ r)) (slice b (τ r) Φ) :=
        Finset.sum_congr rfl fun r _ => by rw [hslice r, hstate r]
    _ = ∑ r, G (stateAt s₀ env b r) (slice b r Φ) :=
        τ.sum_comp (fun r => G (stateAt s₀ env b r) (slice b r Φ))

/-- Ancilla count upper bound for a single instruction (excluding scratch `0` and final output `a_out`). -/
def instAnc [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] : Instruction I W Q → ℕ
  | .gates layer _ => (layer.map fun g => g.1.length + 1).sum
  | .queries _ _ => 0
  | .measure n _ _ => n
  | .rename .. => 0
  | .restart => 0
  | .classical (.gate ..) => 3
  | .classical (.ask ..) => Fintype.card (I.Query I.hash) + Fintype.card (I.Answer I.hash)
  | .classical (.load ..) | .classical (.store ..) => 0

def ancNeeded [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (body : List (Instruction I W Q)) : ℕ :=
  (body.map instAnc).sum

def countRestarts : List (Instruction I W Q) → ℕ
  | [] => 0
  | .restart :: rest => countRestarts rest + 1
  | _ :: rest => countRestarts rest

omit [Fintype Q] in
/-- Helper: `applyGates` for a mapped non-adaptive layer acts slice-by-slice on bank `b`. -/
private theorem slice_applyGates_map {B A : ℕ} (b : Fin B) (wires : Bits W)
    (layer : List (List W × Gate Q)) (Φ : Ket (Bits (PQ Q B A))) (r : Bits (Rest Q B A b)) :
    slice b r (applyGates wires (layer.map fun g => (g.1, Gate.mapQubits (bankEmb b) g.2)) Φ) =
      applyGates wires layer (slice b r Φ) := by
  induction layer generalizing Φ with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, applyGates, List.foldl_cons]
    have hstep : slice b r (if ∀ w ∈ g.1, wires w = 1 then (Gate.mapQubits (bankEmb b) g.2).apply Φ else Φ) =
        if ∀ w ∈ g.1, wires w = 1 then g.2.apply (slice b r Φ) else slice b r Φ := by
      by_cases hc : ∀ w ∈ g.1, wires w = 1
      · rw [ite_eq_left hc, ite_eq_left hc]
        funext x
        unfold slice Gate.apply Gate.mapQubits
        refine Finset.sum_congr rfl fun y _ => ?_
        have hcomp : joinBank b x r ∘ (g.2.qubits.trans (bankEmb b)) = x ∘ g.2.qubits := by
          funext i; exact joinBank_inl_eq b x r (g.2.qubits i)
        have hext : Function.extend (g.2.qubits.trans (bankEmb b)) y (joinBank b x r) =
            joinBank b (Function.extend g.2.qubits y x) r := by
          funext p
          rcases p with ⟨b', q⟩ | a
          · by_cases hb' : b' = b
            · subst hb'
              rw [joinBank_inl_eq]
              by_cases hmem : ∃ i, g.2.qubits i = q
              · obtain ⟨i, rfl⟩ := hmem
                have hi : (inl (b', g.2.qubits i) : PQ Q B A) = (g.2.qubits.trans (bankEmb b')) i := rfl
                rw [hi, (g.2.qubits.trans (bankEmb b')).injective.extend_apply,
                  g.2.qubits.injective.extend_apply]
              · rw [Function.extend_apply' _ _ _ (by
                    rintro ⟨i, hi⟩; exact hmem ⟨i, (Prod.mk.inj (inl.inj hi)).2⟩),
                  Function.extend_apply' _ _ _ hmem, joinBank_inl_eq]
            · rw [Function.extend_apply' _ _ _ (by
                  rintro ⟨i, hi⟩; exact hb' (Prod.mk.inj (inl.inj hi)).1.symm),
                joinBank_inl_ne hb', joinBank_inl_ne hb']
          · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; cases hi),
              joinBank_inr, joinBank_inr]
        rw [hcomp, hext]
      · rw [ite_eq_right hc, ite_eq_right hc]
    exact (ih _).trans (by rw [hstep]; rfl)

omit [Fintype Q] [DecidableEq Q] in
/-- Helper: applying a single bank-`b` gate preserves `Clean bank next`. -/
private theorem clean_mapGate_apply {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (g : Gate Q) (Φ : Ket (Bits (PQ Q B A))) (hclean : Clean bank next Φ) :
    Clean bank next ((Gate.mapQubits (bankEmb b) g).apply Φ) := by
  intro z hz
  unfold Gate.apply Gate.mapQubits at hz
  have hex : ∃ y, Φ (Function.extend (g.qubits.trans (bankEmb b)) y z) ≠ 0 := by
    by_contra hall; push Not at hall; apply hz
    exact Finset.sum_eq_zero fun y _ => by rw [hall y, mul_zero]
  obtain ⟨y, hy⟩ := hex
  obtain ⟨h0, hge, hbk⟩ := hclean _ hy
  refine ⟨fun hA => ?_, fun a ha => ?_, fun b' q hb' => ?_⟩
  · have h := h0 hA
    have hnot : ¬ ∃ i, (g.qubits.trans (bankEmb b)) i = inr ⟨0, hA⟩ := by rintro ⟨i, hi⟩; cases hi
    rwa [Function.extend_apply' _ _ _ hnot] at h
  · have h := hge a ha
    have hnot : ¬ ∃ i, (g.qubits.trans (bankEmb b)) i = inr a := by rintro ⟨i, hi⟩; cases hi
    rwa [Function.extend_apply' _ _ _ hnot] at h
  · have hne : b' ≠ b := fun h => by subst h; omega
    have h := hbk b' q hb'
    have hnot : ¬ ∃ i, (g.qubits.trans (bankEmb (A := A) b)) i = inl (b', q) := by
      rintro ⟨i, hi⟩; exact hne (Prod.mk.inj (inl.inj hi)).1.symm
    rwa [Function.extend_apply' _ _ _ hnot] at h

omit [Fintype Q] [DecidableEq Q] in
/-- Helper: applying a mapped layer of bank-`b` gates preserves `Clean bank next`. -/
private theorem clean_applyGates_map {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (wires : Bits W) (layer : List (List W × Gate Q)) (Φ : Ket (Bits (PQ Q B A)))
    (hclean : Clean bank next Φ) :
    Clean bank next (applyGates wires (layer.map fun g => (g.1, Gate.mapQubits (bankEmb b) g.2)) Φ) := by
  induction layer generalizing Φ with
  | nil => exact hclean
  | cons g rest ih =>
    simp only [List.map_cons, applyGates, List.foldl_cons]
    refine ih _ ?_
    split_ifs
    · exact clean_mapGate_apply b hb g.2 Φ hclean
    · exact hclean

omit [Fintype Q] in
/-- Step 1: Compile `.queries n reg`. -/
private theorem step_queries {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (n : ℕ) (reg : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) :
    ∃ snip : List (Instruction I W (PQ Q B A)),
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum = n ∧
      (snip.map Instruction.gateCount).sum = n * I.cost I.hash ∧
      (snip.map Instruction.layers).sum = (if n = 0 then 0 else I.hashLayers) ∧
      ∀ (O : I.Oracles) (s₀ : State W) (_env : W → Option (Fin A))
        (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next Φ₁ ∧
        (∀ r : Bits (Rest Q B A b), slice b r Φ₁ = applyQueries (O I.hash) reg (slice b r Φ)) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨[], (fun _ h => by cases h), rfl, by simp, rfl, fun O s₀ _env Φ hclean => ⟨hclean, fun r => ?_⟩⟩
    funext x
    unfold slice applyQueries
    have hext : Function.extend reg
        (fun p : Fin 0 × (I.Query I.hash ⊕ I.Answer I.hash) =>
          ((0 : Bits (I.Query I.hash)) ⧺ O I.hash fun a => x (reg (p.1, inl a))) p.2) 0 = 0 := by
      funext q
      exact Function.extend_apply' _ _ _ (by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i)
    rw [hext, add_zero]; rfl
  · refine ⟨[.queries n (reg.trans (bankEmb b))], fun i hi => by
        rw [List.mem_singleton.1 hi]; trivial, by simp [Instruction.classicalCost],
      by simp [Instruction.gateCount], by simp [Instruction.layers, hn],
      fun O s₀ _env Φ hclean => ?_⟩
    have hstep (z : Bits (PQ Q B A)) :
        answered (O I.hash) (reg.trans (bankEmb b)) z =
          joinBank b (answered (O I.hash) reg (splitBank b z).1) (splitBank b z).2 := by
      funext p
      rcases p with ⟨b', q⟩ | a
      · by_cases hb' : b' = b
        · subst hb'
          rw [joinBank_inl_eq]
          unfold answered
          simp only [Pi.add_apply]
          congr 1
          by_cases hmem : ∃ idx, reg idx = q
          · obtain ⟨idx, rfl⟩ := hmem
            have hidx : (inl (b', reg idx) : PQ Q B A) = (reg.trans (bankEmb b')) idx := rfl
            rw [hidx, (reg.trans (bankEmb b')).injective.extend_apply, reg.injective.extend_apply]
            rfl
          · rw [Function.extend_apply' _ _ _ (by
                rintro ⟨idx, hidx⟩; exact hmem ⟨idx, (Prod.mk.inj (inl.inj hidx)).2⟩),
              Function.extend_apply' _ _ _ hmem]; rfl
        · rw [joinBank_inl_ne hb']
          unfold answered
          simp only [Pi.add_apply]
          rw [Function.extend_apply' _ _ _ (by
              rintro ⟨idx, hidx⟩; exact hb' (Prod.mk.inj (inl.inj hidx)).1.symm), Pi.zero_apply, add_zero]
          rfl
      · rw [joinBank_inr]
        unfold answered
        simp only [Pi.add_apply]
        rw [Function.extend_apply' _ _ _ (by rintro ⟨idx, hidx⟩; cases hidx),
          Pi.zero_apply, add_zero]
        rfl
    constructor
    · intro z hz
      simp only [evalCirc, applyQueries_apply, hstep] at hz
      obtain ⟨h0, hge, hbk⟩ := hclean _ hz
      refine ⟨fun hA => ?_, fun a ha => ?_, fun b' q hb' => ?_⟩
      · simpa [joinBank_inr, splitBank] using h0 hA
      · simpa [joinBank_inr, splitBank] using hge a ha
      · have hne : b' ≠ b := fun h => by subst h; omega
        simpa [joinBank_inl_ne hne, splitBank] using hbk b' q hb'
    · intro r; funext x
      simp only [slice, evalCirc, applyQueries_apply, hstep]
      have hsp := (splitBank b).right_inv (x, r)
      have h1 : (splitBank b (joinBank b x r)).1 = x := congrArg Prod.fst hsp
      have h2 : (splitBank b (joinBank b x r)).2 = r := congrArg Prod.snd hsp
      rw [h1, h2]

omit [Fintype Q] in
/-- Step 2: Compile `.rename w p q`. -/
private theorem step_rename {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (env : W → Option (Fin A)) (w : W) (p q : Q) :
    ∃ snip : List (Instruction I W (PQ Q B A)),
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤ 1 ∧
      (snip.map Instruction.gateCount).sum ≤ (if env w = none then 0 else 1) ∧
      (snip.map Instruction.layers).sum ≤ (if env w = none then 0 else 1) ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next Φ₁ ∧
        (∀ r : Bits (Rest Q B A b),
          slice b r Φ₁ = applyRename ((stateAt s₀ env b r).wires w) p q (slice b r Φ)) := by
  cases hw : env w with
  | none =>
    refine ⟨[.rename w (inl (b, p)) (inl (b, q))], fun i hi => by
        rw [List.mem_singleton.1 hi]; trivial, by simp [Instruction.classicalCost],
      by simp [Instruction.gateCount], by simp [Instruction.layers],
      fun O s₀ Φ hclean => ?_⟩
    have hsw (x : Bits Q) (r : Bits (Rest Q B A b)) :
        joinBank b x r ∘ Equiv.swap (inl (b, p)) (inl (b, q)) = joinBank b (x ∘ Equiv.swap p q) r := by
      funext u
      rcases u with ⟨b', q'⟩ | a
      · by_cases hb' : b' = b
        · subst hb'
          simp only [Function.comp_apply, joinBank_inl_eq]
          by_cases hqp : q' = p
          · subst hqp; simp
          · by_cases hqq : q' = q
            · subst hqq; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hqp]) (by simp [hqq]),
                Equiv.swap_apply_of_ne_of_ne hqp hqq, joinBank_inl_eq]
        · simp only [Function.comp_apply, joinBank_inl_ne hb']
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [hb']) (by simp [hb']), joinBank_inl_ne hb']
      · simp only [Function.comp_apply, joinBank_inr]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), joinBank_inr]
    constructor
    · intro z hz
      simp only [evalCirc, applyRename] at hz
      by_cases hc : s₀.wires w = 1
      · rw [ite_eq_left hc] at hz
        obtain ⟨h0, hge, hbk⟩ := hclean _ hz
        refine ⟨fun hA => ?_, fun a ha => ?_, fun b' q' hb' => ?_⟩
        · have h := h0 hA; simp only [Function.comp_apply] at h
          rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
        · have h := hge a ha; simp only [Function.comp_apply] at h
          rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
        · have hne : b' ≠ b := fun h => by subst h; omega
          have h := hbk b' q' hb'; simp only [Function.comp_apply] at h
          rwa [Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])] at h
      · rw [ite_eq_right hc] at hz; exact hclean z hz
    · intro r; funext x
      have hwr : (stateAt s₀ env b r).wires w = s₀.wires w := by simp [stateAt, hw]
      rw [hwr]
      simp only [slice, evalCirc, applyRename]
      by_cases hc : s₀.wires w = 1
      · rw [ite_eq_left hc, ite_eq_left hc, hsw]
      · rw [ite_eq_right hc, ite_eq_right hc]; rfl
  | some anc =>
    by_cases hpq : p = q
    · subst hpq
      refine ⟨[], (fun _ h => by cases h), by simp, by simp, by simp,
        fun O s₀ Φ hclean => ⟨hclean, fun r => ?_⟩⟩
      funext x; unfold applyRename; simp [evalCirc]
    · have h1 : (inr anc : PQ Q B A) ≠ inl (b, p) := by simp
      have h2 : (inr anc : PQ Q B A) ≠ inl (b, q) := by simp
      have h3 : (inl (b, p) : PQ Q B A) ≠ inl (b, q) := fun h => hpq (Prod.mk.inj (inl.inj h)).2
      let fg := fredkinGate (inr anc) (inl (b, p)) (inl (b, q)) h1 h2 h3
      refine ⟨[.gates [([], fg)] (List.pairwise_singleton _ _)],
        fun i hi => by rw [List.mem_singleton.1 hi]; trivial,
        by simp [Instruction.classicalCost], by simp [Instruction.gateCount],
        by simp [Instruction.layers], fun O s₀ Φ hclean => ?_⟩
      have heval (z : Bits (PQ Q B A)) :
          evalCirc O s₀.wires [.gates [([], fg)] (List.pairwise_singleton _ _)] Φ z =
            if z (inr anc) = 1 then Φ (z ∘ Equiv.swap (inl (b, p)) (inl (b, q))) else Φ z := by
        simp only [evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, ite_true]
        exact fredkinGate_apply _ _ _ h1 h2 h3 Φ z
      have hsw (x : Bits Q) (r : Bits (Rest Q B A b)) :
          joinBank b x r ∘ Equiv.swap (inl (b, p)) (inl (b, q)) = joinBank b (x ∘ Equiv.swap p q) r := by
        funext u
        rcases u with ⟨b', q'⟩ | a
        · by_cases hb' : b' = b
          · subst hb'
            simp only [Function.comp_apply, joinBank_inl_eq]
            by_cases hqp : q' = p
            · subst hqp; simp
            · by_cases hqq : q' = q
              · subst hqq; simp
              · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hqp]) (by simp [hqq]),
                  Equiv.swap_apply_of_ne_of_ne hqp hqq, joinBank_inl_eq]
          · simp only [Function.comp_apply, joinBank_inl_ne hb']
            rw [Equiv.swap_apply_of_ne_of_ne (by simp [hb']) (by simp [hb']), joinBank_inl_ne hb']
        · simp only [Function.comp_apply, joinBank_inr]
          rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), joinBank_inr]
      constructor
      · intro z hz
        rw [heval] at hz
        by_cases hc : z (inr anc) = 1
        · rw [ite_eq_left hc] at hz
          obtain ⟨h0, hge, hbk⟩ := hclean _ hz
          refine ⟨fun hA => ?_, fun a ha => ?_, fun b' q' hb' => ?_⟩
          · have h := h0 hA; simp only [Function.comp_apply] at h
            rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
          · have h := hge a ha; simp only [Function.comp_apply] at h
            rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at h
          · have hne : b' ≠ b := fun h => by subst h; omega
            have h := hbk b' q' hb'; simp only [Function.comp_apply] at h
            rwa [Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])] at h
        · rw [ite_eq_right hc] at hz; exact hclean z hz
      · intro r; funext x
        have hwr : (stateAt s₀ env b r).wires w = r ⟨inr anc, fun _ h => by cases h⟩ := by simp [stateAt, hw]
        rw [hwr]
        simp only [slice, heval, joinBank_inr, applyRename]
        by_cases hc : r ⟨inr anc, fun _ h => by cases h⟩ = 1
        · simp only [hc, ite_true, hsw]
        · simp only [hc, ite_false]; rfl

/-- Helper: load a wire `w` into an ancilla qubit (reusing `a` if `env w = some a`, or allocating
1 clean ancilla `next` and emitting `([w], pauliXGate (inr a_new))` if `env w = none`). -/
private theorem load_wire_to_anc {B A : ℕ} {bank next : ℕ} (b : Fin B)
    (hnext1 : 1 ≤ next) (hfit : next + 1 ≤ A) (env : W → Option (Fin A)) (henv : EnvBound next env)
    (w : W) :
    ∃ (snip : List (Instruction I W (PQ Q B A))) (a_w : Fin A) (next₁ : ℕ),
      next ≤ next₁ ∧ next₁ ≤ next + 1 ∧ 1 ≤ a_w.val ∧ a_w.val < next₁ ∧
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤ 2 ∧
      (snip.map Instruction.gateCount).sum ≤ 1 ∧
      (snip.map Instruction.layers).sum ≤ 1 ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next₁ Φ₁ ∧
        (∀ z, Φ₁ z ≠ 0 → ∃ z', Φ z' ≠ 0 ∧ ∀ a' : Fin A, a'.val < next → z' (inr a') = z (inr a')) ∧
        (∀ z, Φ₁ z ≠ 0 → z (inr a_w) = wireOf s₀ env z w) ∧
        (∀ G : State W → Ket (Bits Q) → ℝ,
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ₁) =
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ)) := by
  cases hw : env w with
  | some a =>
    refine ⟨[], a, next, le_rfl, by omega, (henv w a hw).1, (henv w a hw).2,
      (fun _ h => by cases h), by simp, by simp, by simp,
      fun O s₀ Φ hclean => ⟨hclean, fun z hz => ⟨z, hz, fun _ _ => rfl⟩,
        fun z _ => by simp [wireOf, hw], fun _ => rfl⟩⟩
  | none =>
    let a_new : Fin A := ⟨next, by omega⟩
    let snip : List (Instruction I W (PQ Q B A)) :=
      [.gates [([w], pauliXGate (inr a_new))] (List.pairwise_singleton _ _)]
    refine ⟨snip, a_new, next + 1, by omega, le_rfl, by dsimp [a_new]; omega, by dsimp [a_new]; omega,
      fun i hi => by rw [List.mem_singleton.1 hi]; trivial,
      by simp [snip, Instruction.classicalCost], by simp [snip, Instruction.gateCount],
      by simp [snip, Instruction.layers], fun O s₀ Φ hclean => ?_⟩
    have hΦ₁ (z : Bits (PQ Q B A)) :
        evalCirc O s₀.wires snip Φ z =
          Φ (Function.update z (inr a_new) (z (inr a_new) + s₀.wires w)) := by
      simp only [snip, evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.mem_singleton,
        forall_eq]
      rcases bit_eq_zero_or_one (s₀.wires w) with h0 | h1
      · rw [ite_eq_right (by rw [h0]; exact zero_ne_one), h0, add_zero, Function.update_eq_self]
      · rw [ite_eq_left h1, h1, pauliXGate_apply]
    have hfw := sum_slice_fresh_write b a_new (by dsimp [a_new]; omega) (by dsimp [a_new]; omega)
      (fun _ => s₀.wires w) (fun _ _ => rfl) s₀ env henv Φ (evalCirc O s₀.wires snip Φ) hclean hΦ₁
    have hmax : max next (a_new.val + 1) = next + 1 := by dsimp [a_new]; omega
    rw [hmax] at hfw
    refine ⟨hfw.1, fun z hz => ?_, fun z hz => by simpa [wireOf, hw] using hfw.2.1 z hz, hfw.2.2⟩
    refine ⟨Function.update z (inr a_new) (z (inr a_new) + s₀.wires w), by rwa [← hΦ₁], fun a' ha' => ?_⟩
    have hne : (inr a' : PQ Q B A) ≠ inr a_new := fun h => by
      have := congrArg Fin.val (inr.inj h); dsimp [a_new] at this; omega
    exact Function.update_of_ne hne ..

/-- Step 3: Compile `.classical (.gate op wa wb res)`. -/
private theorem step_classical_gate {B A : ℕ} {bank next : ℕ} (b : Fin B)
    (hnext1 : 1 ≤ next) (hfit : next + 3 ≤ A) (env : W → Option (Fin A)) (henv : EnvBound next env)
    (op : Bit → Bit → Bit) (wa wb res : W) :
    ∃ (snip : List (Instruction I W (PQ Q B A))) (env₁ : W → Option (Fin A)) (next₁ : ℕ),
      next ≤ next₁ ∧ next₁ ≤ next + 3 ∧ EnvBound next₁ env₁ ∧
      (∀ w, env₁ w ≠ none → env w ≠ none ∨ w = res) ∧
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤ 5 ∧
      (snip.map Instruction.gateCount).sum ≤ 3 ∧
      (snip.map Instruction.layers).sum ≤ 3 ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next₁ Φ₁ ∧
        (∀ G : State W → Ket (Bits Q) → ℝ, (∀ s, G s 0 = 0) →
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env₁ b r) (slice b r Φ₁) =
          ∑ r : Bits (Rest Q B A b), G ((Step.gate op wa wb res).run O (stateAt s₀ env b r)) (slice b r Φ)) := by
  obtain ⟨sA, ancA, n1, hn01, hn1, haA1, haAlt, hrevA, hcA, hgA, hlA, hsemA⟩ :=
    load_wire_to_anc (Q := Q) b hnext1 (by omega) env henv wa
  have henv1 : EnvBound n1 env := henv.mono hn01
  obtain ⟨sB, ancB, n2, hn12, hn2, haB1, haBlt, hrevB, hcB, hgB, hlB, hsemB⟩ :=
    load_wire_to_anc (Q := Q) b (by omega) (by omega) env henv1 wb
  let ancR : Fin A := ⟨n2, by omega⟩
  have hneAR : (inr ancA : PQ Q B A) ≠ inr ancR := fun h => by
    have := congrArg Fin.val (inr.inj h); dsimp [ancR] at this; omega
  have hneBR : (inr ancB : PQ Q B A) ≠ inr ancR := fun h => by
    have := congrArg Fin.val (inr.inj h); dsimp [ancR] at this; omega
  let gOp : Gate (PQ Q B A) :=
    if hAB : ancA = ancB then opGate2 op (inr ancA) (inr ancR) hneAR
    else opGate3 op (inr ancA) (inr ancB) (inr ancR) (fun h => hAB (inr.inj h)) hneAR hneBR
  let sR : List (Instruction I W (PQ Q B A)) := [.gates [([], gOp)] (List.pairwise_singleton _ _)]
  let snip := sA ++ sB ++ sR
  let env₁ := Function.update env res (some ancR)
  refine ⟨snip, env₁, n2 + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
  · intro w a hw
    by_cases hwr : w = res
    · subst hwr; simp only [env₁, Function.update_self, Option.some.injEq] at hw; subst hw
      dsimp [ancR]; omega
    · dsimp only [env₁] at hw; rw [Function.update_of_ne hwr] at hw
      exact ⟨(henv w a hw).1, lt_of_lt_of_le (henv w a hw).2 (by omega)⟩
  · intro w hw
    by_cases hwr : w = res
    · exact .inr hwr
    · left; simpa [env₁, Function.update_of_ne hwr] using hw
  · intro i hi
    simp only [snip, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact hrevA i hi
    · exact hrevB i hi
    · rw [List.mem_singleton.1 hi]; trivial
  · simp only [snip, List.map_append, List.sum_append, sR, List.sum_singleton,
      Instruction.classicalCost, List.map_cons, List.map_nil, List.length_nil, zero_add]
    omega
  · simp only [snip, List.map_append, List.sum_append, sR, List.map_singleton, List.sum_singleton,
      Instruction.gateCount, List.length_singleton]
    omega
  · simp only [snip, List.map_append, List.sum_append, sR, List.map_singleton, List.sum_singleton,
      Instruction.layers]
    omega
  · obtain ⟨hcleanA, _, hvalA, hsumA⟩ := hsemA O s₀ Φ hclean
    set ΦA := evalCirc O s₀.wires sA Φ
    obtain ⟨hcleanB, hpresB, hvalB, hsumB⟩ := hsemB O s₀ ΦA hcleanA
    set ΦB := evalCirc O s₀.wires sB ΦA
    have hΦ_eq : evalCirc O s₀.wires snip Φ = evalCirc O s₀.wires sR ΦB := by
      simp only [snip, evalCirc_append, ΦB, ΦA]
    rw [hΦ_eq]
    have hvalA_B : ∀ z, ΦB z ≠ 0 → z (inr ancA) = wireOf s₀ env z wa := by
      intro z hz
      obtain ⟨z', hz', hsame⟩ := hpresB z hz
      have h1 := hvalA z' hz'
      rw [hsame ancA haAlt] at h1
      refine h1.trans ?_
      unfold wireOf
      cases hwa : env wa with
      | none => rfl
      | some a => exact hsame a (lt_of_lt_of_le (henv wa a hwa).2 hn01)
    let h_dep : Bits (Rest Q B A b) → Bit := fun r =>
      op (r ⟨inr ancA, fun _ h => by cases h⟩) (r ⟨inr ancB, fun _ h => by cases h⟩)
    have hindep : ∀ r v, h_dep (Function.update r ⟨inr ancR, fun _ h => by cases h⟩ v) = h_dep r := by
      intro r v
      dsimp only [h_dep]
      rw [Function.update_of_ne (fun h => hneAR (congrArg Subtype.val h)),
          Function.update_of_ne (fun h => hneBR (congrArg Subtype.val h))]
    have hΦR (z : Bits (PQ Q B A)) :
        evalCirc O s₀.wires sR ΦB z =
          ΦB (Function.update z (inr ancR) (z (inr ancR) + h_dep (splitBank b z).2)) := by
      simp only [sR, evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, ite_true, gOp]
      split_ifs with hAB
      · rw [opGate2_apply]; subst hAB; rfl
      · rw [opGate3_apply]; rfl
    have henv2 : EnvBound n2 env := henv.mono (le_trans hn01 hn12)
    have hfw := sum_slice_fresh_write b ancR (by dsimp [ancR]; omega) (by dsimp [ancR]; omega)
      h_dep hindep s₀ env henv2 ΦB (evalCirc O s₀.wires sR ΦB) hcleanB hΦR
    have hmax : max n2 (ancR.val + 1) = n2 + 1 := by dsimp [ancR]; omega
    rw [hmax] at hfw
    refine ⟨hfw.1, fun G hG0 => ?_⟩
    set Φ₁ := evalCirc O s₀.wires sR ΦB
    have hstep_r (r : Bits (Rest Q B A b)) :
        G (stateAt s₀ env₁ b r) (slice b r Φ₁) =
        G ((Step.gate op wa wb res).run O (stateAt s₀ env b r)) (slice b r Φ₁) := by
      by_cases h0 : slice b r Φ₁ = 0
      · rw [h0, hG0, hG0]
      · have hex : ∃ x, Φ₁ (joinBank b x r) ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (funext hall)
        obtain ⟨x, hx⟩ := hex
        have hrR : r ⟨inr ancR, fun _ h => by cases h⟩ = h_dep r := by
          have := hfw.2.1 (joinBank b x r) hx
          have hsp : (splitBank b (joinBank b x r)).2 = r := congrArg Prod.snd ((splitBank b).right_inv (x, r))
          rwa [joinBank_inr, hsp] at this
        have hxB : ΦB (Function.update (joinBank b x r) (inr ancR) (r ⟨inr ancR, fun _ h => by cases h⟩ + h_dep r)) ≠ 0 := by
          have hsp : (splitBank b (joinBank b x r)).2 = r := congrArg Prod.snd ((splitBank b).right_inv (x, r))
          have h1 := hΦR (joinBank b x r)
          rw [joinBank_inr, hsp] at h1
          rwa [← h1]
        have hrA : r ⟨inr ancA, fun _ h => by cases h⟩ = (stateAt s₀ env b r).wires wa := by
          have h1 := hvalA_B _ hxB
          rw [Function.update_of_ne hneAR, joinBank_inr] at h1
          refine h1.trans ?_
          unfold wireOf stateAt; dsimp only
          cases hwa : env wa with
          | none => rfl
          | some a =>
            have hne : (inr a : PQ Q B A) ≠ inr ancR := fun h => by
              have h1 := congrArg Fin.val (inr.inj h); have h2 := (henv2 wa a hwa).2; dsimp [ancR] at h1; omega
            dsimp only
            rw [Function.update_of_ne hne, joinBank_inr]
        have hrB : r ⟨inr ancB, fun _ h => by cases h⟩ = (stateAt s₀ env b r).wires wb := by
          have h1 := hvalB _ hxB
          rw [Function.update_of_ne hneBR, joinBank_inr] at h1
          refine h1.trans ?_
          unfold wireOf stateAt; dsimp only
          cases hwb : env wb with
          | none => rfl
          | some a =>
            have hne : (inr a : PQ Q B A) ≠ inr ancR := fun h => by
              have h1 := congrArg Fin.val (inr.inj h); have h2 := (henv2 wb a hwb).2; dsimp [ancR] at h1; omega
            dsimp only
            rw [Function.update_of_ne hne, joinBank_inr]
        congr 1
        unfold Step.run State.write stateAt
        congr 1; funext w
        by_cases hwr : w = res
        · subst hwr
          simp only [env₁, Function.update_self]
          have hinj : Injective (fun _ : Unit => w) := fun () () _ => rfl
          rw [hinj.extend_apply _ _ (), hrR]
          simp only [h_dep, hrA, hrB, stateAt]
        · simp only [env₁, Function.update_of_ne hwr]
          rw [Function.extend_apply' _ _ _ (by rintro ⟨u, h⟩; exact hwr h.symm)]
    calc ∑ r, G (stateAt s₀ env₁ b r) (slice b r Φ₁)
        = ∑ r, G ((Step.gate op wa wb res).run O (stateAt s₀ env b r)) (slice b r Φ₁) :=
          Finset.sum_congr rfl fun r _ => hstep_r r
      _ = ∑ r, G ((Step.gate op wa wb res).run O (stateAt s₀ env b r)) (slice b r ΦB) :=
          hfw.2.2 (fun s ψ => G ((Step.gate op wa wb res).run O s) ψ)
      _ = ∑ r, G ((Step.gate op wa wb res).run O (stateAt s₀ env b r)) (slice b r ΦA) :=
          hsumB (fun s ψ => G ((Step.gate op wa wb res).run O s) ψ)
      _ = ∑ r, G ((Step.gate op wa wb res).run O (stateAt s₀ env b r)) (slice b r Φ) :=
          hsumA (fun s ψ => G ((Step.gate op wa wb res).run O s) ψ)

/-- Step 4: Compile `.measure n qubits outcomes` into ONE parallel CNOT layer of `≤ n` gates (ZERO overhead!). -/
private theorem step_measure {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (hnext1 : 1 ≤ next) {n : ℕ} (hfit : next + n ≤ A) (env : W → Option (Fin A)) (henv : EnvBound next env)
    (qubits : Fin n → Q) (outcomes : Fin n → W) :
    ∃ (snip : List (Instruction I W (PQ Q B A))) (env₁ : W → Option (Fin A)) (next₁ : ℕ),
      next ≤ next₁ ∧ next₁ ≤ next + n ∧ EnvBound next₁ env₁ ∧
      (∀ w, env₁ w ≠ none → env w ≠ none ∨ ∃ k : Fin n, outcomes k = w) ∧
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤ n ∧
      (snip.map Instruction.gateCount).sum ≤ n ∧
      (snip.map Instruction.layers).sum ≤ (if n = 0 then 0 else 1) ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next₁ Φ₁ ∧
        (∀ G : State W → Ket (Bits Q) → ℝ, (∀ s, G s 0 = 0) →
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env₁ b r) (slice b r Φ₁) =
          ∑ r : Bits (Rest Q B A b),
            ∑ x : Bits (Fin n), G ((stateAt s₀ env b r).write outcomes x) (collapse qubits x (slice b r Φ))) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨[], env, next, le_rfl, le_rfl, henv, fun w hw => .inl hw, (fun _ h => by cases h),
      by simp, by simp, by simp, fun O s₀ Φ hclean => ⟨hclean, fun G _ => ?_⟩⟩
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (0 : Bits (Fin 0))]
    · congr 1
      · rcases hst : stateAt s₀ env b r with ⟨wires, mem⟩
        simp only [State.write, State.mk.injEq, and_true]
        funext w
        exact (Function.extend_apply' _ _ _ (by rintro ⟨i, _⟩; exact Fin.elim0 i)).symm
      · funext x; unfold collapse
        rw [ite_eq_left (funext fun i => Fin.elim0 i)]; rfl
    · intro x _ hx; exact (hx (funext fun i => Fin.elim0 i)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · let qs : List Q := ((List.finRange n).map qubits).dedup
    have hqs_nodup : qs.Nodup := List.nodup_dedup _
    have hqs_len : qs.length ≤ n := (List.dedup_sublist _).length_le.trans (by simp)
    let m := qs.length
    let aOf (j : Fin m) : Fin A := ⟨next + j.val, by omega⟩
    let cnotOf (j : Fin m) : List W × Gate (PQ Q B A) :=
      ([], cnotGate (inl (b, qs[j.val]'j.isLt)) (inr (aOf j)) (by simp))
    let cnotLayer : List (List W × Gate (PQ Q B A)) := (List.finRange m).map cnotOf
    have hdisj : cnotLayer.Pairwise fun g g' => ∀ u v, g.2.qubits u ≠ g'.2.qubits v := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange m).imp_of_mem fun {j₁ j₂} _ _ hne u v => ?_
      dsimp only [cnotOf, cnotGate, basisGate]
      fin_cases u <;> fin_cases v
      · intro h
        have hq := (Prod.mk.inj (inl.inj h)).2
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hqs_nodup).1 hq))
      · intro h; cases h
      · intro h; cases h
      · intro h
        have ha := congrArg Fin.val (inr.inj h)
        dsimp [aOf] at ha
        exact hne (Fin.ext (by omega))
    -- Map each `k : Fin n` to its unique index `idxOf k : Fin m` in `qs`.
    have hmem_qs (k : Fin n) : qubits k ∈ qs :=
      List.mem_dedup.2 (List.mem_map_of_mem (List.mem_finRange k))
    have hex_idx (k : Fin n) : ∃ j : Fin m, qs[j.val]'j.isLt = qubits k := by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 (hmem_qs k)
      exact ⟨⟨j, hj⟩, hget⟩
    let idxOf (k : Fin n) : Fin m := Classical.choose (hex_idx k)
    have hidxOf (k : Fin n) : qs[(idxOf k).val]'(idxOf k).isLt = qubits k :=
      Classical.choose_spec (hex_idx k)
    have hidxOf_surj : Surjective idxOf := by
      intro j
      have hmem : qs[j.val]'j.isLt ∈ (List.finRange n).map qubits :=
        List.mem_dedup.1 (List.getElem_mem j.isLt)
      obtain ⟨k, _, hk⟩ := List.mem_map.1 hmem
      refine ⟨k, Fin.ext ((List.Nodup.getElem_inj_iff hqs_nodup (hi := (idxOf k).isLt) (hj := j.isLt)).1 ?_)⟩
      exact (hidxOf k).trans hk
    let env₁ : W → Option (Fin A) := fun w =>
      if h : ∃ k : Fin n, outcomes k = w then some (aOf (idxOf (Classical.choose h))) else env w
    let snip : List (Instruction I W (PQ Q B A)) := [.gates cnotLayer hdisj]
    refine ⟨snip, env₁, next + m, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
    · intro w a hw
      dsimp only [env₁] at hw
      split_ifs at hw with h
      · injection hw with ha; subst ha; dsimp [aOf]; omega
      · exact ⟨(henv w a hw).1, lt_of_lt_of_le (henv w a hw).2 (by omega)⟩
    · intro w hw
      dsimp only [env₁] at hw
      split_ifs at hw with h
      · exact .inr h
      · exact .inl hw
    · intro i hi; rw [List.mem_singleton.1 hi]; trivial
    · simp only [snip, List.map_singleton, List.sum_singleton, Instruction.classicalCost, cnotLayer,
        List.map_map]
      have h1 : ((List.finRange m).map ((fun g : List W × Gate (PQ Q B A) => g.1.length + 1) ∘ cnotOf)).sum = m := by
        have hmap : (List.finRange m).map ((fun g : List W × Gate (PQ Q B A) => g.1.length + 1) ∘ cnotOf) =
            List.replicate m 1 := List.ext_getElem (by simp) fun i hi _ => by simp [cnotOf]
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
      omega
    · simp only [snip, List.map_singleton, List.sum_singleton, Instruction.gateCount, cnotLayer,
        List.length_map, List.length_finRange]
      exact hqs_len
    · simp [snip, Instruction.layers, hn]
    · -- Compute exact action of `cnotLayer` by prefix induction!
      let togglePref (k : ℕ) (hk : k ≤ m) (z : Bits (PQ Q B A)) : Bits (PQ Q B A)
        | inl u => z (inl u)
        | inr a =>
          if h : next ≤ a.val ∧ a.val < next + k then
            z (inr a) + z (inl (b, qs[a.val - next]'(by omega)))
          else z (inr a)
      have hfold (k : ℕ) (hk : k ≤ m) :
          ∀ z, ((List.finRange k).map fun j : Fin k => cnotOf ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).foldl
              (fun ψ g => if ∀ w ∈ g.1, s₀.wires w = 1 then g.2.apply ψ else ψ) Φ z =
            Φ (togglePref k hk z) := by
        induction k with
        | zero =>
          intro z; simp only [List.finRange_zero, List.map_nil, List.foldl_nil]
          congr 1; funext p; cases p with
          | inl u => rfl
          | inr a => simp [togglePref]
        | succ k' ih =>
          intro z
          have hfr : ((List.finRange (k' + 1)).map fun j : Fin (k' + 1) =>
              cnotOf ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) =
              ((List.finRange k').map fun j : Fin k' =>
                cnotOf ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩) ++ [cnotOf ⟨k', by omega⟩] := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            by_cases hik : i < k'
            · rw [List.getElem_append_left (by simpa using hik)]; simp
            · have hi' : i = k' := by simp at hi; omega
              subst hi'; rw [List.getElem_append_right (by simp)]; simp
          rw [hfr, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [cnotOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ite_true]
          rw [cnotGate_apply, ih (by omega)]
          congr 1; funext p
          cases p with
          | inl u =>
            simp only [togglePref]
            exact Function.update_of_ne (by simp) ..
          | inr a =>
            simp only [togglePref]
            by_cases ha : a = aOf ⟨k', by omega⟩
            · subst ha
              have hlt1 : ¬ (next ≤ (aOf ⟨k', by omega⟩).val ∧ (aOf ⟨k', by omega⟩).val < next + k') := by
                dsimp [aOf]; omega
              have hlt2 : next ≤ (aOf ⟨k', by omega⟩).val ∧ (aOf ⟨k', by omega⟩).val < next + (k' + 1) := by
                dsimp [aOf]; omega
              rw [dite_eq_right hlt1, dite_eq_left hlt2, Function.update_self]
              have hsub : (aOf ⟨k', by omega⟩).val - next = k' := by dsimp [aOf]; omega
              simp only [hsub]
            · have hne : (inr a : PQ Q B A) ≠ inr (aOf ⟨k', by omega⟩) := fun h => ha (inr.inj h)
              have hne_val : a.val ≠ next + k' := fun h => ha (Fin.ext h)
              by_cases h1 : next ≤ a.val ∧ a.val < next + k'
              · have h2 : next ≤ a.val ∧ a.val < next + (k' + 1) := ⟨h1.1, by omega⟩
                rw [dite_eq_left h1, dite_eq_left h2, Function.update_of_ne hne, Function.update_of_ne (by simp)]
              · have h2 : ¬ (next ≤ a.val ∧ a.val < next + (k' + 1)) := by omega
                rw [dite_eq_right h1, dite_eq_right h2, Function.update_of_ne hne]
      have hΦ₁ (z : Bits (PQ Q B A)) : evalCirc O s₀.wires snip Φ z = Φ (togglePref m le_rfl z) := by
        simpa [snip, evalCirc, applyGates, cnotLayer] using hfold m le_rfl z
      have hclean₁ : Clean bank (next + m) (evalCirc O s₀.wires snip Φ) := by
        intro z hz
        rw [hΦ₁] at hz
        obtain ⟨h0, hge, hbk⟩ := hclean _ hz
        refine ⟨fun hA => ?_, fun a ha => ?_, fun b' q hb' => ?_⟩
        · have h := h0 hA
          have hnot : ¬ (next ≤ (⟨0, hA⟩ : Fin A).val ∧ (⟨0, hA⟩ : Fin A).val < next + m) := by dsimp; omega
          simp only [togglePref, dite_eq_right hnot] at h
          exact h
        · have h := hge a (le_trans (by omega) ha)
          have hnot : ¬ (next ≤ a.val ∧ a.val < next + m) := by omega
          simp only [togglePref, dite_eq_right hnot] at h
          exact h
        · exact hbk b' q hb'
      refine ⟨hclean₁, fun G hG0 => ?_⟩
      set Φ₁ := evalCirc O s₀.wires snip Φ
      -- Split `Rest Q B A b` into `OldRest` (outside `aOf 0..m-1`) and `Fin m` (`aOf 0..m-1`).
      let OldRest : Type := { p : Rest Q B A b // ∀ j : Fin m, p.1 ≠ inr (aOf j) }
      let joinR (r₀ : Bits OldRest) (y : Bits (Fin m)) : Bits (Rest Q B A b) := fun p =>
        if h : ∃ j : Fin m, p.1 = inr (aOf j) then y (Classical.choose h)
        else r₀ ⟨p, fun j hj => h ⟨j, hj⟩⟩
      let splitR : Bits (Rest Q B A b) ≃ Bits OldRest × Bits (Fin m) :=
        { toFun := fun r => (fun p => r p.1, fun j => r ⟨inr (aOf j), fun _ h => by cases h⟩)
          invFun := fun p => joinR p.1 p.2
          left_inv := fun r => funext fun p => by
            dsimp only [joinR]
            split_ifs with h
            · have heq : (⟨inr (aOf (Classical.choose h)), fun _ h' => by cases h'⟩ : Rest Q B A b) = p :=
                Subtype.ext (Classical.choose_spec h).symm
              rw [heq]
            · rfl
          right_inv := fun ⟨r₀, y⟩ => by
            ext p
            · dsimp only [joinR]
              rw [dite_eq_right (by rintro ⟨j, hj⟩; exact p.2 j hj)]
            · dsimp only [joinR]
              have hex : ∃ j : Fin m, (inr (aOf p) : PQ Q B A) = inr (aOf j) := ⟨p, rfl⟩
              rw [dite_eq_left hex]
              have hcho : Classical.choose hex = p := by
                have := congrArg Fin.val (inr.inj (Classical.choose_spec hex))
                dsimp [aOf] at this; exact Fin.ext (by omega)
              rw [hcho] }
      have hjoinR_old (r₀ : Bits OldRest) (y : Bits (Fin m)) (p : OldRest) :
          joinR r₀ y p.1 = r₀ p := by
        dsimp only [joinR]; rw [dite_eq_right (by rintro ⟨j, hj⟩; exact p.2 j hj)]
      have hjoinR_new (r₀ : Bits OldRest) (y : Bits (Fin m)) (j : Fin m) :
          joinR r₀ y ⟨inr (aOf j), fun _ h => by cases h⟩ = y j := by
        have := congrFun (congrArg Prod.snd (splitR.right_inv (r₀, y))) j
        exact this
      let expand (y : Bits (Fin m)) : Bits (Fin n) := fun k => y (idxOf k)
      have hexp_inj : Injective expand := by
        intro y₁ y₂ h
        funext j
        obtain ⟨k, rfl⟩ := hidxOf_surj j
        exact congrFun h k
      -- Key 1: `slice b (joinR r₀ y) Φ₁ = collapse qubits (expand y) (slice b (joinR r₀ 0) Φ)`.
      have hslice_eq (r₀ : Bits OldRest) (y : Bits (Fin m)) :
          slice b (joinR r₀ y) Φ₁ = collapse qubits (expand y) (slice b (joinR r₀ 0) Φ) := by
        funext x
        unfold slice collapse
        rw [hΦ₁]
        have hiff : x ∘ qubits = expand y ↔ ∀ j : Fin m, x (qs[j.val]'j.isLt) = y j := by
          constructor
          · intro h j
            obtain ⟨k, rfl⟩ := hidxOf_surj j
            simpa [expand, hidxOf k] using congrFun h k
          · intro h; funext k
            simpa [expand, hidxOf k] using h (idxOf k)
        by_cases hmatch : x ∘ qubits = expand y
        · rw [ite_eq_left hmatch]
          have hall := hiff.1 hmatch
          congr 1; funext p
          cases p with
          | inl u =>
            rcases u with ⟨b', q⟩
            simp only [togglePref]
            by_cases hb' : b' = b
            · subst hb'; simp
            · rw [joinBank_inl_ne hb', joinBank_inl_ne hb']
              let pOld : OldRest := ⟨⟨inl (b', q), fun _ h => hb' (Prod.mk.inj (inl.inj h)).1⟩,
                fun j h => by cases h⟩
              rw [hjoinR_old r₀ y pOld, hjoinR_old r₀ 0 pOld]
          | inr a =>
            simp only [togglePref, joinBank_inr]
            by_cases ha : next ≤ a.val ∧ a.val < next + m
            · rw [dite_eq_left ha]
              let j : Fin m := ⟨a.val - next, by omega⟩
              have haj : a = aOf j := Fin.ext (by dsimp [aOf, j]; omega)
              have hsub : a.val - next = j.val := rfl
              simp only [hsub]
              have h1 (v : Bits (Fin m)) : joinR r₀ v ⟨inr a, fun _ h => by cases h⟩ = v j := by
                have heq : (⟨inr a, fun _ h => by cases h⟩ : Rest Q B A b) =
                    ⟨inr (aOf j), fun _ h => by cases h⟩ := Subtype.ext (congrArg inr haj)
                rw [heq, hjoinR_new]
              rw [h1 y, h1 0, joinBank_inl_eq, Pi.zero_apply, hall j, ZModModule.add_self]
            · rw [dite_eq_right ha]
              have hnot : ∀ j : Fin m, (inr a : PQ Q B A) ≠ inr (aOf j) := fun j h => by
                have := congrArg Fin.val (inr.inj h); dsimp [aOf] at this; omega
              let pOld : OldRest := ⟨⟨inr a, fun _ h => by cases h⟩, hnot⟩
              rw [hjoinR_old r₀ y pOld, hjoinR_old r₀ 0 pOld]
        · rw [ite_eq_right hmatch]
          have hex : ∃ j : Fin m, x (qs[j.val]'j.isLt) ≠ y j := by
            by_contra hall; push Not at hall; exact hmatch (hiff.2 hall)
          obtain ⟨j, hj⟩ := hex
          by_contra hne
          have h0 := (hclean _ hne).2.1 (aOf j) (by dsimp [aOf]; omega)
          have ha : next ≤ (aOf j).val ∧ (aOf j).val < next + m := by dsimp [aOf]; omega
          simp only [togglePref, dite_eq_left ha, joinBank_inr, hjoinR_new, joinBank_inl_eq] at h0
          have hsub : (aOf j).val - next = j.val := by dsimp [aOf]; omega
          simp only [hsub] at h0
          have heq : y j = x (qs[j.val]'j.isLt) := by
            have := congrArg (· + x (qs[j.val]'j.isLt)) h0
            rwa [add_assoc, ZModModule.add_self, add_zero, zero_add] at this
          exact hj heq.symm
      -- Key 2: `stateAt s₀ env₁ b (joinR r₀ y) = (stateAt s₀ env b (joinR r₀ 0)).write outcomes (expand y)`.
      have hstate_eq (r₀ : Bits OldRest) (y : Bits (Fin m)) :
          stateAt s₀ env₁ b (joinR r₀ y) = (stateAt s₀ env b (joinR r₀ 0)).write outcomes (expand y) := by
        unfold stateAt State.write
        congr 1; funext w
        rw [Function.extend_def]
        dsimp only [env₁]
        split_ifs with h
        · exact hjoinR_new r₀ y (idxOf (Classical.choose h))
        · cases hw : env w with
          | none => rfl
          | some a =>
            have hnot : ∀ j : Fin m, (inr a : PQ Q B A) ≠ inr (aOf j) := fun j heq => by
              have h1 := congrArg Fin.val (inr.inj heq); have h2 := (henv w a hw).2; dsimp [aOf] at h1; omega
            let pOld : OldRest := ⟨⟨inr a, fun _ h' => by cases h'⟩, hnot⟩
            dsimp only
            rw [hjoinR_old r₀ y pOld, hjoinR_old r₀ 0 pOld]
      -- Key 3: `slice b (joinR r₀ y) Φ = 0` for any `y ≠ 0`.
      have hslice_old_zero (r₀ : Bits OldRest) (y : Bits (Fin m)) (hy : y ≠ 0) :
          slice b (joinR r₀ y) Φ = 0 := by
        have hex : ∃ j : Fin m, y j ≠ 0 := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        obtain ⟨j, hj⟩ := hex
        funext x
        by_contra hne
        have h0 := (hclean _ hne).2.1 (aOf j) (by dsimp [aOf]; omega)
        rw [joinBank_inr, hjoinR_new] at h0
        exact hj h0
      -- Key 4: for any `x_out ∉ Set.range expand`, `collapse qubits x_out ψ = 0`.
      have hcol_nonrange (ψ : Ket (Bits Q)) (x_out : Bits (Fin n)) (hx : x_out ∉ Set.range expand) :
          collapse qubits x_out ψ = 0 := by
        funext x
        unfold collapse
        have hne : x ∘ qubits ≠ x_out := by
          intro h; apply hx
          refine ⟨fun j => x (qs[j.val]'j.isLt), funext fun k => ?_⟩
          simpa [expand, hidxOf k] using congrFun h k
        exact ite_eq_right hne
      -- Assemble via `splitR` bijection!
      rw [Fintype.sum_equiv splitR _ (fun p => G (stateAt s₀ env₁ b (joinR p.1 p.2)) (slice b (joinR p.1 p.2) Φ₁))
          (fun r => by have hr : joinR (splitR r).1 (splitR r).2 = r := splitR.left_inv r; rw [hr]),
        Fintype.sum_prod_type]
      rw [Fintype.sum_equiv splitR _ (fun p =>
          ∑ x : Bits (Fin n), G ((stateAt s₀ env b (joinR p.1 p.2)).write outcomes x)
            (collapse qubits x (slice b (joinR p.1 p.2) Φ)))
          (fun r => by have hr : joinR (splitR r).1 (splitR r).2 = r := splitR.left_inv r; rw [hr]),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      have hrhs : (∑ y : Bits (Fin m),
          ∑ x : Bits (Fin n), G ((stateAt s₀ env b (joinR r₀ y)).write outcomes x)
            (collapse qubits x (slice b (joinR r₀ y) Φ))) =
          ∑ x : Bits (Fin n), G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes x)
            (collapse qubits x (slice b (joinR r₀ 0) Φ)) := by
        rw [Finset.sum_eq_single (0 : Bits (Fin m))]
        · intro y _ hy
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hslice_old_zero r₀ y hy]
          have hcol0 : collapse qubits x (0 : Ket (Bits Q)) = 0 := funext fun z => by simp [collapse]
          rw [hcol0, hG0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hrhs]
      have himg : ∑ y : Bits (Fin m),
          G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes (expand y))
            (collapse qubits (expand y) (slice b (joinR r₀ 0) Φ)) =
          ∑ x ∈ Finset.univ.image expand,
            G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes x)
              (collapse qubits x (slice b (joinR r₀ 0) Φ)) :=
        (Finset.sum_image (f := fun x =>
          G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes x)
            (collapse qubits x (slice b (joinR r₀ 0) Φ)))
          (fun y₁ _ y₂ _ h => hexp_inj h)).symm
      calc ∑ y : Bits (Fin m), G (stateAt s₀ env₁ b (joinR r₀ y)) (slice b (joinR r₀ y) Φ₁)
          = ∑ y : Bits (Fin m),
              G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes (expand y))
                (collapse qubits (expand y) (slice b (joinR r₀ 0) Φ)) :=
            Finset.sum_congr rfl fun y _ => by rw [hstate_eq, hslice_eq]
        _ = ∑ x ∈ Finset.univ.image expand,
              G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes x)
                (collapse qubits x (slice b (joinR r₀ 0) Φ)) := himg
        _ = ∑ x : Bits (Fin n),
              G ((stateAt s₀ env b (joinR r₀ 0)).write outcomes x)
                (collapse qubits x (slice b (joinR r₀ 0) Φ)) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
            have hnr : x ∉ Set.range expand := by
              rintro ⟨y, rfl⟩; exact hnot (Finset.mem_image_of_mem expand (Finset.mem_univ y))
            rw [hcol_nonrange _ x hnr, hG0]

/-- Step 5: Compile `.classical (.ask I.hash query answer)` into coherent `.queries 1` on fresh ancillas. -/
private theorem step_classical_hash [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    {B A : ℕ} {bank next : ℕ} (b : Fin B)
    (hnext1 : 1 ≤ next) (hfit : next + (Fintype.card (I.Query I.hash) + Fintype.card (I.Answer I.hash)) ≤ A)
    (env : W → Option (Fin A)) (henv : EnvBound next env)
    (query : I.Query I.hash → W) (answer : I.Answer I.hash ↪ W) :
    ∃ (snip : List (Instruction I W (PQ Q B A))) (env₁ : W → Option (Fin A)) (next₁ : ℕ),
      next ≤ next₁ ∧ next₁ ≤ next + (Fintype.card (I.Query I.hash) + Fintype.card (I.Answer I.hash)) ∧
      EnvBound next₁ env₁ ∧
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤ 2 * Fintype.card (I.Query I.hash) + 1 ∧
      (snip.map Instruction.gateCount).sum ≤ Fintype.card (I.Query I.hash) + I.cost I.hash ∧
      (snip.map Instruction.layers).sum ≤ Fintype.card (I.Query I.hash) + I.hashLayers ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next₁ Φ₁ ∧
        (∀ G : State W → Ket (Bits Q) → ℝ, (∀ s, G s 0 = 0) →
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env₁ b r) (slice b r Φ₁) =
          ∑ r : Bits (Rest Q B A b), G ((Step.ask I.hash query answer).run O (stateAt s₀ env b r)) (slice b r Φ)) := by
  set nQ := Fintype.card (I.Query I.hash)
  set nA := Fintype.card (I.Answer I.hash)
  let eQ : I.Query I.hash ≃ Fin nQ := Fintype.equivFin (I.Query I.hash)
  let eA : I.Answer I.hash ≃ Fin nA := Fintype.equivFin (I.Answer I.hash)
  let qIn (j : Fin nQ) : Fin A := ⟨next + j.val, by omega⟩
  let qOut (j : Fin nA) : Fin A := ⟨next + nQ + j.val, by omega⟩
  -- Phase A: copy all `nQ` query wires into `qIn 0 .. qIn (nQ - 1)` sequentially.
  have hcopy : ∀ (k : ℕ) (hk : k ≤ nQ),
      ∃ sIn : List (Instruction I W (PQ Q B A)),
        (∀ i ∈ sIn, i.Reversible) ∧
        (sIn.map Instruction.classicalCost).sum ≤ 2 * k ∧
        (sIn.map Instruction.gateCount).sum ≤ k ∧
        (sIn.map Instruction.layers).sum ≤ k ∧
        ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
          let Φ' := evalCirc O s₀.wires sIn Φ
          Clean bank (next + k) Φ' ∧
          (∀ z, Φ' z ≠ 0 → ∀ (j : Fin nQ), j.val < k →
            z (inr (qIn j)) = wireOf s₀ env z (query (eQ.symm j))) ∧
          (∀ G : State W → Ket (Bits Q) → ℝ,
            ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ') =
            ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], (fun _ h => by cases h), by simp, by simp, by simp,
        fun O s₀ Φ hclean => ⟨by simpa [evalCirc] using hclean, fun _ _ _ hj => by omega, fun _ => rfl⟩⟩
    | succ k' ih =>
      intro hk
      obtain ⟨sPrev, hrevP, hcP, hgP, hlP, hsemP⟩ := ih (by omega)
      let jCur : Fin nQ := ⟨k', by omega⟩
      let wCur : W := query (eQ.symm jCur)
      let aCur : Fin A := qIn jCur
      let oneInst : Instruction I W (PQ Q B A) :=
        match hw : env wCur with
        | none => .gates [([wCur], pauliXGate (inr aCur))] (List.pairwise_singleton _ _)
        | some aSrc =>
          .gates [([], cnotGate (inr aSrc) (inr aCur) (by
            intro h; have h1 := congrArg Fin.val (inr.inj h)
            have h2 := (henv wCur aSrc hw).2; dsimp [aCur, qIn, jCur] at h1; omega))]
            (List.pairwise_singleton _ _)
      refine ⟨sPrev ++ [oneInst], ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
      · intro i hi; rcases List.mem_append.1 hi with hi | hi
        · exact hrevP i hi
        · rw [List.mem_singleton.1 hi]; dsimp only [oneInst]; split <;> trivial
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : oneInst.classicalCost ≤ 2 := by
          dsimp only [oneInst]; split <;> simp [Instruction.classicalCost]
        omega
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : oneInst.gateCount ≤ 1 := by
          dsimp only [oneInst]; split <;> simp [Instruction.gateCount]
        omega
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : oneInst.layers ≤ 1 := by
          dsimp only [oneInst]; split <;> simp [Instruction.layers]
        omega
      · obtain ⟨hcleanP, hvalsP, hsumP⟩ := hsemP O s₀ Φ hclean
        set ΦP := evalCirc O s₀.wires sPrev Φ
        rw [evalCirc_append]
        let h_dep : Bits (Rest Q B A b) → Bit := fun r => (stateAt s₀ env b r).wires wCur
        have hindep : ∀ r v, h_dep (Function.update r ⟨inr aCur, fun _ h => by cases h⟩ v) = h_dep r := by
          intro r v
          dsimp only [h_dep, stateAt]
          cases hw : env wCur with
          | none => rfl
          | some aSrc =>
            have hne : (⟨inr aSrc, fun _ h => by cases h⟩ : Rest Q B A b) ≠
                ⟨inr aCur, fun _ h => by cases h⟩ := fun h => by
              have h1 := congrArg Fin.val (inr.inj (congrArg Subtype.val h))
              have h2 := (henv wCur aSrc hw).2; dsimp [aCur, qIn, jCur] at h1; omega
            exact Function.update_of_ne hne ..
        have hΦcur (z : Bits (PQ Q B A)) :
            evalCirc O s₀.wires [oneInst] ΦP z =
              ΦP (Function.update z (inr aCur) (z (inr aCur) + h_dep (splitBank b z).2)) := by
          dsimp only [oneInst]
          split
          · rename_i hw
            simp only [evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.mem_singleton,
              forall_eq, h_dep, stateAt, hw]
            rcases bit_eq_zero_or_one (s₀.wires wCur) with h0 | h1
            · rw [ite_eq_right (by rw [h0]; exact zero_ne_one), h0, add_zero, Function.update_eq_self]
            · rw [ite_eq_left h1, h1, pauliXGate_apply]
          · rename_i aSrc hw
            simp only [evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.not_mem_nil,
              IsEmpty.forall_iff, implies_true, ite_true, h_dep, stateAt, hw]
            rw [cnotGate_apply]; rfl
        have hfw := sum_slice_fresh_write b aCur (by dsimp [aCur, qIn, jCur]; omega)
          (by dsimp [aCur, qIn, jCur]; omega) h_dep hindep s₀ env (henv.mono (by omega))
          ΦP (evalCirc O s₀.wires [oneInst] ΦP) hcleanP hΦcur
        have hmax : max (next + k') (aCur.val + 1) = next + (k' + 1) := by dsimp [aCur, qIn, jCur]; omega
        rw [hmax] at hfw
        refine ⟨hfw.1, fun z hz j hj => ?_, fun G => (hfw.2.2 G).trans (hsumP G)⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
        · have hzP : ΦP (Function.update z (inr aCur) (z (inr aCur) + h_dep (splitBank b z).2)) ≠ 0 := by
            rwa [← hΦcur]
          have hprev := hvalsP _ hzP j hlt
          have hnej : (inr (qIn j) : PQ Q B A) ≠ inr aCur := fun h => by
            have := congrArg Fin.val (inr.inj h); dsimp [aCur, qIn, jCur] at this; omega
          rw [Function.update_of_ne hnej] at hprev
          refine hprev.trans ?_
          unfold wireOf
          cases hw : env (query (eQ.symm j)) with
          | none => rfl
          | some aSrc =>
            have hne : (inr aSrc : PQ Q B A) ≠ inr aCur := fun h => by
              have := congrArg Fin.val (inr.inj h)
              have := (henv _ aSrc hw).2; omega
            exact Function.update_of_ne hne ..
        · have hj' : j = jCur := Fin.ext heq
          subst hj'
          have h1 := hfw.2.1 z hz
          refine h1.trans ?_
          dsimp only [h_dep, stateAt, wireOf]
          cases env wCur <;> rfl
  obtain ⟨sIn, hrevIn, hcIn, hgIn, hlIn, hsemIn⟩ := hcopy nQ le_rfl
  -- Phase B: emit `.queries 1 reg` reading `qIn` and writing `qOut`.
  let reg : Fin 1 × (I.Query I.hash ⊕ I.Answer I.hash) ↪ PQ Q B A :=
    ⟨fun p => match p.2 with | inl q => inr (qIn (eQ q)) | inr a => inr (qOut (eA a)), by
      rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ h
      have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      cases p₁ <;> cases p₂
      · have hval := congrArg Fin.val (inr.inj h)
        dsimp [qIn] at hval
        exact congrArg (Prod.mk i₁ ∘ inl) (eQ.injective (Fin.ext (by omega)))
      · have hval := congrArg Fin.val (inr.inj h)
        dsimp [qIn, qOut] at hval; omega
      · have hval := congrArg Fin.val (inr.inj h)
        dsimp [qIn, qOut] at hval; omega
      · have hval := congrArg Fin.val (inr.inj h)
        dsimp [qOut] at hval
        exact congrArg (Prod.mk i₁ ∘ inr) (eA.injective (Fin.ext (by omega)))⟩
  let qInst : Instruction I W (PQ Q B A) := .queries 1 reg
  let snip := sIn ++ [qInst]
  let env₁ : W → Option (Fin A) := fun w =>
    if h : ∃ a : I.Answer I.hash, answer a = w then some (qOut (eA (Classical.choose h))) else env w
  refine ⟨snip, env₁, next + nQ + nA, by omega, by omega, ?_, ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
  · intro w a hw
    dsimp only [env₁] at hw
    split_ifs at hw with h
    · injection hw with ha; subst ha; dsimp [qOut]; omega
    · exact ⟨(henv w a hw).1, lt_of_lt_of_le (henv w a hw).2 (by omega)⟩
  · intro i hi; rcases List.mem_append.1 hi with hi | hi
    · exact hrevIn i hi
    · rw [List.mem_singleton.1 hi]; trivial
  · simp only [snip, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      qInst, Instruction.classicalCost]
    omega
  · simp only [snip, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      qInst, Instruction.gateCount, one_mul]
    omega
  · simp only [snip, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      qInst, Instruction.layers]
    omega
  · obtain ⟨hcleanIn, hvalsIn, hsumIn⟩ := hsemIn O s₀ Φ hclean
    set ΦIn := evalCirc O s₀.wires sIn Φ
    rw [evalCirc_append]
    set Φ₁ := evalCirc O s₀.wires [qInst] ΦIn
    -- `answered (O I.hash) reg` ONLY touches `qOut` qubits, which lie in `Rest b` and are `≥ next + nQ`!
    have hans_inl (z : Bits (PQ Q B A)) (u : Fin B × Q) :
        answered (O I.hash) reg z (inl u) = z (inl u) := by
      unfold answered; simp only [Pi.add_apply]
      rw [Function.extend_apply' _ _ _ (by rintro ⟨⟨_, p⟩, hp⟩; cases p <;> cases hp),
        Pi.zero_apply, add_zero]
    have hans_non_out (z : Bits (PQ Q B A)) (p : PQ Q B A) (hp : ∀ ans, p ≠ inr (qOut (eA ans))) :
        answered (O I.hash) reg z p = z p := by
      unfold answered; simp only [Pi.add_apply]
      by_cases hmem : ∃ idx, reg idx = p
      · obtain ⟨⟨i, q | ans⟩, rfl⟩ := hmem
        · rw [reg.injective.extend_apply]; simp
        · exact (hp ans rfl).elim
      · rw [Function.extend_apply' _ _ _ hmem, Pi.zero_apply, add_zero]
    have hans_out (z : Bits (PQ Q B A)) (ans : I.Answer I.hash) :
        answered (O I.hash) reg z (inr (qOut (eA ans))) =
          z (inr (qOut (eA ans))) + O I.hash (fun q => z (inr (qIn (eQ q)))) ans := by
      unfold answered; simp only [Pi.add_apply]
      have hidx : (inr (qOut (eA ans)) : PQ Q B A) = reg (0, inr ans) := rfl
      rw [hidx, reg.injective.extend_apply]; rfl
    have hclean₁ : Clean bank (next + nQ + nA) Φ₁ := by
      intro z hz
      simp only [Φ₁, evalCirc, qInst, applyQueries_apply] at hz
      obtain ⟨h0, hge, hbk⟩ := hcleanIn _ hz
      refine ⟨fun hA => ?_, fun a ha => ?_, fun b' q hb' => ?_⟩
      · have hnot : ∀ ans, (inr ⟨0, hA⟩ : PQ Q B A) ≠ inr (qOut (eA ans)) := fun ans h => by
          have := congrArg Fin.val (inr.inj h); dsimp [qOut] at this; omega
        simpa [hans_non_out _ _ hnot] using h0 hA
      · have hnot : ∀ ans, (inr a : PQ Q B A) ≠ inr (qOut (eA ans)) := fun ans h => by
          have := congrArg Fin.val (inr.inj h); dsimp [qOut] at this; omega
        simpa [hans_non_out _ _ hnot] using hge a (by omega)
      · simpa [hans_inl] using hbk b' q hb'
    refine ⟨hclean₁, fun G hG0 => ?_⟩
    -- Involution `τ_out` on `Bits (Rest Q B A b)` induced by `answered (O I.hash) reg`!
    let τOutFun (r : Bits (Rest Q B A b)) : Bits (Rest Q B A b) :=
      fun p => answered (O I.hash) reg (joinBank b 0 r) p.1
    have hjoin_ans (x : Bits Q) (r : Bits (Rest Q B A b)) :
        answered (O I.hash) reg (joinBank b x r) = joinBank b x (τOutFun r) := by
      funext p
      rcases p with ⟨b', q⟩ | a
      · by_cases hb' : b' = b
        · subst hb'; rw [hans_inl, joinBank_inl_eq, joinBank_inl_eq]
        · rw [hans_inl, joinBank_inl_ne hb', joinBank_inl_ne hb']
          dsimp only [τOutFun]; rw [hans_inl, joinBank_inl_ne hb']
      · rw [joinBank_inr]; dsimp only [τOutFun]
        by_cases hout : ∃ ans, a = qOut (eA ans)
        · obtain ⟨ans, rfl⟩ := hout
          rw [hans_out, hans_out, joinBank_inr, joinBank_inr]
          congr 2
        · have hnot : ∀ ans, (inr a : PQ Q B A) ≠ inr (qOut (eA ans)) := fun ans h => hout ⟨ans, inr.inj h⟩
          rw [hans_non_out _ _ hnot, hans_non_out _ _ hnot, joinBank_inr, joinBank_inr]
    have hτ_inv (r : Bits (Rest Q B A b)) : τOutFun (τOutFun r) = r := by
      funext p
      dsimp only [τOutFun]
      rw [← hjoin_ans 0 r, answered_answered]
      exact congrFun (congrArg Prod.snd ((splitBank b).right_inv (0, r))) p
    let τOut : Bits (Rest Q B A b) ≃ Bits (Rest Q B A b) := ⟨τOutFun, τOutFun, hτ_inv, hτ_inv⟩
    have hslice_out (r : Bits (Rest Q B A b)) : slice b r Φ₁ = slice b (τOut r) ΦIn := by
      funext x
      simp only [slice, Φ₁, evalCirc, qInst, applyQueries_apply, hjoin_ans]
      rfl
    have hstate_inv (r : Bits (Rest Q B A b)) : stateAt s₀ env b (τOut r) = stateAt s₀ env b r := by
      unfold stateAt
      congr 1; funext w
      cases hw : env w with
      | none => rfl
      | some a =>
        have hnot : ∀ ans, (inr a : PQ Q B A) ≠ inr (qOut (eA ans)) := fun ans h => by
          have h1 := congrArg Fin.val (inr.inj h); have h2 := (henv w a hw).2; dsimp [qOut] at h1; omega
        exact (hans_non_out (joinBank b 0 r) (inr a) hnot).trans (joinBank_inr b 0 r a)
    have hstate_ans (r : Bits (Rest Q B A b)) :
        G (stateAt s₀ env₁ b r) (slice b r Φ₁) =
        G ((Step.ask I.hash query answer).run O (stateAt s₀ env b r)) (slice b r Φ₁) := by
      by_cases h0 : slice b r Φ₁ = 0
      · rw [h0, hG0, hG0]
      · have hex : ∃ x, Φ₁ (joinBank b x r) ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (funext hall)
        obtain ⟨x, hx⟩ := hex
        have hxIn : ΦIn (answered (O I.hash) reg (joinBank b x r)) ≠ 0 := hx
        have hqin_val (q : I.Query I.hash) :
            r ⟨inr (qIn (eQ q)), fun _ h => by cases h⟩ = (stateAt s₀ env b r).wires (query q) := by
          have h1 := hvalsIn _ hxIn (eQ q) (eQ q).isLt
          have hnot_in : ∀ ans, (inr (qIn (eQ q)) : PQ Q B A) ≠ inr (qOut (eA ans)) := fun ans h => by
            have := congrArg Fin.val (inr.inj h); dsimp [qIn, qOut] at this; omega
          rw [hans_non_out _ _ hnot_in, joinBank_inr, Equiv.symm_apply_apply] at h1
          refine h1.trans ?_
          unfold wireOf stateAt; dsimp only
          cases hw : env (query q) with
          | none => rfl
          | some a =>
            have hnot_a : ∀ ans, (inr a : PQ Q B A) ≠ inr (qOut (eA ans)) := fun ans h => by
              have h1 := congrArg Fin.val (inr.inj h); have h2 := (henv _ a hw).2; dsimp [qOut] at h1; omega
            dsimp only
            rw [hans_non_out _ _ hnot_a, joinBank_inr]
        have hqout_val (ans : I.Answer I.hash) :
            r ⟨inr (qOut (eA ans)), fun _ h => by cases h⟩ =
              O I.hash ((stateAt s₀ env b r).wires ∘ query) ans := by
          have h0_out := (hcleanIn _ hxIn).2.1 (qOut (eA ans)) (by dsimp [qOut]; omega)
          rw [hans_out, joinBank_inr] at h0_out
          have hqeq : (fun q => joinBank b x r (inr (qIn (eQ q)))) = (stateAt s₀ env b r).wires ∘ query :=
            funext fun q => (joinBank_inr b x r _).trans (hqin_val q)
          rw [hqeq] at h0_out
          have hadd := congrArg (· + O I.hash ((stateAt s₀ env b r).wires ∘ query) ans) h0_out
          rwa [add_assoc, ZModModule.add_self, add_zero, zero_add] at hadd
        congr 1
        unfold Step.run State.write stateAt
        congr 1; funext w
        rw [Function.extend_def]
        dsimp only [env₁]
        split_ifs with h
        · exact hqout_val (Classical.choose h)
        · rfl
    calc ∑ r, G (stateAt s₀ env₁ b r) (slice b r Φ₁)
        = ∑ r, G ((Step.ask I.hash query answer).run O (stateAt s₀ env b r)) (slice b r Φ₁) :=
          Finset.sum_congr rfl fun r _ => hstate_ans r
      _ = ∑ r, G ((Step.ask I.hash query answer).run O (stateAt s₀ env b (τOut r))) (slice b (τOut r) ΦIn) :=
          Finset.sum_congr rfl fun r _ => by rw [hslice_out r, hstate_inv r]
      _ = ∑ r, G ((Step.ask I.hash query answer).run O (stateAt s₀ env b r)) (slice b r ΦIn) :=
          τOut.sum_comp (fun r => G ((Step.ask I.hash query answer).run O (stateAt s₀ env b r)) (slice b r ΦIn))
      _ = ∑ r, G ((Step.ask I.hash query answer).run O (stateAt s₀ env b r)) (slice b r Φ) :=
          hsumIn (fun s ψ => G ((Step.ask I.hash query answer).run O s) ψ)

/-- Helper: compile ONE adaptively-controlled gate `(ws, g)` into a reversible snippet using
`ws.length + 1` fresh ancillas + reusable scratch ancilla `0` (for `g.arity = 3`). -/
private theorem step_one_ctrl_gate {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (hnext1 : 1 ≤ next) (ws : List W) (g : Gate Q) (hfit : next + (ws.length + 1) ≤ A)
    (env : W → Option (Fin A)) (henv : EnvBound next env) :
    ∃ (snip : List (Instruction I W (PQ Q B A))) (next₁ : ℕ),
      next ≤ next₁ ∧ next₁ ≤ next + (ws.length + 1) ∧
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤ 2 * (ws.length + 1) + 145 ∧
      (snip.map Instruction.gateCount).sum ≤ (ws.length + 1) + 145 ∧
      (snip.map Instruction.layers).sum ≤ (ws.length + 1) + 145 ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next₁ Φ₁ ∧
        (∀ G : State W → Ket (Bits Q) → ℝ,
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ₁) =
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r)
            (if ∀ w ∈ ws, (stateAt s₀ env b r).wires w = 1 then g.apply (slice b r Φ) else slice b r Φ)) := by
  -- Step A: compute `c_final = (∀ w ∈ ws, wireOf s₀ env z w = 1)` by induction on `ws`.
  have hcond : ∀ (l : List W) (hl : next + (l.length + 1) ≤ A),
      ∃ (sC : List (Instruction I W (PQ Q B A))) (c_fin : Fin A) (nC : ℕ),
        next ≤ c_fin.val ∧ c_fin.val < nC ∧ nC ≤ next + (l.length + 1) ∧
        (∀ i ∈ sC, i.Reversible) ∧
        (sC.map Instruction.classicalCost).sum ≤ 2 * l.length + 1 ∧
        (sC.map Instruction.gateCount).sum ≤ l.length + 1 ∧
        (sC.map Instruction.layers).sum ≤ l.length + 1 ∧
        ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
          let ΦC := evalCirc O s₀.wires sC Φ
          Clean bank nC ΦC ∧
          (∀ z, ΦC z ≠ 0 → z (inr c_fin) = if ∀ w ∈ l, wireOf s₀ env z w = 1 then 1 else 0) ∧
          (∀ G : State W → Ket (Bits Q) → ℝ,
            ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r ΦC) =
            ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ)) := by
    intro l
    induction l with
    | nil =>
      intro hl
      let a0 : Fin A := ⟨next, by omega⟩
      let s0 : List (Instruction I W (PQ Q B A)) :=
        [.gates [([], pauliXGate (inr a0))] (List.pairwise_singleton _ _)]
      refine ⟨s0, a0, next + 1, by dsimp [a0]; omega, by dsimp [a0]; omega, by simp,
        fun i hi => by rw [List.mem_singleton.1 hi]; trivial,
        by simp [s0, Instruction.classicalCost], by simp [s0, Instruction.gateCount],
        by simp [s0, Instruction.layers], fun O s₀ Φ hclean => ?_⟩
      have hΦ (z : Bits (PQ Q B A)) :
          evalCirc O s₀.wires s0 Φ z = Φ (Function.update z (inr a0) (z (inr a0) + 1)) := by
        simp only [s0, evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, ite_true]
        exact pauliXGate_apply ..
      have hfw := sum_slice_fresh_write b a0 (by dsimp [a0]; omega) (by dsimp [a0]; omega)
        (fun _ => (1 : Bit)) (fun _ _ => rfl) s₀ env henv Φ (evalCirc O s₀.wires s0 Φ) hclean hΦ
      have hmax : max next (a0.val + 1) = next + 1 := by dsimp [a0]; omega
      rw [hmax] at hfw
      exact ⟨hfw.1, fun z hz => by simpa using hfw.2.1 z hz, hfw.2.2⟩
    | cons w rest ih =>
      intro hl
      obtain ⟨sP, cP, nP, hgeP, hcPlt, hnP1, hrevP, hcP, hgP, hlP, hsemP⟩ :=
        ih (by simp at hl; omega)
      let cN : Fin A := ⟨nP, by simp at hl; omega⟩
      have hnePN : (inr cP : PQ Q B A) ≠ inr cN := fun h => by
        have := congrArg Fin.val (inr.inj h); dsimp [cN] at this; omega
      let oneInst : Instruction I W (PQ Q B A) :=
        match hw : env w with
        | none => .gates [([w], cnotGate (inr cP) (inr cN) hnePN)] (List.pairwise_singleton _ _)
        | some aW =>
          .gates [([], opGate3 (fun x y => if x = 1 ∧ y = 1 then 1 else 0) (inr cP) (inr aW) (inr cN)
            (fun h => by
              have := congrArg Fin.val (inr.inj h); have := (henv w aW hw).2; omega)
            hnePN
            (fun h => by
              have h1 := congrArg Fin.val (inr.inj h); have h2 := (henv w aW hw).2; dsimp [cN] at h1; omega))]
            (List.pairwise_singleton _ _)
      refine ⟨sP ++ [oneInst], cN, nP + 1, by dsimp [cN]; omega, by dsimp [cN]; omega,
        by simp; omega, ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
      · intro i hi; rcases List.mem_append.1 hi with hi | hi
        · exact hrevP i hi
        · rw [List.mem_singleton.1 hi]; dsimp only [oneInst]; split <;> trivial
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : oneInst.classicalCost ≤ 2 := by
          dsimp only [oneInst]; split <;> simp [Instruction.classicalCost]
        simp; omega
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : oneInst.gateCount ≤ 1 := by
          dsimp only [oneInst]; split <;> simp [Instruction.gateCount]
        simp; omega
      · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h1 : oneInst.layers ≤ 1 := by
          dsimp only [oneInst]; split <;> simp [Instruction.layers]
        simp; omega
      · obtain ⟨hcleanP, hvalP, hsumP⟩ := hsemP O s₀ Φ hclean
        set ΦP := evalCirc O s₀.wires sP Φ
        rw [evalCirc_append]
        let h_dep : Bits (Rest Q B A b) → Bit := fun r =>
          if r ⟨inr cP, fun _ h => by cases h⟩ = 1 ∧ (stateAt s₀ env b r).wires w = 1 then 1 else 0
        have hindep : ∀ r v, h_dep (Function.update r ⟨inr cN, fun _ h => by cases h⟩ v) = h_dep r := by
          intro r v
          dsimp only [h_dep]
          have h1 : (⟨inr cP, fun _ h => by cases h⟩ : Rest Q B A b) ≠
              ⟨inr cN, fun _ h => by cases h⟩ := fun h => hnePN (congrArg Subtype.val h)
          have hst : (stateAt s₀ env b (Function.update r ⟨inr cN, fun _ h => by cases h⟩ v)).wires w =
              (stateAt s₀ env b r).wires w := by
            unfold stateAt; dsimp only
            cases hw : env w with
            | none => rfl
            | some aW =>
              have h2 : (⟨inr aW, fun _ h => by cases h⟩ : Rest Q B A b) ≠
                  ⟨inr cN, fun _ h => by cases h⟩ := fun h => by
                have h1 := congrArg Fin.val (inr.inj (congrArg Subtype.val h))
                have h2 := (henv w aW hw).2; dsimp [cN] at h1; omega
              exact Function.update_of_ne h2 ..
          rw [Function.update_of_ne h1, hst]
        have hΦcur (z : Bits (PQ Q B A)) :
            evalCirc O s₀.wires [oneInst] ΦP z =
              ΦP (Function.update z (inr cN) (z (inr cN) + h_dep (splitBank b z).2)) := by
          dsimp only [oneInst]
          split
          · rename_i hw
            simp only [evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.mem_singleton,
              forall_eq, h_dep, stateAt, hw]
            by_cases hsw : s₀.wires w = 1
            · rw [ite_eq_left hsw, cnotGate_apply]
              congr 2; rcases bit_eq_zero_or_one (z (inr cP)) with h0 | h1
              · simp [splitBank, h0, hsw]
              · simp [splitBank, h1, hsw]
            · rw [ite_eq_right hsw, ite_eq_right (fun h => hsw h.2), add_zero, Function.update_eq_self]
          · rename_i aW hw
            simp only [evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.not_mem_nil,
              IsEmpty.forall_iff, implies_true, ite_true, h_dep, stateAt, hw]
            rw [opGate3_apply]; rfl
        have hfw := sum_slice_fresh_write b cN (by dsimp [cN]; omega) (by dsimp [cN]; omega)
          h_dep hindep s₀ env (henv.mono (by omega)) ΦP (evalCirc O s₀.wires [oneInst] ΦP) hcleanP hΦcur
        have hmax : max nP (cN.val + 1) = nP + 1 := by dsimp [cN]; omega
        rw [hmax] at hfw
        refine ⟨hfw.1, fun z hz => ?_, fun G => (hfw.2.2 G).trans (hsumP G)⟩
        have hzP : ΦP (Function.update z (inr cN) (z (inr cN) + h_dep (splitBank b z).2)) ≠ 0 := by
          rwa [← hΦcur]
        have hcP_val := hvalP _ hzP
        rw [Function.update_of_ne hnePN] at hcP_val
        have hwire_upd (u : W) :
            wireOf s₀ env (Function.update z (inr cN) (z (inr cN) + h_dep (splitBank b z).2)) u =
              wireOf s₀ env z u := by
          unfold wireOf
          cases hu : env u with
          | none => rfl
          | some aU =>
            have hne : (inr aU : PQ Q B A) ≠ inr cN := fun h => by
              have := congrArg Fin.val (inr.inj h); have := (henv u aU hu).2; omega
            exact Function.update_of_ne hne ..
        simp only [hwire_upd] at hcP_val
        have hvalN := hfw.2.1 z hz
        rw [hvalN]; dsimp only [h_dep]
        have hw_eq : (stateAt s₀ env b (splitBank b z).2).wires w = wireOf s₀ env z w := by
          unfold stateAt wireOf; dsimp only; cases env w <;> rfl
        rw [hw_eq, show (splitBank b z).2 ⟨inr cP, fun _ h => by cases h⟩ = z (inr cP) from rfl,
          hcP_val]
        by_cases h1 : wireOf s₀ env z w = 1 <;> by_cases h2 : ∀ u ∈ rest, wireOf s₀ env z u = 1 <;>
          simp [h1, h2]
  obtain ⟨sC, c_fin, nC, hgeC, hcClt, hnC1, hrevC, hcC, hgC, hlC, hsemC⟩ := hcond ws hfit
  -- Step B: apply `c_fin`-controlled `Gate.mapQubits (bankEmb b) g`!
  have hc_disj : ∀ i : Fin g.arity, (inr c_fin : PQ Q B A) ≠ (Gate.mapQubits (bankEmb b) g).qubits i :=
    fun _ h => by cases h
  have h0_lt : 0 < A := by omega
  have ha0_disj : ∀ i : Fin g.arity, (inr ⟨0, h0_lt⟩ : PQ Q B A) ≠ (Gate.mapQubits (bankEmb b) g).qubits i :=
    fun _ h => by cases h
  have hc_ne0 : (inr c_fin : PQ Q B A) ≠ inr ⟨0, h0_lt⟩ := fun h => by
    have := congrArg Fin.val (inr.inj h); dsimp at this; omega
  -- Unify `g.arity ≤ 2` (1 gate) and `g.arity = 3` (`≤ 145` gates) into a single `gs : List (Gate _)`.
  have hex_gs : ∃ gs : List (Gate (PQ Q B A)), gs.length ≤ 145 ∧
      ∀ (ψ : Ket (Bits (PQ Q B A))), Clean bank nC ψ →
        let ψ' := gs.foldl (fun φ g' => g'.apply φ) ψ
        Clean bank nC ψ' ∧
        (∀ z, ψ' z = if z (inr c_fin) = 1 then (Gate.mapQubits (bankEmb b) g).apply ψ z else ψ z) := by
    by_cases har : g.arity ≤ 2
    · refine ⟨[ctrlGateLe2 (inr c_fin) (Gate.mapQubits (bankEmb b) g) har hc_disj], by simp, fun ψ hcl => ?_⟩
      have hact (z : Bits (PQ Q B A)) :
          [ctrlGateLe2 (inr c_fin) (Gate.mapQubits (bankEmb b) g) har hc_disj].foldl (fun φ g' => g'.apply φ) ψ z =
            if z (inr c_fin) = 1 then (Gate.mapQubits (bankEmb b) g).apply ψ z else ψ z :=
        ctrlGateLe2_apply ..
      refine ⟨fun z hz => ?_, hact⟩
      rw [hact] at hz
      split_ifs at hz
      · exact clean_mapGate_apply b hb g ψ hcl z hz
      · exact hcl z hz
    · have har3 : (Gate.mapQubits (bankEmb (A := A) b) g).arity = 3 := by
        change g.arity = 3; have := g.arity_le; omega
      obtain ⟨gs, hglen, hgs⟩ :=
        exists_compileCtrlGate3 (inr c_fin) (inr ⟨0, h0_lt⟩) (Gate.mapQubits (bankEmb b) g) har3
          hc_disj ha0_disj hc_ne0
      refine ⟨gs, hglen, fun ψ hcl => ?_⟩
      obtain ⟨hcl0, hact⟩ := hgs ψ (fun z hz => (hcl z hz).1 h0_lt)
      refine ⟨fun z hz => ?_, hact⟩
      rw [hact] at hz
      split_ifs at hz
      · exact clean_mapGate_apply b hb g ψ hcl z hz
      · exact hcl z hz
  obtain ⟨gs, hglen, hgs⟩ := hex_gs
  let sG : List (Instruction I W (PQ Q B A)) :=
    gs.map fun g' => .gates [([], g')] (List.pairwise_singleton _ _)
  have heval_sG_all : ∀ (O : I.Oracles) (wires : Bits W) (l : List (Gate (PQ Q B A))) (ψ : Ket (Bits (PQ Q B A))),
      evalCirc O wires (l.map fun g' => .gates [([], g')] (List.pairwise_singleton _ _)) ψ =
        l.foldl (fun φ g' => g'.apply φ) ψ := by
    intro O wires l
    induction l with
    | nil => intro _; rfl
    | cons g' rest ih =>
      intro ψ
      simp only [List.map_cons, evalCirc, applyGates, List.foldl_cons, List.foldl_nil,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, ite_true]
      exact ih _
  have heval_sG (O : I.Oracles) (wires : Bits W) (ψ : Ket (Bits (PQ Q B A))) :
      evalCirc O wires sG ψ = gs.foldl (fun φ g' => g'.apply φ) ψ := heval_sG_all O wires gs ψ
  let snip := sC ++ sG
  refine ⟨snip, nC, by omega, hnC1, ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
  · intro i hi; rcases List.mem_append.1 hi with hi | hi
    · exact hrevC i hi
    · obtain ⟨g', _, rfl⟩ := List.mem_map.1 hi; trivial
  · rw [List.map_append, List.sum_append]
    have hsG : (sG.map Instruction.classicalCost).sum = gs.length := by
      dsimp only [sG]; rw [List.map_map]
      have hmap : gs.map (Instruction.classicalCost ∘ fun g' : Gate (PQ Q B A) =>
          Instruction.gates (I := I) (W := W) [([], g')] (List.pairwise_singleton _ _)) =
          List.replicate gs.length 1 := List.ext_getElem (by simp) fun i hi _ => by simp [Instruction.classicalCost]
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    omega
  · rw [List.map_append, List.sum_append]
    have hsG : (sG.map Instruction.gateCount).sum = gs.length := by
      dsimp only [sG]; rw [List.map_map]
      have hmap : gs.map (Instruction.gateCount ∘ fun g' : Gate (PQ Q B A) =>
          Instruction.gates (I := I) (W := W) [([], g')] (List.pairwise_singleton _ _)) =
          List.replicate gs.length 1 := List.ext_getElem (by simp) fun i hi _ => by simp [Instruction.gateCount]
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    omega
  · rw [List.map_append, List.sum_append]
    have hsG : (sG.map Instruction.layers).sum = gs.length := by
      dsimp only [sG]; rw [List.map_map]
      have hmap : gs.map (Instruction.layers ∘ fun g' : Gate (PQ Q B A) =>
          Instruction.gates (I := I) (W := W) [([], g')] (List.pairwise_singleton _ _)) =
          List.replicate gs.length 1 := List.ext_getElem (by simp) fun i hi _ => by simp [Instruction.layers]
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    omega
  · obtain ⟨hcleanC, hvalC, hsumC⟩ := hsemC O s₀ Φ hclean
    set ΦC := evalCirc O s₀.wires sC Φ
    have hΦ₁ : evalCirc O s₀.wires snip Φ = gs.foldl (fun φ g' => g'.apply φ) ΦC := by
      rw [evalCirc_append, heval_sG]
    rw [hΦ₁]
    obtain ⟨hclean₁, hact₁⟩ := hgs ΦC hcleanC
    refine ⟨hclean₁, fun G => ?_⟩
    set Φ₁ := gs.foldl (fun φ g' => g'.apply φ) ΦC
    have hslice_eq (r : Bits (Rest Q B A b)) :
        slice b r Φ₁ =
          if ∀ w ∈ ws, (stateAt s₀ env b r).wires w = 1 then g.apply (slice b r ΦC) else slice b r ΦC := by
      -- Check whether `slice b r ΦC = 0` or not!
      by_cases h0 : slice b r ΦC = 0
      · have hg0 : g.apply (0 : Ket (Bits Q)) = 0 := g.actsUnitarily.map_zero
        rw [h0, hg0, ite_self]
        funext x; unfold slice; rw [hact₁]
        split_ifs
        · unfold Gate.apply Gate.mapQubits
          refine Finset.sum_eq_zero fun y _ => ?_
          have hext : Function.extend (g.qubits.trans (bankEmb b)) y (joinBank b x r) =
              joinBank b (Function.extend g.qubits y x) r := by
            funext p; rcases p with ⟨b', q⟩ | a
            · by_cases hb' : b' = b
              · subst hb'; rw [joinBank_inl_eq]
                by_cases hm : ∃ i, g.qubits i = q
                · obtain ⟨i, rfl⟩ := hm
                  have hi : (inl (b', g.qubits i) : PQ Q B A) = (g.qubits.trans (bankEmb b')) i := rfl
                  rw [hi, (g.qubits.trans (bankEmb b')).injective.extend_apply, g.qubits.injective.extend_apply]
                · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hm ⟨i, (Prod.mk.inj (inl.inj hi)).2⟩),
                    Function.extend_apply' _ _ _ hm, joinBank_inl_eq]
              · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hb' (Prod.mk.inj (inl.inj hi)).1.symm),
                  joinBank_inl_ne hb', joinBank_inl_ne hb']
            · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; cases hi),
                joinBank_inr, joinBank_inr]
          rw [hext, show ΦC (joinBank b (Function.extend g.qubits y x) r) = 0 from congrFun h0 _, mul_zero]
        · exact congrFun h0 x
      · have hex : ∃ x, ΦC (joinBank b x r) ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (funext hall)
        obtain ⟨x₀, hx₀⟩ := hex
        have hrc : r ⟨inr c_fin, fun _ h => by cases h⟩ =
            if ∀ w ∈ ws, (stateAt s₀ env b r).wires w = 1 then 1 else 0 := by
          have h1 := hvalC (joinBank b x₀ r) hx₀
          simpa only [joinBank_inr, wireOf_joinBank] using h1
        funext x; unfold slice; rw [hact₁, joinBank_inr, hrc]
        by_cases hc : ∀ w ∈ ws, (stateAt s₀ env b r).wires w = 1
        · rw [ite_eq_left hc, ite_eq_left rfl, ite_eq_left hc]
          have hmap := congrFun (slice_applyGates_map b s₀.wires [([], g)] ΦC r) x
          simp only [applyGates, List.map_singleton, List.foldl_cons, List.foldl_nil,
            List.not_mem_nil, IsEmpty.forall_iff, implies_true, ite_true] at hmap
          exact hmap
        · rw [ite_eq_right hc, ite_eq_right (by decide : (0 : Bit) ≠ 1), ite_eq_right hc]
    calc ∑ r, G (stateAt s₀ env b r) (slice b r Φ₁)
        = ∑ r, G (stateAt s₀ env b r)
            (if ∀ w ∈ ws, (stateAt s₀ env b r).wires w = 1 then g.apply (slice b r ΦC) else slice b r ΦC) :=
          Finset.sum_congr rfl fun r _ => by rw [hslice_eq r]
      _ = ∑ r, G (stateAt s₀ env b r)
            (if ∀ w ∈ ws, (stateAt s₀ env b r).wires w = 1 then g.apply (slice b r Φ) else slice b r Φ) :=
          hsumC (fun s ψ => G s (if ∀ w ∈ ws, s.wires w = 1 then g.apply ψ else ψ))

/-- Step 6: Compile `.gates layer disjoint` (ZERO-overhead fast path when all controls have `env w = none`,
universal adaptive path otherwise!). -/
private theorem step_gates {B A : ℕ} {bank next : ℕ} (b : Fin B) (hb : b.val = bank)
    (hnext1 : 1 ≤ next) (layer : List (List W × Gate Q))
    (disjoint : layer.Pairwise fun g g' => ∀ a b, g.2.qubits a ≠ g'.2.qubits b)
    (hfit : next + (layer.map fun g => g.1.length + 1).sum ≤ A)
    (env : W → Option (Fin A)) (henv : EnvBound next env) :
    ∃ (snip : List (Instruction I W (PQ Q B A))) (next₁ : ℕ),
      next ≤ next₁ ∧ next₁ ≤ next + (layer.map fun g => g.1.length + 1).sum ∧
      (∀ i ∈ snip, i.Reversible) ∧
      (snip.map Instruction.classicalCost).sum ≤
        (if ∀ g ∈ layer, ∀ w ∈ g.1, env w = none
          then (layer.map fun g => g.1.length + 1).sum
          else 2 * (layer.map fun g => g.1.length + 1).sum + 145 * layer.length) ∧
      (snip.map Instruction.gateCount).sum ≤
        (if ∀ g ∈ layer, ∀ w ∈ g.1, env w = none
          then layer.length
          else (layer.map fun g => g.1.length + 1).sum + 145 * layer.length) ∧
      (snip.map Instruction.layers).sum ≤
        (if ∀ g ∈ layer, ∀ w ∈ g.1, env w = none
          then (if layer = [] then 0 else 1)
          else (layer.map fun g => g.1.length + 1).sum + 145 * layer.length) ∧
      ∀ (O : I.Oracles) (s₀ : State W) (Φ : Ket (Bits (PQ Q B A))), Clean bank next Φ →
        let Φ₁ := evalCirc O s₀.wires snip Φ
        Clean bank next₁ Φ₁ ∧
        (∀ G : State W → Ket (Bits Q) → ℝ,
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (slice b r Φ₁) =
          ∑ r : Bits (Rest Q B A b), G (stateAt s₀ env b r) (applyGates (stateAt s₀ env b r).wires layer (slice b r Φ))) := by
  by_cases hfast : ∀ g ∈ layer, ∀ w ∈ g.1, env w = none
  · rw [ite_eq_left hfast, ite_eq_left hfast, ite_eq_left hfast]
    by_cases hnil : layer = []
    · subst hnil
      refine ⟨[], next, le_rfl, by simp, (fun _ h => by cases h), by simp, by simp, by simp,
        fun O s₀ Φ hclean => ⟨hclean, fun G => rfl⟩⟩
    · let layer' : List (List W × Gate (PQ Q B A)) := layer.map fun g => (g.1, Gate.mapQubits (bankEmb b) g.2)
      have hdisj' : layer'.Pairwise fun g g' => ∀ u v, g.2.qubits u ≠ g'.2.qubits v := by
        rw [List.pairwise_map]
        refine disjoint.imp fun h u v heq => h u v ((bankEmb b).injective heq)
      refine ⟨[.gates layer' hdisj'], next, le_rfl, Nat.le_add_right ..,
        fun i hi => by rw [List.mem_singleton.1 hi]; trivial, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
      · simp [Instruction.classicalCost, layer', List.map_map, Function.comp_def]
      · simp [Instruction.gateCount, layer']
      · simp [Instruction.layers, hnil]
      · refine ⟨clean_applyGates_map b hb s₀.wires layer Φ hclean, fun G => ?_⟩
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [evalCirc, layer']
        rw [slice_applyGates_map]
        congr 1
        have hagree : ∀ g ∈ layer, ∀ w ∈ g.1, s₀.wires w = (stateAt s₀ env b r).wires w := by
          intro g hg w hw; simp [stateAt, hfast g hg w hw]
        have hcongr : ∀ (l : List (List W × Gate Q)),
            (∀ g ∈ l, ∀ w ∈ g.1, s₀.wires w = (stateAt s₀ env b r).wires w) →
            ∀ ψ : Ket (Bits Q), applyGates s₀.wires l ψ = applyGates (stateAt s₀ env b r).wires l ψ := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons g' rest' ihr =>
            intro h' ψ
            simp only [applyGates, List.foldl_cons]
            have hc : (∀ w ∈ g'.1, s₀.wires w = 1) ↔ ∀ w ∈ g'.1, (stateAt s₀ env b r).wires w = 1 :=
              ⟨fun h w hw => by rw [← h' g' List.mem_cons_self w hw]; exact h w hw,
               fun h w hw => by rw [h' g' List.mem_cons_self w hw]; exact h w hw⟩
            rw [ite_congr (propext hc) (fun _ => rfl) (fun _ => rfl)]
            exact ihr (fun g'' hg'' => h' g'' (List.mem_cons_of_mem _ hg'')) _
        exact hcongr layer hagree (slice b r Φ)
  · rw [ite_eq_right hfast, ite_eq_right hfast, ite_eq_right hfast]
    -- General adaptive path: induct on `layer` using `step_one_ctrl_gate`!
    clear disjoint hfast
    induction layer generalizing next with
    | nil =>
      refine ⟨[], next, le_rfl, le_rfl, (fun _ h => by cases h), by simp, by simp, by simp,
        fun O s₀ Φ hclean => ⟨hclean, fun G => rfl⟩⟩
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hfit ⊢
      obtain ⟨s1, n1, hn01, hn1, hrev1, hc1, hg1, hl1, hsem1⟩ :=
        step_one_ctrl_gate b hb hnext1 hd.1 hd.2 (by omega) env henv
      obtain ⟨s2, n2, hn12, hn2, hrev2, hc2, hg2, hl2, hsem2⟩ :=
        ih (by omega) (by omega) (henv.mono hn01)
      refine ⟨s1 ++ s2, n2, le_trans hn01 hn12, by omega, ?_, ?_, ?_, ?_, fun O s₀ Φ hclean => ?_⟩
      · intro i hi; rcases List.mem_append.1 hi with hi | hi
        · exact hrev1 i hi
        · exact hrev2 i hi
      · rw [List.map_append, List.sum_append]; omega
      · rw [List.map_append, List.sum_append]; omega
      · rw [List.map_append, List.sum_append]; omega
      · obtain ⟨hclean1, hsum1⟩ := hsem1 O s₀ Φ hclean
        set Φ1 := evalCirc O s₀.wires s1 Φ
        obtain ⟨hclean2, hsum2⟩ := hsem2 O s₀ Φ1 hclean1
        rw [evalCirc_append]
        refine ⟨hclean2, fun G => ?_⟩
        calc ∑ r, G (stateAt s₀ env b r) (slice b r (evalCirc O s₀.wires s2 Φ1))
            = ∑ r, G (stateAt s₀ env b r) (applyGates (stateAt s₀ env b r).wires tl (slice b r Φ1)) :=
              hsum2 G
          _ = ∑ r, G (stateAt s₀ env b r) (applyGates (stateAt s₀ env b r).wires tl
                (if ∀ w ∈ hd.1, (stateAt s₀ env b r).wires w = 1 then hd.2.apply (slice b r Φ) else slice b r Φ)) :=
              hsum1 (fun s ψ => G s (applyGates s.wires tl ψ))
          _ = ∑ r, G (stateAt s₀ env b r) (applyGates (stateAt s₀ env b r).wires (hd :: tl) (slice b r Φ)) := rfl

/-- Step 7: Compile `.restart` (ZERO gates, ZERO depth, ZERO classicalCost — advances bank `bank ↦ bank + 1`!). -/
private theorem step_restart {B A : ℕ} {bank next : ℕ} (b : Fin B) (b₁ : Fin B)
    (hb : b.val = bank) (hb₁ : b₁.val = bank + 1)
    (env : W → Option (Fin A)) (s₀ : State W)
    (Φ : Ket (Bits (PQ Q B A))) (hclean : Clean bank next Φ)
    (G : State W → Ket (Bits Q) → ℝ) (hGsmul : ∀ s (c : ℂ) ψ, G s (c • ψ) = ‖c‖ ^ 2 * G s ψ) :
    Clean (bank + 1) next Φ ∧
    ∑ r₁ : Bits (Rest Q B A b₁), G (stateAt s₀ env b₁ r₁) (slice b₁ r₁ Φ) =
    ∑ r : Bits (Rest Q B A b), normSq (slice b r Φ) * G (stateAt s₀ env b r) zeroState := by
  refine ⟨hclean.mono_bank (Nat.le_succ bank), ?_⟩
  have hne : b ≠ b₁ := fun h => by have := congrArg Fin.val h; omega
  -- Split `PQ Q B A` into `(bank b) × (bank b₁) × RestBoth`!
  let RestBoth : Type := { p : PQ Q B A // (∀ q, p ≠ inl (b, q)) ∧ ∀ q, p ≠ inl (b₁, q) }
  let joinBoth (x : Bits Q) (y : Bits Q) (rb : Bits RestBoth) : Bits (PQ Q B A)
    | inl (b', q) =>
        if h : b' = b then x q
        else if h₁ : b' = b₁ then y q
        else rb ⟨inl (b', q), fun _ h' => h (Prod.mk.inj (inl.inj h')).1,
          fun _ h' => h₁ (Prod.mk.inj (inl.inj h')).1⟩
    | inr a => rb ⟨inr a, ⟨(fun _ h' => by cases h'), (fun _ h' => by cases h')⟩⟩
  -- Equivalence `Rest b₁ ≃ Bits Q × Bits RestBoth` (extracting bank `b` from `Rest b₁`).
  let joinR1 (x : Bits Q) (rb : Bits RestBoth) : Bits (Rest Q B A b₁) :=
    fun p => joinBoth x 0 rb p.1
  let splitR1 : Bits (Rest Q B A b₁) ≃ Bits Q × Bits RestBoth :=
    { toFun := fun r₁ => (fun q => r₁ ⟨inl (b, q), fun _ h => hne (Prod.mk.inj (inl.inj h)).1⟩,
        fun p => r₁ ⟨p.1, p.2.2⟩)
      invFun := fun p => joinR1 p.1 p.2
      left_inv := fun r₁ => funext fun ⟨p, hp⟩ => by
        rcases p with ⟨b', q⟩ | a
        · have hb1 : b' ≠ b₁ := fun h => hp q (by rw [h])
          by_cases hb0 : b' = b
          · subst hb0; simp [joinR1, joinBoth]
          · simp [joinR1, joinBoth, hb0, hb1]
        · rfl
      right_inv := fun ⟨x, rb⟩ => by
        ext q
        · simp [joinR1, joinBoth]
        · rcases q with ⟨⟨b', q'⟩ | a, hq0, hq1⟩
          · have hb0 : b' ≠ b := fun h => hq0 q' (by rw [h])
            have hb1 : b' ≠ b₁ := fun h => hq1 q' (by rw [h])
            simp [joinR1, joinBoth, hb0, hb1]
          · rfl }
  -- Equivalence `Rest b ≃ Bits Q × Bits RestBoth` (extracting bank `b₁` from `Rest b`).
  let joinR0 (y : Bits Q) (rb : Bits RestBoth) : Bits (Rest Q B A b) :=
    fun p => joinBoth 0 y rb p.1
  let splitR0 : Bits (Rest Q B A b) ≃ Bits Q × Bits RestBoth :=
    { toFun := fun r => (fun q => r ⟨inl (b₁, q), fun _ h => hne.symm (Prod.mk.inj (inl.inj h)).1⟩,
        fun p => r ⟨p.1, p.2.1⟩)
      invFun := fun p => joinR0 p.1 p.2
      left_inv := fun r => funext fun ⟨p, hp⟩ => by
        rcases p with ⟨b', q⟩ | a
        · have hb0 : b' ≠ b := fun h => hp q (by rw [h])
          by_cases hb1 : b' = b₁
          · subst hb1; simp [joinR0, joinBoth, hne.symm]
          · simp [joinR0, joinBoth, hb0, hb1]
        · rfl
      right_inv := fun ⟨y, rb⟩ => by
        ext q
        · simp [joinR0, joinBoth, hne.symm]
        · rcases q with ⟨⟨b', q'⟩ | a, hq0, hq1⟩
          · have hb0 : b' ≠ b := fun h => hq0 q' (by rw [h])
            have hb1 : b' ≠ b₁ := fun h => hq1 q' (by rw [h])
            simp [joinR0, joinBoth, hb0, hb1]
          · rfl }
  have hjoin1 (x y : Bits Q) (rb : Bits RestBoth) :
      joinBank b₁ y (joinR1 x rb) = joinBoth x y rb := by
    funext p; rcases p with ⟨b', q⟩ | a
    · by_cases hb1 : b' = b₁
      · subst hb1; simp [joinBoth, hne.symm]
      · by_cases hb0 : b' = b
        · subst hb0; simp [joinBank_inl_ne hne, joinR1, joinBoth]
        · simp [joinBank_inl_ne hb1, joinR1, joinBoth, hb0, hb1]
    · rfl
  have hjoin0 (x y : Bits Q) (rb : Bits RestBoth) :
      joinBank b x (joinR0 y rb) = joinBoth x y rb := by
    funext p; rcases p with ⟨b', q⟩ | a
    · by_cases hb0 : b' = b
      · subst hb0; simp [joinBoth]
      · by_cases hb1 : b' = b₁
        · subst hb1; simp [joinBank_inl_ne hne.symm, joinR0, joinBoth, hne.symm]
        · simp [joinBank_inl_ne hb0, joinR0, joinBoth, hb0, hb1]
    · rfl
  -- On `Clean bank next Φ`, any `y ≠ 0` in bank `b₁` (`b₁.val = bank + 1 > bank`) makes `Φ = 0`!
  have hzero_y (x y : Bits Q) (rb : Bits RestBoth) (hy : y ≠ 0) : Φ (joinBoth x y rb) = 0 := by
    have hex : ∃ q, y q ≠ 0 := by by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨q, hq⟩ := hex
    by_contra hΦ
    have h0 := (hclean _ hΦ).2.2 b₁ q (by omega)
    simp only [joinBoth, dite_eq_right hne.symm] at h0
    exact hq h0
  -- Hence `slice b₁ (joinR1 x rb) Φ = Φ (joinBoth x 0 rb) • zeroState`!
  have hslice1 (x : Bits Q) (rb : Bits RestBoth) :
      slice b₁ (joinR1 x rb) Φ = Φ (joinBoth x 0 rb) • zeroState := by
    funext y
    unfold slice zeroState
    rw [hjoin1, Pi.smul_apply, smul_eq_mul]
    by_cases hy : y = 0
    · subst hy; simp
    · rw [ite_eq_right hy, mul_zero, hzero_y x y rb hy]
  -- And `stateAt` depends ONLY on `rb` (not on `x` or `y`)!
  have hstate_eq (x y : Bits Q) (rb : Bits RestBoth) :
      stateAt s₀ env b₁ (joinR1 x rb) = stateAt s₀ env b (joinR0 y rb) := by
    unfold stateAt; congr 1
  -- Now reindex both sides via `splitR1` and `splitR0`!
  rw [Fintype.sum_equiv splitR1 _ (fun p => G (stateAt s₀ env b₁ (joinR1 p.1 p.2)) (slice b₁ (joinR1 p.1 p.2) Φ))
      (fun r₁ => by have hr : joinR1 (splitR1 r₁).1 (splitR1 r₁).2 = r₁ := splitR1.left_inv r₁; rw [hr]),
    Fintype.sum_prod_type]
  rw [Fintype.sum_equiv splitR0 _ (fun p => normSq (slice b (joinR0 p.1 p.2) Φ) * G (stateAt s₀ env b (joinR0 p.1 p.2)) zeroState)
      (fun r => by have hr : joinR0 (splitR0 r).1 (splitR0 r).2 = r := splitR0.left_inv r; rw [hr]),
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (0 : Bits Q)]
  · refine Finset.sum_congr rfl fun rb _ => ?_
    have hnorm : normSq (slice b (joinR0 0 rb) Φ) = ∑ x : Bits Q, ‖Φ (joinBoth x 0 rb)‖ ^ 2 := by
      unfold normSq slice
      refine Finset.sum_congr rfl fun x _ => by rw [hjoin0]
    rw [hnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hslice1 x rb, hGsmul, hstate_eq x 0 rb]
  · intro y _ hy
    refine Finset.sum_eq_zero fun rb _ => ?_
    have h0 : slice b (joinR0 y rb) Φ = 0 := funext fun x => by
      unfold slice; rw [hjoin0]; exact hzero_y x y rb hy
    rw [h0, normSq_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Main Inductive Purification Theorem (`purify_body`):**
Compiles ANY purifiable `body` into a reversible circuit `circ` over `PQ Q B A` satisfying BOTH:
1. Exact semantic equivalence (`∑ z, ‖Φ' z‖² * f (wireOf s₀ env' z outW) = ∑ r, mean O ... body ...`),
2. Universal `IsPurifiable` resource bounds (assuming `hcost1`, `hcost2`), AND
3. Zero/near-zero overhead resource bounds whenever `NonAdaptiveBodyK tainted body K`! -/
private theorem purify_body [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (hcost1 : 2 * Fintype.card (I.Query I.hash) + 1 ≤ I.cost I.hash)
    (hcost2 : Fintype.card (I.Query I.hash) + I.hashLayers ≤ I.cost I.hash)
    {B A : ℕ} (body : List (Instruction I W Q)) (hpur : ∀ i ∈ body, IsPurifiableInst i) :
    ∀ (bank next : ℕ) (hnext1 : 1 ≤ next)
      (hbank : bank + countRestarts body < B)
      (hanc : next + ancNeeded body ≤ A)
      (env : W → Option (Fin A)) (henv : EnvBound next env),
    ∃ (circ : List (Instruction I W (PQ Q B A))) (env' : W → Option (Fin A)) (bank' next' : ℕ),
      bank ≤ bank' ∧ bank' ≤ bank + countRestarts body ∧
      next ≤ next' ∧ next' ≤ next + ancNeeded body ∧
      EnvBound next' env' ∧
      (∀ i ∈ circ, i.Reversible) ∧
      -- Universal `IsPurifiable` resource bounds:
      (circ.map Instruction.classicalCost).sum ≤
        5 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum ∧
      (circ.map Instruction.gateCount).sum ≤
        3 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum ∧
      (circ.map Instruction.layers).sum ≤
        3 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum ∧
      -- Tight `NonAdaptiveBodyK` bounds (ZERO overhead when `K = 0`!):
      (∀ (tainted : W → Prop) (K : ℕ), NonAdaptiveBodyK tainted body K →
        (∀ w, env w ≠ none → tainted w) →
        (circ.map Instruction.classicalCost).sum ≤ (body.map Instruction.classicalCost).sum + 5 * K ∧
        (circ.map Instruction.gateCount).sum ≤ (body.map Instruction.gateCount).sum + 3 * K ∧
        (circ.map Instruction.layers).sum ≤ (body.map Instruction.layers).sum + 3 * K) ∧
      -- Exact semantic equivalence:
      ∀ (O : I.Oracles) (s₀ : State W) (f : Bit → ℝ) (outW : W) (Φ : Ket (Bits (PQ Q B A))),
        Clean bank next Φ →
        let Φ' := evalCirc O s₀.wires circ Φ
        Clean bank' next' Φ' ∧
        ∑ z : Bits (PQ Q B A), ‖Φ' z‖ ^ 2 * f (wireOf s₀ env' z outW) =
        ∑ r : Bits (Rest Q B A ⟨bank, by omega⟩),
          mean O (fun s => f (s.wires outW)) body
            (stateAt s₀ env ⟨bank, by omega⟩ r) (slice ⟨bank, by omega⟩ r Φ) := by
  induction body with
  | nil =>
    intro bank next hnext1 hbank hanc env henv
    let b : Fin B := ⟨bank, by simp [countRestarts] at hbank; omega⟩
    refine ⟨[], env, bank, next, le_rfl, by simp [countRestarts], le_rfl, by simp [ancNeeded], henv,
      (fun _ h => by cases h), by simp, by simp, by simp,
      fun _ _ _ _ => ⟨by simp, by simp, by simp⟩, fun O s₀ f outW Φ hclean => ⟨hclean, ?_⟩⟩
    rw [Fintype.sum_equiv (splitBank b) _ (fun p => ‖Φ (joinBank b p.1 p.2)‖ ^ 2 * f (wireOf s₀ env (joinBank b p.1 p.2) outW))
        (fun z => by have hz : joinBank b (splitBank b z).1 (splitBank b z).2 = z := (splitBank b).left_inv z; rw [hz]; rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mean_nil, normSq, slice, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by rw [wireOf_joinBank]
  | cons inst rest ih =>
    intro bank next hnext1 hbank hanc env henv
    have hinst : IsPurifiableInst inst := hpur inst List.mem_cons_self
    have hrest : ∀ j ∈ rest, IsPurifiableInst j := fun j hj => hpur j (List.mem_cons_of_mem _ hj)
    let b : Fin B := ⟨bank, by
      have : countRestarts rest ≤ countRestarts (inst :: rest) := by cases inst <;> simp [countRestarts]
      omega⟩
    have hb : b.val = bank := rfl
    have hanc_cons : ancNeeded (inst :: rest) = instAnc inst + ancNeeded rest := rfl
    cases inst with
    | queries n reg =>
      rw [hanc_cons] at hanc ⊢
      simp only [countRestarts, instAnc, List.map_cons, List.sum_cons, zero_add] at hbank hanc ⊢
      obtain ⟨snip, hrevS, hcS, hgS, hlS, hsemS⟩ := step_queries b hb n reg
      obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
        ih hrest bank next hnext1 hbank hanc env henv
      refine ⟨snip ++ cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv',
        fun i hi => (List.mem_append.1 hi).elim (hrevS i) (hrevR i), ?_, ?_, ?_, ?_, fun O s₀ f outW Φ hclean => ?_⟩
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]
        have hhl : (if n = 0 then 0 else I.hashLayers) ≤ 145 * (n * I.cost I.hash) := by
          split_ifs with hn
          · exact Nat.zero_le _
          · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
            have h1 : I.hashLayers ≤ I.cost I.hash := by omega
            have h2 : I.cost I.hash ≤ n * I.cost I.hash := Nat.le_mul_of_pos_left _ hn1
            omega
        omega
      · intro tainted K hna htaint
        obtain ⟨hcN, hgN, hlN⟩ := hnaR tainted K hna htaint
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append, List.sum_append]
        have hl_le : (if n = 0 then 0 else I.hashLayers) ≤ I.hashLayers := by split_ifs <;> omega
        simp only [Instruction.classicalCost, Instruction.gateCount, Instruction.layers]
        omega
      · obtain ⟨hclean1, hslice1⟩ := hsemS O s₀ env Φ hclean
        obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW (evalCirc O s₀.wires snip Φ) hclean1
        rw [evalCirc_append]
        refine ⟨hclean', heq'.trans (Finset.sum_congr rfl fun r _ => by rw [mean_queries, hslice1 r])⟩
    | rename w p q =>
      rw [hanc_cons] at hanc ⊢
      simp only [countRestarts, instAnc, List.map_cons, List.sum_cons, zero_add] at hbank hanc ⊢
      obtain ⟨snip, hrevS, hcS, hgS, hlS, hsemS⟩ := step_rename b hb env w p q
      obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
        ih hrest bank next hnext1 hbank hanc env henv
      refine ⟨snip ++ cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv',
        fun i hi => (List.mem_append.1 hi).elim (hrevS i) (hrevR i), ?_, ?_, ?_, ?_, fun O s₀ f outW Φ hclean => ?_⟩
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]
        have : (if env w = none then 0 else 1) ≤ 1 := by split_ifs <;> omega
        omega
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]
        have : (if env w = none then 0 else 1) ≤ 1 := by split_ifs <;> omega
        omega
      · intro tainted K hna htaint
        have hwn : env w = none := by_contra fun hne => hna.1 (htaint w hne)
        rw [ite_eq_left hwn] at hgS hlS
        obtain ⟨hcN, hgN, hlN⟩ := hnaR tainted K hna.2 htaint
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append, List.sum_append]
        simp only [Instruction.classicalCost, Instruction.gateCount, Instruction.layers]
        omega
      · obtain ⟨hclean1, hslice1⟩ := hsemS O s₀ Φ hclean
        obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW (evalCirc O s₀.wires snip Φ) hclean1
        rw [evalCirc_append]
        refine ⟨hclean', heq'.trans (Finset.sum_congr rfl fun r _ => by rw [mean_rename, hslice1 r])⟩
    | gates layer disjoint =>
      rw [hanc_cons] at hanc ⊢
      simp only [countRestarts, instAnc, List.map_cons, List.sum_cons] at hbank hanc ⊢
      obtain ⟨snip, n1, hn01, hn1, hrevS, hcS, hgS, hlS, hsemS⟩ :=
        step_gates b hb hnext1 layer disjoint (by omega) env henv
      obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
        ih hrest bank n1 (by omega) hbank (by omega) env (henv.mono hn01)
      refine ⟨snip ++ cR, env', bank', next', hbk0, hbk1, le_trans hn01 hnx0, by omega, henv',
        fun i hi => (List.mem_append.1 hi).elim (hrevS i) (hrevR i), ?_, ?_, ?_, ?_, fun O s₀ f outW Φ hclean => ?_⟩
      · rw [List.map_append, List.sum_append]
        simp only [Instruction.classicalCost, Instruction.gateCount]
        split_ifs at hcS <;> omega
      · rw [List.map_append, List.sum_append]
        simp only [Instruction.classicalCost, Instruction.gateCount]
        split_ifs at hgS <;> omega
      · rw [List.map_append, List.sum_append]
        simp only [Instruction.classicalCost, Instruction.gateCount]
        split_ifs at hlS
        · omega
        · have hpos : 1 ≤ layer.length := List.length_pos_iff.2 (by assumption)
          omega
        · omega
      · intro tainted K hna htaint
        have hfast : ∀ g ∈ layer, ∀ w ∈ g.1, env w = none := fun g hg w hw =>
          by_contra fun hne => hna.1 g hg w hw (htaint w hne)
        rw [ite_eq_left hfast] at hcS hgS hlS
        obtain ⟨hcN, hgN, hlN⟩ := hnaR tainted K hna.2 htaint
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append, List.sum_append]
        have hl1 : (if layer = [] then 0 else 1) ≤ 1 := by split_ifs <;> omega
        simp only [Instruction.classicalCost, Instruction.gateCount, Instruction.layers]
        omega
      · obtain ⟨hclean1, hsum1⟩ := hsemS O s₀ Φ hclean
        obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW (evalCirc O s₀.wires snip Φ) hclean1
        rw [evalCirc_append]
        refine ⟨hclean', heq'.trans (hsum1 (fun s ψ => mean O (fun s' => f (s'.wires outW)) rest s ψ))⟩
    | measure n qubits outcomes =>
      rw [hanc_cons] at hanc ⊢
      simp only [countRestarts, instAnc, List.map_cons, List.sum_cons] at hbank hanc ⊢
      obtain ⟨snip, env1, n1, hn01, hn1, henv1, hdom1, hrevS, hcS, hgS, hlS, hsemS⟩ :=
        step_measure b hb hnext1 (by omega) env henv qubits outcomes
      obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
        ih hrest bank n1 (by omega) hbank (by omega) env1 henv1
      refine ⟨snip ++ cR, env', bank', next', hbk0, hbk1, le_trans hn01 hnx0, by omega, henv',
        fun i hi => (List.mem_append.1 hi).elim (hrevS i) (hrevR i), ?_, ?_, ?_, ?_, fun O s₀ f outW Φ hclean => ?_⟩
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Instruction.gateCount]
        have h1 : (if n = 0 then 0 else 1) ≤ n := by split_ifs <;> omega
        omega
      · intro tainted K hna htaint
        have htaint1 : ∀ w, env1 w ≠ none → tainted w ∨ ∃ k : Fin n, outcomes k = w := fun w hw =>
          (hdom1 w hw).imp (htaint w) id
        obtain ⟨hcN, hgN, hlN⟩ := hnaR (fun w => tainted w ∨ ∃ k : Fin n, outcomes k = w) K hna htaint1
        rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append, List.sum_append]
        have hl1 : (if n = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
        simp only [Instruction.classicalCost, Instruction.gateCount, Instruction.layers]
        omega
      · obtain ⟨hclean1, hsum1⟩ := hsemS O s₀ Φ hclean
        obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW (evalCirc O s₀.wires snip Φ) hclean1
        rw [evalCirc_append]
        refine ⟨hclean', heq'.trans (hsum1 (fun s ψ => mean O (fun s' => f (s'.wires outW)) rest s ψ)
          (fun s => mean_zero O _ rest s))⟩
    | restart =>
      rw [hanc_cons] at hanc ⊢
      simp only [countRestarts, instAnc, List.map_cons, List.sum_cons, zero_add] at hbank hanc ⊢
      obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
        ih hrest (bank + 1) next hnext1 (by omega) hanc env henv
      refine ⟨cR, env', bank', next', by omega, by omega, hnx0, hnx1, henv', hrevR, ?_, ?_, ?_, ?_,
        fun O s₀ f outW Φ hclean => ?_⟩
      · simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · simp [Instruction.classicalCost, Instruction.gateCount]; omega
      · intro _ _ hna; exact False.elim hna
      · let b₁ : Fin B := ⟨bank + 1, by omega⟩
        obtain ⟨hclean1, hsum1⟩ := step_restart b b₁ hb rfl env s₀ Φ hclean
          (fun s ψ => mean O (fun s' => f (s'.wires outW)) rest s ψ)
          (fun s c ψ => mean_smul O _ rest s ψ c)
        obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW Φ hclean1
        exact ⟨hclean', heq'.trans hsum1⟩
    | classical s =>
      cases s with
      | load _ _ _ => exact False.elim hinst
      | store _ _ _ => exact False.elim hinst
      | gate op wa wb res =>
        rw [hanc_cons] at hanc ⊢
        simp only [countRestarts, instAnc, List.map_cons, List.sum_cons] at hbank hanc ⊢
        obtain ⟨snip, env1, n1, hn01, hn1, henv1, hdom1, hrevS, hcS, hgS, hlS, hsemS⟩ :=
          step_classical_gate (Q := Q) b hnext1 (by omega) env henv op wa wb res
        obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
          ih hrest bank n1 (by omega) hbank (by omega) env1 henv1
        refine ⟨snip ++ cR, env', bank', next', hbk0, hbk1, le_trans hn01 hnx0, by omega, henv',
          fun i hi => (List.mem_append.1 hi).elim (hrevS i) (hrevR i), ?_, ?_, ?_, ?_, fun O s₀ f outW Φ hclean => ?_⟩
        · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Step.cost, Instruction.gateCount]; omega
        · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Step.cost, Instruction.gateCount]; omega
        · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Step.cost, Instruction.gateCount]; omega
        · intro tainted K hna htaint
          cases K with
          | zero => exact False.elim hna
          | succ K' =>
            have htaint1 : ∀ w, env1 w ≠ none → tainted w ∨ w = res := fun w hw =>
              (hdom1 w hw).imp (htaint w) id
            obtain ⟨hcN, hgN, hlN⟩ := hnaR (fun w => tainted w ∨ w = res) K' hna htaint1
            rw [List.map_append, List.sum_append, List.map_append, List.sum_append, List.map_append, List.sum_append]
            simp only [Instruction.classicalCost, Step.cost, Instruction.gateCount, Instruction.layers]
            omega
        · obtain ⟨hclean1, hsum1⟩ := hsemS O s₀ Φ hclean
          obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW (evalCirc O s₀.wires snip Φ) hclean1
          rw [evalCirc_append]
          refine ⟨hclean', heq'.trans (hsum1 (fun s ψ => mean O (fun s' => f (s'.wires outW)) rest s ψ)
            (fun s => mean_zero O _ rest s))⟩
      | ask k query answer =>
        have hk : k = I.hash := hinst
        subst hk
        rw [hanc_cons] at hanc ⊢
        simp only [countRestarts, instAnc, List.map_cons, List.sum_cons] at hbank hanc ⊢
        obtain ⟨snip, env1, n1, hn01, hn1, henv1, hrevS, hcS, hgS, hlS, hsemS⟩ :=
          step_classical_hash (Q := Q) b hnext1 (by omega) env henv query answer
        obtain ⟨cR, env', bank', next', hbk0, hbk1, hnx0, hnx1, henv', hrevR, hcR, hgR, hlR, hnaR, hsemR⟩ :=
          ih hrest bank n1 (by omega) hbank (by omega) env1 henv1
        refine ⟨snip ++ cR, env', bank', next', hbk0, hbk1, le_trans hn01 hnx0, by omega, henv',
          fun i hi => (List.mem_append.1 hi).elim (hrevS i) (hrevR i), ?_, ?_, ?_, ?_, fun O s₀ f outW Φ hclean => ?_⟩
        · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Step.cost, Instruction.gateCount]; omega
        · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Step.cost, Instruction.gateCount]; omega
        · rw [List.map_append, List.sum_append]; simp [Instruction.classicalCost, Step.cost, Instruction.gateCount]; omega
        · intro _ _ hna; exact False.elim hna
        · obtain ⟨hclean1, hsum1⟩ := hsemS O s₀ Φ hclean
          obtain ⟨hclean', heq'⟩ := hsemR O s₀ f outW (evalCirc O s₀.wires snip Φ) hclean1
          rw [evalCirc_append]
          refine ⟨hclean', heq'.trans (hsum1 (fun s ψ => mean O (fun s' => f (s'.wires outW)) rest s ψ)
            (fun s => mean_zero O _ rest s))⟩

/-- **Universal Zero-QRAM SSA Deferred-Measurement Purification Theorem (`purify_isPurifiable`):**
Every `E : QuantumProgram I In Unit` with `E.instructions = prelude.map .classical ++ body` where
`∀ i ∈ body, IsPurifiableInst i` compiles into an EXACT `IsOneCircuit` program `E'` with:
- `∀ O x, E'.accepts O x = E.accepts O x` (100% EXACT — ZERO statistical error!),
- `E'.classicalCost ≤ (prelude.map Step.cost).sum + 5 * bodyCost + 145 * bodyGates + 3`,
- `E'.gates ≤ 3 * bodyCost + 145 * bodyGates + 2`,
- `E'.depth ≤ 3 * bodyCost + 145 * bodyGates + 2`,
- AND if `NonAdaptiveBodyK (fun _ => False) body K`, then:
  - `E'.classicalCost ≤ E.classicalCost + 5 * K + 3`,
  - `E'.gates ≤ E.gates + 3 * K + 2`,
  - `E'.depth ≤ E.depth + 3 * K + 2`! -/
theorem purify_isPurifiable {In : Type} [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (hcost1 : 2 * Fintype.card (I.Query I.hash) + 1 ≤ I.cost I.hash)
    (hcost2 : Fintype.card (I.Query I.hash) + I.hashLayers ≤ I.cost I.hash)
    (E : QuantumProgram I In Unit)
    (prelude : List (Step I.toInterface (In ⊕ E.Wire)))
    (body : List (Instruction I (In ⊕ E.Wire) E.Qubit))
    (hpur : ∀ i ∈ body, IsPurifiableInst i)
    (heq : E.instructions = prelude.map .classical ++ body) :
    ∃ E' : QuantumProgram I In Unit,
      E'.IsOneCircuit ∧
      (∀ O x, E'.accepts O x = E.accepts O x) ∧
      E'.classicalCost ≤ (prelude.map Step.cost).sum +
        5 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum + 3 ∧
      E'.gates ≤ 3 * (body.map Instruction.classicalCost).sum +
        145 * (body.map Instruction.gateCount).sum + 2 ∧
      E'.depth ≤ 3 * (body.map Instruction.classicalCost).sum +
        145 * (body.map Instruction.gateCount).sum + 2 ∧
      (∀ K : ℕ, NonAdaptiveBodyK (fun _ => False) body K →
        E'.classicalCost ≤ E.classicalCost + 5 * K + 3 ∧
        E'.gates ≤ E.gates + 3 * K + 2 ∧
        E'.depth ≤ E.depth + 3 * K + 2) := by
  let B := countRestarts body + 1
  let A := ancNeeded body + 2
  let env0 : (In ⊕ E.Wire) → Option (Fin A) := fun _ => none
  have henv0 : EnvBound 1 env0 := fun _ _ h => by cases h
  obtain ⟨circ, env', bank', next', _, _, _, hnx1, henv', hrev, hcU, hgU, hlU, hnaU, hsem⟩ :=
    purify_body (Q := E.Qubit) (B := B) (A := A) hcost1 hcost2 body hpur 0 1 le_rfl (by dsimp [B]; omega)
      (by dsimp [A]; omega) env0 henv0
  -- Final output extraction: either `env' (E.output ()) = some a` (0 extra gates) or load via `pauliXGate` (+1 gate).
  have hfinal : ∃ (tail : List (Instruction I (In ⊕ E.Wire) (PQ E.Qubit B A))) (ans : PQ E.Qubit B A),
      (∀ i ∈ tail, i.Reversible) ∧
      (tail.map Instruction.classicalCost).sum ≤ 2 ∧
      (tail.map Instruction.gateCount).sum ≤ 1 ∧
      (tail.map Instruction.layers).sum ≤ 1 ∧
      ∀ (O : I.Oracles) (s₀ : State (In ⊕ E.Wire)) (Φ' : Ket (Bits (PQ E.Qubit B A))),
        Clean bank' next' Φ' →
        let Φ'' := evalCirc O s₀.wires tail Φ'
        mean O (fun s => if s.wires ∘ E.output = fun _ => 1 then 1 else 0)
          [.measure 1 (fun _ => ans) (fun _ => E.output ())] s₀ Φ'' =
        ∑ z : Bits (PQ E.Qubit B A), ‖Φ' z‖ ^ 2 * if wireOf s₀ env' z (E.output ()) = 1 then 1 else 0 := by
    cases hout : env' (E.output ()) with
    | some a =>
      refine ⟨[], inr a, (fun _ h => by cases h), by simp, by simp, by simp, fun O s₀ Φ' _ => ?_⟩
      simp only [evalCirc, mean_measure, mean_nil]
      let e1 : Bits (Fin 1) ≃ Bit := ⟨fun x => x 0, fun b _ => b, fun x => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
      rw [Fintype.sum_equiv e1 _ (fun b =>
          normSq (collapse (fun _ : Fin 1 => inr a) (fun _ => b) Φ') *
            (if ((s₀.write (fun _ : Fin 1 => E.output ()) (fun _ => b)).wires ∘ E.output) = fun _ => 1 then 1 else 0))
        (fun x => by have hx : (fun _ : Fin 1 => e1 x) = x := e1.left_inv x; rw [hx])]
      have huniv : (Finset.univ : Finset Bit) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : Bit) ≠ 1)]
      have hwr (b : Bit) :
          (((s₀.write (fun _ : Fin 1 => E.output ()) (fun _ => b)).wires ∘ E.output) = fun _ => 1) ↔ b = 1 := by
        constructor
        · intro h
          have h1 := congrFun h ()
          simp only [Function.comp_apply, State.write] at h1
          have hinj : Injective (fun _ : Fin 1 => E.output ()) := fun i j _ => Subsingleton.elim i j
          have he := hinj.extend_apply (fun _ => b) s₀.wires 0
          rwa [he] at h1
        · intro hb; subst hb; funext u; cases u
          simp only [Function.comp_apply, State.write]
          have hinj : Injective (fun _ : Fin 1 => E.output ()) := fun i j _ => Subsingleton.elim i j
          exact hinj.extend_apply (fun _ => 1) s₀.wires 0
      rw [ite_eq_right (fun h => zero_ne_one ((hwr 0).1 h)), mul_zero, zero_add,
        ite_eq_left ((hwr 1).2 rfl), mul_one]
      unfold normSq collapse
      refine Finset.sum_congr rfl fun z _ => ?_
      have hiff : (z ∘ fun _ : Fin 1 => inr a) = (fun _ => 1) ↔ z (inr a) = 1 :=
        ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
      by_cases h1 : z (inr a) = 1
      · rw [ite_eq_left (hiff.2 h1)]; simp [wireOf, hout, h1]
      · rw [ite_eq_right (fun h => h1 (hiff.1 h))]; simp [wireOf, hout, h1]
    | none =>
      let a_out : Fin A := ⟨next', by dsimp [A] at hnx1 ⊢; omega⟩
      let tail : List (Instruction I (In ⊕ E.Wire) (PQ E.Qubit B A)) :=
        [.gates [([E.output ()], pauliXGate (inr a_out))] (List.pairwise_singleton _ _)]
      refine ⟨tail, inr a_out, fun i hi => by rw [List.mem_singleton.1 hi]; trivial,
        by simp [tail, Instruction.classicalCost], by simp [tail, Instruction.gateCount],
        by simp [tail, Instruction.layers], fun O s₀ Φ' hcl' => ?_⟩
      simp only [mean_measure, mean_nil]
      let e1 : Bits (Fin 1) ≃ Bit := ⟨fun x => x 0, fun b _ => b, fun x => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
      set Φ'' := evalCirc O s₀.wires tail Φ'
      rw [Fintype.sum_equiv e1 _ (fun b =>
          normSq (collapse (fun _ : Fin 1 => inr a_out) (fun _ => b) Φ'') *
            (if ((s₀.write (fun _ : Fin 1 => E.output ()) (fun _ => b)).wires ∘ E.output) = fun _ => 1 then 1 else 0))
        (fun x => by have hx : (fun _ : Fin 1 => e1 x) = x := e1.left_inv x; rw [hx])]
      have huniv : (Finset.univ : Finset Bit) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : Bit) ≠ 1)]
      have hwr (b : Bit) :
          (((s₀.write (fun _ : Fin 1 => E.output ()) (fun _ => b)).wires ∘ E.output) = fun _ => 1) ↔ b = 1 := by
        constructor
        · intro h
          have h1 := congrFun h ()
          simp only [Function.comp_apply, State.write] at h1
          have hinj : Injective (fun _ : Fin 1 => E.output ()) := fun i j _ => Subsingleton.elim i j
          have he := hinj.extend_apply (fun _ => b) s₀.wires 0
          rwa [he] at h1
        · intro hb; subst hb; funext u; cases u
          simp only [Function.comp_apply, State.write]
          have hinj : Injective (fun _ : Fin 1 => E.output ()) := fun i j _ => Subsingleton.elim i j
          exact hinj.extend_apply (fun _ => 1) s₀.wires 0
      rw [ite_eq_right (fun h => zero_ne_one ((hwr 0).1 h)), mul_zero, zero_add,
        ite_eq_left ((hwr 1).2 rfl), mul_one]
      have hΦ'' (z : Bits (PQ E.Qubit B A)) :
          Φ'' z = Φ' (Function.update z (inr a_out) (z (inr a_out) + s₀.wires (E.output ()))) := by
        simp only [Φ'', tail, evalCirc, applyGates, List.foldl_cons, List.foldl_nil, List.mem_singleton,
          forall_eq]
        rcases bit_eq_zero_or_one (s₀.wires (E.output ())) with h0 | h1
        · rw [ite_eq_right (by rw [h0]; exact zero_ne_one), h0, add_zero, Function.update_eq_self]
        · rw [ite_eq_left h1, h1, pauliXGate_apply]
      have hwire_eq (z : Bits (PQ E.Qubit B A)) :
          wireOf s₀ env' z (E.output ()) = s₀.wires (E.output ()) := by simp [wireOf, hout]
      simp only [hwire_eq]
      by_cases h1 : s₀.wires (E.output ()) = 1
      · rw [ite_eq_left h1]
        -- `Φ'' z = Φ' (update z (inr a_out) (z (inr a_out) + 1))`, and `Φ'` is supported on `z (inr a_out) = 0`.
        let τ : Bits (PQ E.Qubit B A) ≃ Bits (PQ E.Qubit B A) :=
          { toFun := fun z => Function.update z (inr a_out) (z (inr a_out) + 1)
            invFun := fun z => Function.update z (inr a_out) (z (inr a_out) + 1)
            left_inv := fun z => funext fun p => by
              by_cases hp : p = inr a_out
              · subst hp; simp [add_assoc, ZModModule.add_self]
              · simp [Function.update_of_ne hp]
            right_inv := fun z => funext fun p => by
              by_cases hp : p = inr a_out
              · subst hp; simp [add_assoc, ZModModule.add_self]
              · simp [Function.update_of_ne hp] }
        unfold normSq collapse
        trans (∑ z : Bits (PQ E.Qubit B A),
          ‖if (τ z ∘ fun _ : Fin 1 => inr a_out) = fun _ => 1 then Φ'' (τ z) else 0‖ ^ 2)
        · convert (τ.sum_comp (fun z => ‖if (z ∘ fun _ : Fin 1 => inr a_out) = fun _ => 1 then Φ'' z else 0‖ ^ 2)).symm
        refine Finset.sum_congr rfl fun z _ => ?_
        have hτΦ : Φ'' (τ z) = Φ' z := by rw [hΦ'', h1]; exact congrArg Φ' (τ.left_inv z)
        rw [hτΦ, mul_one]
        by_cases hΦ0 : Φ' z = 0
        · rw [hΦ0]; split_ifs <;> simp
        · have hz0 : z (inr a_out) = 0 := (hcl' z hΦ0).2.1 a_out (by dsimp [a_out]; omega)
          have hτ1 : (τ z ∘ fun _ : Fin 1 => inr a_out) = fun _ => 1 :=
            funext fun _ => by simp [τ, hz0]
          rw [ite_eq_left hτ1]
      · rw [ite_eq_right h1]
        have h0 : s₀.wires (E.output ()) = 0 := (bit_eq_zero_or_one _).resolve_right h1
        unfold normSq collapse
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_zero]
        by_cases hmatch : (z ∘ fun _ : Fin 1 => inr a_out) = fun _ => 1
        · rw [ite_eq_left hmatch]
          have hz1 : z (inr a_out) = 1 := congrFun hmatch 0
          have hΦ0 : Φ'' z = 0 := by
            rw [hΦ'', h0, add_zero, Function.update_eq_self]
            by_contra hne
            have := (hcl' z hne).2.1 a_out (by dsimp [a_out]; omega)
            exact one_ne_zero (hz1.symm.trans this)
          rw [hΦ0, norm_zero, zero_pow (by decide)]
        · rw [ite_eq_right hmatch, norm_zero, zero_pow (by decide)]
  obtain ⟨tail, ans, hrevT, hcT, hgT, hlT, hsemT⟩ := hfinal
  let fullCirc := circ ++ tail
  have hrevFull : ∀ i ∈ fullCirc, i.Reversible := fun i hi =>
    (List.mem_append.1 hi).elim (hrev i) (hrevT i)
  let E' : QuantumProgram I In Unit :=
    { Wire := E.Wire
      Qubit := PQ E.Qubit B A
      instructions := prelude.map .classical ++ fullCirc ++ [.measure 1 (fun _ => ans) (fun _ => E.output ())]
      output := E.output }
  refine ⟨E', ⟨prelude, fullCirc, ans, hrevFull, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro O x
    unfold QuantumProgram.accepts QuantumProgram.prob
    dsimp only [E']
    rw [heq, List.append_assoc, mean_prelude_append, mean_prelude_append]
    set s₀ := prelude.foldl (Step.run O) (.start x)
    rw [mean_reversible_append O _ hrevFull s₀ zeroState]
    have hev : evalCirc O s₀.wires fullCirc zeroState =
        evalCirc O s₀.wires tail (evalCirc O s₀.wires circ zeroState) := evalCirc_append ..
    rw [hev]
    obtain ⟨hcl', hbody_eq⟩ := hsem O s₀ (fun b => if b = 1 then 1 else 0) (E.output ()) zeroState clean_zeroState
    have hmean_eq := hsemT O s₀ _ hcl'
    -- Collapse the `r` sum on `zeroState` to the unique nonzero term `r = 0`!
    let b0 : Fin B := ⟨0, by dsimp [B]; omega⟩
    have htail : (∑ r : Bits (Rest E.Qubit B A b0),
        mean O (fun s => if s.wires (E.output ()) = 1 then 1 else 0) body
          (stateAt s₀ env0 b0 r) (slice b0 r zeroState)) =
        mean O (fun s => if s.wires ∘ E.output = fun _ => 1 then 1 else 0) body s₀ zeroState := by
      rw [Finset.sum_eq_single (0 : Bits (Rest E.Qubit B A b0))]
      · have hst0 : stateAt (Q := E.Qubit) s₀ env0 b0 0 = s₀ := by unfold stateAt; congr 1
        have hsl0 : slice b0 0 (zeroState : Ket (Bits (PQ E.Qubit B A))) = zeroState := by
          funext q; unfold slice zeroState
          have hiff : joinBank b0 q (0 : Bits (Rest E.Qubit B A b0)) = 0 ↔ q = 0 := by
            constructor
            · intro h; funext u; simpa using congrFun h (inl (b0, u))
            · intro h; subst h; funext p; rcases p with ⟨b', u⟩ | a
              · by_cases hb' : b' = b0
                · subst hb'; simp
                · simp [hb']
              · rfl
          by_cases hq : q = 0
          · rw [ite_eq_left (hiff.2 hq), ite_eq_left hq]
          · rw [ite_eq_right (fun h => hq (hiff.1 h)), ite_eq_right hq]
        rw [hst0, hsl0]
        congr 1; funext s
        have hiff : s.wires ∘ E.output = (fun _ => 1) ↔ s.wires (E.output ()) = 1 :=
          ⟨fun h => congrFun h (), fun h => funext fun () => h⟩
        by_cases h1 : s.wires (E.output ()) = 1
        · rw [ite_eq_left h1, ite_eq_left (hiff.2 h1)]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.1 h))]
      · intro r _ hr
        have hsl0 : slice b0 r (zeroState : Ket (Bits (PQ E.Qubit B A))) = 0 := by
          funext q; unfold slice zeroState
          have hne : joinBank b0 q r ≠ 0 := by
            intro h; apply hr; funext p
            have hp := congrFun h p.1
            have heq' : joinBank b0 q r p.1 = r p := congrFun (congrArg Prod.snd ((splitBank b0).right_inv (q, r))) p
            rwa [heq'] at hp
          exact ite_eq_right hne
        rw [hsl0, mean_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    convert hmean_eq.trans (hbody_eq.trans htail) using 2 <;> (funext s; congr 1)
  · unfold QuantumProgram.classicalCost
    dsimp only [E', fullCirc]
    have hpre_c : ((prelude.map (Instruction.classical (I := I) (Q := PQ E.Qubit B A))).map Instruction.classicalCost).sum =
        (prelude.map Step.cost).sum := by rw [List.map_map]; rfl
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Instruction.classicalCost, hpre_c]
    omega
  · unfold QuantumProgram.gates
    dsimp only [E', fullCirc]
    simp only [List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton,
      Instruction.gateCount, Function.comp_def]
    have hpre0 : (prelude.map fun _ => (0 : ℕ)).sum = 0 := by
      induction prelude with | nil => rfl | cons _ _ _ => simp
    rw [hpre0, zero_add]
    omega
  · unfold QuantumProgram.depth
    dsimp only [E', fullCirc]
    rw [longestPhase_oneCircuit prelude hrevFull]
    rw [List.map_append, List.sum_append]
    omega
  · intro K hna
    obtain ⟨hcN, hgN, hlN⟩ := hnaU (fun _ => False) K hna (fun _ h => absurd rfl h)
    have hpre_cost : ∀ (Q' : Type), ((prelude.map (Instruction.classical (I := I) (Q := Q'))).map Instruction.classicalCost).sum =
        (prelude.map Step.cost).sum := fun _ => by rw [List.map_map]; rfl
    have hpre_gates : ∀ (Q' : Type), ((prelude.map (Instruction.classical (I := I) (Q := Q'))).map Instruction.gateCount).sum = 0 :=
      fun _ => List.sum_eq_zero fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hi
        rfl
    have hpre_layers : ∀ (Q' : Type), ((prelude.map (Instruction.classical (I := I) (Q := Q'))).map Instruction.layers).sum = 0 :=
      fun _ => List.sum_eq_zero fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hi
        rfl
    have hE_cost : E.classicalCost = (prelude.map Step.cost).sum + (body.map Instruction.classicalCost).sum := by
      rw [QuantumProgram.classicalCost, heq, List.map_append, List.sum_append, hpre_cost E.Qubit]
    have hE_gates : E.gates = (body.map Instruction.gateCount).sum := by
      rw [QuantumProgram.gates, heq, List.map_append, List.sum_append, hpre_gates E.Qubit, zero_add]
    have hE_depth : E.depth = (body.map Instruction.layers).sum := by
      rw [QuantumProgram.depth, heq, longestPhase_noRestart]
      · rw [zero_add, List.map_append, List.sum_append, hpre_layers E.Qubit, zero_add]
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · obtain ⟨s, _, rfl⟩ := List.mem_map.1 hi; intro h; cases h
        · exact hna.noRestart i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [hE_cost]; unfold QuantumProgram.classicalCost; dsimp only [E', fullCirc]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Instruction.classicalCost, hpre_cost (PQ E.Qubit B A)]
      omega
    · rw [hE_gates]; unfold QuantumProgram.gates; dsimp only [E', fullCirc]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Instruction.gateCount, hpre_gates (PQ E.Qubit B A), zero_add]
      omega
    · rw [hE_depth]; unfold QuantumProgram.depth; dsimp only [E', fullCirc]
      rw [longestPhase_oneCircuit prelude hrevFull, List.map_append, List.sum_append]
      omega

/-- Clean corollary for `IsMultiMeasurePostProc K`: ZERO QRAM, EXACT `accepts`, additive `+5K+3` / `+3K+2` / `+3K+2`! -/
theorem purify_multiMeasurePostProc {In : Type} [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (hcost1 : 2 * Fintype.card (I.Query I.hash) + 1 ≤ I.cost I.hash)
    (hcost2 : Fintype.card (I.Query I.hash) + I.hashLayers ≤ I.cost I.hash)
    (E : QuantumProgram I In Unit) {K : ℕ} (h : IsMultiMeasurePostProc E K) :
    ∃ E' : QuantumProgram I In Unit,
      E'.IsOneCircuit ∧
      (∀ O x, E'.accepts O x = E.accepts O x) ∧
      E'.classicalCost ≤ E.classicalCost + 5 * K + 3 ∧
      E'.gates ≤ E.gates + 3 * K + 2 ∧
      E'.depth ≤ E.depth + 3 * K + 2 := by
  obtain ⟨prelude, body, hna, heq⟩ := h
  obtain ⟨E', h1, hacc, _, _, _, hnaOut⟩ :=
    purify_isPurifiable hcost1 hcost2 E prelude body hna.isPurifiable heq
  obtain ⟨hc, hg, hd⟩ := hnaOut K hna
  exact ⟨E', h1, hacc, hc, hg, hd⟩

/-- Clean corollary for `IsMultiMeasureOnePhase`: ZERO QRAM, EXACT `accepts`, `+3` classicalCost, `+2` gates, `+2` depth! -/
theorem purify_multiMeasureOnePhase {In : Type} [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (hcost1 : 2 * Fintype.card (I.Query I.hash) + 1 ≤ I.cost I.hash)
    (hcost2 : Fintype.card (I.Query I.hash) + I.hashLayers ≤ I.cost I.hash)
    (E : QuantumProgram I In Unit) (h : IsMultiMeasureOnePhase E) :
    ∃ E' : QuantumProgram I In Unit,
      E'.IsOneCircuit ∧
      (∀ O x, E'.accepts O x = E.accepts O x) ∧
      E'.classicalCost ≤ E.classicalCost + 3 ∧
      E'.gates ≤ E.gates + 2 ∧
      E'.depth ≤ E.depth + 2 := by
  simpa using purify_multiMeasurePostProc hcost1 hcost2 E h

end SSAPurification

/-! ## Part 4: End-to-End Zero-Floor `EitherKEM-1` General Security & Strict Inclusion Witnesses -/

section Level1General

theorem level1_card_hashInput :
    Fintype.card (level1.queries.Query level1.queries.hash) = 1040 := by
  change Fintype.card (((Fin 64 ⊕ Fin 320) ⊕ Fin 256) ⊕ Fin 256 ⊕ Fin level1.code.m) = 1040
  have hm : level1.code.m = 144 := rfl
  rw [hm]; simp

theorem level1_hcost1 :
    2 * Fintype.card (level1.queries.Query level1.queries.hash) + 1 ≤
      level1.queries.cost level1.queries.hash := by
  rw [level1_card_hashInput]
  change 2 * 1040 + 1 ≤ hashGates
  decide

theorem level1_hcost2 :
    Fintype.card (level1.queries.Query level1.queries.hash) + level1.queries.hashLayers ≤
      level1.queries.cost level1.queries.hash := by
  rw [level1_card_hashInput]
  change 1040 + 194 ≤ hashGates
  decide

theorem keySearch_mono {T₁ T₂ g₁ g₂ D₁ D₂ : ℕ}
    (hT : T₁ ≤ T₂) (hg : g₁ ≤ g₂) (hD : D₁ ≤ D₂) :
    level1.shannon.keySearch T₁ g₁ D₁ ≤ level1.shannon.keySearch T₂ g₂ D₂ := by
  unfold QuantumLevel.keySearch
  refine add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.2 hT) (by positivity)) ?_
  refine min_le_min ?_ ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 hg) (Nat.cast_le.2 hD) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hg) 2) (by positivity)

/-- Small additive perturbations (`cT ≤ 2^50, cg ≤ 2^28, cD ≤ 2^28`) increase `level1.shannon.keySearch`
by less than `1.01x` whenever `2^60 ≤ T` and `2^40 ≤ D`. -/
theorem keySearch_add_const_le {T g D cT cg cD : ℕ}
    (hT : 2 ^ 60 ≤ T) (hD : 2 ^ 40 ≤ D)
    (hcT : cT ≤ 2 ^ 50) (hcg : cg ≤ 2 ^ 28) (hcD : cD ≤ 2 ^ 28) :
    level1.shannon.keySearch (T + cT) (g + cg) (D + cD) ≤
      1.01 * level1.shannon.keySearch T g D := by
  unfold QuantumLevel.keySearch
  have hlam : level1.shannon.lam = 143 := rfl
  have heta : level1.shannon.η = 157 := rfl
  have h2b : level1.shannon.twoβ = 166 := rfl
  rw [hlam, heta, h2b]
  have hTR : (2 ^ 60 : ℝ) ≤ T := by exact_mod_cast hT
  have hDR : (2 ^ 40 : ℝ) ≤ D := by exact_mod_cast hD
  have hcTR : (cT : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hcT
  have hcgR : (cg : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hcg
  have hcDR : (cD : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hcD
  have hT_step : ((T + cT : ℕ) : ℝ) / 2 ^ 143 ≤ 1.002 * ((T : ℝ) / 2 ^ 143) := by
    push_cast; linarith
  by_cases hg : g ≤ 2 ^ 36
  · have hgR : (g : ℝ) ≤ 2 ^ 36 := by exact_mod_cast hg
    have hmin_nonneg : 0 ≤ min ((g : ℝ) * D / 2 ^ 157) ((g : ℝ) ^ 2 / 2 ^ 166) :=
      le_min (by positivity) (by positivity)
    have hsq : ((g + cg : ℕ) : ℝ) ^ 2 / 2 ^ 166 ≤ 0.008 * ((T : ℝ) / 2 ^ 143) := by
      have hsum : ((g + cg : ℕ) : ℝ) ≤ 2 ^ 37 := by push_cast; linarith
      have hpow : ((g + cg : ℕ) : ℝ) ^ 2 ≤ (2 ^ 37 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
      have h1 : ((g + cg : ℕ) : ℝ) ^ 2 / 2 ^ 166 ≤ (2 ^ 37 : ℝ) ^ 2 / 2 ^ 166 :=
        div_le_div_of_nonneg_right hpow (by positivity)
      linarith
    have hmin_le : min (((g + cg : ℕ) : ℝ) * ((D + cD : ℕ) : ℝ) / 2 ^ 157)
        (((g + cg : ℕ) : ℝ) ^ 2 / 2 ^ 166) ≤ 0.008 * ((T : ℝ) / 2 ^ 143) :=
      (min_le_right _ _).trans hsq
    linarith
  · have hgR : (2 ^ 36 : ℝ) ≤ g := by exact_mod_cast (show 2 ^ 36 ≤ g by omega)
    have hg_step : ((g + cg : ℕ) : ℝ) ≤ 1.004 * (g : ℝ) := by push_cast; linarith
    have hD_step : ((D + cD : ℕ) : ℝ) ≤ 1.001 * (D : ℝ) := by push_cast; linarith
    have hterm1 : ((g + cg : ℕ) : ℝ) * ((D + cD : ℕ) : ℝ) / 2 ^ 157 ≤
        1.01 * ((g : ℝ) * D / 2 ^ 157) := by
      have hm : ((g + cg : ℕ) : ℝ) * ((D + cD : ℕ) : ℝ) ≤ (1.004 * (g : ℝ)) * (1.001 * (D : ℝ)) :=
        mul_le_mul hg_step hD_step (Nat.cast_nonneg _) (by positivity)
      have hm2 : (1.004 * (g : ℝ)) * (1.001 * (D : ℝ)) ≤ 1.01 * ((g : ℝ) * D) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (Nat.cast_nonneg (α := ℝ) D)]
      have := div_le_div_of_nonneg_right (hm.trans hm2) (by positivity : (0 : ℝ) ≤ 2 ^ 157)
      linarith
    have hterm2 : ((g + cg : ℕ) : ℝ) ^ 2 / 2 ^ 166 ≤ 1.01 * ((g : ℝ) ^ 2 / 2 ^ 166) := by
      have hm : ((g + cg : ℕ) : ℝ) ^ 2 ≤ (1.004 * (g : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hg_step 2
      have hm2 : (1.004 * (g : ℝ)) ^ 2 ≤ 1.01 * ((g : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (g : ℝ)]
      have := div_le_div_of_nonneg_right (hm.trans hm2) (by positivity : (0 : ℝ) ≤ 2 ^ 166)
      linarith
    have hmin : min (((g + cg : ℕ) : ℝ) * ((D + cD : ℕ) : ℝ) / 2 ^ 157)
        (((g + cg : ℕ) : ℝ) ^ 2 / 2 ^ 166) ≤
        1.01 * min ((g : ℝ) * D / 2 ^ 157) ((g : ℝ) ^ 2 / 2 ^ 166) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1.01)]
      exact min_le_min hterm1 hterm2
    linarith

/-- **LWE-Only Zero-Floor Linear Security for Multi-Measurement + Post-Processing Attackers (`K ≤ 2^26`):**
NO `+2` depth headroom needed (`E.depth ≤ D` directly!), `W_LWE = 2^241 / 2^259`, ZERO QRAM, ZERO floor! -/
theorem level1_quantum_from_lwe_multiMeasure (X : level1.Implementation)
    {exposed : Set Part} (secret : Part.lwe ∉ exposed)
    {J W_LWE D K : ℕ} (deep : 2 ^ 40 ≤ D) (hK : K ≤ 2 ^ 26)
    (small : W_LWE ≤ level1.lwe.Wmax) (hard : level1.LWEIsQuantumHard W_LWE)
    (hcov : (J ≤ 1 ∧ 2 ^ 241 ≤ W_LWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ W_LWE))
    (E : level1.QuantumAttacker J) (h : IsMultiMeasurePostProc E K) (depth : E.depth ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    γ ≤ 1 / 5 → X.advantage exposed E.accepts ≤ 1.01 * γ := by
  intro γ cheap
  obtain ⟨E', h1, hacc, hcost, hgates, hdepth⟩ :=
    purify_multiMeasurePostProc level1_hcost1 level1_hcost2 E h
  have hacc_eq : E.accepts = E'.accepts := funext fun O => funext fun x => (hacc O x).symm
  rw [hacc_eq]
  let D' := D + (3 * K + 2)
  have hdeep' : 2 ^ 40 ≤ D' := le_trans deep (Nat.le_add_right _ _)
  have hdepth' : E'.depth ≤ D' := by omega
  have hgates' : E'.gates ≤ E.gates + (3 * K + 2) := by omega
  have hT'_le : level1.T' E'.classicalCost J ≤ level1.T' E.classicalCost J + (5 * K + 3) := by
    unfold Level.T'; omega
  have hT'_ge : 2 ^ 60 ≤ level1.T' E.classicalCost J := by unfold Level.T'; omega
  have hγ' : level1.shannon.keySearch (level1.T' E'.classicalCost J) E'.gates D' ≤ 1.01 * γ :=
    (keySearch_mono hT'_le hgates' le_rfl).trans
      (keySearch_add_const_le (cT := 5 * K + 3) (cg := 3 * K + 2) (cD := 3 * K + 2)
        hT'_ge deep (by omega) (by omega) (by omega))
  have hcheap' : level1.shannon.keySearch (level1.T' E'.classicalCost J) E'.gates D' ≤ 1 / 4 := by
    linarith
  have hlin := level1_quantum_from_lwe_oneCircuit X secret hdeep' small hard hcov E' h1 hdepth' hcheap'
  linarith

/-- **FULL END-TO-END ZERO-FLOOR `EitherKEM-1` LINEAR-IN-`γ` SECURITY FOR MULTI-MEASUREMENT +
POST-PROCESSING ATTACKERS (`K ≤ 2^26` post-measurement classical Boolean gates):**
Lifts `eitherKEM1_oneCircuit_linear_quantum_security` strictly beyond `IsOneCircuit` to arbitrary
intermediate `.measure` instructions AND up to `67,108,864` (`2^26`) post-measurement classical
Boolean gates, with **ZERO QRAM**, **ZERO `SegmentTestBudget`**, **ZERO additive floor**, at
`W_LWE = 2^241 / 2^259` and `≤ 2.38 * γ` (`γ ≤ 1/5`) / `≤ 5 * γ` (unconditional)! -/
theorem eitherKEM1_postProc_multiMeasure_linear_quantum_security (X : level1.Implementation)
    {exposed : Set Part} {J W_LWE D K : ℕ} (deep : 2 ^ 40 ≤ D) (hK : K ≤ 2 ^ 26)
    (either :
      (((J ≤ 1 ∧ quantumLevel1.Assumption 40 D) ∨ (J ≤ 2 ^ 20 ∧ quantumLevel1Short.Assumption 27 D)) ∧
        Part.shannon ∉ exposed) ∨
      (((J ≤ 1 ∧ 2 ^ 241 ≤ W_LWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ W_LWE)) ∧
        W_LWE ≤ level1.lwe.Wmax ∧ level1.LWEIsQuantumHard W_LWE ∧ Part.lwe ∉ exposed))
    (E : level1.QuantumAttacker J) (h : IsMultiMeasurePostProc E K) (depth : E.depth + 3 * K + 2 ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    (γ ≤ 1 / 5 → X.advantage exposed E.accepts ≤ 2.38 * γ) ∧
    X.advantage exposed E.accepts ≤ 5 * γ := by
  intro γ
  obtain ⟨E', h1, hacc, hcost, hgates, hdepth⟩ :=
    purify_multiMeasurePostProc level1_hcost1 level1_hcost2 E h
  have hacc_eq : E.accepts = E'.accepts := funext fun O => funext fun x => (hacc O x).symm
  rw [hacc_eq]
  have hdepth' : E'.depth ≤ D := le_trans hdepth (by omega)
  have hgates' : E'.gates ≤ E.gates + (3 * K + 2) := by omega
  have hT'_le : level1.T' E'.classicalCost J ≤ level1.T' E.classicalCost J + (5 * K + 3) := by
    unfold Level.T'; omega
  have hT'_ge : 2 ^ 60 ≤ level1.T' E.classicalCost J := by unfold Level.T'; omega
  have hγ' : level1.shannon.keySearch (level1.T' E'.classicalCost J) E'.gates D ≤ 1.01 * γ :=
    (keySearch_mono hT'_le hgates' (Nat.le_add_right D 0)).trans
      (keySearch_add_const_le (cT := 5 * K + 3) (cg := 3 * K + 2) (cD := 0)
        hT'_ge deep (by omega) (by omega) (by omega))
  have h0 : 0 ≤ γ := keySearch_nonneg
  have hmain := eitherKEM1_oneCircuit_linear_quantum_security X deep either E' h1 hdepth'
  have hcheap : γ ≤ 1 / 5 → X.advantage exposed E'.accepts ≤ 2.38 * γ := by
    intro cheap
    have h14 : level1.shannon.keySearch (level1.T' E'.classicalCost J) E'.gates D ≤ 1 / 4 := by linarith
    have hb := hmain.1 h14
    linarith
  refine ⟨hcheap, ?_⟩
  rcases le_total γ (1 / 5) with cheap | costly
  · linarith [hcheap cheap]
  · have hle1 : X.advantage exposed E'.accepts ≤ 1 := advantage_le_one X exposed E'
    linarith

/-- **FULL END-TO-END ZERO-FLOOR `EitherKEM-1` LINEAR-IN-`γ` SECURITY FOR MULTI-MEASUREMENT
ONE-PHASE ATTACKERS (`IsMultiMeasureOnePhase`):**
Specializes `eitherKEM1_postProc_multiMeasure_linear_quantum_security` to `K = 0` (`E.depth + 2 ≤ D`). -/
theorem eitherKEM1_multiMeasure_linear_quantum_security (X : level1.Implementation)
    {exposed : Set Part} {J W_LWE D : ℕ} (deep : 2 ^ 40 ≤ D)
    (either :
      (((J ≤ 1 ∧ quantumLevel1.Assumption 40 D) ∨ (J ≤ 2 ^ 20 ∧ quantumLevel1Short.Assumption 27 D)) ∧
        Part.shannon ∉ exposed) ∨
      (((J ≤ 1 ∧ 2 ^ 241 ≤ W_LWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ W_LWE)) ∧
        W_LWE ≤ level1.lwe.Wmax ∧ level1.LWEIsQuantumHard W_LWE ∧ Part.lwe ∉ exposed))
    (E : level1.QuantumAttacker J) (h : IsMultiMeasureOnePhase E) (depth : E.depth + 2 ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    (γ ≤ 1 / 5 → X.advantage exposed E.accepts ≤ 2.38 * γ) ∧
    X.advantage exposed E.accepts ≤ 5 * γ :=
  eitherKEM1_postProc_multiMeasure_linear_quantum_security X deep (Nat.zero_le _) either E h
    (by simpa using depth)

/-- **UNIVERSAL ZERO-FLOOR `EitherKEM-1` LINEAR-IN-`γ` SECURITY FOR ALL `IsPurifiable` ATTACKERS:**
Handles EVERY quantum attacker `E` whose instructions split as `prelude.map .classical ++ body` where:
- `prelude` uses UNRESTRICTED classical RAM (`.load`/`.store`), `.ask .hash`, `.ask .decaps`,
- `body` uses ARBITRARY intermediate `.measure` (any widths, non-injective allowed), ADAPTIVE
  measurement-controlled `.gates` of ANY arity `≤ 3`, ADAPTIVE `.rename`, arbitrary post-measurement
  `.classical (.gate ...)` Boolean feedback, arbitrary post-measurement `.classical (.ask .hash ...)`
  adaptive classical hash queries, AND multi-phase `.restart`s!

**ZERO QRAM, ZERO `SegmentTestBudget`, ZERO additive floor, `W_LWE = 2^241 / 2^259`!** -/
theorem eitherKEM1_purifiable_linear_quantum_security (X : level1.Implementation)
    {exposed : Set Part} {J W_LWE D : ℕ} (deep : 2 ^ 40 ≤ D)
    (either :
      (((J ≤ 1 ∧ quantumLevel1.Assumption 40 D) ∨ (J ≤ 2 ^ 20 ∧ quantumLevel1Short.Assumption 27 D)) ∧
        Part.shannon ∉ exposed) ∨
      (((J ≤ 1 ∧ 2 ^ 241 ≤ W_LWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ W_LWE)) ∧
        W_LWE ≤ level1.lwe.Wmax ∧ level1.LWEIsQuantumHard W_LWE ∧ Part.lwe ∉ exposed))
    (E : level1.QuantumAttacker J)
    (prelude : List (Step level1.queries.toInterface (level1.Input J ⊕ E.Wire)))
    (body : List (Instruction level1.queries (level1.Input J ⊕ E.Wire) E.Qubit))
    (hpur : ∀ i ∈ body, IsPurifiableInst i)
    (heq : E.instructions = prelude.map .classical ++ body)
    (depth : 3 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum + 2 ≤ D) :
    let T_p := (prelude.map Step.cost).sum +
      5 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum + 3
    let g_p := 3 * (body.map Instruction.classicalCost).sum + 145 * (body.map Instruction.gateCount).sum + 2
    let γ_p := level1.shannon.keySearch (level1.T' T_p J) g_p D
    (γ_p ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 2.35 * γ_p) ∧
    X.advantage exposed E.accepts ≤ 4 * γ_p := by
  intro T_p g_p γ_p
  obtain ⟨E', h1, hacc, hcost, hgates, hdepth, _⟩ :=
    purify_isPurifiable level1_hcost1 level1_hcost2 E prelude body hpur heq
  have hacc_eq : E.accepts = E'.accepts := funext fun O => funext fun x => (hacc O x).symm
  rw [hacc_eq]
  have hdepth' : E'.depth ≤ D := le_trans hdepth depth
  have hT'_le : level1.T' E'.classicalCost J ≤ level1.T' T_p J := by
    unfold Level.T'; omega
  have hγ_le : level1.shannon.keySearch (level1.T' E'.classicalCost J) E'.gates D ≤ γ_p :=
    keySearch_mono hT'_le hgates le_rfl
  have hmain := eitherKEM1_oneCircuit_linear_quantum_security X deep either E' h1 hdepth'
  refine ⟨fun hcheap => (hmain.1 (hγ_le.trans hcheap)).trans (by linarith),
    hmain.2.trans (by linarith)⟩

/-! ### Formal Strict Inclusion Witnesses: `IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable` -/

/-- Explicit concrete `level1.QuantumAttacker J` that IS `IsMultiMeasureOnePhase` (two measurements)
but is NOT `IsOneCircuit`. -/
theorem exists_multiMeasure_not_oneCircuit (J : ℕ) :
    ∃ E : level1.QuantumAttacker J, IsMultiMeasureOnePhase E ∧ ¬ E.IsOneCircuit := by
  let m : Instruction level1.queries (level1.Input J ⊕ Unit) Unit :=
    .measure 1 (fun _ => ()) (fun _ => inr ())
  let E : level1.QuantumAttacker J :=
    { Wire := Unit
      Qubit := Unit
      instructions := [m, m]
      output := fun _ => inr () }
  refine ⟨E, ⟨[], [m, m], trivial, rfl⟩, ?_⟩
  rintro ⟨steps, circuit, answer, hrev, heq⟩
  have hpre_ne : (steps.map (Instruction.classical (I := level1.queries) (Q := Unit)) ++ circuit) ≠ [] := by
    intro hnil; rw [hnil] at heq; simp [E] at heq
  have hmem : m ∈ steps.map (Instruction.classical (I := level1.queries) (Q := Unit)) ++ circuit := by
    cases hlist : steps.map (Instruction.classical (I := level1.queries) (Q := Unit)) ++ circuit with
    | nil => exact (hpre_ne hlist).elim
    | cons hd tl =>
      rw [hlist] at heq
      have hhd : m = hd := (List.cons.inj heq).1
      rw [hhd]; exact List.mem_cons_self
  rcases List.mem_append.1 hmem with hcl | hcir
  · obtain ⟨s, _, hs⟩ := List.mem_map.1 hcl
    dsimp only [m] at hs; cases hs
  · exact hrev m hcir

/-- Explicit concrete `level1.QuantumAttacker J` with `.restart` that IS `IsPurifiable`
but is NOT `IsMultiMeasurePostProc E K` for ANY `K : ℕ`. -/
theorem exists_purifiable_not_multiMeasure (J : ℕ) :
    ∃ E : level1.QuantumAttacker J, IsPurifiable E ∧ ∀ K : ℕ, ¬ IsMultiMeasurePostProc E K := by
  let m : Instruction level1.queries (level1.Input J ⊕ Unit) Unit :=
    .measure 1 (fun _ => ()) (fun _ => inr ())
  let E : level1.QuantumAttacker J :=
    { Wire := Unit
      Qubit := Unit
      instructions := [m, .restart, m]
      output := fun _ => inr () }
  refine ⟨E, ⟨[], [m, .restart, m], fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> trivial, rfl⟩, fun K hna => ?_⟩
  obtain ⟨prelude, body, hbody, heq⟩ := hna
  have hmem : Instruction.restart ∈ prelude.map .classical ++ body := by
    rw [← heq]; simp [E]
  rcases List.mem_append.1 hmem with hcl | hbd
  · obtain ⟨s, _, hs⟩ := List.mem_map.1 hcl
    cases hs
  · exact hbody.noRestart .restart hbd rfl

/-- Explicit concrete one-phase adaptive `level1.QuantumAttacker J` (NO `.restart`! uses a measured
wire to control a subsequent `.rename`) that IS `IsPurifiable` but is NOT `IsMultiMeasurePostProc E K`
for ANY `K : ℕ`. -/
theorem exists_adaptive_not_multiMeasure (J : ℕ) :
    ∃ E : level1.QuantumAttacker J, IsPurifiable E ∧ ∀ K : ℕ, ¬ IsMultiMeasurePostProc E K := by
  let m : Instruction level1.queries (level1.Input J ⊕ Unit) Unit :=
    .measure 1 (fun _ => ()) (fun _ => inr ())
  let rn : Instruction level1.queries (level1.Input J ⊕ Unit) Unit :=
    .rename (inr ()) () ()
  let E : level1.QuantumAttacker J :=
    { Wire := Unit
      Qubit := Unit
      instructions := [m, rn]
      output := fun _ => inr () }
  refine ⟨E, ⟨[], [m, rn], fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> trivial, rfl⟩, fun K hna => ?_⟩
  obtain ⟨prelude, body, hbody, heq⟩ := hna
  cases prelude with
  | nil =>
    simp only [List.map_nil, List.nil_append] at heq
    rw [← heq] at hbody
    exact hbody.1 (Or.inr ⟨0, rfl⟩)
  | cons s rest =>
    simp only [List.map_cons, List.cons_append] at heq
    have hhd := (List.cons.inj heq).1
    dsimp only [m] at hhd; cases hhd

end Level1General

end Bridges.EitherKEMLevel1General

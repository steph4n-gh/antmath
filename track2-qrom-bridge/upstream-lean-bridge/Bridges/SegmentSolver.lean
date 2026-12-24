import EitherKEM.LWE.TestRun
import EitherKEM.LWE.Tests
import Bridges.OneCircuitCompiler
import Bridges.SegmentRelativeFalseAlarms

/-!
# Unconditional `EitherKEM.Solver` realization of the zero-QRAM `OneWayToHiding.Segments` extractor

This module eliminates the `SegmentTestBudget` boundary hypothesis completely by compiling the
zero-QRAM `OneWayToHiding.Segments` extractor for ANY `IsOneCircuit` `EitherKEM` `LWEAttacker` `B`
directly into an `EitherKEM.Solver (B.gates = 0)` at the explicit concrete cost
`runCostSeg L (usage B) = 3 * u.steps + 2 ^ 21 * u.N + 2 ^ 42 * u.g + 3 * L.d * u.Nd + 2 ^ 55`.
-/

noncomputable section
namespace Bridges.SegmentSolver
open Classical Function Sum Matrix Shared.Quantum ShannonKEM.KEM OneWayToHiding EitherKEM EitherKEM.LWE
open OneWayToHiding.Segments (Wire)
open EitherKEM.Puncturing EitherKEM.Reversible
open Bridges.OneCircuit Bridges.Segments
open ShannonKEM (Bit Bits)
open Complexity (IsProj Faithful Idx bit len)
open OneInstance (ℓB)
set_option exponentiation.threshold 600

/-! ## Cost accounting in `EitherKEM.IsTest`'s metric (`classicalCost + 2^12 * gates`) -/

section MCost
variable {I : QuantumInterface} {W Q : Type}

/-- Exact `EitherKEM.IsTest` cost functional `classicalCost + 2^12 * gates` on an instruction list. -/
def mCost (l : List (ShannonKEM.KEM.Instruction I W Q)) : ℕ :=
  (l.map ShannonKEM.KEM.Instruction.classicalCost).sum +
    2 ^ 12 * (l.map ShannonKEM.KEM.Instruction.gateCount).sum

@[simp] theorem mCost_nil : mCost ([] : List (ShannonKEM.KEM.Instruction I W Q)) = 0 := rfl

@[simp] theorem mCost_cons (i : ShannonKEM.KEM.Instruction I W Q)
    (l : List (ShannonKEM.KEM.Instruction I W Q)) :
    mCost (i :: l) = i.classicalCost + 2 ^ 12 * i.gateCount + mCost l := by
  simp only [mCost, List.map_cons, List.sum_cons, Nat.mul_add]
  omega

@[simp] theorem mCost_append (l₁ l₂ : List (ShannonKEM.KEM.Instruction I W Q)) :
    mCost (l₁ ++ l₂) = mCost l₁ + mCost l₂ := by
  simp only [mCost, List.map_append, List.sum_append, Nat.mul_add]
  omega

theorem mCost_le_of_takes {l : List (ShannonKEM.KEM.Instruction I W Q)} {a b : ℕ}
    (h : Takes l a b) : mCost l ≤ a + 2 ^ 12 * b := by
  obtain ⟨hw, hg⟩ := h
  rw [work_eq] at hw
  unfold mCost
  omega

theorem mCost_le_of_work {l : List (ShannonKEM.KEM.Instruction I W Q)} {n : ℕ}
    (h : work l ≤ n) : mCost l ≤ 2 ^ 12 * n := by
  rw [work_eq] at h
  unfold mCost
  omega

end MCost

/-! ## One-time classical control precomputation (`evalControls`) -/

section ControlPrecompute
variable {I : QuantumInterface} {W : Type}

/-- Classical steps computing `dst := ∏_{c ∈ controls} wires c` (1 iff all controls hold 1). -/
def evalControls (controls : List W) (dst : W) : Steps I W :=
  .gate (fun _ _ => 1) dst dst dst ::
    controls.map fun c => .gate (fun a b => a * b) dst c dst

theorem evalControls_stepsCost (controls : List W) (dst : W) :
    stepsCost (evalControls (I := I) controls dst) ≤ Cost.gates (controls.length + 1) := by
  have hfold : ∀ l : List W,
      stepsCost (l.map fun c => Step.gate (I := I.toInterface) (fun a b => a * b) dst c dst) ≤
        Cost.gates l.length := by
    intro l; induction l with
    | nil => simp [stepsCost, Cost.gates]
    | cons c rest ih =>
      simp only [List.map_cons, stepsCost, List.length_cons, Cost.gates, Cost.le_iff, Cost.add_def,
        Step.cost] at ih ⊢
      omega
  have h1 := hfold controls
  simp only [evalControls, stepsCost, Cost.gates, Cost.le_iff, Cost.add_def, Step.cost] at h1 ⊢
  omega

private theorem runSteps_mulControls (O : I.Oracles) (controls : List W) (dst : W)
    (hnot : dst ∉ controls) (st : State W) :
    let st' := runSteps O (controls.map fun c => Step.gate (fun a b => a * b) dst c dst) st
    st'.memory = st.memory ∧
    (∀ w, w ≠ dst → st'.wires w = st.wires w) ∧
    st'.wires dst = if st.wires dst = 1 ∧ ∀ c ∈ controls, st.wires c = 1 then 1 else 0 := by
  induction controls generalizing st with
  | nil =>
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    rcases Complexity.F2.eq_zero_or_one (st.wires dst) with h | h <;> simp [runSteps, h]
  | cons c rest ih =>
    have hnot' : dst ∉ rest := fun h => hnot (.tail _ h)
    set st1 := Step.run O st (.gate (fun a b => a * b) dst c dst)
    have hst1_mem : st1.memory = st.memory := rfl
    have hst1_ne : ∀ w, w ≠ dst → st1.wires w = st.wires w := fun w hw => by
      simp only [st1, Step.run, State.write]
      exact Function.extend_apply' _ _ _ (by rintro ⟨u, hu⟩; exact hw hu.symm)
    have hst1_dst : st1.wires dst = st.wires dst * st.wires c := by
      simp only [st1, Step.run, State.write]
      exact (Function.injective_of_subsingleton (fun _ : Unit => dst)).extend_apply _ _ ()
    obtain ⟨hmem, hne_rest, hdst_rest⟩ := ih hnot' st1
    refine ⟨hmem.trans hst1_mem, fun w hw => (hne_rest w hw).trans (hst1_ne w hw), ?_⟩
    rw [show runSteps O ((c :: rest).map fun c => Step.gate (fun a b => a * b) dst c dst) st =
        runSteps O (rest.map fun c => Step.gate (fun a b => a * b) dst c dst) st1 from rfl, hdst_rest]
    have hcond : (st1.wires dst = 1 ∧ ∀ c' ∈ rest, st1.wires c' = 1) ↔
        (st.wires dst = 1 ∧ ∀ c' ∈ c :: rest, st.wires c' = 1) := by
      rw [hst1_dst]
      have hrest : (∀ c' ∈ rest, st1.wires c' = 1) ↔ (∀ c' ∈ rest, st.wires c' = 1) :=
        forall₂_congr fun c' hc' => by rw [hst1_ne c' (fun heq => hnot' (heq ▸ hc'))]
      rw [hrest]
      rcases Complexity.F2.eq_zero_or_one (st.wires dst) with hd | hd <;>
        rcases Complexity.F2.eq_zero_or_one (st.wires c) with hc | hc <;>
        simp [hd, hc]
    exact if_congr hcond rfl rfl

theorem runSteps_evalControls (O : I.Oracles) (controls : List W) (dst : W)
    (hnot : dst ∉ controls) (st : State W) :
    let st' := runSteps O (evalControls (I := I) controls dst) st
    st'.memory = st.memory ∧
    (∀ w, w ≠ dst → st'.wires w = st.wires w) ∧
    st'.wires dst = if ∀ c ∈ controls, st.wires c = 1 then 1 else 0 := by
  set st0 := Step.run O st (.gate (fun _ _ => 1) dst dst dst)
  have h0_mem : st0.memory = st.memory := rfl
  have h0_ne : ∀ w, w ≠ dst → st0.wires w = st.wires w := fun w hw => by
    simp only [st0, Step.run, State.write]
    exact Function.extend_apply' _ _ _ (by rintro ⟨u, hu⟩; exact hw hu.symm)
  have h0_dst : st0.wires dst = 1 := by
    simp only [st0, Step.run, State.write]
    exact (Function.injective_of_subsingleton (fun _ : Unit => dst)).extend_apply _ _ ()
  obtain ⟨hmem, hne, hdst⟩ := runSteps_mulControls O controls dst hnot st0
  refine ⟨hmem.trans h0_mem, fun w hw => (hne w hw).trans (h0_ne w hw), ?_⟩
  rw [show runSteps O (evalControls controls dst) st =
      runSteps O (controls.map fun c => Step.gate (fun a b => a * b) dst c dst) st0 from rfl, hdst]
  have hcond : (st0.wires dst = 1 ∧ ∀ c ∈ controls, st0.wires c = 1) ↔
      (∀ c ∈ controls, st.wires c = 1) := by
    rw [h0_dst, eq_self_iff_true, true_and]
    exact forall₂_congr fun c hc => by rw [h0_ne c (fun heq => hnot (heq ▸ hc))]
  exact if_congr hcond rfl rfl

end ControlPrecompute

/-! ## Elementary lifted quantum gates on `(Q ⊕ Wire K) ⊕ X` -/

section LiftedGates
variable {Q K X : Type}

/-- Lift a `ShannonKEM.KEM.Gate Q` to `(Q ⊕ Wire K) ⊕ X` acting on `inl ∘ inl`. -/
def liftGateLeft (g : ShannonKEM.KEM.Gate Q) : ShannonKEM.KEM.Gate ((Q ⊕ Wire K) ⊕ X) where
  arity := g.arity
  arity_le := g.arity_le
  qubits := g.qubits.trans (Embedding.inl.trans .inl)
  matrix := g.matrix
  unitary := g.unitary

theorem liftGateLeft_apply_padded [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] {a b : ℕ} (O side : OneWayToHiding.Oracle a b)
    (g : ShannonKEM.KEM.Gate Q) (φ : Ket (Q ⊕ Wire K → Bool)) :
    (liftGateLeft (K := K) (X := X) g).apply (padded X (ketOfBool φ)) =
      padded X (ketOfBool ((OneWayToHiding.Instruction.hers (a := a) (b := b)
        (OneWayToHiding.Operation.gate (compileGate g))).op O side ∅ *ᵥ φ)) := by
  funext z
  by_cases clean : z ∘ inr = 0
  · rw [padded_clean _ clean]
    change (∑ x : Bits (Fin g.arity),
        g.matrix (z ∘ (g.qubits.trans (Embedding.inl.trans .inl))) x *
        padded X (ketOfBool φ) (Function.extend (g.qubits.trans (Embedding.inl.trans .inl)) x z)) =
      (onWires (g.qubits.trans .inl) (gateMatrixBool g) *ᵥ φ) (bitsToBool (z ∘ inl))
    rw [onWires_mulVec]
    simp only [mulVec, dotProduct, gateMatrixBool, of_apply]
    rw [(bitsToBool.symm.sum_comp (fun x : Bits (Fin g.arity) =>
      g.matrix (z ∘ (g.qubits.trans (Embedding.inl.trans .inl))) x *
        padded X (ketOfBool φ) (Function.extend (g.qubits.trans (Embedding.inl.trans .inl)) x z))).symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hclean_ext : Function.extend (g.qubits.trans (Embedding.inl.trans .inl)) (bitsToBool.symm x) z ∘ inr = 0 := by
      funext ξ
      rw [Function.comp_apply, Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact inl_ne_inr hi)]
      exact congrFun clean ξ
    rw [padded_clean _ hclean_ext]
    have hread : bitsToBool.symm (bitsToBool (z ∘ inl) ∘ g.qubits.trans .inl) =
        z ∘ g.qubits.trans (Embedding.inl.trans .inl) := by
      funext i; simp [bitsToBool_symm_apply]
    rw [hread]
    congr 1
    simp only [ketOfBool]
    congr 1
    funext q
    cases q with
    | inl q₀ =>
      by_cases hq : ∃ i, g.qubits i = q₀
      · obtain ⟨i, rfl⟩ := hq
        have h1 : Function.extend (g.qubits.trans (Embedding.inl.trans .inl)) (bitsToBool.symm x) z (inl (inl (g.qubits i))) =
            bitsToBool.symm x i :=
          (g.qubits.trans (Embedding.inl.trans .inl)).injective.extend_apply _ _ i
        have h2 : overwrite (g.qubits.trans .inl) x (bitsToBool (z ∘ inl)) (inl (g.qubits i)) = x i :=
          overwrite_apply (g.qubits.trans .inl) x (bitsToBool (z ∘ inl)) i
        simp only [bitsToBool_apply, Function.comp_apply, h1, h2, bitsToBool_symm_apply,
          Equiv.apply_symm_apply]
      · have hnot1 : (inl (inl q₀) : (Q ⊕ Wire K) ⊕ X) ∉ Set.range (g.qubits.trans (Embedding.inl.trans .inl)) := by
          rintro ⟨i, hi⟩; exact hq ⟨i, inl.inj (inl.inj hi)⟩
        have hnot2 : (inl q₀ : Q ⊕ Wire K) ∉ Set.range (g.qubits.trans .inl) := by
          rintro ⟨i, hi⟩; exact hq ⟨i, inl.inj hi⟩
        simp only [bitsToBool_apply, Function.comp_apply,
          Function.extend_apply' _ _ _ hnot1, overwrite_of_notMem _ _ _ hnot2]
    | inr k =>
      have hnot1 : (inl (inr k) : (Q ⊕ Wire K) ⊕ X) ∉ Set.range (g.qubits.trans (Embedding.inl.trans .inl)) := by
        rintro ⟨i, hi⟩; exact inl_ne_inr (inl.inj hi)
      have hnot2 : (inr k : Q ⊕ Wire K) ∉ Set.range (g.qubits.trans .inl) := by
        rintro ⟨i, hi⟩; exact inl_ne_inr hi
      simp only [bitsToBool_apply, Function.comp_apply,
        Function.extend_apply' _ _ _ hnot1, overwrite_of_notMem _ _ _ hnot2]
  · rw [padded_dirty _ clean]
    change (∑ x : Bits (Fin g.arity),
        g.matrix (z ∘ (g.qubits.trans (Embedding.inl.trans .inl))) x *
        padded X (ketOfBool φ) (Function.extend (g.qubits.trans (Embedding.inl.trans .inl)) x z)) = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    have hdirty : Function.extend (g.qubits.trans (Embedding.inl.trans .inl)) x z ∘ inr ≠ 0 := by
      intro h0
      apply clean
      funext ξ
      have hξ := congrFun h0 ξ
      rw [Function.comp_apply, Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact inl_ne_inr hi)] at hξ
      exact hξ
    rw [padded_dirty _ hdirty, mul_zero]

/-- Single-qubit phase-flip `Z` gate on qubit `inl q` in `(Q ⊕ Wire K) ⊕ X`. -/
def zGate (q : Q ⊕ Wire K) : ShannonKEM.KEM.Gate ((Q ⊕ Wire K) ⊕ X) where
  arity := 1
  arity_le := by decide
  qubits := ⟨fun _ => inl q, fun a b _ => Subsingleton.elim a b⟩
  matrix := Matrix.diagonal fun x : Bits (Fin 1) => if x 0 = 1 then (-1 : ℂ) else 1
  unitary := isUnitary_diagonal fun x => by split_ifs <;> simp

theorem zGate_apply_padded [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X] (q : Q ⊕ Wire K) (φ : Ket (Q ⊕ Wire K → Bool)) :
    (zGate (X := X) q).apply (padded X (ketOfBool φ)) =
      padded X (ketOfBool (signFlip q *ᵥ φ)) := by
  funext z
  change (∑ x : Bits (Fin 1),
      (Matrix.diagonal fun y : Bits (Fin 1) => if y 0 = 1 then (-1 : ℂ) else 1) (fun _ => z (inl q)) x *
        padded X (ketOfBool φ) (Function.extend (fun _ : Fin 1 => inl q) x z)) = _
  rw [Finset.sum_eq_single (fun _ : Fin 1 => z (inl q))
    (fun x _ hx => by rw [Matrix.diagonal_apply_ne _ hx.symm, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Matrix.diagonal_apply_eq]
  have hext : Function.extend (fun _ : Fin 1 => inl q) (fun _ : Fin 1 => z (inl q)) z = z := by
    funext w
    by_cases hw : w = inl q
    · subst hw
      exact (Function.injective_of_subsingleton (fun _ : Fin 1 => inl q)).extend_apply _ _ 0
    · exact Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hw hi.symm)
  rw [hext]
  by_cases clean : z ∘ inr = 0
  · rw [padded_clean _ clean, padded_clean _ clean]
    simp only [ketOfBool, signFlip, mulVec_diagonal, bitsToBool_apply]
    rcases Complexity.F2.eq_zero_or_one (z (inl q)) with h | h <;> simp [h]
  · rw [padded_dirty _ clean, padded_dirty _ clean, mul_zero]

/-- 3-qubit classical-logic gate on `Wire K` matching `OneWayToHiding.Segments.logic t p k g`. -/
def logicGate [DecidableEq Q] [DecidableEq K] (t : Wire K) (p : Option K) (k : K) (g : Bool → Bool → Bool)
    (ht : t ≠ .seen p ∧ t ≠ .flag k) : ShannonKEM.KEM.Gate ((Q ⊕ Wire K) ⊕ X) :=
  (EitherKEM.Reversible.exists_gate (Q := (Q ⊕ Wire K) ⊕ X) (k := 2) le_rfl
    ![inl (inr (.seen p)), inl (inr (.flag k))] (inl (inr t))
    (fun j => by
      fin_cases j
      · intro h; exact ht.1 (inr.inj (inl.inj h)).symm
      · intro h; exact ht.2 (inr.inj (inl.inj h)).symm)
    (fun x => bitToBool.symm (g (bitToBool (x 0)) (bitToBool (x 1))))).choose

theorem logicGate_apply_padded [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K] [Fintype X]
    {a b : ℕ} (O side : OneWayToHiding.Oracle a b)
    (S : Set (OneWayToHiding.Bits a))
    (t : Wire K) (p : Option K) (k : K) (g : Bool → Bool → Bool)
    (ht : t ≠ .seen p ∧ t ≠ .flag k) (φ : Ket (Q ⊕ Wire K → Bool)) :
    (logicGate (Q := Q) (X := X) t p k g ht).apply (padded X (ketOfBool φ)) =
      padded X (ketOfBool ((OneWayToHiding.Instruction.gate (a := a) (b := b)
        (basisMap (flipIf (inr t : Q ⊕ Wire K) fun z => g (z (inr (.seen p))) (z (inr (.flag k)))))).op O side S *ᵥ φ)) := by
  have happly : ∀ ψ z, (logicGate (Q := Q) (X := X) t p k g ht).apply ψ z =
      ψ (update z (inl (inr t))
        (z (inl (inr t)) +
          bitToBool.symm (g (bitToBool (z (inl (inr (.seen p))))) (bitToBool (z (inl (inr (.flag k)))))))) := by
    intro ψ z
    have h0 := (EitherKEM.Reversible.exists_gate (Q := (Q ⊕ Wire K) ⊕ X) (k := 2) le_rfl
      ![inl (inr (.seen p)), inl (inr (.flag k))] (inl (inr t))
      (fun j => by
        fin_cases j
        · intro h; exact ht.1 (inr.inj (inl.inj h)).symm
        · intro h; exact ht.2 (inr.inj (inl.inj h)).symm)
      (fun x => bitToBool.symm (g (bitToBool (x 0)) (bitToBool (x 1))))).choose_spec ψ z
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    unfold logicGate
    exact h0
  have hgate_op : (OneWayToHiding.Instruction.gate (a := a) (b := b)
        (basisMap (flipIf (inr t : Q ⊕ Wire K) fun z => g (z (inr (.seen p))) (z (inr (.flag k)))))).op O side S =
      basisMap (flipIf (inr t : Q ⊕ Wire K) fun z => g (z (inr (.seen p))) (z (inr (.flag k)))) :=
    (isGate_flipIf ([inr (.seen p), inr (.flag k)] : List (Q ⊕ Wire K)) (by simp)
      (by simp [ht.1, ht.2]) (by simp +contextual)).op_gate O side S
  rw [hgate_op]
  have hinv : Involutive (flipIf (inr t : Q ⊕ Wire K) fun z : Q ⊕ Wire K → Bool =>
      g (z (inr (.seen p))) (z (inr (.flag k)))) := fun z => by
    dsimp only [flipIf]
    have h1 : update z (inr t) (xor (z (inr t)) (g (z (inr (.seen p))) (z (inr (.flag k))))) (inr (.seen p)) =
        z (inr (.seen p)) := update_of_ne (fun h => ht.1 (inr.inj h).symm) ..
    have h2 : update z (inr t) (xor (z (inr t)) (g (z (inr (.seen p))) (z (inr (.flag k))))) (inr (.flag k)) =
        z (inr (.flag k)) := update_of_ne (fun h => ht.2 (inr.inj h).symm) ..
    rw [h1, h2]
    funext q
    by_cases hq : q = inr t
    · subst hq; simp
    · simp [update_of_ne hq]
  rw [basisMap_mulVec_of_involutive hinv]
  funext z
  rw [happly (padded X (ketOfBool φ)) z]
  have hclean_upd : update z (inl (inr t)) (z (inl (inr t)) +
      bitToBool.symm (g (bitToBool (z (inl (inr (.seen p))))) (bitToBool (z (inl (inr (.flag k))))))) ∘ inr =
      z ∘ inr := by
    funext ξ; exact update_of_ne inr_ne_inl ..
  by_cases clean : z ∘ inr = 0
  · rw [padded_clean _ (hclean_upd.trans clean), padded_clean _ clean]
    simp only [ketOfBool, Function.comp_apply]
    congr 1
    funext q
    by_cases hq : q = inr t
    · subst hq
      simp only [bitsToBool_apply, Function.comp_apply, update_self, bitToBool_add,
        Equiv.apply_symm_apply, flipIf]
    · simp only [bitsToBool_apply, Function.comp_apply,
        update_of_ne (show inl q ≠ inl (inr t) from fun h => hq (inl.inj h)),
        flipIf, update_of_ne hq]
  · rw [padded_dirty _ (by rwa [hclean_upd]), padded_dirty _ clean]

end LiftedGates

/-! ## Weighted symbolic segments and `SymInstr` -/

section SymbolicSegments
variable {I : QuantumInterface} [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
variable {W Q : Type}

/-- Exact `EitherKEM` `mCost` budget per `Atom` (`rename ↦ 1`, `gate ↦ 2^13`, `query ↦ 2^57 + 2^51`). -/
def atomWeight : Atom I W Q → ℕ
  | .rename _ _ _ => 1
  | .gate _ _ => 2 ^ 13
  | .query _ => 2 ^ 57 + 2 ^ 51

@[simp] theorem atomWeight_inv (a : Atom I W Q) : atomWeight a.inv = atomWeight a := by
  cases a <;> rfl

theorem atomWeight_le (a : Atom I W Q) : atomWeight a ≤ 2 ^ 57 + 2 ^ 51 := by
  cases a <;> simp only [atomWeight] <;> omega

/-- An indexed `Atom` carrying its unique position `idx : Fin N`. -/
abbrev IdxAtom (I : QuantumInterface) [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (W Q : Type) (N : ℕ) := Atom I W Q × Fin N

def idxAtomInv {N : ℕ} (L : List (IdxAtom I W Q N)) : List (IdxAtom I W Q N) :=
  (L.map fun p => (p.1.inv, p.2)).reverse

theorem idxAtomInv_compile [DecidableEq Q] {N : ℕ} (wires : Bits W) (L : List (IdxAtom I W Q N)) :
    (idxAtomInv L).map (fun p => p.1.compile wires) =
      OneWayToHiding.Circuit.inv (L.map fun p => p.1.compile wires) := by
  rw [idxAtomInv, OneWayToHiding.Circuit.inv, List.map_reverse, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => (Atom.compile_inv wires p.1).symm

theorem idxAtomInv_weight {N : ℕ} (L : List (IdxAtom I W Q N)) :
    ((idxAtomInv L).map fun p => atomWeight p.1).sum = (L.map fun p => atomWeight p.1).sum := by
  rw [idxAtomInv, List.map_reverse, List.sum_reverse, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => atomWeight_inv p.1)

/-- Symbolic instruction of `watch ++ amplify`, independent of classical wires. -/
inductive SymInstr (I : QuantumInterface) [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (W Q K : Type) (N : ℕ) where
  | atom (a : Atom I W Q) (idx : Fin N)
  | turn (q : Q)
  | logic (t : Wire K) (p : Option K) (k : K) (g : Bool → Bool → Bool)
  | flipSeen (p : Option K)
  | test (w : Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q) (t : Wire K)
  | giveUpIf (t : Wire K)
  | outputIf (t : Wire K) (reg : Fin (queryWidth I) ↪ Q)

/-- Well-formedness of a `SymInstr`: every `.logic` gate has target disjoint from its two inputs. -/
def SymInstr.WellFormed {K : Type} {N : ℕ} : SymInstr I W Q K N → Prop
  | .logic t p k _ => t ≠ .seen p ∧ t ≠ .flag k
  | _ => True

/-- Compile one `SymInstr` into a `OneWayToHiding.Instruction` for fixed classical `wires`. -/
def SymInstr.compile [Fintype Q] [DecidableEq Q] {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} (wires : Bits W) :
    SymInstr I W Q K N → OneWayToHiding.Instruction (queryWidth I) (answerWidth I) (Q ⊕ Wire K)
  | .atom a _ => OneWayToHiding.Instruction.hers (a.compile wires)
  | .turn q => OneWayToHiding.Instruction.hers (.gate (gateOf (signFlip q)))
  | .logic t p k g => .gate (basisMap (flipIf (.inr t) fun z => g (z (.inr (.seen p))) (z (.inr (.flag k)))))
  | .flipSeen p => .gate (signFlip (.inr (.seen p)))
  | .test w t => .test (testWires w t)
  | .giveUpIf t => .giveUpIf (.inr t)
  | .outputIf t reg => .outputIf (.inr t) (fun i => .inl (reg i))

/-- Concrete `mCost` upper bound of one `SymInstr`. -/
def SymInstr.costBound {K : Type} {N : ℕ} : SymInstr I W Q K N → ℕ
  | .atom (.rename _ _ _) _ => 1
  | .atom (.gate _ _) _ => 2 ^ 13
  | .atom (.query _) _ => 2 ^ 57
  | .turn _ => 2 ^ 13
  | .logic .. => 2 ^ 13
  | .flipSeen _ => 2 ^ 13
  | .test .. => 2 ^ 48
  | .giveUpIf _ => 2 ^ 21
  | .outputIf .. => 2 ^ 50

/-- Symbolic `watch false .stop` on an `IdxAtom` list. -/
def symWatchAtoms {K : Type} {N : ℕ} : List (IdxAtom I W Q N) → List (SymInstr I W Q K N)
  | [] => []
  | (.query w, idx) :: rest => .test w .stop :: .giveUpIf .stop :: .atom (.query w) idx :: symWatchAtoms rest
  | (.gate c g, idx) :: rest => .atom (.gate c g) idx :: symWatchAtoms rest
  | (.rename c a b, idx) :: rest => .atom (.rename c a b) idx :: symWatchAtoms rest

theorem symWatchAtoms_compile [Fintype Q] [DecidableEq Q] {K : Type} [Fintype K] [DecidableEq K] {N : ℕ} (wires : Bits W)
    (L : List (IdxAtom I W Q N)) :
    (symWatchAtoms (K := K) L).map (SymInstr.compile wires) =
      watch false (.stop : Wire K) (L.map fun p => p.1.compile wires) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, idx⟩
    cases a with
    | query w =>
      simp only [symWatchAtoms, List.map_cons, SymInstr.compile, Atom.compile, watch,
        Bool.false_eq_true, ite_false, ih]
    | gate controls g =>
      simp only [symWatchAtoms, List.map_cons, SymInstr.compile, Atom.compile, ih]
      split_ifs <;> rfl
    | rename c x y =>
      simp only [symWatchAtoms, List.map_cons, SymInstr.compile, Atom.compile, ih]
      split_ifs <;> rfl

theorem symWatchAtoms_cost {K : Type} {N : ℕ} (L : List (IdxAtom I W Q N)) :
    ((symWatchAtoms (K := K) L).map SymInstr.costBound).sum ≤ (L.map fun p => atomWeight p.1).sum := by
  induction L with
  | nil => exact le_rfl
  | cons p rest ih =>
    rcases p with ⟨a, idx⟩
    cases a with
    | query w =>
      simp only [symWatchAtoms, List.map_cons, List.sum_cons, SymInstr.costBound]
      have hw : atomWeight (Atom.query (I := I) (W := W) w) = 2 ^ 57 + 2 ^ 51 := rfl
      rw [hw]; omega
    | gate c g =>
      simp only [symWatchAtoms, List.map_cons, List.sum_cons, SymInstr.costBound]
      have hw : atomWeight (Atom.gate (I := I) c g) = 2 ^ 13 := rfl
      rw [hw]; omega
    | rename c x y =>
      simp only [symWatchAtoms, List.map_cons, List.sum_cons, SymInstr.costBound]
      have hw : atomWeight (Atom.rename (I := I) c x y) = 1 := rfl
      rw [hw]; omega

theorem symWatchAtoms_wf {K : Type} {N : ℕ} (L : List (IdxAtom I W Q N)) :
    ∀ instr ∈ symWatchAtoms (K := K) L, instr.WellFormed := by
  induction L with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    rcases p with ⟨a, idx⟩
    cases a with
    | query w =>
      intro instr hi
      simp only [symWatchAtoms, List.mem_cons] at hi
      rcases hi with rfl | rfl | rfl | hr
      · trivial
      · trivial
      · trivial
      · exact ih instr hr
    | gate _ _ =>
      intro instr hi
      simp only [symWatchAtoms, List.mem_cons] at hi
      rcases hi with rfl | hr
      · trivial
      · exact ih instr hr
    | rename _ _ _ =>
      intro instr hi
      simp only [symWatchAtoms, List.mem_cons] at hi
      rcases hi with rfl | hr
      · trivial
      · exact ih instr hr

/-- Symbolic `step` inside `pass`. -/
def symStep {K : Type} {N : ℕ} : IdxAtom I W Q N × K → List (SymInstr I W Q K N)
  | ((.query w, idx), k) => [.test w (.flag k), .atom (.query w) idx]
  | ((.gate c g, idx), _) => [.atom (.gate c g) idx]
  | ((.rename c a b, idx), _) => [.atom (.rename c a b) idx]

def symPass {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) : List (SymInstr I W Q K N) :=
  F.flatMap symStep

def symFlaggedInv {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) : List (IdxAtom I W Q N × K) :=
  (F.map fun x => ((x.1.1.inv, x.1.2), x.2)).reverse

theorem symFlaggedInv_nodup {K : Type} {N : ℕ} {F : List (IdxAtom I W Q N × K)}
    (h : (F.map Prod.snd).Nodup) : ((symFlaggedInv F).map Prod.snd).Nodup := by
  rw [symFlaggedInv, List.map_reverse, List.map_map]
  have heq : (Prod.snd ∘ fun x : IdxAtom I W Q N × K => ((x.1.1.inv, x.1.2), x.2)) = Prod.snd := rfl
  rw [heq]
  exact List.nodup_reverse.2 h

theorem symFlaggedInv_weight {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) :
    (((symFlaggedInv F).map Prod.fst).map fun p => atomWeight p.1).sum =
      ((F.map Prod.fst).map fun p => atomWeight p.1).sum := by
  rw [symFlaggedInv, List.map_reverse, List.map_reverse, List.sum_reverse, List.map_map, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => atomWeight_inv x.1.1)

theorem symPass_compile {A : Attacker (queryWidth I) (answerWidth I)} {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
    (wires : Bits W) (F : List (IdxAtom I W A.Qubit N × K)) :
    (symPass F).map (SymInstr.compile wires) =
      Segments.pass (A := A) (F.map fun x => (x.1.1.compile wires, x.2)) := by
  induction F with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    simp only [symPass, List.flatMap_cons, List.map_append, List.map_cons, Segments.pass_cons]
    congr 1
    cases a with
    | query w => rfl
    | gate controls g =>
      simp only [symStep, List.map_singleton, SymInstr.compile, Atom.compile]
      split_ifs <;> simp only [Segments.step]
    | rename c x y =>
      simp only [symStep, List.map_singleton, SymInstr.compile, Atom.compile]
      split_ifs <;> simp only [Segments.step]

/-- Symbolic `marking`. -/
def symMarking {K : Type} {N : ℕ} (p : Option K) (k : K)
    (P : List (SymInstr I W Q K N)) : List (SymInstr I W Q K N) :=
  [.logic (.seen (some k)) p k or] ++ P ++ [.logic (.seen (some k)) p k or]

/-- Symbolic `reflect`. -/
def symReflect {K : Type} {N : ℕ} : List (IdxAtom I W Q N × K) → Option K → List (SymInstr I W Q K N)
  | [], p => [.flipSeen p]
  | ((.query _, _), k) :: rest, p => symMarking p k (symReflect rest (some k))
  | ((.gate _ _, _), _) :: rest, p => symReflect rest p
  | ((.rename _ _ _, _), _) :: rest, p => symReflect rest p

theorem symReflect_compile {A : Attacker (queryWidth I) (answerWidth I)} {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
    (wires : Bits W) (F : List (IdxAtom I W A.Qubit N × K)) (p : Option K) :
    (symReflect F p).map (SymInstr.compile wires) =
      Segments.reflect (A := A) (F.map fun x => (x.1.1.compile wires, x.2)) p := by
  induction F generalizing p with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    cases a with
    | query w =>
      simp only [symReflect, symMarking, List.map_append, List.map_cons, List.map_nil,
        Atom.compile, Segments.reflect, Segments.marking, Segments.logic, SymInstr.compile, ih]
    | gate controls g =>
      simp only [symReflect, List.map_cons, Atom.compile, ih]
      split_ifs <;> rfl
    | rename c x y =>
      simp only [symReflect, List.map_cons, Atom.compile, ih]
      split_ifs <;> rfl

theorem symReflect_wf {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) (p : Option K)
    (hnd : (F.map Prod.snd).Nodup) (hp : ∀ k ∈ F.map Prod.snd, p ≠ some k) :
    ∀ instr ∈ symReflect F p, instr.WellFormed := by
  induction F generalizing p with
  | nil => intro instr hi; simp only [symReflect, List.mem_singleton] at hi; subst hi; trivial
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
    have hhead : p ≠ some k := hp k (.head _)
    have hp_next : ∀ j ∈ rest.map Prod.snd, some k ≠ some j := fun j hj h => hnot (Option.some.inj h ▸ hj)
    have hp_same : ∀ j ∈ rest.map Prod.snd, p ≠ some j := fun j hj => hp j (.tail _ hj)
    cases a with
    | query w =>
      intro instr hi
      simp only [symReflect, symMarking, List.mem_append, List.mem_singleton] at hi
      rcases hi with (rfl | hr) | rfl
      · exact ⟨fun h => hhead (Wire.seen.inj h).symm, by simp⟩
      · exact ih (some k) hnd' hp_next instr hr
      · exact ⟨fun h => hhead (Wire.seen.inj h).symm, by simp⟩
    | gate _ _ => exact ih p hnd' hp_same
    | rename _ _ _ => exact ih p hnd' hp_same

/-- Symbolic `report`. -/
def symReport {K : Type} {N : ℕ} (w : Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q)
    (p : Option K) (k : K) : List (SymInstr I W Q K N) :=
  [.logic .stop p k (fun seen flag => flag && !seen),
   .outputIf .stop (Embedding.inl.trans w)]

/-- Symbolic `finish`. -/
def symFinish {K : Type} {N : ℕ} : List (IdxAtom I W Q N × K) → Option K → List (SymInstr I W Q K N)
  | [], _ => []
  | ((.query w, idx), k) :: rest, p =>
    symMarking p k (symFinish rest (some k)) ++ symReport w p k ++ symStep ((.query w, idx), k)
  | ((.gate c g, idx), k) :: rest, p =>
    symFinish rest p ++ symStep (((Atom.gate c g).inv, idx), k)
  | ((.rename c a b, idx), k) :: rest, p =>
    symFinish rest p ++ symStep (((Atom.rename c a b).inv, idx), k)

theorem symFinish_compile {A : Attacker (queryWidth I) (answerWidth I)} {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
    (wires : Bits W) (F : List (IdxAtom I W A.Qubit N × K)) (p : Option K) :
    (symFinish F p).map (SymInstr.compile wires) =
      Segments.finish (A := A) (F.map fun x => (x.1.1.compile wires, x.2)) p := by
  induction F generalizing p with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    cases a with
    | query w =>
      simp only [symFinish, symMarking, symReport, symStep, List.map_append, List.map_cons,
        List.map_nil, Atom.compile, Segments.finish, Segments.marking, Segments.logic,
        Segments.report, Segments.step, SymInstr.compile, ih]
      rfl
    | gate controls g =>
      have hinv := Atom.compile_inv wires (Atom.gate (I := I) controls g)
      simp only [Atom.inv, Atom.compile] at hinv
      simp only [symFinish, symStep, Atom.inv, List.map_append, List.map_cons, List.map_nil, ih,
        SymInstr.compile]
      by_cases hc : ∀ w ∈ controls, wires w = 1
      · simp only [Atom.compile, ite_eq_left hc] at hinv ⊢
        simp only [Segments.finish]
        rw [hinv]
        simp only [Segments.step]
      · simp only [Atom.compile, ite_eq_right hc] at hinv ⊢
        simp only [Segments.finish]
        rw [hinv]
        simp only [Segments.step]
    | rename c x y =>
      have hinv := Atom.compile_inv wires (Atom.rename (I := I) c x y)
      simp only [Atom.inv, Atom.compile] at hinv
      simp only [symFinish, symStep, Atom.inv, List.map_append, List.map_cons, List.map_nil, ih,
        SymInstr.compile]
      by_cases hc : wires c = 1
      · simp only [Atom.compile, ite_eq_left hc] at hinv ⊢
        simp only [Segments.finish]
        rw [hinv]
        simp only [Segments.step]
      · simp only [Atom.compile, ite_eq_right hc] at hinv ⊢
        simp only [Segments.finish]
        rw [hinv]
        simp only [Segments.step]

theorem symFinish_wf {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) (p : Option K)
    (hnd : (F.map Prod.snd).Nodup) (hp : ∀ k ∈ F.map Prod.snd, p ≠ some k) :
    ∀ instr ∈ symFinish F p, instr.WellFormed := by
  induction F generalizing p with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
    have hhead : p ≠ some k := hp k (.head _)
    have hp_next : ∀ j ∈ rest.map Prod.snd, some k ≠ some j := fun j hj h => hnot (Option.some.inj h ▸ hj)
    have hp_same : ∀ j ∈ rest.map Prod.snd, p ≠ some j := fun j hj => hp j (.tail _ hj)
    cases a with
    | query w =>
      intro instr hi
      simp only [symFinish, symMarking, symReport, symStep, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with (((rfl | hr) | rfl) | (rfl | rfl)) | (rfl | rfl)
      · exact ⟨fun h => hhead (Wire.seen.inj h).symm, by simp⟩
      · exact ih (some k) hnd' hp_next instr hr
      · exact ⟨fun h => hhead (Wire.seen.inj h).symm, by simp⟩
      · exact ⟨by simp, by simp⟩
      · trivial
      · trivial
      · trivial
    | gate _ _ =>
      intro instr hi
      simp only [symFinish, symStep, Atom.inv, List.mem_append, List.mem_singleton] at hi
      rcases hi with hr | rfl
      · exact ih p hnd' hp_same instr hr
      · trivial
    | rename _ _ _ =>
      intro instr hi
      simp only [symFinish, symStep, Atom.inv, List.mem_append, List.mem_singleton] at hi
      rcases hi with hr | rfl
      · exact ih p hnd' hp_same instr hr
      · trivial

/-- Symbolic `amplify`. -/
def symAmplify {K : Type} {N : ℕ} : ℕ → List (IdxAtom I W Q N × K) → List (SymInstr I W Q K N)
  | 0, F => symFinish F none
  | j + 1, F => symReflect F none ++ symPass (symFlaggedInv F) ++ symAmplify j (symFlaggedInv F)

theorem symAmplify_compile {A : Attacker (queryWidth I) (answerWidth I)} {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
    (wires : Bits W) (j : ℕ) (F : List (IdxAtom I W A.Qubit N × K)) :
    (symAmplify j F).map (SymInstr.compile wires) =
      Segments.amplify (A := A) j (F.map fun x => (x.1.1.compile wires, x.2)) := by
  induction j generalizing F with
  | zero => exact symFinish_compile wires F none
  | succ j ih =>
    simp only [symAmplify, List.map_append, symReflect_compile, symPass_compile, ih, Segments.amplify]
    have hinv : (symFlaggedInv F).map (fun x => (x.1.1.compile wires, x.2)) =
        Segments.Flagged.inv (A := A) (F.map fun x => (x.1.1.compile wires, x.2)) := by
      rw [symFlaggedInv, Segments.Flagged.inv, List.map_reverse, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun x _ => Prod.ext (Atom.compile_inv wires x.1.1).symm rfl
    rw [hinv]

theorem symAmplify_wf {K : Type} {N : ℕ} (j : ℕ) (F : List (IdxAtom I W Q N × K))
    (hnd : (F.map Prod.snd).Nodup) : ∀ instr ∈ symAmplify j F, instr.WellFormed := by
  induction j generalizing F with
  | zero => exact symFinish_wf F none hnd (fun _ _ => by simp)
  | succ j ih =>
    intro instr hi
    simp only [symAmplify, List.mem_append] at hi
    rcases hi with (hr | hp) | ha
    · exact symReflect_wf F none hnd (fun _ _ => by simp) instr hr
    · obtain ⟨⟨⟨a, idx⟩, k⟩, -, hs⟩ := List.mem_flatMap.1 hp
      cases a with
      | query _ =>
        simp only [symStep, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> trivial
      | gate _ _ => simp only [symStep, List.mem_singleton] at hs; subst hs; trivial
      | rename _ _ _ => simp only [symStep, List.mem_singleton] at hs; subst hs; trivial
    · exact ih (symFlaggedInv F) (symFlaggedInv_nodup hnd) instr ha

/-! ### Exact `costBound` sum for `symReflect`, `symPass`, `symFinish`, `symAmplify` -/

private def queryCountIdx {N : ℕ} : List (IdxAtom I W Q N) → ℕ
  | [] => 0
  | (.query _, _) :: rest => queryCountIdx rest + 1
  | (.gate _ _, _) :: rest => queryCountIdx rest
  | (.rename _ _ _, _) :: rest => queryCountIdx rest

private theorem symReflect_cost {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) (p : Option K) :
    ((symReflect F p).map SymInstr.costBound).sum =
      2 * 2 ^ 13 * queryCountIdx (F.map Prod.fst) + 2 ^ 13 := by
  induction F generalizing p with
  | nil => simp [symReflect, queryCountIdx, SymInstr.costBound]
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    cases a with
    | query w =>
      have h := ih (some k)
      simp only [symReflect, symMarking, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, queryCountIdx]
      omega
    | gate _ _ => simpa only [symReflect, List.map_cons, queryCountIdx] using ih p
    | rename _ _ _ => simpa only [symReflect, List.map_cons, queryCountIdx] using ih p

private theorem symPass_cost_add_reflect {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) :
    2 * 2 ^ 13 * queryCountIdx (F.map Prod.fst) + ((symPass F).map SymInstr.costBound).sum ≤
      ((F.map Prod.fst).map fun p => atomWeight p.1).sum := by
  induction F with
  | nil => simp [symPass, queryCountIdx]
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    cases a with
    | query w =>
      simp only [symPass, List.flatMap_cons, symStep, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, queryCountIdx] at ih ⊢
      have hw : atomWeight (Atom.query (I := I) (W := W) w) = 2 ^ 57 + 2 ^ 51 := rfl
      rw [hw]; omega
    | gate c g =>
      simp only [symPass, List.flatMap_cons, symStep, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, queryCountIdx] at ih ⊢
      have hw : atomWeight (Atom.gate (I := I) c g) = 2 ^ 13 := rfl
      rw [hw]; omega
    | rename c x y =>
      simp only [symPass, List.flatMap_cons, symStep, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, queryCountIdx] at ih ⊢
      have hw : atomWeight (Atom.rename (I := I) c x y) = 1 := rfl
      rw [hw]; omega

private theorem queryCountIdx_inv {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) :
    queryCountIdx ((symFlaggedInv F).map Prod.fst) = queryCountIdx (F.map Prod.fst) := by
  have hrev : ∀ L : List (IdxAtom I W Q N), queryCountIdx L.reverse = queryCountIdx L := by
    intro L; induction L with
    | nil => rfl
    | cons p rest ih =>
      have happ : ∀ A B : List (IdxAtom I W Q N), queryCountIdx (A ++ B) = queryCountIdx A + queryCountIdx B := by
        intro A B; induction A with
        | nil => simp [queryCountIdx]
        | cons x xs ihA =>
          rcases x with ⟨a, idx⟩
          cases a <;> (simp only [List.cons_append, queryCountIdx, ihA]; try omega)
      rw [List.reverse_cons, happ, ih]
      rcases p with ⟨a, idx⟩
      cases a <;> simp [queryCountIdx]
  have hmap : ∀ L : List (IdxAtom I W Q N), queryCountIdx (L.map fun p => (p.1.inv, p.2)) = queryCountIdx L := by
    intro L; induction L with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨a, idx⟩
      cases a with
      | query w =>
        have hi : (Atom.query (I := I) (W := W) w).inv = .query w := rfl
        rw [List.map_cons, hi]; simp only [queryCountIdx, ih]
      | gate c g =>
        have hi : (Atom.gate (I := I) c g).inv = .gate c (gateInv g) := rfl
        rw [List.map_cons, hi]; simp only [queryCountIdx, ih]
      | rename c x y =>
        have hi : (Atom.rename (I := I) c x y).inv = .rename c x y := rfl
        rw [List.map_cons, hi]; simp only [queryCountIdx, ih]
  rw [symFlaggedInv, List.map_reverse, hrev, List.map_map,
    show (Prod.fst ∘ fun x : IdxAtom I W Q N × K => ((x.1.1.inv, x.1.2), x.2)) =
      (fun p : IdxAtom I W Q N => (p.1.inv, p.2)) ∘ Prod.fst from rfl,
    ← List.map_map, hmap]

private theorem symFinish_cost {K : Type} {N : ℕ} (F : List (IdxAtom I W Q N × K)) (p : Option K) :
    ((symFinish F p).map SymInstr.costBound).sum ≤
      ((F.map Prod.fst).map fun p => atomWeight p.1).sum := by
  induction F generalizing p with
  | nil => exact le_rfl
  | cons x rest ih =>
    rcases x with ⟨⟨a, idx⟩, k⟩
    cases a with
    | query w =>
      have h1 := ih (some k)
      simp only [symFinish, symMarking, symReport, symStep, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, atomWeight] at h1 ⊢
      omega
    | gate _ _ =>
      have h1 := ih p
      simp only [symFinish, symStep, Atom.inv, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, atomWeight] at h1 ⊢
      omega
    | rename _ _ _ =>
      have h1 := ih p
      simp only [symFinish, symStep, Atom.inv, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SymInstr.costBound, atomWeight] at h1 ⊢
      omega

theorem symAmplify_cost {K : Type} {N : ℕ} (j : ℕ) (F : List (IdxAtom I W Q N × K)) :
    ((symAmplify j F).map SymInstr.costBound).sum ≤
      (j + 1) * ((F.map Prod.fst).map fun p => atomWeight p.1).sum + j * 2 ^ 13 := by
  induction j generalizing F with
  | zero =>
    simpa only [symAmplify, zero_add, one_mul, zero_mul, add_zero] using symFinish_cost F none
  | succ j ih =>
    have hrest := ih (symFlaggedInv F)
    rw [symFlaggedInv_weight] at hrest
    have href := symReflect_cost F none
    have hpass := symPass_cost_add_reflect (symFlaggedInv F)
    rw [queryCountIdx_inv, symFlaggedInv_weight] at hpass
    simp only [symAmplify, List.map_append, List.sum_append, href]
    have h1 : (j + 1 + 1) * ((F.map Prod.fst).map fun p => atomWeight p.1).sum =
        (j + 1) * ((F.map Prod.fst).map fun p => atomWeight p.1).sum +
        ((F.map Prod.fst).map fun p => atomWeight p.1).sum := Nat.add_one_mul ..
    have h2 : (j + 1) * 2 ^ 13 = j * 2 ^ 13 + 2 ^ 13 := Nat.add_one_mul ..
    omega

end SymbolicSegments

/-! ## Concrete `segmentProgWith` helper for index-length congruence -/

section SegmentProgWith
variable {a b : ℕ}

def segmentProgWith (n : ℕ) (A : Attacker a b) (before segment : OneWayToHiding.Circuit a b A.Qubit)
    (j : ℕ) : OneWayToHiding.Program a b (A.Qubit ⊕ Wire (Fin n)) :=
  let F : Segments.Flagged A (Fin n) := segment.inv.zip ((List.finRange n).take segment.inv.length)
  watch false .stop before ++ Segments.amplify j F

theorem segmentProgWith_outputs_congr {n₁ n₂ : ℕ} (h : n₁ = n₂) (A : Attacker a b)
    (before segment : OneWayToHiding.Circuit a b A.Qubit) (j : ℕ)
    (O side : OneWayToHiding.Oracle a b) (S goal : Set (OneWayToHiding.Bits a))
    (start : Ket (A.Qubit → Bool)) :
    (segmentProgWith n₁ A before segment j).outputs O side S goal (sideBySide start zeros) =
      (segmentProgWith n₂ A before segment j).outputs O side S goal (sideBySide start zeros) := by
  subst h; rfl

end SegmentProgWith

/-! ## Weighted atomic segments of an `IsOneCircuit` `L.LWEAttacker J` -/

section WeightedExtractor
variable {L : Level} {J : ℕ} {B : L.LWEAttacker J}

/-- Indexed atoms of `w.circuit`, each carrying its unique position `idx : Fin N`. -/
def indexedAtoms (w : OneCircuitWitness B) :
    List (IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit (atomize (I := Queries L) w.circuit).length) :=
  let atoms := atomize (I := Queries L) w.circuit
  atoms.zip (List.finRange atoms.length)

theorem indexedAtoms_length (w : OneCircuitWitness B) :
    (indexedAtoms w).length = (atomize (I := Queries L) w.circuit).length := by
  simp [indexedAtoms]

theorem indexedAtoms_compile (w : OneCircuitWitness B) (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    (indexedAtoms w).map (fun p => p.1.compile wires) = (compileAttacker (I := Queries L) w wires).circuit := by
  unfold indexedAtoms compileAttacker
  have h : ∀ (l : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit))
      (k : List (Fin (atomize (I := Queries L) w.circuit).length)),
      l.length = k.length →
      (l.zip k).map (fun p => p.1.compile wires) = l.map (Atom.compile wires) := by
    intro l k hlen
    induction l generalizing k with
    | nil => cases k <;> simp at hlen ⊢
    | cons a rest ih =>
      cases k with
      | nil => simp at hlen
      | cons i krest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp [ih krest hlen]
  exact h _ _ (by simp)

/-- Fixed, classical-wire-independent weighted segment partition of `indexedAtoms w`. -/
def symAtomSegments (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) :
    List (List (IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit
      (atomize (I := Queries L) w.circuit).length)) :=
  let base := indexedAtoms w
  let s := segmentCount d hd
  greedyPartition (fun p => atomWeight p.1) (((base.map fun p => atomWeight p.1).sum : ℝ) / s) (s - 1) base

theorem symAtomSegments_length (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) :
    (symAtomSegments w d hd).length = segmentCount d hd := by
  have pos := segmentCount_pos hd
  unfold symAtomSegments
  rw [greedyPartition_length]
  omega

theorem symAtomSegments_flatten (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) :
    (symAtomSegments w d hd).flatten = indexedAtoms w :=
  greedyPartition_flatten ..

theorem symAtomSegments_weight_le (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    {seg : List (IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit
      (atomize (I := Queries L) w.circuit).length)}
    (hseg : seg ∈ symAtomSegments w d hd) :
    ((seg.map fun p => atomWeight p.1).sum : ℝ) ≤
      (((indexedAtoms w).map fun p => atomWeight p.1).sum : ℝ) / segmentCount d hd + (2 ^ 57 + 2 ^ 51 : ℕ) := by
  have pos := segmentCount_pos hd
  have s₀ : (0 : ℝ) < segmentCount d hd := Nat.cast_pos.2 pos
  unfold symAtomSegments at hseg
  exact greedyPartition_cost_le (fun p => atomWeight p.1)
    (B := (((indexedAtoms w).map fun p => atomWeight p.1).sum : ℝ) / segmentCount d hd)
    (T₁ := (2 ^ 57 + 2 ^ 51 : ℕ)) (by positivity) (Nat.cast_nonneg _)
    (fun p => Nat.cast_le.2 (atomWeight_le p.1))
    (segmentCount d hd - 1) (indexedAtoms w)
    (by rw [Nat.cast_sub pos, Nat.cast_one, sub_add_cancel, mul_div_cancel₀ _ s₀.ne'])
    seg hseg

/-- Symbolic segment `i` in direction `reversed`. -/
def symSegPiece (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) (i : ℕ) (reversed : Bool) :
    List (IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit
      (atomize (I := Queries L) w.circuit).length) :=
  let segs := symAtomSegments w d hd
  if reversed then idxAtomInv (segs.getD i []) else segs.getD i []

/-- Symbolic `watch` prefix for `(i, reversed)`. -/
def symWatchBefore (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) (i : ℕ) (reversed : Bool) :
    List (SymInstr (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit
      (Fin (2 * (atomize (I := Queries L) w.circuit).length + 1))
      (atomize (I := Queries L) w.circuit).length) :=
  let segs := symAtomSegments w d hd
  if reversed then
    symWatchAtoms (indexedAtoms w) ++ [.turn w.answer] ++ symWatchAtoms (idxAtomInv (segs.drop (i + 1)).flatten)
  else
    symWatchAtoms (segs.take i).flatten

theorem symWatchBefore_cost_add_piece (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) :
    ((symWatchBefore w d hd i reversed).map SymInstr.costBound).sum +
      ((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum ≤
      2 * ((indexedAtoms w).map fun p => atomWeight p.1).sum + 2 ^ 13 := by
  have hflat : (symAtomSegments w d hd).flatten = indexedAtoms w := symAtomSegments_flatten w d hd
  have hsplit := Segments.flatten_eq (symAtomSegments w d hd) i
  rw [hflat] at hsplit
  have hsum := congrArg (fun l => (l.map fun p => atomWeight p.1).sum) hsplit
  simp only [List.map_append, List.sum_append] at hsum
  cases reversed
  · simp only [symWatchBefore, symSegPiece, Bool.false_eq_true, ite_false]
    have h1 := symWatchAtoms_cost (K := Fin (2 * (atomize (I := Queries L) w.circuit).length + 1))
      ((symAtomSegments w d hd).take i).flatten
    omega
  · simp only [symWatchBefore, symSegPiece, ite_true, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, SymInstr.costBound, idxAtomInv_weight]
    have h1 := symWatchAtoms_cost (K := Fin (2 * (atomize (I := Queries L) w.circuit).length + 1))
      (indexedAtoms w)
    have h2 := symWatchAtoms_cost (K := Fin (2 * (atomize (I := Queries L) w.circuit).length + 1))
      (idxAtomInv ((symAtomSegments w d hd).drop (i + 1)).flatten)
    rw [idxAtomInv_weight] at h2
    omega

theorem symSegPiece_length_le (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d) (i : ℕ) (reversed : Bool) :
    (symSegPiece w d hd i reversed).length ≤ 2 * (atomize (I := Queries L) w.circuit).length + 1 := by
  have hflat : (symAtomSegments w d hd).flatten = indexedAtoms w := symAtomSegments_flatten w d hd
  have hsplit := Segments.flatten_eq (symAtomSegments w d hd) i
  rw [hflat] at hsplit
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, indexedAtoms_length] at hlen
  cases reversed
  · simp only [symSegPiece, Bool.false_eq_true, ite_false]; omega
  · simp only [symSegPiece, ite_true, idxAtomInv, List.length_reverse, List.length_map]; omega

/-- Fixed, classical-wire-independent symbolic `watch ++ amplify` program for `(i, reversed, j)`. -/
def symSegmentProg (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) (j : ℕ) :
    List (SymInstr (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit
      (Fin (2 * (atomize (I := Queries L) w.circuit).length + 1))
      (atomize (I := Queries L) w.circuit).length) :=
  let pieceInv := idxAtomInv (symSegPiece w d hd i reversed)
  let N2 := 2 * (atomize (I := Queries L) w.circuit).length + 1
  let F := pieceInv.zip ((List.finRange N2).take pieceInv.length)
  symWatchBefore w d hd i reversed ++ symAmplify j F

/-- Compiled segment partition of `compileAttacker w wires` from `symAtomSegments`. -/
def compiledSegments (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    List (OneWayToHiding.Circuit (queryWidth (Queries L)) (answerWidth (Queries L)) B.Qubit) :=
  (symAtomSegments w d hd).map (List.map fun p => p.1.compile wires)

theorem compiledSegments_length (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    (compiledSegments w d hd wires).length = segmentCount d hd := by
  simp [compiledSegments, symAtomSegments_length]

theorem compiledSegments_flatten (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    (compiledSegments w d hd wires).flatten = (compileAttacker (I := Queries L) w wires).circuit := by
  unfold compiledSegments
  rw [← List.map_flatten, symAtomSegments_flatten, indexedAtoms_compile]

theorem compileAttacker_thereAndBack_length (w : OneCircuitWitness B)
    (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    (compileAttacker (I := Queries L) w wires).thereAndBack.length =
      2 * (atomize (I := Queries L) w.circuit).length + 1 := by
  simp only [Attacker.thereAndBack, List.length_append, List.length_singleton,
    OneWayToHiding.Circuit.inv, List.length_reverse, List.length_map, compileAttacker_length]
  omega

theorem symSegmentProg_compile (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) (j : ℕ) (wires : Bits (InputPosition L J ⊕ B.Wire)) :
    (symSegmentProg w d hd i reversed j).map (SymInstr.compile wires) =
      segmentProgWith (2 * (atomize (I := Queries L) w.circuit).length + 1)
        (compileAttacker (I := Queries L) w wires)
        (segBefore (compileAttacker (I := Queries L) w wires) (compiledSegments w d hd wires) i reversed)
        (segPiece (compileAttacker (I := Queries L) w wires) (compiledSegments w d hd wires) i reversed) j := by
  set A := compileAttacker (I := Queries L) w wires
  set N2 := 2 * (atomize (I := Queries L) w.circuit).length + 1
  have hwatch_append : ∀ {Q' : Type} [Fintype Q'] [DecidableEq Q']
      (C₁ C₂ : OneWayToHiding.Circuit (queryWidth (Queries L)) (answerWidth (Queries L)) Q'),
      watch false (.stop : Wire (Fin N2)) (C₁ ++ C₂) =
        watch false (.stop : Wire (Fin N2)) C₁ ++ watch false (.stop : Wire (Fin N2)) C₂ := by
    intro Q' _ _ C₁ C₂
    induction C₁ with
    | nil => rfl
    | cons o rest ih => cases o <;> simp [watch, ih]
  have hbefore : (symWatchBefore w d hd i reversed).map (SymInstr.compile wires) =
      watch false (.stop : Wire (Fin N2)) (segBefore A (compiledSegments w d hd wires) i reversed) := by
    cases reversed
    · simp only [symWatchBefore, segBefore, compiledSegments, Bool.false_eq_true, ite_false]
      rw [symWatchAtoms_compile, List.map_flatten, List.map_take]
      rfl
    · simp only [symWatchBefore, segBefore, compiledSegments, ite_true]
      dsimp only [A]
      rw [List.map_append, List.map_append, List.map_singleton, symWatchAtoms_compile,
        symWatchAtoms_compile, indexedAtoms_compile, idxAtomInv_compile,
        List.map_flatten, List.map_drop, hwatch_append, hwatch_append]
      rfl
  have hpiece : (symSegPiece w d hd i reversed).map (fun p => p.1.compile wires) =
      segPiece A (compiledSegments w d hd wires) i reversed := by
    have hgetD : ((symAtomSegments w d hd).getD i []).map (fun p => p.1.compile wires) =
        (compiledSegments w d hd wires).getD i [] := by
      unfold compiledSegments
      by_cases hi : i < (symAtomSegments w d hd).length
      · simp [hi]
      · simp [Nat.not_lt.1 hi]
    cases reversed
    · simp only [symSegPiece, segPiece, Bool.false_eq_true, ite_false, hgetD]; rfl
    · simp only [symSegPiece, segPiece, ite_true, idxAtomInv_compile, hgetD]; rfl
  unfold symSegmentProg segmentProgWith
  dsimp only
  rw [List.map_append, hbefore]
  congr 1
  have hzip : ((idxAtomInv (symSegPiece w d hd i reversed)).zip
      ((List.finRange N2).take (idxAtomInv (symSegPiece w d hd i reversed)).length)).map
      (fun x => (x.1.1.compile wires, x.2)) =
      (segPiece A (compiledSegments w d hd wires) i reversed).inv.zip
        ((List.finRange N2).take (segPiece A (compiledSegments w d hd wires) i reversed).inv.length) := by
    have hinv_eq : (segPiece A (compiledSegments w d hd wires) i reversed).inv =
        (idxAtomInv (symSegPiece w d hd i reversed)).map (fun p => p.1.compile wires) :=
      (congrArg OneWayToHiding.Circuit.inv hpiece.symm).trans (idxAtomInv_compile wires _).symm
    have hlen : (segPiece A (compiledSegments w d hd wires) i reversed).inv.length =
        (idxAtomInv (symSegPiece w d hd i reversed)).length :=
      (congrArg List.length hinv_eq).trans (List.length_map ..)
    rw [hlen]
    refine Eq.trans ?_ (congrArg
      (fun L : OneWayToHiding.Circuit (queryWidth (Queries L)) (answerWidth (Queries L)) A.Qubit =>
        L.zip ((List.finRange N2).take (idxAtomInv (symSegPiece w d hd i reversed)).length)) hinv_eq.symm)
    generalize idxAtomInv (symSegPiece w d hd i reversed) = L₁
    generalize (List.finRange N2).take L₁.length = L₂
    induction L₁ generalizing L₂ with
    | nil => cases L₂ <;> rfl
    | cons x xs ih =>
      cases L₂ with
      | nil => rfl
      | cons y ys => exact congrArg ((Atom.compile wires x.1, y) :: ·) (ih ys)
  exact (symAmplify_compile (A := A) wires j _).trans (congrArg (Segments.amplify (A := A) j) hzip)

/-- Exact `costBound` sum for `symSegmentProg` when `j ≤ segmentCount d hd`. -/
theorem symSegmentProg_cost_le (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) {j : ℕ} (hj : j ≤ segmentCount d hd) :
    ((symSegmentProg w d hd i reversed j).map SymInstr.costBound).sum ≤
      3 * ((indexedAtoms w).map fun p => atomWeight p.1).sum + 2 ^ 13 +
        segmentCount d hd * (2 ^ 57 + 2 ^ 51 + 2 ^ 13) := by
  set W := ((indexedAtoms w).map fun p => atomWeight p.1).sum
  set s := segmentCount d hd
  have hs_pos : 0 < s := segmentCount_pos hd
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs_pos
  have hlen_inv : (idxAtomInv (symSegPiece w d hd i reversed)).length ≤
      2 * (atomize (I := Queries L) w.circuit).length + 1 := by
    have := symSegPiece_length_le w d hd i reversed
    simpa [idxAtomInv] using this
  have hF_fst : (((idxAtomInv (symSegPiece w d hd i reversed)).zip
      ((List.finRange (2 * (atomize (I := Queries L) w.circuit).length + 1)).take
        (idxAtomInv (symSegPiece w d hd i reversed)).length)).map Prod.fst) =
      idxAtomInv (symSegPiece w d hd i reversed) := List.map_fst_zip (by simp [hlen_inv])
  have hamp := symAmplify_cost j
    ((idxAtomInv (symSegPiece w d hd i reversed)).zip
      ((List.finRange (2 * (atomize (I := Queries L) w.circuit).length + 1)).take
        (idxAtomInv (symSegPiece w d hd i reversed)).length))
  rw [hF_fst, idxAtomInv_weight] at hamp
  have hbp := symWatchBefore_cost_add_piece w d hd i reversed
  have hpiece_real : (((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum : ℝ) ≤
      (W : ℝ) / s + (2 ^ 57 + 2 ^ 51 : ℕ) := by
    have hget : (((symAtomSegments w d hd).getD i []).map fun p => atomWeight p.1).sum ≤
        ((W : ℝ) / s + (2 ^ 57 + 2 ^ 51 : ℕ)) := by
      by_cases hi : i < (symAtomSegments w d hd).length
      · exact symAtomSegments_weight_le w d hd (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.1 hi)]
        simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
        positivity
    cases reversed
    · simpa [symSegPiece] using hget
    · simpa [symSegPiece, idxAtomInv_weight] using hget
  have htot_real : (((symSegmentProg w d hd i reversed j).map SymInstr.costBound).sum : ℝ) ≤
      (3 * W + 2 ^ 13 + s * (2 ^ 57 + 2 ^ 51 + 2 ^ 13) : ℕ) := by
    have hstep : ((symSegmentProg w d hd i reversed j).map SymInstr.costBound).sum ≤
        (2 * W + 2 ^ 13) + j * (((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum + 2 ^ 13) := by
      unfold symSegmentProg
      simp only [List.map_append, List.sum_append]
      have hmul_j : (j + 1) * ((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum =
          j * ((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum +
            ((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum := Nat.add_one_mul ..
      have hmul_j2 : j * (((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum + 2 ^ 13) =
          j * ((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum + j * 2 ^ 13 := Nat.mul_add ..
      omega
    have hjR : (j : ℝ) ≤ s := Nat.cast_le.2 hj
    have hstepR : (((symSegmentProg w d hd i reversed j).map SymInstr.costBound).sum : ℝ) ≤
        ((2 * W + 2 ^ 13 : ℕ) : ℝ) +
          (j : ℝ) * ((((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum : ℝ) + 2 ^ 13) := by
      exact_mod_cast hstep
    have hmul : (j : ℝ) * ((((symSegPiece w d hd i reversed).map fun p => atomWeight p.1).sum : ℝ) + 2 ^ 13) ≤
        (s : ℝ) * ((W : ℝ) / s + (2 ^ 57 + 2 ^ 51 : ℕ) + 2 ^ 13) :=
      mul_le_mul hjR (by linarith) (by positivity) hs0.le
    have hs_mul : (s : ℝ) * ((W : ℝ) / s + (2 ^ 57 + 2 ^ 51 : ℕ) + 2 ^ 13) =
        (W : ℝ) + (s : ℝ) * ((2 ^ 57 + 2 ^ 51 + 2 ^ 13 : ℕ) : ℝ) := by
      rw [add_assoc, mul_add, mul_div_cancel₀ _ hs0.ne']
      push_cast; ring
    push_cast at hstepR hmul hs_mul ⊢
    linarith
  exact_mod_cast htot_real

/-- Exact breakdown of `((indexedAtoms w).map (atomWeight ∘ Prod.fst)).sum` plus classical prelude & control precomputation. -/
theorem total_atomWeight_and_controls_le (w : OneCircuitWitness B) :
    let u := usage B
    let stepsPre := ((w.steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.steps).sum
    let ctrlPre := ((atomize (I := Queries L) w.circuit).map fun a =>
      match a with | .gate controls _ => controls.length + 1 | _ => 0).sum
    let renames := ((atomize (I := Queries L) w.circuit).map fun a =>
      match a with | .rename _ _ _ => 1 | _ => 0).sum
    let gatesN := ((atomize (I := Queries L) w.circuit).map fun a =>
      match a with | .gate _ _ => 1 | _ => 0).sum
    let queriesN := ((atomize (I := Queries L) w.circuit).map fun a =>
      match a with | .query _ => 1 | _ => 0).sum
    stepsPre + ctrlPre + 3 * renames ≤ 3 * u.steps ∧
    gatesN ≤ u.g ∧
    queriesN = u.Q ∧
    ((indexedAtoms w).map fun p => atomWeight p.1).sum =
      renames + 2 ^ 13 * gatesN + (2 ^ 57 + 2 ^ 51) * queriesN := by
  intro u stepsPre ctrlPre renames gatesN queriesN
  have hweight_atom : ((indexedAtoms w).map fun p => atomWeight p.1).sum =
      ((atomize (I := Queries L) w.circuit).map atomWeight).sum := by
    unfold indexedAtoms
    have h : ∀ (l : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit))
        (k : List (Fin (atomize (I := Queries L) w.circuit).length)),
        l.length = k.length →
        ((l.zip k).map fun p => atomWeight p.1).sum = (l.map atomWeight).sum := by
      intro l k hlen
      induction l generalizing k with
      | nil => cases k <;> simp at hlen ⊢
      | cons a rest ih =>
        cases k with
        | nil => simp at hlen
        | cons i kr =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp [ih kr hlen]
    exact h _ _ (by simp)
  have hdecomp : ∀ l : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit),
      (l.map atomWeight).sum =
        (l.map fun a => match a with | .rename _ _ _ => 1 | _ => 0).sum +
        2 ^ 13 * (l.map fun a => match a with | .gate _ _ => 1 | _ => 0).sum +
        (2 ^ 57 + 2 ^ 51) * (l.map fun a => match a with | .query _ => 1 | _ => 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      cases a <;> (simp only [List.map_cons, List.sum_cons, atomWeight, ih]; omega)
  have hcirc : ∀ l : List (ShannonKEM.KEM.Instruction (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit),
      (∀ i ∈ l, i.Reversible) →
      ((atomize (I := Queries L) l).map fun a => match a with | .gate c _ => c.length + 1 | _ => 0).sum +
      ((atomize (I := Queries L) l).map fun a => match a with | .rename _ _ _ => 1 | _ => 0).sum ≤
        (l.map Count.steps).sum ∧
      ((atomize (I := Queries L) l).map fun a => match a with | .gate _ _ => 1 | _ => 0).sum ≤
        (l.map ShannonKEM.KEM.Instruction.gateCount).sum ∧
      ((atomize (I := Queries L) l).map fun a => match a with | .query _ => 1 | _ => 0).sum =
        (l.map Count.superpositions).sum := by
    intro l hrev
    induction l with
    | nil => simp [atomize]
    | cons i rest ih =>
      have hi := hrev i (.head _)
      have hrest := ih (fun j hj => hrev j (.tail _ hj))
      cases i with
      | gates layer _ =>
        have hgl : ((layer.map fun g => Atom.gate (I := Queries L) g.1 g.2).map fun a =>
              match a with | .gate c _ => c.length + 1 | _ => 0).sum =
            (layer.map fun g => g.1.length + 1).sum := by
          rw [List.map_map]; rfl
        have hgr : ∀ l' : List (List (InputPosition L J ⊕ B.Wire) × ShannonKEM.KEM.Gate B.Qubit),
            ((l'.map fun g => Atom.gate (I := Queries L) g.1 g.2).map fun a =>
              match a with | .rename _ _ _ => 1 | _ => 0).sum = 0 := by
          intro l'; induction l' with
          | nil => rfl
          | cons _ _ ih' => simp only [List.map_cons, List.sum_cons, ih', zero_add]
        have hgg : ∀ l' : List (List (InputPosition L J ⊕ B.Wire) × ShannonKEM.KEM.Gate B.Qubit),
            ((l'.map fun g => Atom.gate (I := Queries L) g.1 g.2).map fun a =>
              match a with | .gate _ _ => 1 | _ => 0).sum = l'.length := by
          intro l'; induction l' with
          | nil => rfl
          | cons _ _ ih' => simp only [List.map_cons, List.sum_cons, List.length_cons, ih']; omega
        have hgq : ∀ l' : List (List (InputPosition L J ⊕ B.Wire) × ShannonKEM.KEM.Gate B.Qubit),
            ((l'.map fun g => Atom.gate (I := Queries L) g.1 g.2).map fun a =>
              match a with | .query _ => 1 | _ => 0).sum = 0 := by
          intro l'; induction l' with
          | nil => rfl
          | cons _ _ ih' => simp only [List.map_cons, List.sum_cons, ih', zero_add]
        simp only [atomize, List.map_append, List.sum_append, hgl, hgr layer, hgg layer, hgq layer,
          List.map_cons, List.sum_cons, Count.steps, ShannonKEM.KEM.Instruction.classicalCost,
          ShannonKEM.KEM.Instruction.gateCount, Count.superpositions]
        omega
      | queries n registers =>
        have hql : ∀ qs : List (Fin (queryWidth (Queries L)) ⊕ Fin (answerWidth (Queries L)) ↪ B.Qubit),
            ((qs.map Atom.query).map fun a : Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit =>
              match a with | .gate c _ => c.length + 1 | _ => 0).sum = 0 ∧
            ((qs.map Atom.query).map fun a : Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit =>
              match a with | .rename _ _ _ => 1 | _ => 0).sum = 0 ∧
            ((qs.map Atom.query).map fun a : Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit =>
              match a with | .gate _ _ => 1 | _ => 0).sum = 0 ∧
            ((qs.map Atom.query).map fun a : Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit =>
              match a with | .query _ => 1 | _ => 0).sum = qs.length := by
          intro qs; induction qs with
          | nil => exact ⟨rfl, rfl, rfl, rfl⟩
          | cons _ _ ihQ =>
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [List.map_cons, List.sum_cons, ihQ.1, zero_add]
            · simp only [List.map_cons, List.sum_cons, ihQ.2.1, zero_add]
            · simp only [List.map_cons, List.sum_cons, ihQ.2.2.1, zero_add]
            · simp only [List.map_cons, List.sum_cons, List.length_cons, ihQ.2.2.2]; omega
        have hq := hql (compileQueryList (I := Queries L) registers)
        have hlen : (compileQueryList (I := Queries L) registers).length = n := by
          simp only [compileQueryList, List.length_ofFn]
        simp only [atomize, List.map_append, List.sum_append, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2,
          hlen, List.map_cons, List.sum_cons, Count.steps, ShannonKEM.KEM.Instruction.classicalCost,
          ShannonKEM.KEM.Instruction.gateCount, Count.superpositions]
        omega
      | rename w_c a b =>
        simp only [atomize, List.map_cons, List.sum_cons, Count.steps,
          ShannonKEM.KEM.Instruction.classicalCost, ShannonKEM.KEM.Instruction.gateCount,
          Count.superpositions]
        omega
      | _ => exact hi.elim
  obtain ⟨hc_steps, hc_gates, hc_queries⟩ := hcirc w.circuit w.reversible
  have hc_steps' : ctrlPre + renames ≤ (w.circuit.map Count.steps).sum := hc_steps
  have hu_steps : stepsPre + (w.circuit.map Count.steps).sum ≤ u.steps := by
    simp only [u, usage, w.instructions_eq, List.map_append, List.sum_append, stepsPre]
    omega
  have hu_gates : (w.circuit.map ShannonKEM.KEM.Instruction.gateCount).sum ≤ u.g := by
    simp only [u, usage, QuantumProgram.gates, w.instructions_eq, List.map_append, List.sum_append]
    omega
  have hu_Q : (w.circuit.map Count.superpositions).sum = u.Q := by
    have hsteps0 : ((w.steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map
        Count.superpositions).sum = 0 := by
      induction w.steps with | nil => rfl | cons _ _ ih => simpa [Count.superpositions] using ih
    simp only [u, usage, w.instructions_eq, List.map_append, List.sum_append, hsteps0]
    simp [Count.superpositions]
  refine ⟨by omega, hc_gates.trans hu_gates, hc_queries.trans hu_Q, hweight_atom.trans (hdecomp _)⟩

end WeightedExtractor

/-- Default dummy side oracle (unused because `Queries L` quantum instructions never issue side queries). -/
def zeroSideOracle (L : Level) : OneWayToHiding.Oracle (queryWidth (Queries L)) (answerWidth (Queries L)) :=
  fun _ _ => false

/-! ## Concrete `runCostSeg` and the `SimulatesSym` Hilbert-space compiler -/

/-- Exact concrete 3-run solver cost for the zero-QRAM `OneWayToHiding.Segments` extractor.
Matches upstream `EitherKEM.LWE.runCost` on `u.N`, `u.Nd`, `u.g`, and `2^55`, with only `3 * u.steps`. -/
def runCostSeg (L : Level) (u : Usage) : ℕ :=
  3 * u.steps + 2 ^ 21 * u.N + 2 ^ 42 * u.g + 3 * L.d * u.Nd + 2 ^ 55

theorem runCostSeg_le_three_runCost (L : Level) (u : Usage) :
    runCostSeg L u ≤ 3 * runCost L u := by
  unfold runCostSeg runCost; omega

section CompilerToHost
variable {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ} {B : L.LWEAttacker J}

/-- Guest wire layout for the segment solver: attacker's `In ⊕ B.Wire`, precomputed control wires `Fin N`,
plus the 2-bit `statusWire` and 2-bit `outcomeWire`. -/
abbrev SegGuestWire (L : Level) (J : ℕ) (U : Type) (N : ℕ) : Type :=
  GuestWire (InputPosition L J) (U ⊕ Fin N)

def segOwnWire {U : Type} {N : ℕ} : InputPosition L J ⊕ U ↪ SegGuestWire L J U N :=
  Embedding.sumMap (.refl _) .inl |>.trans (ownWire (In := InputPosition L J) (U := U ⊕ Fin N))

def segCtrlWire {U : Type} {N : ℕ} : Fin N ↪ SegGuestWire L J U N :=
  Embedding.inr.trans (Embedding.inr.trans (ownWire (In := InputPosition L J) (U := U ⊕ Fin N)))

omit [L.Listed] in
theorem segOwnWire_ne_ctrlWire {U : Type} {N : ℕ} (w : InputPosition L J ⊕ U) (idx : Fin N) :
    segOwnWire (L := L) (J := J) w ≠ segCtrlWire idx := by
  cases w
  · intro h; exact inl_ne_inr ((ownWire (In := InputPosition L J) (U := U ⊕ Fin N)).injective h)
  · intro h; exact inl_ne_inr (inr.inj ((ownWire (In := InputPosition L J) (U := U ⊕ Fin N)).injective h))

omit [L.Listed] in
theorem segOwnWire_ne_status {U : Type} {N : ℕ} (w : InputPosition L J ⊕ U) (j : Fin 2) :
    segOwnWire (L := L) (J := J) w ≠ statusWire (In := InputPosition L J) (U := U ⊕ Fin N) j :=
  ownWire_ne (In := InputPosition L J) (U := U ⊕ Fin N) (Embedding.sumMap (.refl _) .inl w) (inl j)

omit [L.Listed] in
theorem segCtrlWire_ne_status {U : Type} {N : ℕ} (idx : Fin N) (j : Fin 2) :
    segCtrlWire (L := L) (J := J) (U := U) idx ≠ statusWire (In := InputPosition L J) (U := U ⊕ Fin N) j :=
  ownWire_ne (In := InputPosition L J) (U := U ⊕ Fin N) (inr (inr idx)) (inl j)

omit [L.Listed] in
theorem segCtrlWire_ne_outcome {U : Type} {N : ℕ} (idx : Fin N) (j : Fin 2) :
    segCtrlWire (L := L) (J := J) (U := U) idx ≠ outcomeWire (In := InputPosition L J) (U := U ⊕ Fin N) j :=
  ownWire_ne (In := InputPosition L J) (U := U ⊕ Fin N) (inr (inr idx)) (inr j)

/-- Extract the attacker's own classical state `State (InputPosition L J ⊕ B.Wire)` from `SegGuestWire`. -/
def segOwn {U : Type} {N : ℕ} (g : State (SegGuestWire L J U N)) : State (InputPosition L J ⊕ U) :=
  ⟨g.wires ∘ segOwnWire, g.memory⟩

/-- Invariant during the quantum phase of the segment solver. -/
structure SegValid {Given S : Type} [Wired S] {N : ℕ}
    (atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit))
    (hlen : atoms.length = N)
    (tables : List (Table (StateBit S))) (s : S) (σ : Verdict)
    (ownSt : State (InputPosition L J ⊕ B.Wire))
    (st : State (HostWire Given (SegGuestWire L J B.Wire N) S)) : Prop where
  ready : Ready tables s st
  status : (guestState st).wires ∘ statusWire = σ
  own_eq : segOwn (guestState st) = ownSt
  controls : ∀ (idx : Fin N) (controls : List (InputPosition L J ⊕ B.Wire)) (g : ShannonKEM.KEM.Gate B.Qubit),
    atoms[idx.val]'(hlen.symm ▸ idx.isLt) = .gate controls g →
    (guestState st).wires (segCtrlWire idx) = if ∀ c ∈ controls, ownSt.wires c = 1 then 1 else 0

/-- Matching invariant: every `.atom (.gate controls g) idx` refers to a `.gate controls g₀` at `atoms[idx]`. -/
def IdxAtom.Matches {N : ℕ} (atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit))
    (hlen : atoms.length = N) :
    IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit N → Prop
  | (.gate controls _, idx) => ∃ g₀, atoms[idx.val]'(hlen.symm ▸ idx.isLt) = .gate controls g₀
  | _ => True

def SymInstr.Matches {K : Type} {N : ℕ}
    (atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit)) (hlen : atoms.length = N) :
    SymInstr (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit K N → Prop
  | .atom a idx => IdxAtom.Matches atoms hlen (a, idx)
  | _ => True

omit [L.Listed] in
theorem IdxAtom.Matches.inv {N : ℕ} {atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit)}
    {hlen : atoms.length = N} {p : IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit N}
    (h : p.Matches atoms hlen) : IdxAtom.Matches atoms hlen (p.1.inv, p.2) := by
  rcases p with ⟨a, idx⟩
  cases a with
  | gate _ _ => exact h
  | query _ => trivial
  | rename _ _ _ => trivial

omit [L.Listed] in
theorem indexedAtoms_matches (w : OneCircuitWitness B) :
    ∀ p ∈ indexedAtoms w, p.Matches (atomize (I := Queries L) w.circuit) rfl := by
  rintro ⟨a, idx⟩ hmem
  unfold indexedAtoms at hmem
  have hget : (atomize (I := Queries L) w.circuit)[idx.val]'idx.isLt = a := by
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨k, hk, heq⟩ := hmem
    simp only [List.length_zip, List.length_finRange, min_self] at hk
    simp only [List.getElem_zip, List.getElem_finRange, Prod.mk.injEq] at heq
    obtain ⟨ha, hidx⟩ := heq
    have hval : idx.val = k := (congrArg Fin.val hidx).symm
    subst hval
    exact ha
  cases a with
  | gate controls g => exact ⟨g, hget⟩
  | query _ => trivial
  | rename _ _ _ => trivial

omit [L.Listed] in
theorem symSegmentProg_matches_and_wf (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) (j : ℕ) :
    ∀ instr ∈ symSegmentProg w d hd i reversed j,
      instr.Matches (atomize (I := Queries L) w.circuit) rfl ∧ instr.WellFormed := by
  set atoms := atomize (I := Queries L) w.circuit
  set N2 := 2 * atoms.length + 1
  have hmem_seg : ∀ seg ∈ symAtomSegments w d hd, ∀ p ∈ seg, p.Matches atoms rfl := fun seg hseg p hp =>
    indexedAtoms_matches w p (symAtomSegments_flatten w d hd ▸ List.mem_flatten.2 ⟨seg, hseg, hp⟩)
  have hinv_m : ∀ L : List (IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit atoms.length),
      (∀ p ∈ L, p.Matches atoms rfl) → ∀ p ∈ idxAtomInv L, p.Matches atoms rfl := by
    intro L hL p hp
    rw [idxAtomInv, List.mem_reverse, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    exact (hL p' hp').inv
  have hwatch_m : ∀ L, (∀ p ∈ L, p.Matches atoms rfl) →
      ∀ instr ∈ symWatchAtoms (K := Fin N2) L, instr.Matches atoms rfl := by
    intro L hL
    induction L with
    | nil => intro _ h; cases h
    | cons p rest ih =>
      have hp := hL p (.head _)
      have hrest := ih (fun p' h => hL p' (.tail _ h))
      rcases p with ⟨a, idx⟩
      cases a with
      | query _ =>
        intro instr hi; simp only [symWatchAtoms, List.mem_cons] at hi
        rcases hi with rfl | rfl | rfl | hr
        · trivial
        · trivial
        · exact hp
        · exact hrest instr hr
      | gate _ _ =>
        intro instr hi; simp only [symWatchAtoms, List.mem_cons] at hi
        rcases hi with rfl | hr
        · exact hp
        · exact hrest instr hr
      | rename _ _ _ =>
        intro instr hi; simp only [symWatchAtoms, List.mem_cons] at hi
        rcases hi with rfl | hr
        · exact hp
        · exact hrest instr hr
  have hbefore_mw : ∀ instr ∈ symWatchBefore w d hd i reversed,
      instr.Matches atoms rfl ∧ instr.WellFormed := by
    intro instr hi
    cases reversed
    · simp only [symWatchBefore, Bool.false_eq_true, ite_false] at hi
      refine ⟨hwatch_m _ (fun p hp => ?_) instr hi, symWatchAtoms_wf _ instr hi⟩
      obtain ⟨seg, hseg, hpseg⟩ := List.mem_flatten.1 hp
      exact hmem_seg seg (List.mem_of_mem_take hseg) p hpseg
    · simp only [symWatchBefore, ite_true, List.mem_append, List.mem_singleton] at hi
      rcases hi with (h1 | rfl) | h2
      · exact ⟨hwatch_m _ (indexedAtoms_matches w) instr h1, symWatchAtoms_wf _ instr h1⟩
      · exact ⟨trivial, trivial⟩
      · refine ⟨hwatch_m _ (hinv_m _ fun p hp => ?_) instr h2, symWatchAtoms_wf _ instr h2⟩
        obtain ⟨seg, hseg, hpseg⟩ := List.mem_flatten.1 hp
        exact hmem_seg seg (List.mem_of_mem_drop hseg) p hpseg
  have hpiece_m : ∀ p ∈ symSegPiece w d hd i reversed, p.Matches atoms rfl := by
    have hget : ∀ p ∈ (symAtomSegments w d hd).getD i [], p.Matches atoms rfl := by
      intro p hp
      by_cases hi : i < (symAtomSegments w d hd).length
      · exact hmem_seg _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi) p hp
      · exact (List.not_mem_nil (by rwa [List.getD_eq_default _ _ (Nat.not_lt.1 hi)] at hp)).elim
    intro p hp
    cases reversed
    · exact hget p (by simpa [symSegPiece] using hp)
    · exact hinv_m _ hget p (by simpa [symSegPiece] using hp)
  have hstep_m : ∀ (x : IdxAtom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit atoms.length × Fin N2),
      x.1.Matches atoms rfl → ∀ instr ∈ symStep x, instr.Matches atoms rfl := by
    rintro ⟨⟨a, idx⟩, k⟩ hx instr hi
    cases a with
    | query _ =>
      simp only [symStep, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · trivial
      · exact hx
    | gate _ _ => simp only [symStep, List.mem_singleton] at hi; subst hi; exact hx
    | rename _ _ _ => simp only [symStep, List.mem_singleton] at hi; subst hi; exact hx
  have href_m : ∀ (F : List (_ × Fin N2)) (p : Option _), ∀ instr ∈ symReflect F p, instr.Matches atoms rfl := by
    intro F p
    induction F generalizing p with
    | nil => intro instr hi; simp only [symReflect, List.mem_singleton] at hi; subst hi; trivial
    | cons x rest ih =>
      rcases x with ⟨⟨a, idx⟩, k⟩
      cases a with
      | query _ =>
        intro instr hi
        simp only [symReflect, symMarking, List.mem_append, List.mem_singleton] at hi
        rcases hi with (rfl | hr) | rfl
        · trivial
        · exact ih (some k) instr hr
        · trivial
      | gate _ _ => exact ih p
      | rename _ _ _ => exact ih p
  have hfin_m : ∀ (F : List (_ × Fin N2)) (p : Option _),
      (∀ x ∈ F, x.1.Matches atoms rfl) → ∀ instr ∈ symFinish F p, instr.Matches atoms rfl := by
    intro F p hF
    induction F generalizing p with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      rcases x with ⟨⟨a, idx⟩, k⟩
      have hx := hF ((a, idx), k) (.head _)
      have hrest := ih p (fun y hy => hF y (.tail _ hy))
      cases a with
      | query _ =>
        intro instr hi
        simp only [symFinish, symMarking, symReport, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hi
        rcases hi with (((rfl | hr) | rfl) | (rfl | rfl)) | hs
        · trivial
        · exact ih (some k) (fun y hy => hF y (.tail _ hy)) instr hr
        · trivial
        · trivial
        · trivial
        · exact hstep_m _ hx instr hs
      | gate _ _ =>
        intro instr hi
        simp only [symFinish, List.mem_append] at hi
        rcases hi with hr | hs
        · exact hrest instr hr
        · exact hstep_m _ hx.inv instr hs
      | rename _ _ _ =>
        intro instr hi
        simp only [symFinish, List.mem_append] at hi
        rcases hi with hr | hs
        · exact hrest instr hr
        · exact hstep_m _ hx.inv instr hs
  have hamp_m : ∀ (k : ℕ) (F : List (_ × Fin N2)),
      (∀ x ∈ F, x.1.Matches atoms rfl) → ∀ instr ∈ symAmplify k F, instr.Matches atoms rfl := by
    intro k
    induction k with
    | zero => intro F hF; exact hfin_m F none hF
    | succ k ih =>
      intro F hF instr hi
      have hFinv : ∀ x ∈ symFlaggedInv F, x.1.Matches atoms rfl := by
        intro x hx
        rw [symFlaggedInv, List.mem_reverse, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact (hF y hy).inv
      simp only [symAmplify, List.mem_append] at hi
      rcases hi with (hr | hp) | ha
      · exact href_m F none instr hr
      · obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hp
        exact hstep_m x (hFinv x hx) instr hs
      · exact ih _ hFinv instr ha
  have hlen_inv : (idxAtomInv (symSegPiece w d hd i reversed)).length ≤ N2 := by
    have := symSegPiece_length_le w d hd i reversed
    simpa [idxAtomInv] using this
  have hnd : (((idxAtomInv (symSegPiece w d hd i reversed)).zip
      ((List.finRange N2).take (idxAtomInv (symSegPiece w d hd i reversed)).length)).map Prod.snd).Nodup := by
    rw [List.map_snd_zip (by simp [hlen_inv])]
    exact (List.nodup_finRange _).sublist (List.take_sublist ..)
  intro instr hi
  unfold symSegmentProg at hi
  simp only [List.mem_append] at hi
  rcases hi with hw | ha
  · exact hbefore_mw instr hw
  · refine ⟨hamp_m j _ (fun x hx => ?_) instr ha, symAmplify_wf j _ hnd instr ha⟩
    exact hinv_m _ hpiece_m x.1 (List.of_mem_zip hx).1

/-! ### Exact Hilbert-space compilation of any `List SymInstr` -/

/-- Bundles the 4 reversible adders + 1 verdict-recording subroutine needed to execute any `SymInstr` list. -/
structure SegHardware {S : Type} [Wired S] (tables : List (Table (StateBit S)))
    (X_sp : Type) [Fintype X_sp]
    (H_fn : randomFunction.Oracles → S → L.Hash)
    (Y_pred : Bits L.code.HashInput → Prop)
    (G_pred : Bits L.code.HashInput → Prop) where
  SpareH : Type
  SpareT : Type
  SpareO : Type
  SpareG : Type
  embH : SpareH ↪ X_sp
  embT : SpareT ↪ X_sp
  embO : Fin 2 ⊕ SpareO ↪ X_sp
  embG : Fin 2 ⊕ SpareG ↪ X_sp
  δH : randomFunction.Oracles → Bits (Idx S) → Bits (L.code.HashInput ⊕ SpareH) → Bits (Fin 1088)
  addsH : Adds δH (2 ^ 45)
  specH : ∀ R s x, δH R (fun j => bit j s) (x ⧺ 0) = H_fn R s x
  δT : randomFunction.Oracles → Bits (Idx Unit) → Bits (L.code.HashInput ⊕ SpareT) → Bits Unit
  addsT : Adds δT (2 ^ 36)
  specT : ∀ R x, δT R (fun j => bit j ()) (x ⧺ 0) = fun _ => if Y_pred x then 1 else 0
  δO : randomFunction.Oracles → Bits (Idx Unit) → Bits ((Unit ⊕ L.code.HashInput) ⊕ SpareO) → Verdict
  addsO : Adds δO (2 ^ 36)
  specO : ∀ R x, δO R (fun j => bit j ()) (x ⧺ 0) = verdict (x (inl ()) = 1) (x (inl ()) = 1 ∧ G_pred (x ∘ inr))
  δG : randomFunction.Oracles → Bits (Idx Unit) → Bits (Unit ⊕ SpareG) → Verdict
  addsG : Adds δG (2 ^ 7)
  specG : ∀ R x, δG R (fun j => bit j ()) (x ⧺ 0) = verdict (x () = 1) False
  records : Callable tables (recording fun _ _ o => o) (2 ^ 10)

private theorem onWires_one_mulVec {Q' K' : Type} [Fintype Q'] [DecidableEq Q'] [Fintype K'] [DecidableEq K']
    (φ : Ket (Q' ⊕ K' → Bool)) :
    onWires (Embedding.inl : Q' ↪ Q' ⊕ K') (1 : Op (Q' → Bool)) *ᵥ φ = φ := by
  funext z
  rw [onWires_mulVec]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (z ∘ ⇑(Embedding.inl : Q' ↪ Q' ⊕ K'))
    (fun x _ hx => by rw [Matrix.one_apply, ite_eq_right hx.symm, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Matrix.one_apply, ite_eq_left rfl, one_mul, overwrite_self]

private theorem normSq_ketOfBool {Q' : Type} [Fintype (Bits Q')] [Fintype (Q' → Bool)]
    (φ : Ket (Q' → Bool)) : normSq (ketOfBool φ) = normSq φ :=
  normSq_comp_equiv φ bitsToBool

omit [L.Listed] in
private theorem idGate_hers_mulVec {K : Type} [Fintype K] [DecidableEq K]
    (O side : OneWayToHiding.Oracle (queryWidth (Queries L)) (answerWidth (Queries L)))
    (S : Set (OneWayToHiding.Bits (queryWidth (Queries L))))
    (φ : Ket (B.Qubit ⊕ Wire K → Bool)) :
    (OneWayToHiding.Instruction.hers (OneWayToHiding.Operation.gate (idGate B.Qubit))).op O side S *ᵥ φ = φ := by
  change ((OneWayToHiding.Operation.gate (idGate B.Qubit)).map Embedding.inl).op O side *ᵥ φ = φ
  rw [OneWayToHiding.Operation.op_map]
  have h1 : (OneWayToHiding.Operation.gate (idGate B.Qubit) :
      OneWayToHiding.Operation (queryWidth (Queries L)) (answerWidth (Queries L)) B.Qubit).op O side = 1 :=
    ext_ket fun z => (idGate_op_mulVec O side (ket z)).trans (one_mulVec _).symm
  rw [h1]
  exact onWires_one_mulVec φ

omit [L.Listed] in
/-- Compile one `SymInstr` into `EitherKEM` instructions with exact `mCost ≤ instr.costBound`
and exact `resume`/`Program.outputs` semantics. -/
theorem compileSymInstr {Given S X_sp K : Type} [Wired S] [Fintype X_sp]
    [Fintype K] [DecidableEq K] {N : ℕ}
    {tables : List (Table (StateBit S))}
    {H_fn : randomFunction.Oracles → S → L.Hash}
    {Y_pred G_pred : Bits L.code.HashInput → Prop}
    (hw : SegHardware (L := L) tables X_sp H_fn Y_pred G_pred)
    {atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit)}
    (hlen : atoms.length = N)
    (instr : SymInstr (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit K N)
    (hmatch : instr.Matches atoms hlen) (hwf : instr.WellFormed) :
    ∃ l : List (ShannonKEM.KEM.Instruction randomFunction
        (HostWire Given (SegGuestWire L J B.Wire N) S) ((B.Qubit ⊕ Wire K) ⊕ X_sp)),
      mCost l ≤ instr.costBound ∧
      ∀ (rest : List (ShannonKEM.KEM.Instruction randomFunction
          (HostWire Given (SegGuestWire L J B.Wire N) S) ((B.Qubit ⊕ Wire K) ⊕ X_sp)))
        (P_tail : OneWayToHiding.Program (queryWidth (Queries L)) (answerWidth (Queries L)) (B.Qubit ⊕ Wire K))
        (R : randomFunction.Oracles) (s : S) (ownSt : State (InputPosition L J ⊕ B.Wire)),
        (∀ σ st (φ : Ket (B.Qubit ⊕ Wire K → Bool)),
          SegValid atoms hlen tables s σ ownSt st →
          mean R (fun st' => weight ((guestState st').wires ∘ statusWire)) rest st (padded X_sp (ketOfBool φ)) =
            resume (fun ψ => OneWayToHiding.Program.outputs (encodeOracle (Queries L) (H_fn R s))
              (zeroSideOracle L) (encodeSet (Queries L) Y_pred) (encodeSet (Queries L) G_pred)
              P_tail (ketToBool ψ)) σ (ketOfBool φ)) →
        ∀ σ st (φ : Ket (B.Qubit ⊕ Wire K → Bool)),
          SegValid atoms hlen tables s σ ownSt st →
          mean R (fun st' => weight ((guestState st').wires ∘ statusWire)) (l ++ rest) st
              (padded X_sp (ketOfBool φ)) =
            resume (fun ψ => OneWayToHiding.Program.outputs (encodeOracle (Queries L) (H_fn R s))
              (zeroSideOracle L) (encodeSet (Queries L) Y_pred) (encodeSet (Queries L) G_pred)
              (instr.compile ownSt.wires :: P_tail) (ketToBool ψ)) σ (ketOfBool φ) := by
  let result : State (HostWire Given (SegGuestWire L J B.Wire N) S) → ℝ :=
    fun st' => weight ((guestState st').wires ∘ statusWire)
  cases instr with
  | atom a idx =>
    cases a with
    | gate controls g =>
      obtain ⟨g₀, hget⟩ := hmatch
      refine ⟨[.gates [([guestWire (segCtrlWire idx)], liftGateLeft g)] (by simp)],
        by simp [mCost, SymInstr.costBound, ShannonKEM.KEM.Instruction.classicalCost,
          ShannonKEM.KEM.Instruction.gateCount], ?_⟩
      intro rest P_tail R s ownSt hrest σ st φ hv
      simp only [List.singleton_append, mean_gates, applyGates, List.foldl_cons, List.foldl_nil,
        List.mem_singleton, forall_eq]
      have hctrl : st.wires (guestWire (segCtrlWire idx)) =
          if ∀ c ∈ controls, ownSt.wires c = 1 then 1 else 0 := hv.controls idx controls g₀ hget
      have hcond : (st.wires (guestWire (segCtrlWire idx)) = 1) ↔ (∀ c ∈ controls, ownSt.wires c = 1) := by
        rw [hctrl]
        by_cases hc : ∀ c ∈ controls, ownSt.wires c = 1
        · rw [ite_eq_left hc]; exact ⟨fun _ => hc, fun _ => rfl⟩
        · rw [ite_eq_right hc]; exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hc⟩
      by_cases hc : ∀ c ∈ controls, ownSt.wires c = 1
      · rw [ite_eq_left (hcond.2 hc), liftGateLeft_apply_padded (a := queryWidth (Queries L))
          (b := answerWidth (Queries L)) (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L),
          hrest σ st _ hv]
        simp only [resume, SymInstr.compile, Atom.compile, ite_eq_left hc,
          OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
        by_cases hσ : σ = 0
        · simp only [hσ, ite_true, OneWayToHiding.Instruction.op]
        · simp only [hσ, ite_false]
          have hnorm : normSq (ketOfBool ((OneWayToHiding.Instruction.hers
              (OneWayToHiding.Operation.gate (compileGate g))).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) ∅ *ᵥ φ)) =
              normSq (ketOfBool φ) := by
            rw [normSq_ketOfBool, normSq_ketOfBool]
            exact IsIsometry.normSq_mulVec
              (((OneWayToHiding.Operation.gate (a := queryWidth (Queries L)) (b := answerWidth (Queries L))
                (compileGate g)).map Embedding.inl).isUnitary_op
                (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)) φ
          rw [hnorm]
      · rw [ite_eq_right (mt hcond.1 hc), hrest σ st φ hv]
        simp only [resume, SymInstr.compile, Atom.compile, ite_eq_right hc,
          OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
        by_cases hσ : σ = 0
        · simp only [hσ, ite_true]
          have hid := idGate_hers_mulVec (B := B) (encodeOracle (Queries L) (H_fn R s))
            (zeroSideOracle L) (encodeSet (Queries L) Y_pred) φ
          change _ = OneWayToHiding.Program.outputs _ _ _ _ P_tail
            ((OneWayToHiding.Instruction.hers (OneWayToHiding.Operation.gate (idGate B.Qubit))).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
              (encodeSet (Queries L) Y_pred) *ᵥ φ)
          rw [hid]
        · simp [hσ]
    | rename c x y =>
      refine ⟨[.rename (guestWire (segOwnWire c)) (inl (inl x)) (inl (inl y))],
        by simp [mCost, SymInstr.costBound, ShannonKEM.KEM.Instruction.classicalCost,
          ShannonKEM.KEM.Instruction.gateCount], ?_⟩
      intro rest P_tail R s ownSt hrest σ st φ hv
      simp only [List.singleton_append, mean_rename]
      have hcw : st.wires (guestWire (segOwnWire c)) = ownSt.wires c :=
        congrArg (fun u : State _ => u.wires c) hv.own_eq
      rw [hcw]
      by_cases hc : ownSt.wires c = 1
      · have hswap : applyRename (ownSt.wires c) (inl (inl x)) (inl (inl y)) (padded X_sp (ketOfBool φ)) =
            padded X_sp (ketOfBool ((OneWayToHiding.Instruction.hers
              (OneWayToHiding.Operation.gate (swapGate x y))).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
              (encodeSet (Queries L) Y_pred) *ᵥ φ)) := by
          unfold applyRename
          rw [ite_eq_left hc]
          have hop : (OneWayToHiding.Instruction.hers
              (OneWayToHiding.Operation.gate (swapGate x y))).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
              (encodeSet (Queries L) Y_pred) *ᵥ φ =
              fun z => φ (z ∘ Equiv.swap (inl x) (inl y)) := by
            change ((OneWayToHiding.Operation.gate (swapGate x y)).map Embedding.inl).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) *ᵥ φ = _
            rw [OneWayToHiding.Operation.op_map]
            have hsw : (OneWayToHiding.Operation.gate (swapGate x y) :
                OneWayToHiding.Operation (queryWidth (Queries L)) (answerWidth (Queries L)) B.Qubit).op
                (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) =
                basisMap (fun z : B.Qubit → Bool => z ∘ Equiv.swap x y) :=
              ext_ket fun z => by
                rw [swapGate_op_mulVec, basisMap_mulVec_of_involutive (fun u => by funext q; simp)]
                rfl
            have hinv_ov : Involutive (fun z : B.Qubit ⊕ Wire K → Bool =>
                overwrite (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)
                  ((z ∘ ⇑(Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)) ∘ Equiv.swap x y) z) := by
              intro z; dsimp only; funext q
              cases q with
              | inl q₀ =>
                change overwrite (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K) _ _ (Embedding.inl q₀) = z (inl q₀)
                rw [overwrite_apply (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)]
                change overwrite (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)
                  ((z ∘ ⇑(Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)) ∘ Equiv.swap x y) z (Embedding.inl (Equiv.swap x y q₀)) = z (inl q₀)
                rw [overwrite_apply (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)]
                simp
              | inr k =>
                have hnot : (inr k : B.Qubit ⊕ Wire K) ∉ Set.range (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K) := by
                  rintro ⟨q₀, h⟩; exact inl_ne_inr h
                rw [overwrite_of_notMem _ _ _ hnot, overwrite_of_notMem _ _ _ hnot]
            rw [hsw, onWires_basisMap, basisMap_mulVec_of_involutive hinv_ov]
            funext z
            exact congrArg φ (funext fun q => by
              dsimp only
              cases q with
              | inl q₀ =>
                change overwrite (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)
                    ((z ∘ ⇑(Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)) ∘ Equiv.swap x y) z (Embedding.inl q₀) =
                    (z ∘ Equiv.swap (inl x) (inl y)) (inl q₀)
                rw [overwrite_apply (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K)]
                by_cases hqx : q₀ = x
                · subst hqx; simp
                · by_cases hqy : q₀ = y
                  · subst hqy; simp
                  · simp [Equiv.swap_apply_of_ne_of_ne hqx hqy,
                      Equiv.swap_apply_of_ne_of_ne (show inl q₀ ≠ inl x from fun h => hqx (inl.inj h))
                        (show inl q₀ ≠ inl y from fun h => hqy (inl.inj h))]
              | inr k =>
                have hnot : (inr k : B.Qubit ⊕ Wire K) ∉ Set.range (Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K) := by
                  rintro ⟨q₀, h⟩; exact inl_ne_inr h
                rw [overwrite_of_notMem _ _ _ hnot]
                simp [Equiv.swap_apply_of_ne_of_ne inr_ne_inl inr_ne_inl])
          rw [hop]
          funext z
          have hclean_sw : (z ∘ Equiv.swap (inl (inl x)) (inl (inl y))) ∘ inr = z ∘ inr := by
            funext ξ; simp [Equiv.swap_apply_of_ne_of_ne inr_ne_inl inr_ne_inl]
          by_cases clean : z ∘ inr = 0
          · rw [padded_clean _ (hclean_sw.trans clean), padded_clean _ clean]
            simp only [ketOfBool]
            congr 1; funext q
            cases q with
            | inl q₀ =>
              by_cases hqx : q₀ = x
              · subst hqx; simp
              · by_cases hqy : q₀ = y
                · subst hqy; simp
                · simp [Equiv.swap_apply_of_ne_of_ne (show inl q₀ ≠ inl x from fun h => hqx (inl.inj h))
                      (show inl q₀ ≠ inl y from fun h => hqy (inl.inj h)),
                    Equiv.swap_apply_of_ne_of_ne (show inl (inl q₀) ≠ inl (inl x) from fun h => hqx (inl.inj (inl.inj h)))
                      (show inl (inl q₀) ≠ inl (inl y) from fun h => hqy (inl.inj (inl.inj h)))]
            | inr k =>
              simp [Equiv.swap_apply_of_ne_of_ne inr_ne_inl inr_ne_inl,
                Equiv.swap_apply_of_ne_of_ne (show inl (inr k) ≠ inl (inl x) from fun h => inr_ne_inl (inl.inj h))
                  (show inl (inr k) ≠ inl (inl y) from fun h => inr_ne_inl (inl.inj h))]
          · rw [padded_dirty _ (by rwa [hclean_sw]), padded_dirty _ clean]
        rw [hswap, hrest σ st _ hv]
        simp only [resume, SymInstr.compile, Atom.compile, ite_eq_left hc,
          OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
        by_cases hσ : σ = 0
        · simp only [hσ, ite_true, OneWayToHiding.Instruction.op]
        · simp only [hσ, ite_false]
          have hnorm : normSq (ketOfBool ((OneWayToHiding.Instruction.hers
              (OneWayToHiding.Operation.gate (swapGate x y))).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
              (encodeSet (Queries L) Y_pred) *ᵥ φ)) = normSq (ketOfBool φ) := by
            rw [normSq_ketOfBool, normSq_ketOfBool]
            exact IsIsometry.normSq_mulVec
              (((OneWayToHiding.Operation.gate (a := queryWidth (Queries L)) (b := answerWidth (Queries L))
                (swapGate x y)).map Embedding.inl).isUnitary_op
                (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)) φ
          rw [hnorm]
      · unfold applyRename
        rw [ite_eq_right hc, hrest σ st φ hv]
        simp only [resume, SymInstr.compile, Atom.compile, ite_eq_right hc,
          OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
        by_cases hσ : σ = 0
        · simp only [hσ, ite_true]
          have hid := idGate_hers_mulVec (B := B) (encodeOracle (Queries L) (H_fn R s))
            (zeroSideOracle L) (encodeSet (Queries L) Y_pred) φ
          change _ = OneWayToHiding.Program.outputs _ _ _ _ P_tail
            ((OneWayToHiding.Instruction.hers (OneWayToHiding.Operation.gate (idGate B.Qubit))).op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
              (encodeSet (Queries L) Y_pred) *ᵥ φ)
          rw [hid]
        · simp [hσ]
    | query w_q =>
      let qIn : L.code.HashInput ↪ B.Qubit ⊕ Wire K :=
        (queryIndexEquiv (Queries L)).toEmbedding.trans (Embedding.inl.trans (w_q.trans .inl))
      let qOut : Fin 1088 ↪ B.Qubit ⊕ Wire K :=
        (answerIndexEquiv (Queries L)).toEmbedding.trans (Embedding.inr.trans (w_q.trans .inl))
      let aEmb : L.code.HashInput ⊕ hw.SpareH ↪ (B.Qubit ⊕ Wire K) ⊕ X_sp :=
        qIn.sumMap hw.embH
      let bEmb : Fin 1088 ↪ (B.Qubit ⊕ Wire K) ⊕ X_sp := qOut.trans .inl
      have hapart : ∀ i j, aEmb i ≠ bEmb j := by
        rintro (p | sp) k h
        · exact inl_ne_inr (w_q.injective (inl.inj (inl.inj h)))
        · exact inr_ne_inl h
      obtain ⟨l, hwork, hperm⟩ := hw.addsH (stateWire (Given := Given) (V := SegGuestWire L J B.Wire N) ∘ inl)
        aEmb bEmb hapart
      refine ⟨l, (mCost_le_of_work hwork).trans (by simp [SymInstr.costBound]), ?_⟩
      intro rest P_tail R s ownSt hrest σ st φ hv
      rw [hperm R result rest st (padded X_sp (ketOfBool φ))]
      have hcontrols : st.wires ∘ stateWire ∘ inl = fun j => bit j s := funext fun j => hv.ready.wires (inl j)
      have hact : (padded X_sp (ketOfBool φ) ∘ fun z =>
          addAt bEmb (hw.δH R (st.wires ∘ stateWire ∘ inl) (z ∘ aEmb)) z) =
          padded X_sp (ketOfBool ((OneWayToHiding.Instruction.hers
            (OneWayToHiding.Operation.query w_q)).op
            (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
            (encodeSet (Queries L) Y_pred) *ᵥ φ)) := by
        have hop : (OneWayToHiding.Instruction.hers (OneWayToHiding.Operation.query w_q)).op
            (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
            (encodeSet (Queries L) Y_pred) *ᵥ φ =
            fun z => φ (OneWayToHiding.answer (w_q.trans .inl) (encodeOracle (Queries L) (H_fn R s)) z) := by
          change (OneWayToHiding.Operation.query (w_q.trans .inl)).op
            (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) *ᵥ φ = _
          rw [OneWayToHiding.Operation.op_query,
            basisMap_mulVec_of_involutive (OneWayToHiding.answer_involutive _ _)]
          rfl
        rw [hop]
        funext z
        have hclean_add : addAt bEmb (hw.δH R (st.wires ∘ stateWire ∘ inl) (z ∘ aEmb)) z ∘ inr = z ∘ inr :=
          addAt_comp (fun _ _ => inr_ne_inl) _ z
        by_cases clean : z ∘ inr = 0
        · rw [Function.comp_apply, padded_clean _ (hclean_add.trans clean), padded_clean _ clean]
          simp only [ketOfBool]
          congr 1
          have hread : z ∘ aEmb = (z ∘ inl ∘ qIn) ⧺ 0 := funext fun
            | inl p => rfl
            | inr sp => congrFun clean (hw.embH sp)
          rw [hcontrols, hread, hw.specH R s (z ∘ inl ∘ qIn)]
          have hinp : (encodeQuery (Queries L)).symm (OneWayToHiding.input (w_q.trans .inl) (bitsToBool (z ∘ inl))) =
              z ∘ inl ∘ qIn := by
            funext p
            rw [encodeQuery_symm_apply]
            simp only [OneWayToHiding.input, qIn, Embedding.trans_apply, Equiv.coe_toEmbedding,
              Function.comp_apply, bitsToBool_apply, Equiv.symm_apply_apply]
            rfl
          funext q
          by_cases hq : ∃ k : Fin 1088, qOut k = q
          · obtain ⟨k, rfl⟩ := hq
            have hq_eq : qOut k = (w_q.trans .inl) (.inr (answerIndexEquiv (Queries L) k)) := rfl
            have hb_eq : inl ((w_q.trans .inl) (.inr (answerIndexEquiv (Queries L) k))) = bEmb k := rfl
            rw [hq_eq, OneWayToHiding.answer_output]
            simp only [bitsToBool_apply, Function.comp_apply, hb_eq,
              addAt_self bEmb.injective _ z k, bitToBool_add, encodeOracle, hinp]
            rw [encodeAnswer_apply, Equiv.symm_apply_apply]
          · have hne_ans : ∀ k, (w_q.trans .inl) (.inr k) ≠ q := fun k heq =>
              hq ⟨(answerIndexEquiv (Queries L)).symm k, by simpa [qOut] using heq⟩
            have hne_b : ∀ k, inl q ≠ bEmb k := fun k heq => hq ⟨k, (inl.inj heq).symm⟩
            rw [OneWayToHiding.answer_of_ne _ _ _ hne_ans]
            simp only [bitsToBool_apply, Function.comp_apply, addAt_other _ z hne_b]
        · rw [Function.comp_apply, padded_dirty _ (by rwa [hclean_add]), padded_dirty _ clean]
      rw [hact, hrest σ st _ hv]
      simp only [resume, SymInstr.compile, Atom.compile, OneWayToHiding.Program.outputs,
        ketToBool_ketOfBool]
      by_cases hσ : σ = 0
      · simp [hσ]; rfl
      · simp only [hσ, ite_false]
        have hnorm : normSq (ketOfBool ((OneWayToHiding.Instruction.hers
            (OneWayToHiding.Operation.query w_q)).op
            (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
            (encodeSet (Queries L) Y_pred) *ᵥ φ)) = normSq (ketOfBool φ) := by
          rw [normSq_ketOfBool, normSq_ketOfBool]
          exact IsIsometry.normSq_mulVec
            ((OneWayToHiding.Operation.query (w_q.trans .inl)).isUnitary_op
              (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)) φ
        rw [hnorm]
  | turn q =>
    refine ⟨[.gates [([], zGate (inl q))] (by simp)],
      by simp [mCost, SymInstr.costBound, ShannonKEM.KEM.Instruction.classicalCost,
        ShannonKEM.KEM.Instruction.gateCount], ?_⟩
    intro rest P_tail R s ownSt hrest σ st φ hv
    simp only [List.singleton_append, mean_gates, applyGates, List.foldl_cons, List.foldl_nil,
      List.not_mem_nil, false_implies, forall_const, ite_true]
    rw [zGate_apply_padded, hrest σ st _ hv]
    have hsf_eq : (OneWayToHiding.Instruction.hers (OneWayToHiding.Operation.gate
        (gateOf (signFlip q)) : OneWayToHiding.Operation (queryWidth (Queries L)) (answerWidth (Queries L)) B.Qubit)).op
        (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
        (encodeSet (Queries L) Y_pred) *ᵥ φ = signFlip (inl q) *ᵥ φ := by
      change ((OneWayToHiding.Operation.gate (gateOf (signFlip q))).map Embedding.inl).op
        (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) *ᵥ φ = _
      rw [OneWayToHiding.Operation.op_map]
      have hgate : (OneWayToHiding.Operation.gate (gateOf (signFlip q)) :
          OneWayToHiding.Operation (queryWidth (Queries L)) (answerWidth (Queries L)) B.Qubit).op
          (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) = signFlip q :=
        (isGate_signFlip q).op_gateOf
      rw [hgate]
      funext z
      rw [onWires_mulVec]
      conv_rhs => rw [signFlip, mulVec_diagonal]
      simp only [signFlip, mulVec, dotProduct, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (z ∘ ⇑(Embedding.inl : B.Qubit ↪ B.Qubit ⊕ Wire K))
        (fun x _ hx => by rw [ite_eq_right hx.symm, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [ite_eq_left rfl, overwrite_self]
      rfl
    simp only [resume, SymInstr.compile, OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
    by_cases hσ : σ = 0
    · simp only [hσ, ite_true]
      change _ = OneWayToHiding.Program.outputs _ _ _ _ P_tail
        ((OneWayToHiding.Instruction.hers (OneWayToHiding.Operation.gate (gateOf (signFlip q)))).op
          (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
          (encodeSet (Queries L) Y_pred) *ᵥ φ)
      rw [hsf_eq]
    · simp only [hσ, ite_false]
      have hnorm : normSq (ketOfBool (signFlip (inl q) *ᵥ φ)) = normSq (ketOfBool φ) := by
        rw [normSq_ketOfBool, normSq_ketOfBool]
        exact IsIsometry.normSq_mulVec (isUnitary_signFlip (inl q)) φ
      rw [hnorm]
  | flipSeen p =>
    refine ⟨[.gates [([], zGate (inr (.seen p)))] (by simp)],
      by simp [mCost, SymInstr.costBound, ShannonKEM.KEM.Instruction.classicalCost,
        ShannonKEM.KEM.Instruction.gateCount], ?_⟩
    intro rest P_tail R s ownSt hrest σ st φ hv
    simp only [List.singleton_append, mean_gates, applyGates, List.foldl_cons, List.foldl_nil,
      List.not_mem_nil, false_implies, forall_const, ite_true]
    rw [zGate_apply_padded, hrest σ st _ hv]
    have hsf_eq : (OneWayToHiding.Instruction.gate (a := queryWidth (Queries L)) (b := answerWidth (Queries L))
        (signFlip (inr (.seen p)))).op (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
        (encodeSet (Queries L) Y_pred) *ᵥ φ = signFlip (inr (.seen p)) *ᵥ φ := by
      rw [(isGate_signFlip _).op_gate]
    simp only [resume, SymInstr.compile, OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
    by_cases hσ : σ = 0
    · simp only [hσ, ite_true]
      change _ = OneWayToHiding.Program.outputs _ _ _ _ P_tail
        ((OneWayToHiding.Instruction.gate (a := queryWidth (Queries L)) (b := answerWidth (Queries L))
          (signFlip (inr (.seen p)))).op (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
          (encodeSet (Queries L) Y_pred) *ᵥ φ)
      rw [hsf_eq]
    · simp only [hσ, ite_false]
      have hnorm : normSq (ketOfBool (signFlip (inr (.seen p)) *ᵥ φ)) = normSq (ketOfBool φ) := by
        rw [normSq_ketOfBool, normSq_ketOfBool]
        exact IsIsometry.normSq_mulVec (isUnitary_signFlip _) φ
      rw [hnorm]
  | logic t p k g =>
    refine ⟨[.gates [([], logicGate t p k g hwf)] (by simp)],
      by simp [mCost, SymInstr.costBound, ShannonKEM.KEM.Instruction.classicalCost,
        ShannonKEM.KEM.Instruction.gateCount], ?_⟩
    intro rest P_tail R s ownSt hrest σ st φ hv
    simp only [List.singleton_append, mean_gates, applyGates, List.foldl_cons, List.foldl_nil,
      List.not_mem_nil, false_implies, forall_const, ite_true]
    rw [logicGate_apply_padded (Q := B.Qubit) (X := X_sp) (a := queryWidth (Queries L))
      (b := answerWidth (Queries L)) (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L)
      (encodeSet (Queries L) Y_pred) t p k g hwf φ,
      hrest σ st _ hv]
    have hgate_op : (OneWayToHiding.Instruction.gate (a := queryWidth (Queries L))
        (b := answerWidth (Queries L))
        (basisMap (flipIf (inr t : B.Qubit ⊕ Wire K) fun z => g (z (inr (.seen p))) (z (inr (.flag k)))))).op
        (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) (encodeSet (Queries L) Y_pred) =
        basisMap (flipIf (inr t : B.Qubit ⊕ Wire K) fun z => g (z (inr (.seen p))) (z (inr (.flag k)))) :=
      (isGate_flipIf ([inr (.seen p), inr (.flag k)] : List (B.Qubit ⊕ Wire K)) (by simp)
        (by simp [hwf.1, hwf.2]) (by simp +contextual)).op_gate ..
    simp only [resume, SymInstr.compile, OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
    by_cases hσ : σ = 0
    · simp only [hσ, ite_true]; rfl
    · simp only [hσ, ite_false]
      have hinv : Involutive (flipIf (inr t : B.Qubit ⊕ Wire K) fun z : B.Qubit ⊕ Wire K → Bool =>
          g (z (inr (.seen p))) (z (inr (.flag k)))) := fun z => by
        dsimp only [flipIf]
        have h1 : update z (inr t) (xor (z (inr t)) (g (z (inr (.seen p))) (z (inr (.flag k))))) (inr (.seen p)) =
            z (inr (.seen p)) := update_of_ne (fun h => hwf.1 (inr.inj h).symm) ..
        have h2 : update z (inr t) (xor (z (inr t)) (g (z (inr (.seen p))) (z (inr (.flag k))))) (inr (.flag k)) =
            z (inr (.flag k)) := update_of_ne (fun h => hwf.2 (inr.inj h).symm) ..
        rw [h1, h2]
        funext q; by_cases hq : q = inr t
        · subst hq; simp
        · simp [update_of_ne hq]
      have hnorm : normSq (ketOfBool ((OneWayToHiding.Instruction.gate (a := queryWidth (Queries L))
          (b := answerWidth (Queries L))
          (basisMap (flipIf (inr t : B.Qubit ⊕ Wire K) fun z => g (z (inr (.seen p))) (z (inr (.flag k)))))).op
          (encodeOracle (Queries L) (H_fn R s)) (zeroSideOracle L) (encodeSet (Queries L) Y_pred) *ᵥ φ)) =
          normSq (ketOfBool φ) := by
        rw [normSq_ketOfBool, normSq_ketOfBool, hgate_op]
        exact IsIsometry.normSq_mulVec (isIsometry_basisMap hinv.injective) φ
      rw [hnorm]
  | test w_q t =>
    let qIn : L.code.HashInput ↪ B.Qubit ⊕ Wire K :=
      (queryIndexEquiv (Queries L)).toEmbedding.trans (Embedding.inl.trans (w_q.trans .inl))
    let aEmb : L.code.HashInput ⊕ hw.SpareT ↪ (B.Qubit ⊕ Wire K) ⊕ X_sp :=
      qIn.sumMap hw.embT
    let bEmb : Unit ↪ (B.Qubit ⊕ Wire K) ⊕ X_sp :=
      ⟨fun _ => inl (inr t), fun _ _ _ => Subsingleton.elim _ _⟩
    have hapart : ∀ i j, aEmb i ≠ bEmb j := by
      rintro (p | sp) _ h
      · exact inl_ne_inr (inl.inj h)
      · exact inr_ne_inl h
    obtain ⟨l, hwork, hperm⟩ := hw.addsT (fun j : Idx Unit => j.elim) aEmb bEmb hapart
    refine ⟨l, (mCost_le_of_work hwork).trans (by simp [SymInstr.costBound]), ?_⟩
    intro rest P_tail R s ownSt hrest σ st φ hv
    rw [hperm R result rest st (padded X_sp (ketOfBool φ))]
    have hact : (padded X_sp (ketOfBool φ) ∘ fun z =>
        addAt bEmb (hw.δT R (st.wires ∘ fun j : Idx Unit => j.elim) (z ∘ aEmb)) z) =
        padded X_sp (ketOfBool (onWires (testWires w_q t)
          (xorOracle fun x _ => decide (x ∈ encodeSet (Queries L) Y_pred)) *ᵥ φ)) := by
      rw [onWires_xorOracle_eq, basisMap_mulVec_of_involutive (OneWayToHiding.answer_involutive _ _)]
      funext z
      have hclean_add : addAt bEmb (hw.δT R (st.wires ∘ fun j : Idx Unit => j.elim) (z ∘ aEmb)) z ∘ inr = z ∘ inr :=
        addAt_comp (fun _ _ => inr_ne_inl) _ z
      by_cases clean : z ∘ inr = 0
      · rw [Function.comp_apply, padded_clean _ (hclean_add.trans clean), padded_clean _ clean]
        simp only [ketOfBool]
        congr 1
        have hread : z ∘ aEmb = (z ∘ inl ∘ qIn) ⧺ 0 := funext fun
          | inl p => rfl
          | inr sp => congrFun clean (hw.embT sp)
        have hunit : (st.wires ∘ fun j : Idx Unit => j.elim) = (fun j : Idx Unit => bit j ()) :=
          funext fun j => j.elim
        rw [hunit, hread, hw.specT R (z ∘ inl ∘ qIn)]
        have hinp : (encodeQuery (Queries L)).symm (OneWayToHiding.input (testWires w_q t) (bitsToBool (z ∘ inl))) =
            z ∘ inl ∘ qIn := by
          funext p
          rw [encodeQuery_symm_apply]
          simp only [OneWayToHiding.input, testWires, qIn, Embedding.trans_apply, Equiv.coe_toEmbedding,
            Function.comp_apply, bitsToBool_apply, Equiv.symm_apply_apply]
          rfl
        funext q
        by_cases hq : q = inr t
        · subst hq
          have ht_eq : inr t = testWires w_q t (.inr ()) := rfl
          have hb_eq : inl (testWires w_q t (.inr ())) = bEmb () := rfl
          rw [ht_eq, OneWayToHiding.answer_output]
          simp only [bitsToBool_apply, Function.comp_apply, hb_eq,
            addAt_self bEmb.injective _ z (), bitToBool_add, mem_encodeSet_iff, hinp]
          by_cases hy : Y_pred (z ∘ inl ∘ qIn) <;> simp [hy]
        · have hne_t : ∀ u : Unit, testWires w_q t (.inr u) ≠ q := fun _ heq => hq heq.symm
          have hne_b : ∀ u : Unit, inl q ≠ bEmb u := fun _ heq => hq (inl.inj heq)
          rw [OneWayToHiding.answer_of_ne _ _ _ hne_t]
          simp only [bitsToBool_apply, Function.comp_apply, addAt_other _ z hne_b]
      · rw [Function.comp_apply, padded_dirty _ (by rwa [hclean_add]), padded_dirty _ clean]
    rw [hact, hrest σ st _ hv]
    simp only [resume, SymInstr.compile, OneWayToHiding.Program.outputs, ketToBool_ketOfBool]
    by_cases hσ : σ = 0
    · simp [hσ]
    · simp only [hσ, ite_false]
      have hnorm : normSq (ketOfBool (onWires (testWires w_q t)
          (xorOracle fun x _ => decide (x ∈ encodeSet (Queries L) Y_pred)) *ᵥ φ)) =
          normSq (ketOfBool φ) := by
        rw [normSq_ketOfBool, normSq_ketOfBool, onWires_xorOracle_eq]
        exact IsIsometry.normSq_mulVec (isIsometry_basisMap (OneWayToHiding.answer_involutive _ _).injective) φ
      rw [hnorm]
  | giveUpIf t =>
    let qIn : Unit ↪ B.Qubit ⊕ Wire K := ⟨fun _ => inr t, fun _ _ _ => Subsingleton.elim _ _⟩
    obtain ⟨l₁, hwork₁, hmeas⟩ := hw.addsG.exists_measurement
      (c := fun j : Idx Unit => (j.elim : HostWire Given (SegGuestWire L J B.Wire N) S))
      hw.embG (guestWire ∘ outcomeWire) (fun i _ => i.elim) qIn
    obtain ⟨l₂, htake₂, hrec⟩ := exists_record Given (B.Qubit ⊕ Wire K) X_sp hw.records
      (outcomeWire (In := InputPosition L J) (U := B.Wire ⊕ Fin N))
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [mCost_append]
      have h1 := mCost_le_of_work hwork₁
      have h2 := mCost_le_of_takes htake₂
      simp only [SymInstr.costBound]
      omega
    · intro rest P_tail R s ownSt hrest σ st φ hv
      rw [List.append_assoc, hmeas R result (l₂ ++ rest) st (ketOfBool φ)]
      have hunit : (st.wires ∘ fun j : Idx Unit => (j.elim : HostWire Given (SegGuestWire L J B.Wire N) S)) =
          (fun j : Idx Unit => bit j ()) := funext fun j => j.elim
      have hpart_eq : ∀ o : Verdict,
          part (fun z => hw.δG R (st.wires ∘ fun j : Idx Unit => j.elim) (z ∘ qIn ⧺ 0)) o (ketOfBool φ) =
          part (fun z : Bits (B.Qubit ⊕ Wire K) => verdict (z (inr t) = 1) False) o (ketOfBool φ) := by
        intro o; funext z; simp only [part, hunit, hw.specG]; rfl
      have hsum : (∑ o : Verdict, mean R result (l₂ ++ rest) (st.write (guestWire ∘ outcomeWire) o)
          (padded X_sp (part (fun z => hw.δG R (st.wires ∘ fun j : Idx Unit => j.elim) (z ∘ qIn ⧺ 0)) o (ketOfBool φ)))) =
          ∑ o : Verdict, resume (fun ψ => OneWayToHiding.Program.outputs (encodeOracle (Queries L) (H_fn R s))
            (zeroSideOracle L) (encodeSet (Queries L) Y_pred) (encodeSet (Queries L) G_pred)
            P_tail (ketToBool ψ)) (first σ o)
            (part (fun z : Bits (B.Qubit ⊕ Wire K) => verdict (z (inr t) = 1) False) o (ketOfBool φ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [hpart_eq o]
        have hkept_st : (guestState (st.write (guestWire ∘ outcomeWire) o)).wires ∘ statusWire = σ := by
          rw [guestState_write, ← hv.status]
          exact funext fun j => extend_outside (v := outcomeWire) _ _ fun _ same => inr_ne_inl (inr.inj (inr.inj same))
        have hstat : (setting (Q := B.Qubit ⊕ Wire K) (X := X_sp) tables R s).Status σ
            (st.write (guestWire ∘ outcomeWire) o) :=
          ⟨hv.ready.write outcomeWire o, hkept_st⟩
        obtain ⟨st', ⟨hstat', hown'⟩, hrun⟩ := hrec R s σ (st.write (guestWire ∘ outcomeWire) o) hstat
        have hrec_o : first σ ((guestState (st.write (guestWire ∘ outcomeWire) o)).wires ∘ outcomeWire) = first σ o := by
          have holds : ((guestState st).write outcomeWire o).wires ∘ outcomeWire = o :=
            extend_comp outcomeWire.injective _ _
          rw [guestState_write, holds]
        rw [hrec_o] at hstat'
        have hv' : SegValid atoms hlen tables s (first σ o) ownSt st' := by
          refine ⟨hstat'.1, hstat'.2, ?_, ?_⟩
          · have hown_eq' : own (guestState st') = own (guestState st) :=
              hown'.trans (by rw [guestState_write]; exact own_write _ inr o)
            have hseg_eq : ∀ g : State (SegGuestWire L J B.Wire N),
                segOwn g = ⟨(own g).wires ∘ Embedding.sumMap (.refl _) .inl, (own g).memory⟩ := fun _ => rfl
            rw [hseg_eq, hown_eq', ← hseg_eq, hv.own_eq]
          · intro idx controls g hget
            have hown_eq' : own (guestState st') = own (guestState st) :=
              hown'.trans (by rw [guestState_write]; exact own_write _ inr o)
            have hctrl_eq : (guestState st').wires (segCtrlWire idx) = (guestState st).wires (segCtrlWire idx) :=
              congrFun (congrArg State.wires hown_eq') (inr (inr idx))
            rw [hctrl_eq]
            exact hv.controls idx controls g hget
        let φ' : Ket (Bits (B.Qubit ⊕ Wire K)) :=
          part (fun z : Bits (B.Qubit ⊕ Wire K) => verdict (z (inr t) = 1) False) o (ketOfBool φ)
        change mean R result (l₂ ++ rest) (st.write (guestWire ∘ outcomeWire) o) (padded X_sp φ') = _
        rw [hrun result rest _, ← ketOfBool_ketToBool φ', hrest (first σ o) st' (ketToBool φ') hv', ketOfBool_ketToBool]
      rw [hsum, sum_resume]
      congr 1
      funext ψ
      simp only [checked, SymInstr.compile, OneWayToHiding.Program.outputs]
      have hw0 : (∑ z : Bits (B.Qubit ⊕ Wire K), ‖ψ z‖ ^ 2 * weight (verdict (z (inr t) = 1) False)) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z (inr t) = 1 <;> simp [verdict, weight, hz]
      rw [hw0, zero_add]
      congr 1
      funext z
      simp only [ketToBool, part, proj_mulVec]
      have hcond : (verdict (bitsToBool.symm z (inr t) = 1) False = 0) ↔ z (inr t) = false := by
        unfold verdict
        by_cases hz : z (inr t) = false
        · simp [hz]
        · have htrue : z (inr t) = true := by cases h : z (inr t) <;> simp_all
          have h1 : bitsToBool.symm z (inr t) = 1 := by simp [bitsToBool_symm_apply, htrue]
          simp only [h1, ite_true, htrue, Bool.true_eq_false, iff_false]
          intro h; exact one_ne_zero (congrFun h 0)
      by_cases hz : z (inr t) = false
      · rw [ite_eq_left (hcond.2 hz), ite_eq_left hz]
      · rw [ite_eq_right (mt hcond.1 hz), ite_eq_right hz]
  | outputIf t reg =>
    let qIn : Unit ⊕ L.code.HashInput ↪ B.Qubit ⊕ Wire K :=
      { toFun
          | inl _ => inr t
          | inr p => inl (reg (queryIndexEquiv (Queries L) p))
        inj' := by
          rintro (_ | p₁) (_ | p₂) h
          · rfl
          · exact (inr_ne_inl h).elim
          · exact (inl_ne_inr h).elim
          · exact congrArg inr ((queryIndexEquiv (Queries L)).injective (reg.injective (inl.inj h))) }
    obtain ⟨l₁, hwork₁, hmeas⟩ := hw.addsO.exists_measurement
      (c := fun j : Idx Unit => (j.elim : HostWire Given (SegGuestWire L J B.Wire N) S))
      hw.embO (guestWire ∘ outcomeWire) (fun i _ => i.elim) qIn
    obtain ⟨l₂, htake₂, hrec⟩ := exists_record Given (B.Qubit ⊕ Wire K) X_sp hw.records
      (outcomeWire (In := InputPosition L J) (U := B.Wire ⊕ Fin N))
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [mCost_append]
      have h1 := mCost_le_of_work hwork₁
      have h2 := mCost_le_of_takes htake₂
      simp only [SymInstr.costBound]
      omega
    · intro rest P_tail R s ownSt hrest σ st φ hv
      rw [List.append_assoc, hmeas R result (l₂ ++ rest) st (ketOfBool φ)]
      have hunit : (st.wires ∘ fun j : Idx Unit => (j.elim : HostWire Given (SegGuestWire L J B.Wire N) S)) =
          (fun j : Idx Unit => bit j ()) := funext fun j => j.elim
      let v_out (z : Bits (B.Qubit ⊕ Wire K)) : Verdict :=
        verdict (z (inr t) = 1) (z (inr t) = 1 ∧ G_pred (z ∘ qIn ∘ inr))
      have hpart_eq : ∀ o : Verdict,
          part (fun z => hw.δO R (st.wires ∘ fun j : Idx Unit => j.elim) (z ∘ qIn ⧺ 0)) o (ketOfBool φ) =
          part v_out o (ketOfBool φ) := by
        intro o; funext z; simp only [part, hunit, hw.specO, v_out]; rfl
      have hsum : (∑ o : Verdict, mean R result (l₂ ++ rest) (st.write (guestWire ∘ outcomeWire) o)
          (padded X_sp (part (fun z => hw.δO R (st.wires ∘ fun j : Idx Unit => j.elim) (z ∘ qIn ⧺ 0)) o (ketOfBool φ)))) =
          ∑ o : Verdict, resume (fun ψ => OneWayToHiding.Program.outputs (encodeOracle (Queries L) (H_fn R s))
            (zeroSideOracle L) (encodeSet (Queries L) Y_pred) (encodeSet (Queries L) G_pred)
            P_tail (ketToBool ψ)) (first σ o) (part v_out o (ketOfBool φ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [hpart_eq o]
        have hkept_st : (guestState (st.write (guestWire ∘ outcomeWire) o)).wires ∘ statusWire = σ := by
          rw [guestState_write, ← hv.status]
          exact funext fun j => extend_outside (v := outcomeWire) _ _ fun _ same => inr_ne_inl (inr.inj (inr.inj same))
        have hstat : (setting (Q := B.Qubit ⊕ Wire K) (X := X_sp) tables R s).Status σ
            (st.write (guestWire ∘ outcomeWire) o) :=
          ⟨hv.ready.write outcomeWire o, hkept_st⟩
        obtain ⟨st', ⟨hstat', hown'⟩, hrun⟩ := hrec R s σ (st.write (guestWire ∘ outcomeWire) o) hstat
        have hrec_o : first σ ((guestState (st.write (guestWire ∘ outcomeWire) o)).wires ∘ outcomeWire) = first σ o := by
          have holds : ((guestState st).write outcomeWire o).wires ∘ outcomeWire = o :=
            extend_comp outcomeWire.injective _ _
          rw [guestState_write, holds]
        rw [hrec_o] at hstat'
        have hv' : SegValid atoms hlen tables s (first σ o) ownSt st' := by
          refine ⟨hstat'.1, hstat'.2, ?_, ?_⟩
          · have hown_eq' : own (guestState st') = own (guestState st) :=
              hown'.trans (by rw [guestState_write]; exact own_write _ inr o)
            have hseg_eq : ∀ g : State (SegGuestWire L J B.Wire N),
                segOwn g = ⟨(own g).wires ∘ Embedding.sumMap (.refl _) .inl, (own g).memory⟩ := fun _ => rfl
            rw [hseg_eq, hown_eq', ← hseg_eq, hv.own_eq]
          · intro idx controls g hget
            have hown_eq' : own (guestState st') = own (guestState st) :=
              hown'.trans (by rw [guestState_write]; exact own_write _ inr o)
            have hctrl_eq : (guestState st').wires (segCtrlWire idx) = (guestState st).wires (segCtrlWire idx) :=
              congrFun (congrArg State.wires hown_eq') (inr (inr idx))
            rw [hctrl_eq]
            exact hv.controls idx controls g hget
        let φ' : Ket (Bits (B.Qubit ⊕ Wire K)) := part v_out o (ketOfBool φ)
        change mean R result (l₂ ++ rest) (st.write (guestWire ∘ outcomeWire) o) (padded X_sp φ') = _
        rw [hrun result rest _, ← ketOfBool_ketToBool φ', hrest (first σ o) st' (ketToBool φ') hv', ketOfBool_ketToBool]
      rw [hsum, sum_resume]
      congr 1
      funext ψ
      simp only [checked, SymInstr.compile, OneWayToHiding.Program.outputs]
      congr 1
      · unfold outcomeProb
        rw [← bitsToBool.symm.sum_comp]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hgoal_eq : (encodeQuery (Queries L)).symm (z ∘ fun i => inl (reg i)) = bitsToBool.symm z ∘ qIn ∘ inr := by
          funext p
          rw [encodeQuery_symm_apply]
          simp only [qIn, Function.comp_apply, bitsToBool_symm_apply]
          rfl
        have hflag_eq : (bitsToBool.symm z (inr t) = 1) ↔ z (inr t) = true := by
          cases hz : z (inr t) <;> simp [bitsToBool_symm_apply, hz]
        by_cases h1 : z (inr t) = true
        · by_cases h2 : G_pred (bitsToBool.symm z ∘ qIn ∘ inr)
          · have h2' : (z ∘ fun i => inl (reg i)) ∈ encodeSet (Queries L) G_pred := by
              rw [mem_encodeSet_iff]
              exact hgoal_eq.symm ▸ h2
            simp [v_out, verdict, weight, hflag_eq.2 h1, h1, h2, h2', ketToBool]
          · have h2' : (z ∘ fun i => inl (reg i)) ∉ encodeSet (Queries L) G_pred := by
              rw [mem_encodeSet_iff]
              exact hgoal_eq.symm ▸ h2
            simp [v_out, verdict, weight, hflag_eq.2 h1, h1, h2, h2']
        · simp [v_out, verdict, weight, h1]
      · congr 1
        funext z
        simp only [ketToBool, part, proj_mulVec, v_out]
        have hcond : (verdict (bitsToBool.symm z (inr t) = 1)
            (bitsToBool.symm z (inr t) = 1 ∧ G_pred (bitsToBool.symm z ∘ qIn ∘ inr)) = 0) ↔
            z (inr t) = false := by
          unfold verdict
          by_cases hz : z (inr t) = false
          · simp [hz]
          · have htrue : z (inr t) = true := by cases h : z (inr t) <;> simp_all
            have h1 : bitsToBool.symm z (inr t) = 1 := by simp [bitsToBool_symm_apply, htrue]
            simp only [h1, ite_true, htrue, Bool.true_eq_false, iff_false]
            intro h; exact one_ne_zero (congrFun h 0)
        by_cases hz : z (inr t) = false
        · rw [ite_eq_left (hcond.2 hz), ite_eq_left hz]
        · rw [ite_eq_right (mt hcond.1 hz), ite_eq_right hz]

omit [L.Listed] in
/-- Compile an entire symbolic segment program `sp : List SymInstr` into `EitherKEM` instructions. -/
theorem compileSymProg {Given S X_sp K : Type} [Wired S] [Fintype X_sp]
    [Fintype K] [DecidableEq K] {N : ℕ}
    {tables : List (Table (StateBit S))}
    {H_fn : randomFunction.Oracles → S → L.Hash}
    {Y_pred G_pred : Bits L.code.HashInput → Prop}
    (hw : SegHardware (L := L) tables X_sp H_fn Y_pred G_pred)
    {atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit)}
    (hlen : atoms.length = N)
    (sp : List (SymInstr (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit K N))
    (hmw : ∀ instr ∈ sp, instr.Matches atoms hlen ∧ instr.WellFormed) :
    ∃ l : List (ShannonKEM.KEM.Instruction randomFunction
        (HostWire Given (SegGuestWire L J B.Wire N) S) ((B.Qubit ⊕ Wire K) ⊕ X_sp)),
      mCost l ≤ (sp.map SymInstr.costBound).sum ∧
      ∀ (R : randomFunction.Oracles) (s : S) (ownSt : State (InputPosition L J ⊕ B.Wire))
        (σ : Verdict) (st : State (HostWire Given (SegGuestWire L J B.Wire N) S))
        (φ : Ket (B.Qubit ⊕ Wire K → Bool)),
        SegValid atoms hlen tables s σ ownSt st →
        mean R (fun st' => weight ((guestState st').wires ∘ statusWire)) l st
            (padded X_sp (ketOfBool φ)) =
          resume (fun ψ => OneWayToHiding.Program.outputs (encodeOracle (Queries L) (H_fn R s))
            (zeroSideOracle L) (encodeSet (Queries L) Y_pred) (encodeSet (Queries L) G_pred)
            (sp.map (SymInstr.compile ownSt.wires)) (ketToBool ψ)) σ (ketOfBool φ) := by
  induction sp with
  | nil =>
    refine ⟨[], le_rfl, fun R s ownSt σ st φ hv => ?_⟩
    rw [mean_nil, normSq_beside, hv.status]
    by_cases hσ : σ = 0
    · simp [resume, hσ]
    · simp [resume, hσ]
  | cons instr rest ih =>
    obtain ⟨hm, hwf⟩ := hmw instr (.head _)
    obtain ⟨l₁, hc₁, hrun₁⟩ := compileSymInstr hw hlen instr hm hwf
    obtain ⟨l₂, hc₂, hrun₂⟩ := ih (fun i hi => hmw i (.tail _ hi))
    refine ⟨l₁ ++ l₂, ?_, fun R s ownSt σ st φ hv =>
      hrun₁ l₂ (rest.map (SymInstr.compile ownSt.wires)) R s ownSt
        (fun σ' st' φ' hv' => hrun₂ R s ownSt σ' st' φ' hv') σ st φ hv⟩
    rw [mCost_append, List.map_cons, List.sum_cons]
    omega

/-! ### Classical prelude simulation (recording any `Y`-hit into `statusWire` as `![1, 0]`) -/

omit [L.Listed] in
/-- Compile `w.steps` into purely classical `EitherKEM` instructions (0 quantum gates!) that
preserve `Ready`, track `classicalStop` in `statusWire` (as `0` or `![1, 0]`), and compute
`w.steps.foldl (Step.run O) s` into `segOwn` whenever `classicalStop = none`. -/
theorem compileClassicalPrelude {Given S Q' : Type} [Wired S] [Fintype Q'] [DecidableEq Q'] {N : ℕ}
    {tables : List (Table (StateBit S))}
    {O : randomFunction.Oracles → S → (Queries L).Oracles}
    {Y : randomFunction.Oracles → S → QuerySet (Queries L)}
    {n₁ n₂ : ℕ}
    (hclass : ∀ k, ∃ a b, (a + b ≤ if k = (Queries L).hash then n₁ else n₂) ∧
      Callable tables (recording (verdictAt Y (fun _ _ _ => False) false k)) a ∧
      Callable tables (O · · k) b)
    (steps : List (Step (Queries L).toInterface (InputPosition L J ⊕ B.Wire))) :
    ∃ l : List (ShannonKEM.KEM.Instruction randomFunction
        (HostWire Given (SegGuestWire L J B.Wire N) S) Q'),
      Takes l (((steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.steps).sum +
        n₁ * ((steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.hashes).sum +
        n₂ * ((steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.decapsulations).sum) 0 ∧
      ∀ (R : randomFunction.Oracles) (s : S) (st : State (HostWire Given (SegGuestWire L J B.Wire N) S))
        (σ : Verdict),
        Ready tables s st → (guestState st).wires ∘ statusWire = σ → (σ = 0 ∨ σ = ![1, 0]) →
        ∃ st', Ready tables s st' ∧
          (∀ rest f ψ, mean R f (l ++ rest) st ψ = mean R f rest st' ψ) ∧
          (σ = ![1, 0] → (guestState st').wires ∘ statusWire = ![1, 0]) ∧
          (σ = 0 → match classicalStop (O R s) (Y R s) steps (segOwn (guestState st)) with
            | some _ => (guestState st').wires ∘ statusWire = ![1, 0]
            | none => (guestState st').wires ∘ statusWire = 0 ∧
                segOwn (guestState st') = steps.foldl (Step.run (O R s)) (segOwn (guestState st))) := by
  have hstopped : (![1, 0] : Verdict) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hsegOwn_write : ∀ {A : Type} (g : State (SegGuestWire L J B.Wire N))
      (v : A → InputPosition L J ⊕ B.Wire) (x : Bits A),
      segOwn (g.write (segOwnWire ∘ v) x) = (segOwn g).write v x := fun g v x =>
    congrArg (State.mk · g.memory) (extend_comp_embedding segOwnWire v x g.wires)
  induction steps with
  | nil =>
    refine ⟨[], ⟨le_rfl, le_rfl⟩, fun R s st σ hready hstat _ =>
      ⟨st, hready, fun _ _ _ => rfl, fun h => h ▸ hstat, fun h => by simp [classicalStop, h ▸ hstat]⟩⟩
  | cons step rest ih =>
    obtain ⟨l₂, ht₂, hrun₂⟩ := ih
    cases step with
    | ask k query answer =>
      obtain ⟨a, b, hab, hrec, hans⟩ := hclass k
      obtain ⟨l_chk', ht_chk', hchk'⟩ := hrec Given Q' (statusWire ⧺ (segOwnWire ∘ query)) statusWire
      obtain ⟨l_ans, ht_ans, hans_run⟩ := hans Given Q' (segOwnWire ∘ query) (answer.trans segOwnWire)
      refine ⟨l_chk' ++ l_ans ++ l₂, ?_, fun R s st σ hready hstat hσ => ?_⟩
      · refine ((ht_chk'.append ht_ans).append ht₂).mono ⟨?_, by omega⟩
        simp only [List.map_cons, List.sum_cons, Count.steps, Count.hashes, Count.decapsulations]
        split_ifs at hab ⊢ <;> (simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero]; omega)
      · obtain ⟨st₁, hready₁, hwrite₁, hmean₁⟩ := hchk' R s st hready
        have hstat₁ : (guestState st₁).wires ∘ statusWire =
            first σ (verdict (Y R s k ((segOwn (guestState st)).wires ∘ query)) False) := by
          rw [hwrite₁]
          have holds : ((guestState st).write statusWire
              (recording (verdictAt Y (fun _ _ _ => False) false k) R s
                ((guestState st).wires ∘ (statusWire ⧺ (segOwnWire ∘ query))))).wires ∘ statusWire =
              recording (verdictAt Y (fun _ _ _ => False) false k) R s
                ((guestState st).wires ∘ (statusWire ⧺ (segOwnWire ∘ query))) :=
            extend_comp statusWire.injective _ _
          rw [holds]
          simp only [recording, verdictAt, Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr, hstat]
          rfl
        have hown₁ : segOwn (guestState st₁) = segOwn (guestState st) := by
          rw [hwrite₁]
          refine congrArg (State.mk · _) (funext fun w => ?_)
          exact extend_outside _ _ fun j => (segOwnWire_ne_status w j).symm
        obtain ⟨st₂, hready₂, hwrite₂, hmean₂⟩ := hans_run R s st₁ hready₁
        have hstat₂ : (guestState st₂).wires ∘ statusWire =
            first σ (verdict (Y R s k ((segOwn (guestState st)).wires ∘ query)) False) := by
          rw [hwrite₂, ← hstat₁]
          exact funext fun j => extend_outside _ _ fun _ => segOwnWire_ne_status _ j
        have hown₂ : segOwn (guestState st₂) = (Step.ask k query answer).run (O R s) (segOwn (guestState st)) := by
          rw [hwrite₂]
          change segOwn ((guestState st₁).write (segOwnWire ∘ answer) _) = _
          rw [hsegOwn_write, hown₁]
          have hw1 : (guestState st₁).wires ∘ ⇑(segOwnWire (L := L) (J := J)) = (segOwn (guestState st)).wires :=
            congrArg State.wires hown₁
          dsimp only [Step.run]
          rw [← Function.comp_assoc, hw1]
        have hσ₂ : first σ (verdict (Y R s k ((segOwn (guestState st)).wires ∘ query)) False) = 0 ∨
            first σ (verdict (Y R s k ((segOwn (guestState st)).wires ∘ query)) False) = ![1, 0] := by
          rcases hσ with rfl | rfl
          · by_cases hy : Y R s k ((segOwn (guestState st)).wires ∘ query) <;>
              simp [first, verdict, hy]
          · right; simp [first, hstopped]
        obtain ⟨st', hready', hmean', hstop', hgo'⟩ := hrun₂ R s st₂ _ hready₂ hstat₂ hσ₂
        refine ⟨st', hready', fun tail f ψ => by
          rw [List.append_assoc, List.append_assoc, hmean₁, hmean₂, hmean'], ?_, ?_⟩
        · intro h10
          exact hstop' (by simp [first, h10, hstopped])
        · intro h0
          subst h0
          simp only [classicalStop]
          by_cases hy : Y R s k ((segOwn (guestState st)).wires ∘ query)
          · rw [ite_eq_left hy]
            exact hstop' (by simp [first, verdict, hy])
          · rw [ite_eq_right hy, List.foldl_cons, ← hown₂]
            exact hgo' (by simp [first, verdict, hy])
    | gate op a b res =>
      let i' : ShannonKEM.KEM.Instruction randomFunction (HostWire Given (SegGuestWire L J B.Wire N) S) Q' :=
        .classical (.gate op (guestWire (segOwnWire a)) (guestWire (segOwnWire b)) (guestWire (segOwnWire res)))
      refine ⟨i' :: l₂, ?_, fun R s st σ hready hstat hσ => ?_⟩
      · have h1 : Takes [i'] (Count.steps (ShannonKEM.KEM.Instruction.classical (I := Queries L) (Q := B.Qubit) (.gate op a b res))) 0 :=
          ⟨le_rfl, le_rfl⟩
        refine (h1.append ht₂).mono ⟨?_, by omega⟩
        simp only [List.map_cons, List.sum_cons, Count.steps, Count.hashes, Count.decapsulations, zero_add]
        omega
      · let st₁ := Step.run R st (.gate op (guestWire (segOwnWire a)) (guestWire (segOwnWire b)) (guestWire (segOwnWire res)))
        have hready₁ : Ready tables s st₁ := hready.write (fun _ : Unit => segOwnWire res) _
        have hstat₁ : (guestState st₁).wires ∘ statusWire = σ := by
          rw [← hstat]
          funext j
          have hg1 : guestState st₁ = (guestState st).write (fun _ : Unit => segOwnWire res)
              (fun _ => op (st.wires (guestWire (segOwnWire a))) (st.wires (guestWire (segOwnWire b)))) :=
            guestState_write st (fun _ : Unit => segOwnWire res) _
          simp only [Function.comp_apply, hg1, State.write]
          exact extend_outside _ _ fun _ => segOwnWire_ne_status res j
        have hown₁ : segOwn (guestState st₁) = (Step.gate op a b res).run (O R s) (segOwn (guestState st)) := by
          let vRes : Unit → InputPosition L J ⊕ B.Wire := fun _ => res
          have hg1 : guestState st₁ = (guestState st).write (segOwnWire ∘ vRes)
              (fun _ => op (st.wires (guestWire (segOwnWire a))) (st.wires (guestWire (segOwnWire b)))) :=
            guestState_write st (segOwnWire ∘ vRes) _
          rw [hg1, hsegOwn_write]
          rfl
        obtain ⟨st', hready', hmean', hstop', hgo'⟩ := hrun₂ R s st₁ σ hready₁ hstat₁ hσ
        exact ⟨st', hready', fun tail f ψ => hmean' tail f ψ, hstop', fun h0 => by
          simpa only [classicalStop, List.foldl_cons, ← hown₁] using hgo' h0⟩
    | load m addr word =>
      let i' : ShannonKEM.KEM.Instruction randomFunction (HostWire Given (SegGuestWire L J B.Wire N) S) Q' :=
        .classical (.load (0 :: m) (addr.map (guestWire ∘ segOwnWire)) (guestWire ∘ segOwnWire ∘ word))
      refine ⟨i' :: l₂, ?_, fun R s st σ hready hstat hσ => ?_⟩
      · have h1 : Takes [i'] (Count.steps (ShannonKEM.KEM.Instruction.classical (I := Queries L) (Q := B.Qubit) (.load m addr word))) 0 := by
          simp [Takes, i', Count.steps, ShannonKEM.KEM.Instruction.classicalCost, ShannonKEM.KEM.Instruction.gateCount, Step.cost]
        refine (h1.append ht₂).mono ⟨?_, by omega⟩
        simp only [List.map_cons, List.sum_cons, Count.steps, Count.hashes, Count.decapsulations, zero_add]
        omega
      · let st₁ := Step.run R st (.load (0 :: m) (addr.map (guestWire ∘ segOwnWire)) (guestWire ∘ segOwnWire ∘ word))
        have hready₁ : Ready tables s st₁ := hready.write (segOwnWire ∘ word) _
        have hstat₁ : (guestState st₁).wires ∘ statusWire = σ := by
          rw [← hstat]
          funext j
          have hg1 : guestState st₁ = (guestState st).write (segOwnWire ∘ word)
              (fun i => (st.memory (0 :: m, (addr.map (guestWire ∘ segOwnWire)).map st.wires)).getD i 0) :=
            guestState_write st (segOwnWire ∘ word) _
          simp only [Function.comp_apply, hg1, State.write]
          exact extend_outside _ _ fun _ => segOwnWire_ne_status _ j
        have hown₁ : segOwn (guestState st₁) = (Step.load m addr word).run (O R s) (segOwn (guestState st)) := by
          have hg1 : guestState st₁ = (guestState st).write (segOwnWire ∘ word) _ :=
            guestState_write st (segOwnWire ∘ word) _
          rw [hg1, hsegOwn_write]
          have haddr : (addr.map (guestWire ∘ segOwnWire)).map st.wires = addr.map (segOwn (guestState st)).wires := by
            rw [List.map_map]; rfl
          simp only [Step.run, haddr]
          rfl
        obtain ⟨st', hready', hmean', hstop', hgo'⟩ := hrun₂ R s st₁ σ hready₁ hstat₁ hσ
        exact ⟨st', hready', fun tail f ψ => hmean' tail f ψ, hstop', fun h0 => by
          simpa only [classicalStop, List.foldl_cons, ← hown₁] using hgo' h0⟩
    | store m addr word =>
      let i' : ShannonKEM.KEM.Instruction randomFunction (HostWire Given (SegGuestWire L J B.Wire N) S) Q' :=
        .classical (.store (0 :: m) (addr.map (guestWire ∘ segOwnWire)) (word.map (guestWire ∘ segOwnWire)))
      refine ⟨i' :: l₂, ?_, fun R s st σ hready hstat hσ => ?_⟩
      · have h1 : Takes [i'] (Count.steps (ShannonKEM.KEM.Instruction.classical (I := Queries L) (Q := B.Qubit) (.store m addr word))) 0 := by
          simp [Takes, i', Count.steps, ShannonKEM.KEM.Instruction.classicalCost, ShannonKEM.KEM.Instruction.gateCount, Step.cost]
        refine (h1.append ht₂).mono ⟨?_, by omega⟩
        simp only [List.map_cons, List.sum_cons, Count.steps, Count.hashes, Count.decapsulations, zero_add]
        omega
      · let st₁ := Step.run R st (.store (0 :: m) (addr.map (guestWire ∘ segOwnWire)) (word.map (guestWire ∘ segOwnWire)))
        have hready₁ : Ready tables s st₁ := ⟨hready.wires, fun k a => by
          dsimp only [st₁, Step.run]
          have hne : (([1, k], a) : List ℕ × List Bit) ≠ (0 :: m, (addr.map (guestWire ∘ segOwnWire)).map st.wires) := fun h =>
            Nat.one_ne_zero (List.cons.inj (Prod.mk.inj h).1).1
          rw [update_of_ne hne]
          exact hready.memory k a⟩
        have hstat₁ : (guestState st₁).wires ∘ statusWire = σ := hstat
        have hown₁ : segOwn (guestState st₁) = (Step.store m addr word).run (O R s) (segOwn (guestState st)) := by
          refine congrArg (State.mk _) (funext fun a => ?_)
          simp only [st₁, segOwn, guestState, Step.run, update_apply, List.map_map, Prod.ext_iff,
            List.cons.injEq, true_and]
          rfl
        obtain ⟨st', hready', hmean', hstop', hgo'⟩ := hrun₂ R s st₁ σ hready₁ hstat₁ hσ
        exact ⟨st', hready', fun tail f ψ => hmean' tail f ψ, hstop', fun h0 => by
          simpa only [classicalStop, List.foldl_cons, ← hown₁] using hgo' h0⟩

omit [L.Listed] in
/-- Precompute all `ctrlWire idx` bits for `atoms` in one classical pass right after `w.steps`. -/
theorem compileControlPrecompute {Given S Q' : Type} [Wired S] [Fintype Q'] [DecidableEq Q'] {N : ℕ}
    (tables : List (Table (StateBit S)))
    (atoms : List (Atom (Queries L) (InputPosition L J ⊕ B.Wire) B.Qubit)) (hlen : atoms.length = N) :
    ∃ l : List (ShannonKEM.KEM.Instruction randomFunction
        (HostWire Given (SegGuestWire L J B.Wire N) S) Q'),
      Takes l ((atoms.map fun a => match a with | .gate c _ => c.length + 1 | _ => 0).sum) 0 ∧
      ∀ (R : randomFunction.Oracles) (s : S) (σ : Verdict)
        (st : State (HostWire Given (SegGuestWire L J B.Wire N) S)),
        Ready tables s st → (guestState st).wires ∘ statusWire = σ →
        ∃ st', SegValid atoms hlen tables s σ (segOwn (guestState st)) st' ∧
          ∀ rest f ψ, mean R f (l ++ rest) st ψ = mean R f rest st' ψ := by
  let stepsFor (idx : Fin N) : Steps randomFunction (HostWire Given (SegGuestWire L J B.Wire N) S) :=
    match atoms[idx.val]'(hlen.symm ▸ idx.isLt) with
    | .gate controls _ =>
      evalControls (controls.map (guestWire ∘ segOwnWire)) (guestWire (segCtrlWire idx))
    | _ => []
  let allSteps : Steps randomFunction (HostWire Given (SegGuestWire L J B.Wire N) S) :=
    (List.finRange N).flatMap stepsFor
  have hcost_one (idx : Fin N) :
      stepsCost (stepsFor idx) ≤ Cost.gates (match atoms[idx.val]'(hlen.symm ▸ idx.isLt) with
        | .gate controls _ => controls.length + 1 | _ => 0) := by
    dsimp only [stepsFor]
    cases h : atoms[idx.val]'(hlen.symm ▸ idx.isLt) with
    | gate controls g =>
      simpa only [List.length_map] using
        evalControls_stepsCost (I := randomFunction) (controls.map (guestWire ∘ segOwnWire)) (guestWire (segCtrlWire idx))
    | query _ => simp [stepsCost, Cost.gates]
    | rename _ _ _ => simp [stepsCost, Cost.gates]
  have hcost_all : stepsCost allSteps ≤
      Cost.gates ((atoms.map fun a => match a with | .gate c _ => c.length + 1 | _ => 0).sum) := by
    have hflat_cost : ∀ (L_idx : List (Fin N)),
        stepsCost (L_idx.flatMap stepsFor) ≤
          Cost.gates ((L_idx.map fun idx => match atoms[idx.val]'(hlen.symm ▸ idx.isLt) with
            | .gate c _ => c.length + 1 | _ => 0).sum) := by
      intro L_idx
      induction L_idx with
      | nil => simp [stepsCost, Cost.gates]
      | cons idx rest ih =>
        rw [List.flatMap_cons, List.map_cons, List.sum_cons]
        refine (stepsCost_append_le (hcost_one idx) ih).trans ?_
        simp [Cost.gates, Cost.add_def]
    have hsum_eq : ((List.finRange N).map fun idx : Fin N =>
        match atoms[idx.val]'(hlen.symm ▸ idx.isLt) with | .gate c _ => c.length + 1 | _ => 0).sum =
        (atoms.map fun a => match a with | .gate c _ => c.length + 1 | _ => 0).sum := by
      subst hlen
      have hof : (List.finRange atoms.length).map (fun idx : Fin atoms.length =>
          match atoms[idx.val]'idx.isLt with | .gate c _ => c.length + 1 | _ => 0) =
          atoms.map (fun a => match a with | .gate c _ => c.length + 1 | _ => 0) := by
        apply List.ext_getElem
        · simp
        · intro k hk₁ hk₂; simp
      rw [hof]
    exact (hflat_cost (List.finRange N)).trans_eq (congrArg Cost.gates hsum_eq)
  have htake : Takes (allSteps.map (.classical (Q := Q')))
      ((atoms.map fun a => match a with | .gate c _ => c.length + 1 | _ => 0).sum) 0 := by
    refine (takes_steps hcost_all).mono ⟨?_, le_rfl⟩
    simp [Cost.classical, Cost.gates]
  refine ⟨allSteps.map .classical, htake, fun R s σ st hready hstat => ?_⟩
  have hrun_list : ∀ (L_idx : List (Fin N)), L_idx.Nodup →
      ∀ st₀ : State (HostWire Given (SegGuestWire L J B.Wire N) S),
        let st' := runSteps R (L_idx.flatMap stepsFor) st₀
        st'.memory = st₀.memory ∧
        (∀ w, (∀ idx ∈ L_idx, w ≠ guestWire (segCtrlWire idx)) → st'.wires w = st₀.wires w) ∧
        (∀ idx ∈ L_idx, ∀ controls g, atoms[idx.val]'(hlen.symm ▸ idx.isLt) = .gate controls g →
          st'.wires (guestWire (segCtrlWire idx)) =
            if ∀ c ∈ controls, st₀.wires (guestWire (segOwnWire c)) = 1 then 1 else 0) := by
    intro L_idx hnd
    induction L_idx with
    | nil => intro st₀; exact ⟨rfl, fun _ _ => rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons idx rest ih =>
      obtain ⟨hnot_mem, hnd'⟩ := List.nodup_cons.1 hnd
      intro st₀
      rw [List.flatMap_cons, runSteps_append]
      set st₁ := runSteps R (stepsFor idx) st₀
      have h1 : st₁.memory = st₀.memory ∧
          (∀ w, w ≠ guestWire (segCtrlWire idx) → st₁.wires w = st₀.wires w) ∧
          (∀ controls g, atoms[idx.val]'(hlen.symm ▸ idx.isLt) = .gate controls g →
            st₁.wires (guestWire (segCtrlWire idx)) =
              if ∀ c ∈ controls, st₀.wires (guestWire (segOwnWire c)) = 1 then 1 else 0) := by
        dsimp only [st₁, stepsFor]
        cases h : atoms[idx.val]'(hlen.symm ▸ idx.isLt) with
        | gate controls g =>
          have hnot_in : guestWire (Given := Given) (S := S) (segCtrlWire idx) ∉
              controls.map (guestWire (Given := Given) (S := S) ∘ segOwnWire) := by
            intro hm
            obtain ⟨c, -, hc⟩ := List.mem_map.1 hm
            exact segOwnWire_ne_ctrlWire (L := L) (J := J) c idx (guestWire.injective hc)
          obtain ⟨hm, hne, hdst⟩ := runSteps_evalControls R
            (controls.map (guestWire (Given := Given) (S := S) ∘ segOwnWire))
            (guestWire (Given := Given) (S := S) (segCtrlWire idx)) hnot_in st₀
          refine ⟨hm, hne, fun controls' g' heq => ?_⟩
          cases heq
          rw [hdst]
          exact if_congr (by simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            Function.comp_apply]) rfl rfl
        | query _ => exact ⟨rfl, fun _ _ => rfl, fun _ _ heq => by cases heq⟩
        | rename _ _ _ => exact ⟨rfl, fun _ _ => rfl, fun _ _ heq => by cases heq⟩
      obtain ⟨hm₂, hne₂, hctrl₂⟩ := ih hnd' st₁
      refine ⟨hm₂.trans h1.1, fun w hw => (hne₂ w fun j hj => hw j (.tail _ hj)).trans
        (h1.2.1 w (hw idx (.head _))), fun j hj controls g hget => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · rw [hne₂ _ (fun j' hj' heq => hnot_mem (by rw [segCtrlWire.injective (guestWire.injective heq)]; exact hj'))]
        exact h1.2.2 controls g hget
      · rw [hctrl₂ j hj' controls g hget]
        refine if_congr (forall₂_congr fun c _ => ?_) rfl rfl
        rw [h1.2.1 _ (fun heq => segOwnWire_ne_ctrlWire (L := L) (J := J) c idx (guestWire.injective heq))]
  obtain ⟨hmem, hne, hctrl⟩ := hrun_list (List.finRange N) (List.nodup_finRange N) st
  set st' := runSteps R allSteps st
  refine ⟨st', ⟨?_, ?_, ?_, ?_⟩, fun rest f ψ => mean_steps ..⟩
  · exact ⟨fun i => (hne _ fun idx _ => (guestWire_ne_stateWire _ i).symm).trans (hready.wires i),
      fun k a => hmem.symm ▸ hready.memory k a⟩
  · rw [← hstat]
    exact funext fun j => hne _ fun idx _ heq => segCtrlWire_ne_status idx j (guestWire.injective heq).symm
  · refine congrArg₂ State.mk (funext fun w => hne _ fun idx _ heq =>
      segOwnWire_ne_ctrlWire (L := L) (J := J) w idx (guestWire.injective heq)) ?_
    funext p; exact congrFun hmem (0 :: p.1, p.2)
  · intro idx controls g hget
    exact hctrl idx (List.mem_finRange idx) controls g hget

/-! ## Building the `SegHardware` from upstream `routine_hash` and `routine_among` -/

theorem exists_segHardware (few : J ≤ 2 ^ 20) (ω : Choices L J) (chosen : Fin J → Prop) (z : Label)
    {tables : List (Table (StateBit (Material L J × Bits (InputPosition L J))))}
    (hrec_call : Callable tables (recording fun _ _ o => o) (2 ^ 10)) :
    ∃ (X_sp : Type) (_ : Fintype X_sp),
      Nonempty (SegHardware (L := L) tables X_sp
        (fun R s => retagged ω.seed (padsOf (runFunction (R ()) z))
          ((columnsAt ω.seed).write (hashOf (runFunction (R ()) z)) s.1.1))
        (fun q => ∃ c, ω.point c = q ∘ pointPlace)
        (fun q => ∃ c, chosen c ∧ ω.point c = q ∘ pointPlace)) := by
  have material := (IsProj.id (α := Material L J × Bits (InputPosition L J))).fst
  have hhash_rout := routine_hash ω.seed z material.fst
  obtain ⟨SpareH, _, δH, addsH, specH⟩ := hhash_rout.exists_adder
  have hH_le : 3 * Fintype.card (Fin 1088) + blockCost.reversible +
      6 * (2 + len (Material L J × Bits (InputPosition L J))) ≤ 2 ^ 45 := by
    have hs := len_state (L := L) few
    simp only [Fintype.card_fin, Cost.reversible]
    omega
  have hlenUnit : len Unit = 0 := Complexity.len_unit
  have hlenBool : len Bool = 1 := Complexity.len_bool
  have hlenBitsUnit : len (Bits Unit) = 1 := by
    rw [Complexity.len_fun, Complexity.len_F2]; decide
  have hY_bool : Routine randomFunction
      (fun _ (_ : Unit) (q : Bits L.code.HashInput) => decide (∃ c, ω.point c = q ∘ pointPlace))
      (.table (2 ^ 20) (len L.Point)) := by
    have r := (routine_among (S := Unit) few (fun _ => True) (.const ω.point)).comp
      (Routine.input.proj (isProj_comp IsProj.id pointPlace))
    refine (r.mono (by simp)).congr fun _ _ q => by simp
  have hY_bit : Routine randomFunction
      (fun _ (_ : Unit) (q : Bits L.code.HashInput) => (fun _ : Unit => if (∃ c, ω.point c = q ∘ pointPlace) then (1 : Bit) else 0))
      (.table (2 ^ 20) (len L.Point) + .gates 4) := by
    have hcirc : Complexity.HasCirc (fun b : Bool => (fun _ : Unit => if b then (1 : Bit) else 0)) 4 :=
      ((Complexity.HasCirc.ifThenElse (p := fun b : Bool => b = true) (u := 0) (s := 0) (t := 0)
        ((Complexity.IsProj.id (α := Bool)).hasCirc.congr fun b => by cases b <;> rfl)
        (Complexity.IsProj.const (fun _ : Unit => (1 : Bit))).hasCirc
        (Complexity.IsProj.const (fun _ : Unit => (0 : Bit))).hasCirc).mono
        (by rw [hlenBitsUnit]; omega)).congr fun b => by cases b <;> rfl
    exact (hY_bool.map hcirc).congr fun _ _ q => by by_cases h : ∃ c, ω.point c = q ∘ pointPlace <;> simp [h]
  obtain ⟨SpareT, _, δT, addsT, specT⟩ := hY_bit.exists_adder
  have hT_le : 3 * Fintype.card Unit + (Cost.table (2 ^ 20) (len L.Point) + .gates 4).reversible +
      6 * (2 + len Unit) ≤ 2 ^ 36 := by
    have hpt : len L.Point ≤ 2 ^ 11 := by cost_at L
    simp only [Fintype.card_unit, Cost.reversible, Cost.add_def, Cost.table, Cost.gates, hlenUnit]
    omega
  have hG_bool : Routine randomFunction
      (fun _ (_ : Unit) (x : Bits (Unit ⊕ L.code.HashInput)) =>
        (@decide (x (inl ()) = 1) (propDecidable _),
         @decide (x (inl ()) = 1 ∧ ∃ c, chosen c ∧ ω.point c = (x ∘ inr) ∘ pointPlace) (propDecidable _)))
      (.table (2 ^ 20) (len L.Point) + .gates 14) := by
    have hflag_circ : Complexity.HasCirc (fun x : Bits Unit => @decide (x () = 1) (propDecidable _)) 4 :=
      ((Complexity.HasCirc.decideEq (s := 0) (t := 0)
        (Complexity.IsProj.id (α := Bits Unit)).hasCirc
        (Complexity.IsProj.const (fun _ : Unit => (1 : Bit))).hasCirc).mono (by rw [hlenBitsUnit]; omega)).congr
        fun x => decide_eq_decide.2 (by simp only [funext_iff]; exact ⟨fun h _ => h, fun h => h ()⟩)
    have hflag : Routine randomFunction
        (fun _ (_ : Unit) (x : Bits (Unit ⊕ L.code.HashInput)) => @decide (x (inl ()) = 1) (propDecidable _)) (.gates 4) :=
      ((Routine.input.proj (isProj_comp IsProj.id inl)).map hflag_circ).mono (by simp [Cost.add_def, Cost.gates])
    have hch : Routine randomFunction
        (fun _ (_ : Unit) (x : Bits (Unit ⊕ L.code.HashInput)) =>
          @decide (∃ c, chosen c ∧ ω.point c = (x ∘ inr) ∘ pointPlace) (propDecidable _))
        (.table (2 ^ 20) (len L.Point)) :=
      (((routine_among (S := Unit) few chosen (.const ω.point)).comp
        (Routine.input.proj (isProj_comp (isProj_comp IsProj.id inr) pointPlace))).mono (by simp)).congr
        fun _ _ _ => decide_eq_decide.2 Iff.rfl
    have hand : Complexity.HasCirc (fun p : Bool × Bool => (p.1, p.1 && p.2)) 10 := by
      have hfst := (Complexity.IsProj.id (α := Bool × Bool)).fst.hasCirc (s := 0)
      have hsnd := (Complexity.IsProj.id (α := Bool × Bool)).snd.hasCirc (s := 0)
      have hfst_dec : Complexity.HasCirc (fun p : Bool × Bool => decide (p.1 = true)) 0 :=
        hfst.congr (fun p => by simp)
      exact ((hfst.prodMk (hfst_dec.ifThenElse hsnd ((Complexity.IsProj.const false).hasCirc (s := 0)))).mono
        (by rw [hlenBool]; omega)).congr fun p => by cases p.1 <;> cases p.2 <;> rfl
    exact (((hflag.prodMk hch).map hand).mono (by simp only [Cost.le_iff, Cost.add_def, Cost.gates, Cost.table]; omega)).congr
      fun _ _ x => by by_cases h1 : x (inl ()) = 1 <;> by_cases h2 : ∃ c, chosen c ∧ ω.point c = (x ∘ inr) ∘ pointPlace <;> simp [h1, h2]
  have hO_verd := hG_bool.verdict
  obtain ⟨SpareO, _, δO, addsO, specO⟩ := hO_verd.exists_adder
  have hO_le : 3 * Fintype.card (Fin 2) + (Cost.table (2 ^ 20) (len L.Point) + .gates 14 + .gates 12).reversible +
      6 * (2 + len Unit) ≤ 2 ^ 36 := by
    have hpt : len L.Point ≤ 2 ^ 11 := by cost_at L
    simp only [Fintype.card_fin, Cost.reversible, Cost.add_def, Cost.table, Cost.gates, hlenUnit]
    omega
  have hG_verd : Routine randomFunction
      (fun _ (_ : Unit) (x : Bits Unit) => verdict (x () = 1) False) (.gates 16) := by
    have hflag : Routine randomFunction
        (fun _ (_ : Unit) (x : Bits Unit) => (@decide (x () = 1) (propDecidable _), @decide False (propDecidable _))) (.gates 4) := by
      have hcirc : Complexity.HasCirc (fun x : Bits Unit => (@decide (x () = 1) (propDecidable _), @decide False (propDecidable _))) 4 :=
        (((Complexity.HasCirc.decideEq (s := 0) (t := 0)
          (Complexity.IsProj.id (α := Bits Unit)).hasCirc
          (Complexity.IsProj.const (fun _ : Unit => (1 : Bit))).hasCirc).prodMk
          ((Complexity.IsProj.const false).hasCirc (s := 0))).mono (by rw [hlenBitsUnit]; omega)).congr fun x => by
            refine Prod.ext (decide_eq_decide.2 (by simp only [funext_iff]; exact ⟨fun h _ => h, fun h => h ()⟩)) (by simp)
      exact (Routine.input.map hcirc).mono (by simp [Cost.add_def, Cost.gates])
    exact (hflag.verdict.mono (by simp [Cost.add_def, Cost.gates])).congr fun _ _ _ => rfl
  obtain ⟨SpareG, _, δG, addsG, specG⟩ := hG_verd.exists_adder
  have hG_le : 3 * Fintype.card (Fin 2) + (Cost.gates 16).reversible + 6 * (2 + len Unit) ≤ 2 ^ 7 := by
    simp only [Fintype.card_fin, Cost.reversible, Cost.gates, hlenUnit]
    omega
  let X_sp := Fin 2 ⊕ SpareH ⊕ SpareT ⊕ SpareO ⊕ SpareG
  refine ⟨X_sp, inferInstance, ⟨
    { SpareH := SpareH, SpareT := SpareT, SpareO := SpareO, SpareG := SpareG
      embH := Embedding.inl.trans .inr
      embT := Embedding.inl.trans (Embedding.inr.trans .inr)
      embO := Embedding.sumMap (.refl _) (Embedding.inl.trans (Embedding.inr.trans .inr))
      embG := Embedding.sumMap (.refl _) (Embedding.inr.trans (Embedding.inr.trans .inr))
      δH := δH, addsH := addsH.mono hH_le, specH := specH
      δT := δT, addsT := addsT.mono hT_le, specT := fun R x => (specT R () x).trans (funext fun _ => by
        by_cases h : ∃ c, ω.point c = x ∘ pointPlace <;> simp [h])
      δO := δO, addsO := addsO.mono hO_le, specO := fun R x => specO R () x
      δG := δG, addsG := addsG.mono hG_le, specG := fun R x => specG R () x
      records := hrec_call }⟩⟩

/-! ## Unconditional `IsTest` for one `(i, reversed, j)` slice of `weightedSegmentRunOn` -/

/-- One run of the weighted zero-QRAM `segmentExtractorOf` for fixed `(i, reversed, j)`. -/
def weightedSegmentSliceOneRun (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) (j : ℕ)
    (v : Shown L J) (Γ : Pads L) (H : L.Hash) (key : Fin J → Key L.code) (x : Fin J → L.Point) :
    Law (Set (Fin J)) :=
  let O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  let Y := punctures X v Γ x
  let x_in := input X v key
  match classicalStop O Y w.steps (.start x_in) with
  | some _ => .pure ∅
  | none =>
    let s_post := w.steps.foldl (Step.run O) (.start x_in)
    let A_s := compileAttacker (I := Queries L) w s_post.wires
    let segs := compiledSegments w d hd s_post.wires
    let P := segmentProg A_s (segBefore A_s segs i reversed) (segPiece A_s segs i reversed) j
    (programOutputLaw (encodeOracle (Queries L) H) (zeroSideOracle L)
        (encodeSet (Queries L) (Y .hash)) P (sideBySide zeros zeros)
        ((isState_ket _).sideBySide (isState_ket _))).map fun o =>
      { c : Fin J | ∃ q ∈ o, x c = (encodeQuery (Queries L)).symm q ∘ pointPlace }

def Choices.weightedSegmentSliceRunOn (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)
    (i : ℕ) (reversed : Bool) (j : ℕ) (ω : Choices L J) (mat : Material L J) : Law (Set (Fin J)) :=
  (unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
    weightedSegmentSliceOneRun X w d hd i reversed j ⟨mat.2.1, ω.ζ, mat.2.2⟩ Γ
      (retagged ω.seed Γ ((columnsAt ω.seed).write H mat.1))
      (keys X ⟨mat.2.1, ω.ζ, mat.2.2⟩ H ω.preKey) ω.point

private theorem decaps_cost_le_three_d {L : Level} [L.Listed] :
    ({ steps := 9 * L.d / 8, hashes := 2 ^ 21 + 1, stored := 2 ^ 53 } : Cost).classical +
      2 * (Fintype.card Unit + L.κ) + 2 ^ 10 ≤ 3 * L.d := by
  have hdL : L.d = 2 ^ 39 ∨ L.d = 2 ^ 40 ∨ L.d = 2 ^ 41 := by
    rcases L.cases with rfl | rfl | rfl <;> simp [level1, level3, level5]
  have hκL : L.κ ≤ 2 ^ 9 := by
    rcases L.cases with rfl | rfl | rfl <;> decide
  simp only [Cost.classical, Fintype.card_unit, hashGates]
  rcases hdL with h | h | h <;> rw [h] <;> omega

/-- **Theorem (Unconditional `IsTest` for every fixed `(i, reversed, j)` slice with `j ≤ s` and `s ≤ u.Q`):**
Constructs a concrete `QuantumProgram randomFunction` realizing `Choices.weightedSegmentSliceRunOn`
at cost `runCostSeg L (usage B)` with ZERO `SegmentTestBudget` hypothesis! -/
theorem isTest_weightedSegmentSlice (few : J ≤ 2 ^ 20) (w : OneCircuitWitness B)
    (d : ℕ) (hd : 3 ≤ d) (hsQ : segmentCount d hd ≤ (usage B).Q)
    (i : ℕ) (reversed : Bool) {j : ℕ} (hj : j ≤ segmentCount d hd)
    (ω : Choices L J) (chosen : Fin J → Prop) :
    IsTest (B.gates = 0)
      (fun mat => (Choices.weightedSegmentSliceRunOn X w d hd i reversed j ω mat).map fun stopped =>
        @decide (∃ c, chosen c ∧ c ∈ stopped) (propDecidable _))
      (runCostSeg L (usage B)) := by
  let shown (mat : Material L J) : Shown L J := ⟨mat.2.1, ω.ζ, mat.2.2⟩
  let hash R (mat : Material L J) := retagged ω.seed (padsOf R) ((columnsAt ω.seed).write (hashOf R) mat.1)
  let O R (mat : Material L J) : (Queries L).Oracles :=
    twoOracles (hash R mat) (answer X (fromTag (padsOf R)) (shown mat) (hash R mat))
  let Y R (mat : Material L J) := punctures X (shown mat) (padsOf R) ω.point
  let F_val (R : RunFunction) (mat : Material L J) : ℝ :=
    let x_in := input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey)
    match classicalStop (O R mat) (Y R mat) w.steps (.start x_in) with
    | some _ => 0
    | none =>
      let s_post := w.steps.foldl (Step.run (O R mat)) (.start x_in)
      let A_s := compileAttacker (I := Queries L) w s_post.wires
      let segs := compiledSegments w d hd s_post.wires
      let P := segmentProg A_s (segBefore A_s segs i reversed) (segPiece A_s segs i reversed) j
      P.outputs (encodeOracle (Queries L) (hash R mat)) (zeroSideOracle L)
        (encodeSet (Queries L) (Y R mat .hash))
        (encodeSet (Queries L) fun q => ∃ c, chosen c ∧ ω.point c = q ∘ pointPlace)
        (sideBySide zeros zeros)
  refine ⟨F_val, fun mat => ?_, fun z => ?_⟩
  · simp only [Law.mass_map, decide_eq_true_eq, Choices.weightedSegmentSliceRunOn, Law.pr_bind]
    rw [← ex_runFunction]
    refine (unif RunFunction).ex_congr fun R => ?_
    dsimp only [weightedSegmentSliceOneRun, F_val]
    cases classicalStop (O R mat) (Y R mat) w.steps
        (.start (input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey))) with
    | some _ => simp [Law.pr]
    | none =>
      dsimp only
      rw [Law.pr_map]
      refine ((Law.pr_congr _ fun o => ?_).trans (pr_programOutputLaw
        (encodeOracle (Queries L) (hash R mat)) (zeroSideOracle L)
        (encodeSet (Queries L) (Y R mat .hash))
        (encodeSet (Queries L) fun q => ∃ c, chosen c ∧ ω.point c = q ∘ pointPlace)
        (segmentProg (compileAttacker (I := Queries L) w
            (w.steps.foldl (Step.run (O R mat)) (.start (input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey)))).wires)
          (segBefore (compileAttacker (I := Queries L) w
              (w.steps.foldl (Step.run (O R mat)) (.start (input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey)))).wires)
            (compiledSegments w d hd
              (w.steps.foldl (Step.run (O R mat)) (.start (input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey)))).wires)
            i reversed)
          (segPiece (compileAttacker (I := Queries L) w
              (w.steps.foldl (Step.run (O R mat)) (.start (input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey)))).wires)
            (compiledSegments w d hd
              (w.steps.foldl (Step.run (O R mat)) (.start (input X (shown mat) (keys X (shown mat) (hashOf R) ω.preKey)))).wires)
            i reversed) j)
        (sideBySide zeros zeros) ((isState_ket _).sideBySide (isState_ket _)))).symm
      constructor
      · rintro ⟨c, hc, q, hqo, hpt⟩; exact ⟨q, hqo, by rw [mem_encodeSet_iff]; exact ⟨c, hc, hpt⟩⟩
      · rintro ⟨q, hqo, hmem⟩; rw [mem_encodeSet_iff] at hmem; obtain ⟨c, hc, hpt⟩ := hmem; exact ⟨c, hc, q, hqo, hpt⟩
  · obtain ⟨read, wired, reads⟩ : ∃ read : _ → Material L J, IsProj read ∧ ∀ mat, read (Complexity.bits mat) = mat :=
      ⟨_, Complexity.isProj_ofBits id, (Complexity.bitsEquiv (Material L J)).symm_apply_apply⟩
    let S := Material L J × Bits (InputPosition L J)
    let prepare (R : randomFunction.Oracles) (y : Bits (Idx (Material L J))) : S :=
      (read y, input X (shown (read y)) (keys X (shown (read y)) (hashOf (runFunction (R ()) z)) ω.preKey))
    have material := (IsProj.id (α := S)).fst
    have setupR := (Routine.input.prodMk ((hashCircuit_input X few ω.ζ ω.preKey).routine
      (routine_marked (S := Unit) z 0))).comp (Routine.input.proj wired)
    have block := routine_hash ω.seed z material.fst
    have hashes := handles few ω.point false (fun _ => False) block
      (Routine.input.proj (isProj_comp IsProj.id pointPlace))
      { steps := 2 ^ 16, hashes := 4, stored := 2 ^ 33 } (by simp)
    have decapsulations := handles few ω.point false (fun _ => False)
      (routine_answer X few block (routine_pads z) material.snd.fst ω.ζ material.snd.snd)
      ((routine_fromTag (routine_pads z)).comp (routine_relabel X material.snd.fst))
      { steps := 9 * L.d / 8, hashes := 2 ^ 21 + 1, stored := 2 ^ 53 } (by cost_at L)
    obtain ⟨tables₁, size₁, hashC⟩ := hashes.callable
    obtain ⟨tables₂, size₂, decapsC⟩ := decapsulations.callable
    obtain ⟨tables₃, size₃, recC⟩ := (Routine.input (S := S) (X := Verdict)).recording.callable
    let tables := tables₁ ++ (tables₂ ++ tables₃)
    have hrec_call : Callable tables (recording fun _ _ o => o) (2 ^ 10) := by
      have h1 := recC tables (fun _ h => by simp [tables, h])
      have hle : ((0 + Cost.gates 10).classical + 2 * Fintype.card (Fin 2)) ≤ 2 ^ 10 := by
        simp [Cost.classical, Cost.add_def, Cost.gates, Cost.zero_def]
      intro Given Q' _ _ V q a
      obtain ⟨l, ht, hr⟩ := h1 Given Q' q a
      exact ⟨l, ht.mono ⟨hle, le_rfl⟩, hr⟩
    obtain ⟨X_sp, _, ⟨hw⟩⟩ := exists_segHardware (L := L) (J := J) few ω chosen z hrec_call
    set N := (atomize (I := Queries L) w.circuit).length
    set K := Fin (2 * N + 1)
    let Q_tot := B.Qubit ⊕ Wire K
    obtain ⟨setupSteps, hsetup_cost, hsetup_run⟩ := exists_setup ((B.Wire ⊕ Fin N) ⊕ (Fin 2 ⊕ Fin 2))
      (setupR.mono (d := { steps := 2 ^ 54, hashes := 2 ^ 20 }) (by simp)) (by simp) IsProj.id.snd tables
    have hclass : ∀ k, ∃ a b,
        (a + b ≤ if k = (Queries L).hash then ({ steps := 2 ^ 16, hashes := 4, stored := 2 ^ 33 } : Cost).classical + 2 ^ 12
          else ({ steps := 9 * L.d / 8, hashes := 2 ^ 21 + 1, stored := 2 ^ 53 } : Cost).classical +
            2 * (Fintype.card Unit + L.κ) + 2 ^ 10) ∧
        Callable tables (recording (verdictAt (fun R s => Y (runFunction (R ()) z) s.1) (fun _ _ _ => False) false k)) a ∧
        Callable tables (fun R s => O (runFunction (R ()) z) s.1 k) b := by
      rintro (_ | _)
      · obtain ⟨a, b, hab, h1, h2⟩ := hashC tables (fun _ h => by simp [tables, h])
        have h1_eq : (recording fun R (s : S) (q : Bits L.code.HashInput) =>
            verdict (∃ c, ω.point c = q ∘ pointPlace)
              (∃ c, False ∧ ω.point c = q ∘ pointPlace ∧ (false = true → false = true))) =
            recording (verdictAt (fun R s => Y (runFunction (R ()) z) s.1) (fun _ _ _ => False) false Request.hash) := by
          funext R s x
          simp only [recording, verdictAt, Y, punctures, about, false_and, exists_false]
        rw [h1_eq] at h1
        rw [Fintype.card_fin, Nat.add_assoc] at hab
        have hcost : a + b ≤ if Request.hash = (Queries L).hash then
            ({ steps := 2 ^ 16, hashes := 4, stored := 2 ^ 33 } : Cost).classical + 2 ^ 12
            else ({ steps := 9 * L.d / 8, hashes := 2 ^ 21 + 1, stored := 2 ^ 53 } : Cost).classical +
              2 * (Fintype.card Unit + L.κ) + 2 ^ 10 := by
          rw [ite_eq_left rfl]
          exact hab.trans (Nat.add_le_add_left (by decide) _)
        exact ⟨a, b, hcost, h1, h2⟩
      · obtain ⟨a, b, hab, h1, h2⟩ := decapsC tables (fun _ h => by simp [tables, h])
        have h1_eq : (recording fun R (s : S) (q : Bits L.CiphertextPosition₂) =>
            verdict (∃ c, ω.point c = fromTag (padsOf (runFunction (R ()) z)) (X.relabel s.1.2.1 q))
              (∃ c, False ∧ ω.point c = fromTag (padsOf (runFunction (R ()) z)) (X.relabel s.1.2.1 q) ∧ (false = true → false = true))) =
            recording (verdictAt (fun R s => Y (runFunction (R ()) z) s.1) (fun _ _ _ => False) false Request.decaps) := by
          funext R s x
          simp only [recording, verdictAt, Y, punctures, about, shown, false_and, exists_false]
        rw [h1_eq] at h1
        have hne : Request.decaps ≠ (Queries L).hash := Request.noConfusion
        have hcard : Fintype.card (Unit ⊕ Fin L.κ) = Fintype.card Unit + L.κ := by
          rw [Fintype.card_sum, Fintype.card_fin]
        rw [hcard] at hab
        exact ⟨a, b, hab.trans_eq (ite_eq_right hne).symm, h1, h2⟩
    obtain ⟨l_pre, ht_pre, hrun_pre⟩ := compileClassicalPrelude
      (Given := Idx (Material L J)) (Q' := Q_tot ⊕ X_sp) (N := N) hclass w.steps
    obtain ⟨l_ctrl, ht_ctrl, hrun_ctrl⟩ := compileControlPrecompute
      (Given := Idx (Material L J)) (Q' := Q_tot ⊕ X_sp) tables (atomize (I := Queries L) w.circuit) rfl
    obtain ⟨l_sym, hm_sym, hrun_sym⟩ := compileSymProg (Given := Idx (Material L J)) hw rfl
      (symSegmentProg w d hd i reversed j) (symSegmentProg_matches_and_wf w d hd i reversed j)
    let M : QuantumProgram randomFunction (Idx (Material L J)) Unit :=
      { Wire := SegGuestWire L J B.Wire N ⊕ StateBit S ⊕ ℕ
        Qubit := Q_tot ⊕ X_sp
        instructions := setupSteps.map .classical ++ l_pre ++ l_ctrl ++ l_sym
        output := fun _ => guestWire (statusWire 1) }
    refine ⟨M, ?cost, ?noGates, ?accepts⟩
    case noGates =>
      intro hno
      have hpriced : 150562 * (usage B).Q ≤ B.gates := (usage_bounds B).1
      have hpos : 0 < segmentCount d hd := segmentCount_pos hd
      omega
    case cost =>
      have hM_eq : M.classicalCost + 2 ^ 12 * M.gates = mCost M.instructions := rfl
      rw [hM_eq]
      simp only [M, mCost_append]
      have h1 : mCost (setupSteps.map (.classical (Q := Q_tot ⊕ X_sp))) ≤ 2 ^ 55 := by
        refine (mCost_le_of_takes (takes_steps hsetup_cost)).trans ?_
        have hsum_t : (tables.map Table.size).sum =
            (tables₁.map Table.size).sum + (tables₂.map Table.size).sum + (tables₃.map Table.size).sum := by
          simp only [tables, List.map_append, List.sum_append]; omega
        rw [hsum_t]
        simp only [Nat.mul_zero, add_zero, Cost.classical, Cost.add_def, Cost.gates] at size₁ size₂ size₃ ⊢
        have h3 : (tables₃.map Table.size).sum = 0 := Nat.le_zero.1 size₃
        rw [h3, add_zero]
        have hbound : 2 ^ 54 +
            ((tables₁.map Table.size).sum + (tables₂.map Table.size).sum +
              2 * len (Material L J × Bits (InputPosition L J)) + Fintype.card (InputPosition L J) + 6) +
            3 * hashGates * 2 ^ 20 ≤ 2 ^ 55 := by
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add size₁ size₂) (Nat.mul_le_mul_left 2 (len_state few)))
            (card_inputPosition few)) 6) _) _).trans ?_
          unfold hashGates; decide
        exact hbound
      have h2 : mCost l_pre ≤
          ((w.steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.steps).sum +
          2 ^ 21 * (usage B).N + 3 * L.d * (usage B).Nd := by
        refine (mCost_le_of_takes ht_pre).trans ?_
        simp only [Nat.mul_zero, add_zero]
        have hN_le : ((w.steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.hashes).sum ≤
            (usage B).N := by
          simp only [usage, w.instructions_eq, List.map_append, List.sum_append]; omega
        have hNd_le : ((w.steps.map (ShannonKEM.KEM.Instruction.classical (Q := B.Qubit))).map Count.decapsulations).sum ≤
            (usage B).Nd := by
          simp only [usage, w.instructions_eq, List.map_append, List.sum_append]; omega
        have hc1 : ({ steps := 2 ^ 16, hashes := 4, stored := 2 ^ 33 } : Cost).classical + 2 ^ 12 ≤ 2 ^ 21 := by
          simp [Cost.classical, hashGates]
        have hc2 : ({ steps := 9 * L.d / 8, hashes := 2 ^ 21 + 1, stored := 2 ^ 53 } : Cost).classical +
            2 * (Fintype.card Unit + L.κ) + 2 ^ 10 ≤ 3 * L.d := decaps_cost_le_three_d
        exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul hc1 hN_le)) (Nat.mul_le_mul hc2 hNd_le)
      have h3 : mCost l_ctrl ≤
          ((atomize (I := Queries L) w.circuit).map fun a =>
            match a with | .gate c _ => c.length + 1 | _ => 0).sum :=
        (mCost_le_of_takes ht_ctrl).trans_eq (Nat.add_zero _)
      have h4 : mCost l_sym ≤
          3 * ((indexedAtoms w).map fun p => atomWeight p.1).sum + 2 ^ 13 +
            segmentCount d hd * (2 ^ 57 + 2 ^ 51 + 2 ^ 13) :=
        hm_sym.trans (symSegmentProg_cost_le w d hd i reversed hj)
      obtain ⟨hsteps_tot, hgates_tot, hQ_tot, hW_eq⟩ := total_atomWeight_and_controls_le w
      dsimp only at hsteps_tot hgates_tot hQ_tot hW_eq
      have hpriced : 150562 * (usage B).Q ≤ (usage B).g := (usage_bounds B).1
      have hsQ_mul : segmentCount d hd * (2 ^ 57 + 2 ^ 51 + 2 ^ 13) ≤ (usage B).Q * (2 ^ 57 + 2 ^ 51 + 2 ^ 13) :=
        Nat.mul_le_mul_right _ hsQ
      have hQ_pos : 1 ≤ (usage B).Q := (segmentCount_pos hd).trans_le hsQ
      unfold runCostSeg
      rw [hW_eq, hQ_tot] at h4
      omega
    case accepts =>
      intro R mat
      rw [accepts_eq_mean]
      have hres_eq : (fun st : State (HostWire (Idx (Material L J)) (SegGuestWire L J B.Wire N) S) =>
          if st.wires (guestWire (statusWire 1)) = 1 then (1 : ℝ) else 0) =
          (fun st => weight ((guestState st).wires ∘ statusWire)) := rfl
      rw [hres_eq]
      simp only [M, List.append_assoc]
      rw [mean_steps]
      obtain ⟨hready0, hstart0⟩ := hsetup_run (fun _ => R) (Complexity.bits mat)
      set st0 := runSteps (fun _ => R) setupSteps (.start (Complexity.bits mat))
      change mean (fun _ => R) _ (l_pre ++ (l_ctrl ++ l_sym)) st0 zeroState = _
      have hstat0 : (guestState st0).wires ∘ statusWire = 0 := by
        rw [hstart0]; rfl
      have hown0 : segOwn (guestState st0) = .start (input X (shown mat) (keys X (shown mat) (hashOf (runFunction R z)) ω.preKey)) := by
        rw [hstart0]
        refine congrArg (State.mk · _) (funext fun | inl _ => ?_ | inr _ => ?_)
        · simp [reads]; rfl
        · rfl
      obtain ⟨st1, hready1, hmean1, _, hgo1⟩ := hrun_pre (fun _ => R) (prepare (fun _ => R) (Complexity.bits mat))
        st0 0 hready0 hstat0 (.inl rfl)
      rw [hmean1]
      have hprep1 : (prepare (fun _ => R) (Complexity.bits mat)).1 = mat := reads mat
      have hO_eq : O (runFunction R z) (prepare (fun _ => R) (Complexity.bits mat)).1 = O (runFunction R z) mat := by
        rw [hprep1]
      have hY_eq : Y (runFunction R z) (prepare (fun _ => R) (Complexity.bits mat)).1 = Y (runFunction R z) mat := by
        rw [hprep1]
      specialize hgo1 rfl
      rw [hO_eq, hY_eq, hown0] at hgo1
      dsimp only [F_val]
      cases hc : classicalStop (O (runFunction R z) mat) (Y (runFunction R z) mat) w.steps
          (.start (input X (shown mat) (keys X (shown mat) (hashOf (runFunction R z)) ω.preKey))) with
      | some q =>
        rw [hc] at hgo1
        obtain ⟨st2, hv2, hmean2⟩ := hrun_ctrl (fun _ => R) (prepare (fun _ => R) (Complexity.bits mat))
          ![1, 0] st1 hready1 hgo1
        rw [hmean2, ← beside_zeroState (Embedding.inl : Q_tot ↪ Q_tot ⊕ X_sp)]
        have hzs : (zeroState : Ket (Bits Q_tot)) = ketOfBool zeros := by
          rw [← ketToBool_zeroState, ketOfBool_ketToBool]
        rw [hzs]
        change mean (fun _ => R) _ l_sym st2 (padded X_sp (ketOfBool zeros)) = _
        rw [hrun_sym (fun _ => R) (prepare (fun _ => R) (Complexity.bits mat)) (segOwn (guestState st1))
          ![1, 0] st2 zeros hv2]
        have h10 : (![1, 0] : Verdict) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        simp [resume, h10, weight]
      | none =>
        rw [hc] at hgo1
        obtain ⟨hstat1, hown1⟩ := hgo1
        obtain ⟨st2, hv2, hmean2⟩ := hrun_ctrl (fun _ => R) (prepare (fun _ => R) (Complexity.bits mat))
          0 st1 hready1 hstat1
        rw [hmean2, ← beside_zeroState (Embedding.inl : Q_tot ↪ Q_tot ⊕ X_sp)]
        have hzs : (zeroState : Ket (Bits Q_tot)) = ketOfBool zeros := by
          rw [← ketToBool_zeroState, ketOfBool_ketToBool]
        rw [hzs]
        change mean (fun _ => R) _ l_sym st2 (padded X_sp (ketOfBool zeros)) = _
        rw [hrun_sym (fun _ => R) (prepare (fun _ => R) (Complexity.bits mat)) (segOwn (guestState st1))
          0 st2 zeros hv2]
        simp only [resume, ite_true, ketToBool_ketOfBool, hown1, hprep1]
        rw [symSegmentProg_compile]
        have hside : (zeros : Ket (Q_tot → Bool)) = sideBySide zeros zeros := by
          funext z
          simp only [zeros, sideBySide, ket_def]
          have hiff : (z = fun _ => false) ↔ ((z ∘ inl = fun _ => false) ∧ (z ∘ inr = fun _ => false)) := by
            constructor
            · intro h; subst h; exact ⟨rfl, rfl⟩
            · rintro ⟨h1, h2⟩; funext q; cases q with
              | inl q₀ => exact congrFun h1 q₀
              | inr q₁ => exact congrFun h2 q₁
          by_cases h1 : z ∘ inl = fun _ => false <;> by_cases h2 : z ∘ inr = fun _ => false
          · simp [hiff.2 ⟨h1, h2⟩, Function.comp_def]
          · simp [show z ≠ fun _ => false from fun h => h2 (hiff.1 h).2, h1, h2]
          · simp [show z ≠ fun _ => false from fun h => h1 (hiff.1 h).1, h1, h2]
          · simp [show z ≠ fun _ => false from fun h => h1 (hiff.1 h).1, h1, h2]
        rw [hside]
        exact segmentProgWith_outputs_congr (compileAttacker_thereAndBack_length w _).symm ..

end CompilerToHost

/-! ## Full weighted zero-QRAM experiment and unconditional `Solver` -/

section WeightedExperiment
variable {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ} {B : L.LWEAttacker J}
variable (w : OneCircuitWitness B) (d : ℕ) (hd : 3 ≤ d)

/-- One run of the weighted zero-QRAM `segmentExtractorOf` after the classical prelude `w.steps`. -/
def weightedSegmentOneRun (v : Shown L J) (Γ : Pads L) (H : L.Hash)
    (key : Fin J → Key L.code) (x : Fin J → L.Point) : Law (Set (Fin J)) :=
  let O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
  let Y := punctures X v Γ x
  let x_in := input X v key
  match classicalStop O Y w.steps (.start x_in) with
  | some _ => .pure ∅
  | none =>
    let s_post := w.steps.foldl (Step.run O) (.start x_in)
    let A_s := compileAttacker (I := Queries L) w s_post.wires
    let E_s := segmentExtractorOf A_s d hd (compiledSegments w d hd s_post.wires)
    let env : Environment A_s :=
      ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L,
        encodeSet (Queries L) (Y .hash)⟩
    (extractorOutputLaw E_s env).map fun o =>
      { c : Fin J | ∃ q ∈ o, x c = (encodeQuery (Queries L)).symm q ∘ pointPlace }

theorem pr_weightedSegmentOneRun (v : Shown L J) (Γ : Pads L) (H : L.Hash)
    (key : Fin J → Key L.code) (x : Fin J → L.Point) (S : Fin J → Prop) :
    (weightedSegmentOneRun X w d hd v Γ H key x).pr (fun stopped => ∃ c, S c ∧ c ∈ stopped) =
      let O : (Queries L).Oracles := twoOracles H (answer X (fromTag Γ) v H)
      let Y := punctures X v Γ x
      let x_in := input X v key
      match classicalStop O Y w.steps (.start x_in) with
      | some _ => 0
      | none =>
        let s_post := w.steps.foldl (Step.run O) (.start x_in)
        let A_s := compileAttacker (I := Queries L) w s_post.wires
        let E_s := segmentExtractorOf A_s d hd (compiledSegments w d hd s_post.wires)
        let env : Environment A_s :=
          ⟨zeros, isState_ket _, encodeOracle (Queries L) H, zeroSideOracle L,
            encodeSet (Queries L) (Y .hash)⟩
        E_s.outputs env { q | ∃ c, S c ∧ x c = (encodeQuery (Queries L)).symm q ∘ pointPlace } := by
  dsimp only [weightedSegmentOneRun]
  cases classicalStop (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x) w.steps
      (.start (input X v key)) with
  | some _ => simp [Law.pr]
  | none =>
    rw [Law.pr_map]
    refine (Law.pr_congr _ fun o => ?_).trans (pr_extractorOutputLaw _ _ _)
    constructor
    · rintro ⟨c, hS, q, hqo, hxc⟩; exact ⟨q, hqo, c, hS, hxc⟩
    · rintro ⟨q, hqo, c, hS, hxc⟩; exact ⟨c, hS, q, hqo, hxc⟩

/-- The weighted segment experiment for given choices `ω : Choices L J`. -/
def Choices.weightedSegmentRun (ω : Choices L J) : L.lwe.Experiment J (Set (Fin J)) := fun Â v =>
  (unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
    weightedSegmentOneRun X w d hd (ω.shown Â v) Γ (ω.hash Â Γ H)
      (keys X (ω.shown Â v) H ω.preKey) ω.point

/-- **The unconditional zero-QRAM weighted segment experiment** on `EitherKEM`'s LWE component. -/
def weightedSegmentExperiment (seed ζ : Seed) : L.lwe.Experiment J (Set (Fin J)) := fun Â v =>
  (choices seed ζ).bind fun ω => Choices.weightedSegmentRun X w d hd ω Â v

/-- Probability that the unconditional zero-QRAM weighted segment extractor finds a challenge point. -/
def weightedSegmentStopChance (seed ζ : Seed) : ℝ :=
  (L.lwe.real (weightedSegmentExperiment X w d hd seed ζ)).pr fun stopped => ∃ c, c ∈ stopped

/-- Unconditional `Trun` for the weighted zero-QRAM segment solver. -/
def weightedSegmentTrun (L : Level) (u : Usage) (J : ℕ) : ℕ :=
  2 ^ 50 + (2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg L u))

theorem weightedSegmentOneRun_eq_bind (v : Shown L J) (Γ : Pads L) (H : L.Hash)
    (key : Fin J → Key L.code) (x : Fin J → L.Point) :
    weightedSegmentOneRun X w d hd v Γ H key x =
      (unifOn (.range (segmentCount d hd)) (by simpa using (segmentCount_pos hd).ne')).bind fun i =>
        (unif Bool).bind fun reversed =>
          (Segments.passes (segmentCount d hd)).bind fun j =>
            weightedSegmentSliceOneRun X w d hd i reversed (min j (segmentCount d hd)) v Γ H key x := by
  ext f
  simp only [Law.ex_bind]
  dsimp only [weightedSegmentOneRun]
  cases hc : classicalStop (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x) w.steps
      (.start (input X v key)) with
  | some _ =>
    simp only [weightedSegmentSliceOneRun, hc, Law.ex_pure, Law.ex_const]
  | none =>
    simp only [weightedSegmentSliceOneRun, hc]
    simp only [extractorOutputLaw, segmentExtractorOf, Law.ex_map, Law.ex_bind]
    refine Law.ex_congr _ fun i => Law.ex_congr _ fun reversed => ?_
    refine Law.ex_congr_support _ fun j hj => ?_
    have hjle : j ≤ segmentCount d hd := Segments.le_of_mem_passes hj
    rw [Nat.min_eq_left hjle]
    rfl

/-- **MAIN GOAL-1 THEOREM (`weightedSegmentExperiment_computed_unconditional`):**
For ANY `IsOneCircuit` `L.LWEAttacker J` (`J ≤ 2^20`) with `segmentCount d hd ≤ (usage B).Q`,
`weightedSegmentExperiment` is unconditionally an `EitherKEM.Solver (B.gates = 0)` at cost
`2 ^ 46 + runCostSeg L (usage B)` — **ZERO `SegmentTestBudget` hypothesis!** -/
theorem weightedSegmentExperiment_computed_unconditional (few : J ≤ 2 ^ 20)
    (hsQ : segmentCount d hd ≤ (usage B).Q) (seed ζ : Seed) (S : Fin J → Prop) :
    Solver (B.gates = 0)
      (fun q : Syndromes L J => (weightedSegmentExperiment X w d hd seed ζ q.1 q.2).map fun stopped =>
        @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _))
      (2 ^ 46 + runCostSeg L (usage B)) := by
  have heq : (fun q : Syndromes L J => (weightedSegmentExperiment X w d hd seed ζ q.1 q.2).map fun stopped =>
        @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _)) =
      (fun q : Syndromes L J =>
        (choices seed ζ).bind fun ω =>
          (unifOn (.range (segmentCount d hd)) (by simpa using (segmentCount_pos hd).ne')).bind fun i =>
            (unif Bool).bind fun reversed =>
              (Segments.passes (segmentCount d hd)).bind fun j =>
                ((unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
                  weightedSegmentSliceOneRun X w d hd i reversed (min j (segmentCount d hd))
                    (ω.shown q.1 q.2) Γ (ω.hash q.1 Γ H)
                    (keys X (ω.shown q.1 q.2) H ω.preKey) ω.point).map fun stopped =>
                  @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _)) := by
    funext q
    simp only [weightedSegmentExperiment, Choices.weightedSegmentRun, weightedSegmentOneRun_eq_bind,
      Law.bind_map]
    ext f
    simp only [Law.ex_bind]
    refine Law.ex_congr _ fun ω => ?_
    have hH : ∀ Γ,
        ((unif L.Hash).ex fun H =>
          (unifOn (.range (segmentCount d hd)) (by simpa using (segmentCount_pos hd).ne')).ex fun i =>
            (unif Bool).ex fun reversed =>
              (Segments.passes (segmentCount d hd)).ex fun j =>
                ((weightedSegmentSliceOneRun X w d hd i reversed (min j (segmentCount d hd))
                    (ω.shown q.1 q.2) Γ (ω.hash q.1 Γ H)
                    (keys X (ω.shown q.1 q.2) H ω.preKey) ω.point).map fun stopped =>
                  @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _)).ex f) =
        ((unifOn (.range (segmentCount d hd)) (by simpa using (segmentCount_pos hd).ne')).ex fun i =>
          (unif Bool).ex fun reversed =>
            (Segments.passes (segmentCount d hd)).ex fun j =>
              (unif L.Hash).ex fun H =>
                ((weightedSegmentSliceOneRun X w d hd i reversed (min j (segmentCount d hd))
                    (ω.shown q.1 q.2) Γ (ω.hash q.1 Γ H)
                    (keys X (ω.shown q.1 q.2) H ω.preKey) ω.point).map fun stopped =>
                  @decide (∃ c, S c ∧ c ∈ stopped) (propDecidable _)).ex f) := fun Γ => by
      rw [Law.ex_comm (unif L.Hash)]
      refine Law.ex_congr _ fun i => ?_
      rw [Law.ex_comm (unif L.Hash)]
      refine Law.ex_congr _ fun reversed => ?_
      rw [Law.ex_comm (unif L.Hash)]
    simp only [hH]
    rw [Law.ex_comm (unif (Pads L))]
    refine Law.ex_congr _ fun i => ?_
    rw [Law.ex_comm (unif (Pads L))]
    refine Law.ex_congr _ fun reversed => ?_
    rw [Law.ex_comm (unif (Pads L))]
  rw [heq]
  refine .draw (choices seed ζ) fun ω =>
    .draw (unifOn (.range (segmentCount d hd)) (by simpa using (segmentCount_pos hd).ne')) fun i =>
      .draw (unif Bool) fun reversed =>
        .draw (Segments.passes (segmentCount d hd)) fun j => ?_
  have short := len_material (L := L) few
  have htest := isTest_weightedSegmentSlice X few w d hd hsQ i reversed (Nat.min_le_right j _) ω S
  have run := (Solver.test htest).mono (d := 2 ^ 42 + runCostSeg L (usage B)) (by omega)
  refine (solver_blackBox (OneInstance.BlackBox.self.comp (hasCirc_material few ω)) run fun q => ?_).mono (by omega)
  exact congrArg _ (funext fun _ => decide_eq_decide.2 .rfl)

theorem weightedSegmentKeyTest_computed (few : J ≤ 2 ^ 20)
    (hsQ : segmentCount d hd ≤ (usage B).Q) (seed ζ : Seed) (i : Fin L.lwe.ℓA) :
    Solver (B.gates = 0)
      (L.lwe.keyTest (weightedSegmentExperiment X w d hd seed ζ) (fun stopped => ∃ c, c ∈ stopped) i)
      (2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg L (usage B))) := by
  simpa only [true_and] using
    solver_keyTest (weightedSegmentExperiment_computed_unconditional X w d hd few hsQ seed ζ (fun _ => True)) i

theorem weightedSegmentChallengeTest_computed (few : J ≤ 2 ^ 20)
    (hsQ : segmentCount d hd ≤ (usage B).Q) (seed ζ : Seed) (c : Fin J) (j : Fin ℓB) :
    Solver (B.gates = 0)
      (L.lwe.challengeTest (weightedSegmentExperiment X w d hd seed ζ) (fun stopped => c ∈ stopped) c j)
      (2 ^ 42 + L.d * J + (2 ^ 46 + runCostSeg L (usage B))) := by
  simpa only [exists_eq_left] using
    solver_challengeTest (weightedSegmentExperiment_computed_unconditional X w d hd few hsQ seed ζ (· = c)) c j

end WeightedExperiment
end Bridges.SegmentSolver

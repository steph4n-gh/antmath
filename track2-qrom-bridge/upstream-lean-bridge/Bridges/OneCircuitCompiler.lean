import EitherKEM.Definitions.Usage
import EitherKEM.Queries.Punctured
import OneWayToHiding.Definitions.Extractors
import OneWayToHiding.Circuits.Operations
import OneWayToHiding.Circuits.Layers

/-!
# Hilbert-space compiler from `ShannonKEM.KEM.QuantumProgram.IsOneCircuit` to `OneWayToHiding.Attacker`

Given any `IsOneCircuit` quantum program `E` (whose instructions are `steps.map .classical ++ circuit ++ [.measure 1 ...]`,
with every `i ∈ circuit` reversible: `.gates`, `.queries`, or `.rename`), this module first lowers `circuit` to a
**classical-wire-independent** atomic list `atomize w.circuit : List (Atom I W E.Qubit)` and then compiles each atom
uniformly for any fixed post-prelude classical wire assignment `wires` into a genuine `OneWayToHiding.Attacker a b` with:
- **Zero QRAM:** `A.circuit.memory = 0`.
- **Exact query count:** `A.circuit.queries = (usage E).Q`.
- **Exact query depth:** `A.circuit.HasQueryDepth (usage E).Δ` (and `HasQueryDepth (max 3 (usage E).Δ)`).
- **Wires-independent structure:** `A.circuit = (atomize w.circuit).map (Atom.compile wires)`, `A.output = w.answer`,
  and every operation's kind (`.gate` vs `.query`) and `Prices`-cost is identical for all `wires`, with exact inverse
  commutation `(Atom.compile wires a).inv = Atom.compile wires a.inv`.
- **Exact Hilbert-space acceptance equality:** `A.accepts zeros (encodeOracle (O I.hash)) side` equals `ShannonKEM.KEM.mean`
  of `circuit ++ [.measure 1 ...]` starting from `(s, zeroState)`.

We also define the classical-prelude stop detector `classicalStop` and prove that whenever `classicalStop` returns `none`,
any two oracles agreeing outside the puncture set `Y` yield the exact same post-prelude classical state `s`.
-/

noncomputable section
namespace Bridges.OneCircuit
open Function Sum Matrix Shared.Quantum ShannonKEM.KEM OneWayToHiding
open ShannonKEM (Bit Bits)

/-! ## Bit and oracle encodings between `ZMod 2` (`ShannonKEM`) and `Bool` (`OneWayToHiding`) -/

/-- Bijection between `ShannonKEM.Bit` (`ZMod 2`) and `Bool`, sending `0 ↦ false` and `1 ↦ true`. -/
def bitToBool : Bit ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> decide

@[simp] theorem bitToBool_zero : bitToBool 0 = false := by decide
@[simp] theorem bitToBool_one : bitToBool 1 = true := by decide
@[simp] theorem bitToBool_symm_false : bitToBool.symm false = 0 := rfl
@[simp] theorem bitToBool_symm_true : bitToBool.symm true = 1 := rfl

theorem bitToBool_add (x y : Bit) : bitToBool (x + y) = xor (bitToBool x) (bitToBool y) := by
  fin_cases x <;> fin_cases y <;> decide

open Classical

/-- Pointwise bijection between `ShannonKEM.Bits ι` and `ι → Bool`. -/
def bitsToBool {ι : Type} : Bits ι ≃ (ι → Bool) where
  toFun z i := bitToBool (z i)
  invFun z i := bitToBool.symm (z i)
  left_inv z := funext fun i => bitToBool.left_inv (z i)
  right_inv z := funext fun i => bitToBool.right_inv (z i)

@[simp] theorem bitsToBool_apply {ι : Type} (z : Bits ι) (i : ι) : bitsToBool z i = bitToBool (z i) := rfl
@[simp] theorem bitsToBool_symm_apply {ι : Type} (z : ι → Bool) (i : ι) : bitsToBool.symm z i = bitToBool.symm (z i) := rfl

@[simp] theorem bitsToBool_zero {ι : Type} : bitsToBool (0 : Bits ι) = fun _ => false := by
  funext i; exact bitToBool_zero

@[simp] theorem bitsToBool_symm_false {ι : Type} : bitsToBool.symm (fun _ : ι => false) = 0 := by
  funext i; rfl

theorem bitsToBool_comp {ι κ : Type} (z : Bits ι) (f : κ → ι) :
    bitsToBool (z ∘ f) = bitsToBool z ∘ f := rfl

theorem bitsToBool_symm_comp {ι κ : Type} (z : ι → Bool) (f : κ → ι) :
    bitsToBool.symm (z ∘ f) = bitsToBool.symm z ∘ f := rfl

theorem bitsToBool_symm_overwrite {ι κ : Type} (w : κ ↪ ι) (x : κ → Bool) (z : ι → Bool) :
    bitsToBool.symm (overwrite w x z) = Function.extend w (bitsToBool.symm x) (bitsToBool.symm z) := by
  funext i
  by_cases hi : i ∈ Set.range w
  · obtain ⟨k, rfl⟩ := hi
    simp only [bitsToBool_symm_apply, overwrite_apply, w.injective.extend_apply]
  · simp only [bitsToBool_symm_apply, overwrite_of_notMem w x z hi, Function.extend_apply' _ _ _ hi]

/-- Transport a ket on `ShannonKEM.Bits Q` to a ket on `Q → Bool`. -/
def ketToBool {Q : Type} (ψ : Ket (Bits Q)) : Ket (Q → Bool) := fun z => ψ (bitsToBool.symm z)

/-- Transport a ket on `Q → Bool` back to a ket on `ShannonKEM.Bits Q`. -/
def ketOfBool {Q : Type} (φ : Ket (Q → Bool)) : Ket (Bits Q) := fun z => φ (bitsToBool z)

@[simp] theorem ketToBool_ketOfBool {Q : Type} (φ : Ket (Q → Bool)) : ketToBool (ketOfBool φ) = φ := by
  funext z; simp [ketToBool, ketOfBool]

@[simp] theorem ketOfBool_ketToBool {Q : Type} (ψ : Ket (Bits Q)) : ketOfBool (ketToBool ψ) = ψ := by
  funext z; simp [ketToBool, ketOfBool]

theorem ketToBool_zeroState {Q : Type} [Fintype Q] :
    ketToBool (zeroState : Ket (Bits Q)) = zeros := by
  funext z
  simp only [ketToBool, zeroState, zeros, ket_def]
  have h : bitsToBool.symm z = 0 ↔ z = fun _ => false := by
    rw [← bitsToBool_symm_false, Equiv.apply_eq_iff_eq]
  simp [h]

theorem normSq_ketToBool {Q : Type} [Fintype Q] (ψ : Ket (Bits Q)) :
    normSq (ketToBool ψ) = normSq ψ :=
  normSq_comp_equiv ψ bitsToBool.symm

/-! ## Interface-level hash query/answer encoding -/

section Encoding
variable (I : QuantumInterface)

/-- Bit-width of a hash query input. -/
abbrev queryWidth [Fintype (I.Query I.hash)] : ℕ := Fintype.card (I.Query I.hash)

/-- Bit-width of a hash query answer. -/
abbrev answerWidth [Fintype (I.Answer I.hash)] : ℕ := Fintype.card (I.Answer I.hash)

/-- Canonical equivalence between `I.Query I.hash` and `Fin (queryWidth I)`. -/
def queryIndexEquiv [Fintype (I.Query I.hash)] : I.Query I.hash ≃ Fin (queryWidth I) :=
  Fintype.equivFin (I.Query I.hash)

/-- Canonical equivalence between `I.Answer I.hash` and `Fin (answerWidth I)`. -/
def answerIndexEquiv [Fintype (I.Answer I.hash)] : I.Answer I.hash ≃ Fin (answerWidth I) :=
  Fintype.equivFin (I.Answer I.hash)

/-- Encode a `ShannonKEM` hash input string as a `OneWayToHiding.Bits (queryWidth I)` string. -/
def encodeQuery [Fintype (I.Query I.hash)] : Bits (I.Query I.hash) ≃ OneWayToHiding.Bits (queryWidth I) :=
  bitsToBool.trans (Equiv.arrowCongr (queryIndexEquiv I) (Equiv.refl Bool))

/-- Encode a `ShannonKEM` hash output string as a `OneWayToHiding.Bits (answerWidth I)` string. -/
def encodeAnswer [Fintype (I.Answer I.hash)] : Bits (I.Answer I.hash) ≃ OneWayToHiding.Bits (answerWidth I) :=
  bitsToBool.trans (Equiv.arrowCongr (answerIndexEquiv I) (Equiv.refl Bool))

@[simp] theorem encodeQuery_apply [Fintype (I.Query I.hash)] (x : Bits (I.Query I.hash)) (i : Fin (queryWidth I)) :
    encodeQuery I x i = bitToBool (x ((queryIndexEquiv I).symm i)) := rfl

@[simp] theorem encodeQuery_symm_apply [Fintype (I.Query I.hash)]
    (x : OneWayToHiding.Bits (queryWidth I)) (p : I.Query I.hash) :
    (encodeQuery I).symm x p = bitToBool.symm (x (queryIndexEquiv I p)) := rfl

@[simp] theorem encodeAnswer_apply [Fintype (I.Answer I.hash)] (y : Bits (I.Answer I.hash)) (j : Fin (answerWidth I)) :
    encodeAnswer I y j = bitToBool (y ((answerIndexEquiv I).symm j)) := rfl

@[simp] theorem encodeAnswer_symm_apply [Fintype (I.Answer I.hash)]
    (y : OneWayToHiding.Bits (answerWidth I)) (p : I.Answer I.hash) :
    (encodeAnswer I).symm y p = bitToBool.symm (y (answerIndexEquiv I p)) := rfl

/-- Encode a `ShannonKEM` hash oracle into a `OneWayToHiding.Oracle`. -/
def encodeOracle [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (H : Bits (I.Query I.hash) → Bits (I.Answer I.hash)) :
    OneWayToHiding.Oracle (queryWidth I) (answerWidth I) :=
  fun x => encodeAnswer I (H ((encodeQuery I).symm x))

/-- Encode a predicate on `ShannonKEM` hash inputs as a set of `OneWayToHiding.Bits`. -/
def encodeSet [Fintype (I.Query I.hash)] (Y : Bits (I.Query I.hash) → Prop) :
    Set (OneWayToHiding.Bits (queryWidth I)) :=
  { x | Y ((encodeQuery I).symm x) }

theorem mem_encodeSet_iff [Fintype (I.Query I.hash)] (Y : Bits (I.Query I.hash) → Prop)
    (x : OneWayToHiding.Bits (queryWidth I)) :
    x ∈ encodeSet I Y ↔ Y ((encodeQuery I).symm x) := Iff.rfl

theorem encodeOracle_agree_outside [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    {H H' : Bits (I.Query I.hash) → Bits (I.Answer I.hash)}
    {Y : Bits (I.Query I.hash) → Prop} (agree : ∀ q, ¬ Y q → H' q = H q) :
    ∀ x, x ∉ encodeSet I Y → encodeOracle I H' x = encodeOracle I H x := by
  intro x hx
  unfold encodeOracle
  rw [agree _ hx]

end Encoding

/-! ## Elementary unitary gates: `idGate`, `swapGate`, and `gateInv` -/

section ElementaryGates
variable {Q : Type}

private theorem placedGate_mk_eq {n : ℕ} {U V : Op (Fin n → Bool)} (h : U = V)
    (m₁ : ⟨n, U⟩ ∈ gatesOn 3) (m₂ : ⟨n, V⟩ ∈ gatesOn 3) (w : Fin n ↪ Q) :
    (⟨⟨n, U⟩, m₁, w⟩ : PlacedGate (gatesOn 3) Q) = ⟨⟨n, V⟩, m₂, w⟩ := by
  subst h; rfl

/-- The 0-qubit identity gate in `PlacedGate (gatesOn 3) Q`. -/
def idGate (Q : Type) : PlacedGate (gatesOn 3) Q where
  gate := ⟨0, 1⟩
  mem := ⟨by decide, isUnitary_one⟩
  wires := ⟨Fin.elim0, fun i => i.elim0⟩

theorem idGate_inv {a b : ℕ} :
    (OneWayToHiding.Operation.gate (idGate Q) : OneWayToHiding.Operation a b Q).inv =
      .gate (idGate Q) :=
  congrArg OneWayToHiding.Operation.gate (placedGate_mk_eq conjTranspose_one _ _ _)

theorem idGate_op_mulVec [Fintype Q] [DecidableEq Q] {a b : ℕ}
    (O side : OneWayToHiding.Oracle a b) (φ : Ket (Q → Bool)) :
    (OneWayToHiding.Operation.gate (idGate Q)).op O side *ᵥ φ = φ := by
  funext z
  let w : Fin 0 ↪ Q := ⟨Fin.elim0, fun i => i.elim0⟩
  change (onWires w (1 : Op (Fin 0 → Bool)) *ᵥ φ) z = φ z
  rw [onWires_mulVec]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (z ∘ w)
    (fun x _ hx => (hx (Subsingleton.elim x _)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [Matrix.one_apply_eq, one_mul]
  congr 1
  funext q
  exact overwrite_of_notMem _ _ _ (by rintro ⟨i, -⟩; exact i.elim0)

/-- The 2-qubit swap involution on `Fin 2 → Bool`. -/
private def swapFin2 (x : Fin 2 → Bool) : Fin 2 → Bool := x ∘ Equiv.swap 0 1

private theorem swapFin2_involutive : Involutive swapFin2 := fun x => by
  funext i; simp [swapFin2]

/-- The 2-qubit SWAP unitary matrix on `Fin 2 → Bool`. -/
def swapMat2 : Op (Fin 2 → Bool) := basisMap swapFin2

theorem isUnitary_swapMat2 : IsUnitary swapMat2 :=
  isIsometry_basisMap swapFin2_involutive.injective

theorem conjTranspose_swapMat2 : swapMat2ᴴ = swapMat2 :=
  conjTranspose_basisMap_of_involutive swapFin2_involutive

/-- A 2-qubit SWAP gate on `(a, b)` (or `idGate Q` when `a = b`) in `PlacedGate (gatesOn 3) Q`. -/
def swapGate [DecidableEq Q] (a b : Q) : PlacedGate (gatesOn 3) Q :=
  if h : a = b then idGate Q
  else
    { gate := ⟨2, swapMat2⟩
      mem := ⟨by decide, isUnitary_swapMat2⟩
      wires := ⟨fun i => if i = 0 then a else b, by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩ }

theorem swapGate_inv [DecidableEq Q] {a b : ℕ} (x y : Q) :
    (OneWayToHiding.Operation.gate (swapGate x y) : OneWayToHiding.Operation a b Q).inv =
      .gate (swapGate x y) := by
  unfold swapGate
  split_ifs with h
  · exact idGate_inv
  · exact congrArg OneWayToHiding.Operation.gate (placedGate_mk_eq conjTranspose_swapMat2 _ _ _)

theorem swapGate_op_mulVec [Fintype Q] [DecidableEq Q] {a b : ℕ}
    (O side : OneWayToHiding.Oracle a b) (x y : Q) (φ : Ket (Q → Bool)) :
    (OneWayToHiding.Operation.gate (swapGate x y)).op O side *ᵥ φ = fun z => φ (z ∘ Equiv.swap x y) := by
  unfold swapGate
  split_ifs with h
  · subst h
    rw [idGate_op_mulVec]
    funext z; simp
  · change onWires _ (basisMap swapFin2) *ᵥ φ = _
    rw [onWires_basisMap]
    let w : Fin 2 ↪ Q := ⟨fun i => if i = 0 then x else y, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    have hw0 : w 0 = x := rfl
    have hw1 : w 1 = y := by change (if (1 : Fin 2) = 0 then x else y) = y; exact ite_eq_right (by decide)
    have hact : (fun z : Q → Bool => overwrite w (swapFin2 (z ∘ w)) z) =
        fun z => z ∘ Equiv.swap x y := by
      funext z q
      by_cases hqx : q = x
      · subst hqx
        rw [← hw0, overwrite_apply]
        simp only [swapFin2, Function.comp_apply, Equiv.swap_apply_left, hw1]
      · by_cases hqy : q = y
        · subst hqy
          rw [← hw1, overwrite_apply]
          simp only [swapFin2, Function.comp_apply, Equiv.swap_apply_right, hw0]
        · have hnot : q ∉ Set.range w := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hqx (hw0.symm.trans hi).symm
            · exact hqy (hw1.symm.trans hi).symm
          rw [overwrite_of_notMem _ _ _ hnot]
          simp [Equiv.swap_apply_of_ne_of_ne hqx hqy]
    change basisMap (fun z => overwrite w (swapFin2 (z ∘ w)) z) *ᵥ φ = _
    rw [hact, basisMap_mulVec_of_involutive (fun z => by funext q; simp)]
    rfl

/-- Adjoint (inverse) of a `ShannonKEM.KEM.Gate`. -/
def gateInv (g : ShannonKEM.KEM.Gate Q) : ShannonKEM.KEM.Gate Q where
  arity := g.arity
  arity_le := g.arity_le
  qubits := g.qubits
  matrix := g.matrixᴴ
  unitary := IsIsometry.conjTranspose g.unitary

@[simp] theorem gateInv_inv (g : ShannonKEM.KEM.Gate Q) : gateInv (gateInv g) = g := by
  cases g; simp [gateInv]

/-- Convert a `ShannonKEM.KEM.Gate` matrix from `Bits (Fin k)` to `Fin k → Bool`. -/
def gateMatrixBool (g : ShannonKEM.KEM.Gate Q) : Op (Fin g.arity → Bool) :=
  Matrix.of fun y x => g.matrix (bitsToBool.symm y) (bitsToBool.symm x)

theorem isUnitary_gateMatrixBool (g : ShannonKEM.KEM.Gate Q) : IsUnitary (gateMatrixBool g) := by
  rw [IsUnitary, IsIsometry]
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, gateMatrixBool, of_apply, Matrix.one_apply]
  have h := congrFun (congrFun g.unitary (bitsToBool.symm x)) (bitsToBool.symm y)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  have hsum : (∑ z : Fin g.arity → Bool, star (g.matrix (bitsToBool.symm z) (bitsToBool.symm x)) *
      g.matrix (bitsToBool.symm z) (bitsToBool.symm y)) =
      ∑ z : Bits (Fin g.arity), star (g.matrix z (bitsToBool.symm x)) * g.matrix z (bitsToBool.symm y) :=
    bitsToBool.symm.sum_comp (fun z => star (g.matrix z (bitsToBool.symm x)) * g.matrix z (bitsToBool.symm y))
  rw [hsum, h]
  simp

theorem gateMatrixBool_gateInv (g : ShannonKEM.KEM.Gate Q) :
    gateMatrixBool (gateInv g) = (gateMatrixBool g)ᴴ := by
  ext y x
  rfl

/-- Compile one `ShannonKEM.KEM.Gate` directly on its qubits `g.qubits`. -/
def compileGate (g : ShannonKEM.KEM.Gate Q) : PlacedGate (gatesOn 3) Q where
  gate := ⟨g.arity, gateMatrixBool g⟩
  mem := ⟨g.arity_le, isUnitary_gateMatrixBool g⟩
  wires := g.qubits

theorem compileGate_inv {a b : ℕ} (g : ShannonKEM.KEM.Gate Q) :
    (OneWayToHiding.Operation.gate (compileGate g) : OneWayToHiding.Operation a b Q).inv =
      .gate (compileGate (gateInv g)) :=
  congrArg OneWayToHiding.Operation.gate (placedGate_mk_eq (gateMatrixBool_gateInv g).symm _ _ _)

theorem ketToBool_gate_apply [Fintype Q] [DecidableEq Q] {a b : ℕ}
    (O side : OneWayToHiding.Oracle a b) (g : ShannonKEM.KEM.Gate Q) (ψ : Ket (Bits Q)) :
    ketToBool (g.apply ψ) =
      (OneWayToHiding.Operation.gate (compileGate g)).op O side *ᵥ ketToBool ψ := by
  funext z
  change (∑ x : Bits (Fin g.arity),
      g.matrix (bitsToBool.symm z ∘ g.qubits) x * ψ (Function.extend g.qubits x (bitsToBool.symm z))) =
      (onWires g.qubits (gateMatrixBool g) *ᵥ ketToBool ψ) z
  rw [onWires_mulVec]
  simp only [mulVec, dotProduct, gateMatrixBool, of_apply]
  have hsum : (∑ x : Bits (Fin g.arity),
      g.matrix (bitsToBool.symm z ∘ g.qubits) x * ψ (Function.extend g.qubits x (bitsToBool.symm z))) =
      ∑ x : Fin g.arity → Bool,
      g.matrix (bitsToBool.symm z ∘ g.qubits) (bitsToBool.symm x) *
        ψ (Function.extend g.qubits (bitsToBool.symm x) (bitsToBool.symm z)) :=
    (bitsToBool.symm.sum_comp (fun x : Bits (Fin g.arity) =>
      g.matrix (bitsToBool.symm z ∘ g.qubits) x * ψ (Function.extend g.qubits x (bitsToBool.symm z)))).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← bitsToBool_symm_comp, ← bitsToBool_symm_overwrite]
  rfl

end ElementaryGates

/-! ## Classical-wire-independent atomic instructions (`Atom`) and uniform compilation -/

section Compiler
variable {I : QuantumInterface} [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
variable {W Q : Type}

/-- The qubit embedding for the `j`-th parallel hash query in a `.queries n registers` layer. -/
def queryEmbed {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) (j : Fin n) :
    Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q where
  toFun
    | inl i => registers (j, inl ((queryIndexEquiv I).symm i))
    | inr k => registers (j, inr ((answerIndexEquiv I).symm k))
  inj' := by
    rintro (i₁ | k₁) (i₂ | k₂) h
    · have := registers.injective h
      simp only [Prod.mk.injEq, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact congrArg inl this.2
    · have := registers.injective h
      simp at this
    · have := registers.injective h
      simp at this
    · have := registers.injective h
      simp only [Prod.mk.injEq, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact congrArg inr this.2

@[simp] theorem queryEmbed_inl {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) (j : Fin n) (i : Fin (queryWidth I)) :
    queryEmbed (I := I) registers j (inl i) = registers (j, inl ((queryIndexEquiv I).symm i)) := rfl

@[simp] theorem queryEmbed_inr {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) (j : Fin n) (k : Fin (answerWidth I)) :
    queryEmbed (I := I) registers j (inr k) = registers (j, inr ((answerIndexEquiv I).symm k)) := rfl

/-- The compiled list of embeddings for a `.queries n registers` instruction. -/
def compileQueryList {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) :
    List (Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q) :=
  List.ofFn (queryEmbed (I := I) registers)

theorem isLayer_compileQueryList {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) :
    IsLayer (compileQueryList (I := I) registers) := by
  unfold IsLayer compileQueryList
  rw [List.pairwise_iff_getElem]
  intro i₁ i₂ h₁ h₂ hlt a b heq
  simp only [List.length_ofFn] at h₁ h₂
  simp only [List.getElem_ofFn] at heq
  have hne : (⟨i₁, h₁⟩ : Fin n) ≠ ⟨i₂, h₂⟩ := by
    intro h; exact Nat.ne_of_lt hlt (congrArg Fin.val h)
  cases a <;> cases b <;>
    · have hpair := registers.injective heq
      simp only [Prod.mk.injEq] at hpair
      exact hne hpair.1

/-- Action of a disjoint list of `OneWayToHiding` queries on a basis state `z`. -/
def layerAnswer {a b : ℕ} (O : OneWayToHiding.Oracle a b) :
    List (Fin a ⊕ Fin b ↪ Q) → (Q → Bool) → (Q → Bool)
  | [], z => z
  | w :: L, z => OneWayToHiding.answer w O (layerAnswer O L z)

theorem layerAnswer_involutive {a b : ℕ} (O : OneWayToHiding.Oracle a b)
    {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L) :
    Involutive (layerAnswer O L) := by
  have comm : ∀ (v : Fin a ⊕ Fin b ↪ Q) (M : List (Fin a ⊕ Fin b ↪ Q)),
      (∀ w ∈ M, ∀ i j, v i ≠ w j) → ∀ z,
      layerAnswer O M (OneWayToHiding.answer v O z) = OneWayToHiding.answer v O (layerAnswer O M z) := by
    intro v M hdisj
    induction M with
    | nil => intro z; rfl
    | cons w M ih =>
      intro z
      rw [layerAnswer, ih (fun u hu => hdisj u (.tail _ hu)), layerAnswer]
      have hvw : ∀ i j, v i ≠ w j := hdisj w (.head _)
      funext q
      by_cases hqv : ∃ k, v (.inr k) = q
      · obtain ⟨k, rfl⟩ := hqv
        have hne_w : ∀ k', w (.inr k') ≠ v (.inr k) := fun k' heq => hvw (.inr k) (.inr k') heq.symm
        rw [OneWayToHiding.answer_of_ne w O _ hne_w, OneWayToHiding.answer_output,
          OneWayToHiding.answer_output, OneWayToHiding.answer_of_ne w O _ hne_w,
          input_answer_of_disjoint (fun i j => (hvw j i).symm) O]
      · by_cases hqw : ∃ k', w (.inr k') = q
        · obtain ⟨k', rfl⟩ := hqw
          have hne_v : ∀ k, v (.inr k) ≠ w (.inr k') := fun k heq => hvw (.inr k) (.inr k') heq
          rw [OneWayToHiding.answer_output, OneWayToHiding.answer_of_ne v O _ hne_v,
            OneWayToHiding.answer_of_ne v O _ hne_v, OneWayToHiding.answer_output,
            input_answer_of_disjoint hvw O]
        · rw [OneWayToHiding.answer_of_ne w O _ (not_exists.1 hqw),
            OneWayToHiding.answer_of_ne v O _ (not_exists.1 hqv),
            OneWayToHiding.answer_of_ne v O _ (not_exists.1 hqv),
            OneWayToHiding.answer_of_ne w O _ (not_exists.1 hqw)]
  induction hL with
  | nil => intro z; rfl
  | @cons v M head _ ih =>
    intro z
    rw [layerAnswer, layerAnswer, comm v M head, OneWayToHiding.answer_involutive, ih]

theorem op_map_query_mulVec [Fintype Q] [DecidableEq Q] {a b : ℕ}
    (O side : OneWayToHiding.Oracle a b) {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L)
    (φ : Ket (Q → Bool)) :
    OneWayToHiding.Circuit.op O side (L.map OneWayToHiding.Operation.query) *ᵥ φ =
      fun z => φ (layerAnswer O L z) := by
  induction hL generalizing φ with
  | nil => simp [layerAnswer]
  | @cons v M head hM ih =>
    rw [List.map_cons, OneWayToHiding.Circuit.op_cons, ← mulVec_mulVec, ih]
    funext z
    rw [OneWayToHiding.Operation.op_query, basisMap_mulVec_of_involutive (OneWayToHiding.answer_involutive v O)]
    rfl

theorem layerAnswer_apply {a b : ℕ} (O : OneWayToHiding.Oracle a b)
    {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L) (z : Q → Bool) (q : Q) :
    (∀ w ∈ L, ∀ k, w (.inr k) ≠ q) → layerAnswer O L z q = z q := by
  induction hL with
  | nil => intro _; rfl
  | @cons v M head _ ih =>
    intro hne
    rw [layerAnswer, OneWayToHiding.answer_of_ne v O _ (hne v (.head _))]
    exact ih (fun w hw => hne w (.tail _ hw))

theorem layerAnswer_output {a b : ℕ} (O : OneWayToHiding.Oracle a b)
    {L : List (Fin a ⊕ Fin b ↪ Q)} (hL : IsLayer L) {w : Fin a ⊕ Fin b ↪ Q} (hw : w ∈ L)
    (k : Fin b) (z : Q → Bool) :
    layerAnswer O L z (w (.inr k)) = xor (z (w (.inr k))) (O (OneWayToHiding.input w z) k) := by
  have input_layer : ∀ {M : List (Fin a ⊕ Fin b ↪ Q)} (u₀ : Fin a ⊕ Fin b ↪ Q),
      (∀ u ∈ M, ∀ i j, u₀ i ≠ u j) → ∀ z, OneWayToHiding.input u₀ (layerAnswer O M z) = OneWayToHiding.input u₀ z := by
    intro M u₀ hdisj
    induction M with
    | nil => intro z; rfl
    | cons u M ih =>
      intro z
      rw [layerAnswer, input_answer_of_disjoint (fun i j => (hdisj u (.head _) j i).symm),
        ih (fun u' hu' => hdisj u' (.tail _ hu'))]
  induction hL with
  | nil => cases hw
  | @cons v M head hM ih =>
    rcases List.mem_cons.1 hw with rfl | hw'
    · rw [layerAnswer, OneWayToHiding.answer_output,
        layerAnswer_apply O hM z (w (.inr k)) (fun u hu k' heq => head u hu (.inr k) (.inr k') heq.symm),
        input_layer w head z]
    · have hne : ∀ k', v (.inr k') ≠ w (.inr k) := fun k' heq => head w hw' (.inr k') (.inr k) heq
      rw [layerAnswer, OneWayToHiding.answer_of_ne v O _ hne, ih hw']

theorem ketToBool_applyQueries [Fintype Q] [DecidableEq Q]
    (H : Bits (I.Query I.hash) → Bits (I.Answer I.hash))
    (side : OneWayToHiding.Oracle (queryWidth I) (answerWidth I))
    {n : ℕ} (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) (ψ : Ket (Bits Q)) :
    ketToBool (applyQueries H registers ψ) =
      OneWayToHiding.Circuit.op (encodeOracle I H) side
        ((compileQueryList (I := I) registers).map OneWayToHiding.Operation.query) *ᵥ ketToBool ψ := by
  have hL := isLayer_compileQueryList (I := I) registers
  funext z
  rw [op_map_query_mulVec (encodeOracle I H) side hL (ketToBool ψ)]
  simp only [ketToBool, applyQueries_apply]
  congr 1
  have harg : bitsToBool (answered H registers (bitsToBool.symm z)) =
      layerAnswer (encodeOracle I H) (compileQueryList (I := I) registers) z := by
    funext q
    by_cases hq : ∃ (j : Fin n) (y : I.Answer I.hash), registers (j, inr y) = q
    · obtain ⟨j, y, hreg⟩ := hq
      have hq_eq : q = queryEmbed (I := I) registers j (.inr (answerIndexEquiv I y)) := by
        simp [queryEmbed_inr, hreg]
      have hw_mem : queryEmbed (I := I) registers j ∈ compileQueryList (I := I) registers := by
        simp [compileQueryList]
      rw [hq_eq, layerAnswer_output (encodeOracle I H) hL hw_mem]
      simp only [bitsToBool_apply, answered, Pi.add_apply, bitToBool_add]
      have hreg' : queryEmbed (I := I) registers j (.inr (answerIndexEquiv I y)) = registers (j, inr y) := by
        simp [queryEmbed_inr]
      rw [hreg', registers.injective.extend_apply]
      simp only [Sum.elim_inr, bitsToBool_symm_apply, Equiv.apply_symm_apply]
      congr 1
      simp only [encodeOracle, encodeAnswer_apply, Equiv.symm_apply_apply]
      have hinp : queryInput registers (bitsToBool.symm z) j =
          (encodeQuery I).symm (OneWayToHiding.input (queryEmbed (I := I) registers j) z) := by
        funext p
        simp [encodeQuery_symm_apply, OneWayToHiding.input, queryEmbed_inl, queryInput, bitsToBool_symm_apply]
      rw [hinp]
    · push Not at hq
      have hne_L : ∀ w ∈ compileQueryList (I := I) registers, ∀ k, w (.inr k) ≠ q := by
        intro w hw k heq
        simp only [compileQueryList, List.mem_ofFn] at hw
        obtain ⟨j, rfl⟩ := hw
        have hreg : registers (j, inr ((answerIndexEquiv I).symm k)) = q := by
          rw [← heq]; simp [queryEmbed_inr]
        exact hq j ((answerIndexEquiv I).symm k) hreg
      rw [layerAnswer_apply (encodeOracle I H) hL z q hne_L]
      simp only [bitsToBool_apply, answered, Pi.add_apply]
      by_cases hrange : q ∈ Set.range registers
      · obtain ⟨⟨j, p | y⟩, hreg⟩ := hrange
        · rw [← hreg, registers.injective.extend_apply]
          simp [bitsToBool_symm_apply]
        · exact (hq j y hreg).elim
      · rw [Function.extend_apply' _ _ _ hrange]
        simp [bitsToBool_symm_apply]
  rw [← harg, Equiv.symm_apply_apply]

/-- Classical-wire-independent atomic instruction of a reversible `ShannonKEM` circuit. -/
inductive Atom (I : QuantumInterface) [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)]
    (W Q : Type) where
  | gate (controls : List W) (g : ShannonKEM.KEM.Gate Q)
  | query (w : Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q)
  | rename (control : W) (a b : Q)

/-- Symbolic inverse of an atomic instruction. -/
def Atom.inv : Atom I W Q → Atom I W Q
  | .gate controls g => .gate controls (gateInv g)
  | .query w => .query w
  | .rename c a b => .rename c a b

@[simp] theorem Atom.inv_inv (a : Atom I W Q) : a.inv.inv = a := by
  cases a with
  | gate controls g => simp [Atom.inv]
  | query w => rfl
  | rename c a b => rfl

/-- Uniform compilation of one `Atom` into a `OneWayToHiding.Operation` for fixed post-prelude `wires`. -/
def Atom.compile [DecidableEq Q] (wires : Bits W) :
    Atom I W Q → OneWayToHiding.Operation (queryWidth I) (answerWidth I) Q
  | .gate controls g =>
    if ∀ w ∈ controls, wires w = 1 then .gate (compileGate g) else .gate (idGate Q)
  | .query w => .query w
  | .rename c a b =>
    if wires c = 1 then .gate (swapGate a b) else .gate (idGate Q)

/-- Exact commutation of `Atom.compile` with `.inv`. -/
theorem Atom.compile_inv [DecidableEq Q] (wires : Bits W) (a : Atom I W Q) :
    (a.compile wires).inv = a.inv.compile wires := by
  cases a with
  | gate controls g =>
    simp only [Atom.compile, Atom.inv]
    split_ifs
    · exact compileGate_inv g
    · exact idGate_inv
  | query w => rfl
  | rename c x y =>
    simp only [Atom.compile, Atom.inv]
    split_ifs
    · exact swapGate_inv x y
    · exact idGate_inv

/-- Classical-wire-independent `Prices`-cost of an `Atom`. -/
def Atom.priceCost (p : Prices) : Atom I W Q → ℕ
  | .query _ => p.query
  | _ => 1

theorem Atom.cost_compile [DecidableEq Q] (p : Prices) (wires : Bits W) (a : Atom I W Q) :
    (a.compile wires).cost p = a.priceCost p := by
  cases a with
  | gate controls g => simp only [Atom.compile, Atom.priceCost]; split_ifs <;> rfl
  | query w => rfl
  | rename c x y => simp only [Atom.compile, Atom.priceCost]; split_ifs <;> rfl

theorem Atom.queries_compile [DecidableEq Q] (wires : Bits W) (a : Atom I W Q) :
    (a.compile wires).queries = match a with | .query _ => 1 | _ => 0 := by
  cases a with
  | gate controls g => simp only [Atom.compile]; split_ifs <;> rfl
  | query w => rfl
  | rename c x y => simp only [Atom.compile]; split_ifs <;> rfl

theorem Atom.compile_ne_access [DecidableEq Q] (wires : Bits W) (a : Atom I W Q) (m : Access Q) :
    a.compile wires ≠ .access m := by
  cases a with
  | gate controls g => simp only [Atom.compile]; split_ifs <;> simp
  | query w => simp [Atom.compile]
  | rename c x y => simp only [Atom.compile]; split_ifs <;> simp

/-- Lower a reversible instruction list to a classical-wire-independent list of `Atom`s. -/
def atomize : List (ShannonKEM.KEM.Instruction I W Q) → List (Atom I W Q)
  | [] => []
  | .gates layer _ :: rest => layer.map (fun g => Atom.gate g.1 g.2) ++ atomize rest
  | .queries _ registers :: rest => (compileQueryList (I := I) registers).map Atom.query ++ atomize rest
  | .rename w a b :: rest => Atom.rename w a b :: atomize rest
  | _ :: rest => atomize rest

theorem atomize_append (l₁ l₂ : List (ShannonKEM.KEM.Instruction I W Q)) :
    atomize (I := I) (l₁ ++ l₂) = atomize (I := I) l₁ ++ atomize (I := I) l₂ := by
  induction l₁ with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp [atomize, ih, List.append_assoc]

theorem no_access_map_compile [DecidableEq Q] (wires : Bits W) (L : List (Atom I W Q)) (m : Access Q) :
    OneWayToHiding.Operation.access m ∉ L.map (Atom.compile wires) := by
  intro hm
  obtain ⟨a, -, ha⟩ := List.mem_map.1 hm
  exact Atom.compile_ne_access wires a m ha

theorem memory_map_compile [DecidableEq Q] (wires : Bits W) (L : List (Atom I W Q)) :
    OneWayToHiding.Circuit.memory (L.map (Atom.compile wires)) = 0 := by
  unfold OneWayToHiding.Circuit.memory
  refine Finset.sum_eq_zero fun m hm => ?_
  simp only [List.mem_toFinset, List.mem_filterMap] at hm
  obtain ⟨o, ho, hmo⟩ := hm
  cases o with
  | access m' =>
    simp only [Option.some.injEq] at hmo
    subst hmo
    exact (no_access_map_compile wires L m' ho).elim
  | _ => simp at hmo

theorem inv_map_compile [DecidableEq Q] (wires : Bits W) (L : List (Atom I W Q)) :
    OneWayToHiding.Circuit.inv (L.map (Atom.compile wires)) =
      (L.map Atom.inv).reverse.map (Atom.compile wires) := by
  rw [OneWayToHiding.Circuit.inv, List.map_map, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => Atom.compile_inv wires a

theorem queries_map_gate [DecidableEq Q] (wires : Bits W)
    (layer : List (List W × ShannonKEM.KEM.Gate Q)) :
    OneWayToHiding.Circuit.queries
      ((layer.map fun g => Atom.gate (I := I) g.1 g.2).map (Atom.compile wires)) = 0 := by
  induction layer with
  | nil => rfl
  | cons g rest ih =>
    rw [List.map_cons, List.map_cons, OneWayToHiding.Circuit.queries_cons, Atom.queries_compile,
      zero_add, ih]

theorem queries_compileQueryList [DecidableEq Q] (wires : Bits W) {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) :
    OneWayToHiding.Circuit.queries
      (((compileQueryList (I := I) registers).map Atom.query).map (Atom.compile wires)) = n := by
  have hmap : ((compileQueryList (I := I) registers).map Atom.query).map (Atom.compile wires) =
      (compileQueryList (I := I) registers).map OneWayToHiding.Operation.query := by
    rw [List.map_map]; rfl
  rw [hmap]
  have h : ∀ L : List (Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q),
      OneWayToHiding.Circuit.queries (L.map OneWayToHiding.Operation.query) = L.length := by
    intro L; induction L with
    | nil => rfl
    | cons w L ih =>
      rw [List.map_cons, OneWayToHiding.Circuit.queries_cons, OneWayToHiding.Operation.queries, ih,
        List.length_cons, add_comm]
  rw [h, compileQueryList, List.length_ofFn]

theorem hasQueryDepth_compileQueryList {n : ℕ}
    (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q) :
    OneWayToHiding.Circuit.HasQueryDepth
      ((compileQueryList (I := I) registers).map OneWayToHiding.Operation.query) (min 1 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.min_zero, compileQueryList, List.ofFn_zero, List.map_nil]
    exact .gates rfl
  · rw [Nat.min_eq_left hn]
    exact .layer (isLayer_compileQueryList registers)

theorem hasQueryDepth_mono {a b : ℕ} {C : OneWayToHiding.Circuit a b Q} {d d' : ℕ}
    (h : C.HasQueryDepth d) (hle : d ≤ d') : C.HasQueryDepth d' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hempty : OneWayToHiding.Circuit.HasQueryDepth ([] : OneWayToHiding.Circuit a b Q) 1 := by
      have hL : IsLayer ([] : List (Fin a ⊕ Fin b ↪ Q)) := List.Pairwise.nil
      simpa using OneWayToHiding.Circuit.HasQueryDepth.layer hL
    simpa [Nat.add_assoc] using ih.append hempty

theorem queries_atomize [DecidableEq Q] (wires : Bits W)
    (l : List (ShannonKEM.KEM.Instruction I W Q)) (hrev : ∀ i ∈ l, i.Reversible) :
    OneWayToHiding.Circuit.queries ((atomize (I := I) l).map (Atom.compile wires)) =
      (l.map EitherKEM.Count.superpositions).sum := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    have hi := hrev i (.head _)
    have hrest := fun j hj => hrev j (.tail _ hj)
    cases i with
    | gates layer _ =>
      simp only [atomize, List.map_append, OneWayToHiding.Circuit.queries_append,
        queries_map_gate, zero_add, List.map_cons, List.sum_cons, EitherKEM.Count.superpositions]
      exact ih hrest
    | queries n registers =>
      simp only [atomize, List.map_append, OneWayToHiding.Circuit.queries_append,
        queries_compileQueryList, List.map_cons, List.sum_cons, EitherKEM.Count.superpositions]
      rw [ih hrest]
    | rename w a b =>
      simp only [atomize, List.map_cons, OneWayToHiding.Circuit.queries_cons, Atom.queries_compile,
        zero_add, List.sum_cons, EitherKEM.Count.superpositions]
      exact ih hrest
    | _ => exact hi.elim

theorem hasQueryDepth_atomize [DecidableEq Q] (wires : Bits W)
    (l : List (ShannonKEM.KEM.Instruction I W Q)) (hrev : ∀ i ∈ l, i.Reversible) :
    OneWayToHiding.Circuit.HasQueryDepth ((atomize (I := I) l).map (Atom.compile wires))
      (l.map fun i => min 1 (EitherKEM.Count.superpositions i)).sum := by
  induction l with
  | nil => exact .gates rfl
  | cons i rest ih =>
    have hi := hrev i (.head _)
    have hrest := fun j hj => hrev j (.tail _ hj)
    cases i with
    | gates layer _ =>
      simp only [atomize, List.map_append, List.map_cons, List.sum_cons, EitherKEM.Count.superpositions, Nat.min_zero]
      exact (OneWayToHiding.Circuit.HasQueryDepth.gates (queries_map_gate wires layer)).append (ih hrest)
    | queries n registers =>
      simp only [atomize, List.map_append, List.map_cons, List.sum_cons, EitherKEM.Count.superpositions]
      have hmap : ((compileQueryList (I := I) registers).map Atom.query).map (Atom.compile wires) =
          (compileQueryList (I := I) registers).map OneWayToHiding.Operation.query := by
        rw [List.map_map]; rfl
      rw [hmap]
      exact (hasQueryDepth_compileQueryList registers).append (ih hrest)
    | rename w a b =>
      have h1 : OneWayToHiding.Circuit.HasQueryDepth ([Atom.compile wires (Atom.rename (I := I) w a b)] :
          OneWayToHiding.Circuit (queryWidth I) (answerWidth I) Q) 0 :=
        .gates (by rw [OneWayToHiding.Circuit.queries_cons, OneWayToHiding.Circuit.queries_nil,
          Atom.queries_compile])
      have h2 := h1.append (ih hrest)
      change OneWayToHiding.Circuit.HasQueryDepth
        (Atom.compile wires (Atom.rename w a b) :: (atomize rest).map (Atom.compile wires))
        (0 + (rest.map fun i => min 1 (EitherKEM.Count.superpositions i)).sum)
      simpa only [List.singleton_append] using h2
    | _ => exact hi.elim

theorem cost_atomize_le [DecidableEq Q] (p : Prices) (wires : Bits W)
    (l : List (ShannonKEM.KEM.Instruction I W Q)) (hrev : ∀ i ∈ l, i.Reversible) :
    OneWayToHiding.Circuit.cost p ((atomize (I := I) l).map (Atom.compile wires)) ≤
      (l.map ShannonKEM.KEM.Instruction.gateCount).sum +
      (l.map EitherKEM.Count.steps).sum +
      (l.map EitherKEM.Count.superpositions).sum * p.query := by
  have hcost_gate : ∀ layer : List (List W × ShannonKEM.KEM.Gate Q),
      OneWayToHiding.Circuit.cost p ((layer.map fun g => Atom.gate (I := I) g.1 g.2).map (Atom.compile wires)) =
        layer.length := by
    intro layer; induction layer with
    | nil => rfl
    | cons g rest ih =>
      rw [List.map_cons, List.map_cons, OneWayToHiding.Circuit.cost_cons, Atom.cost_compile, ih,
        List.length_cons, add_comm]
      rfl
  have hcost_q : ∀ {n : ℕ} (registers : Fin n × (I.Query I.hash ⊕ I.Answer I.hash) ↪ Q),
      OneWayToHiding.Circuit.cost p (((compileQueryList (I := I) registers).map Atom.query).map (Atom.compile wires)) =
        n * p.query := by
    intro n registers
    have h : ∀ L : List (Fin (queryWidth I) ⊕ Fin (answerWidth I) ↪ Q),
        OneWayToHiding.Circuit.cost p ((L.map Atom.query).map (Atom.compile (I := I) (W := W) wires)) =
          L.length * p.query := by
      intro L; induction L with
      | nil => simp
      | cons w L ih =>
        rw [List.map_cons, List.map_cons, OneWayToHiding.Circuit.cost_cons, Atom.cost_compile, ih,
          List.length_cons, Nat.succ_mul, add_comm]
        rfl
    rw [h, compileQueryList, List.length_ofFn]
  induction l with
  | nil => simp [atomize]
  | cons i rest ih =>
    have hi := hrev i (.head _)
    have hrest := fun j hj => hrev j (.tail _ hj)
    cases i with
    | gates layer _ =>
      have h2 := ih hrest
      simp only [atomize, List.map_append, OneWayToHiding.Circuit.cost_append, hcost_gate,
        List.map_cons, List.sum_cons, ShannonKEM.KEM.Instruction.gateCount, EitherKEM.Count.steps,
        EitherKEM.Count.superpositions, zero_add]
      omega
    | queries n registers =>
      have h2 := ih hrest
      simp only [atomize, List.map_append, OneWayToHiding.Circuit.cost_append, hcost_q,
        List.map_cons, List.sum_cons, ShannonKEM.KEM.Instruction.gateCount, EitherKEM.Count.steps,
        EitherKEM.Count.superpositions, Nat.add_mul]
      omega
    | rename w a b =>
      have h2 := ih hrest
      simp only [atomize, List.map_cons, OneWayToHiding.Circuit.cost_cons, Atom.cost_compile,
        Atom.priceCost, List.sum_cons, ShannonKEM.KEM.Instruction.gateCount, EitherKEM.Count.steps,
        ShannonKEM.KEM.Instruction.classicalCost, EitherKEM.Count.superpositions, zero_add]
      omega
    | _ => exact hi.elim

theorem ketToBool_applyGates [Fintype Q] [DecidableEq Q]
    (O side : OneWayToHiding.Oracle (queryWidth I) (answerWidth I))
    (wires : Bits W) (layer : List (List W × ShannonKEM.KEM.Gate Q)) (ψ : Ket (Bits Q)) :
    ketToBool (applyGates wires layer ψ) =
      OneWayToHiding.Circuit.op O side
        ((layer.map fun g => Atom.gate (I := I) g.1 g.2).map (Atom.compile wires)) *ᵥ ketToBool ψ := by
  induction layer generalizing ψ with
  | nil => simp [applyGates]
  | cons g rest ih =>
    unfold applyGates at ih ⊢
    simp only [List.foldl_cons, List.map_cons, OneWayToHiding.Circuit.op_cons, ← mulVec_mulVec]
    split_ifs with hc
    · rw [ih]
      congr 1
      dsimp only [Atom.compile]
      rw [ite_eq_left hc]
      exact ketToBool_gate_apply O side g.2 ψ
    · rw [ih]
      congr 1
      dsimp only [Atom.compile]
      rw [ite_eq_right hc]
      exact (idGate_op_mulVec O side (ketToBool ψ)).symm

theorem mean_atomize [Fintype Q] [DecidableEq Q]
    (O : I.Oracles) (side : OneWayToHiding.Oracle (queryWidth I) (answerWidth I))
    (f : State W → ℝ) (tail : List (ShannonKEM.KEM.Instruction I W Q))
    (l : List (ShannonKEM.KEM.Instruction I W Q)) (hrev : ∀ i ∈ l, i.Reversible)
    (s : State W) (ψ : Ket (Bits Q)) :
    mean O f (l ++ tail) s ψ =
      mean O f tail s (ketOfBool (OneWayToHiding.Circuit.op (encodeOracle I (O I.hash)) side
        ((atomize (I := I) l).map (Atom.compile s.wires)) *ᵥ ketToBool ψ)) := by
  induction l generalizing ψ with
  | nil => simp [atomize]
  | cons i rest ih =>
    have hi := hrev i (.head _)
    have hrest := fun j hj => hrev j (.tail _ hj)
    cases i with
    | gates layer _ =>
      simp only [List.cons_append, mean_gates, atomize, List.map_append,
        OneWayToHiding.Circuit.op_append, ← mulVec_mulVec]
      rw [ih hrest, ketToBool_applyGates (I := I) (encodeOracle I (O I.hash)) side s.wires layer ψ]
    | queries n registers =>
      simp only [List.cons_append, mean_queries, atomize, List.map_append,
        OneWayToHiding.Circuit.op_append, ← mulVec_mulVec]
      rw [ih hrest]
      have hmap : ((compileQueryList (I := I) registers).map Atom.query).map (Atom.compile s.wires) =
          (compileQueryList (I := I) registers).map OneWayToHiding.Operation.query := by
        rw [List.map_map]; rfl
      rw [hmap, ketToBool_applyQueries (I := I) (O I.hash) side registers ψ]
    | rename w a b =>
      simp only [List.cons_append, mean_rename, atomize, List.map_cons,
        OneWayToHiding.Circuit.op_cons, ← mulVec_mulVec]
      rw [ih hrest]
      congr 3
      dsimp only [applyRename, Atom.compile]
      split_ifs with hw
      · rw [swapGate_op_mulVec]
        funext z
        simp [ketToBool, bitsToBool_symm_comp]
      · rw [idGate_op_mulVec]
    | _ => exact hi.elim

/-! ## Compiling a full `IsOneCircuit` `QuantumProgram` -/

/-- Witness data extracted from `E.IsOneCircuit`. -/
structure OneCircuitWitness {I : QuantumInterface} {In : Type} (E : QuantumProgram I In Unit) where
  steps : List (Step I.toInterface (In ⊕ E.Wire))
  circuit : List (ShannonKEM.KEM.Instruction I (In ⊕ E.Wire) E.Qubit)
  answer : E.Qubit
  reversible : ∀ i ∈ circuit, i.Reversible
  instructions_eq : E.instructions =
    steps.map .classical ++ circuit ++ [.measure 1 (fun _ => answer) fun _ => E.output ()]

/-- Every `E.IsOneCircuit` yields a `OneCircuitWitness E`. -/
def OneCircuitWitness.ofIsOneCircuit {I : QuantumInterface} {In : Type}
    {E : QuantumProgram I In Unit} (h : E.IsOneCircuit) : OneCircuitWitness E :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1, h.choose_spec.choose_spec.choose_spec.2⟩

/-- Compile the quantum phase of an `IsOneCircuit` program (for fixed post-prelude wires `wires`) into a
genuine `OneWayToHiding.Attacker` with zero QRAM and wires-independent circuit structure. -/
def compileAttacker {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    OneWayToHiding.Attacker (queryWidth I) (answerWidth I) where
  Qubit := E.Qubit
  circuit := (atomize (I := I) w.circuit).map (Atom.compile wires)
  output := w.answer

@[simp] theorem compileAttacker_output {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w wires).output = w.answer := rfl

@[simp] theorem compileAttacker_length {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w wires).circuit.length = (atomize (I := I) w.circuit).length := by
  simp [compileAttacker]

/-- **Zero QRAM:** the compiled `OneWayToHiding.Attacker` uses zero quantum random-access memory. -/
theorem compileAttacker_memory {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w wires).circuit.memory = 0 :=
  memory_map_compile wires (atomize (I := I) w.circuit)

/-- **Exact query count:** the compiled circuit makes exactly `(usage E).Q` queries. -/
theorem compileAttacker_queries {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w wires).circuit.queries = (EitherKEM.usage E).Q := by
  rw [compileAttacker, queries_atomize wires w.circuit w.reversible]
  simp only [EitherKEM.usage, w.instructions_eq, List.map_append, List.sum_append, List.map_map]
  have hsteps : (w.steps.map (fun s : Step I.toInterface (In ⊕ E.Wire) =>
      EitherKEM.Count.superpositions (ShannonKEM.KEM.Instruction.classical (Q := E.Qubit) s))).sum = 0 := by
    induction w.steps with
    | nil => rfl
    | cons s rest ih => simp [EitherKEM.Count.superpositions]
  change (w.circuit.map EitherKEM.Count.superpositions).sum =
    (w.steps.map (fun s => EitherKEM.Count.superpositions (ShannonKEM.KEM.Instruction.classical (Q := E.Qubit) s))).sum +
    (w.circuit.map EitherKEM.Count.superpositions).sum +
    ([ShannonKEM.KEM.Instruction.measure 1 (fun _ => w.answer) fun _ => E.output ()].map
      EitherKEM.Count.superpositions).sum
  rw [hsteps]
  simp [EitherKEM.Count.superpositions]

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
private theorem longestPhase_no_restart {W' Q' : Type}
    (weight : ShannonKEM.KEM.Instruction I W' Q' → ℕ)
    (l : List (ShannonKEM.KEM.Instruction I W' Q'))
    (hno : ∀ i ∈ l, i ≠ .restart) (d : ℕ) :
    longestPhase weight d l = d + (l.map weight).sum := by
  induction l generalizing d with
  | nil => simp [longestPhase]
  | cons i rest ih =>
    have hi : i ≠ .restart := hno i (.head _)
    have hrest : ∀ j ∈ rest, j ≠ .restart := fun j hj => hno j (.tail _ hj)
    cases i with
    | restart => exact (hi rfl).elim
    | _ =>
      simp only [longestPhase, List.map_cons, List.sum_cons, ih hrest (d + weight _)]
      omega

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
private theorem no_restart_of_witness {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) : ∀ i ∈ E.instructions, i ≠ .restart := by
  intro i hi
  rw [w.instructions_eq] at hi
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hi
  rcases hi with (⟨s, -, rfl⟩ | hc) | rfl
  · intro h; cases h
  · have hr := w.reversible i hc
    cases i with
    | restart => exact hr.elim
    | _ => intro h; cases h
  · intro h; cases h

/-- **Exact query depth:** the compiled circuit has query depth `(usage E).Δ`. -/
theorem compileAttacker_hasQueryDepth {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w wires).circuit.HasQueryDepth (EitherKEM.usage E).Δ := by
  have hΔ : (EitherKEM.usage E).Δ =
      (w.circuit.map fun i => min 1 (EitherKEM.Count.superpositions i)).sum := by
    unfold EitherKEM.usage
    rw [longestPhase_no_restart _ _ (no_restart_of_witness w), zero_add, w.instructions_eq]
    simp only [List.map_append, List.sum_append, List.map_map]
    have hsteps : (w.steps.map (fun s : Step I.toInterface (In ⊕ E.Wire) =>
        min 1 (EitherKEM.Count.superpositions (ShannonKEM.KEM.Instruction.classical (Q := E.Qubit) s)))).sum = 0 := by
      induction w.steps with
      | nil => rfl
      | cons s rest ih => simp [EitherKEM.Count.superpositions]
    change (w.steps.map (fun s => min 1 (EitherKEM.Count.superpositions
        (ShannonKEM.KEM.Instruction.classical (Q := E.Qubit) s)))).sum +
      (w.circuit.map fun i => min 1 (EitherKEM.Count.superpositions i)).sum +
      ([ShannonKEM.KEM.Instruction.measure 1 (fun _ => w.answer) fun _ => E.output ()].map
        fun i => min 1 (EitherKEM.Count.superpositions i)).sum = _
    rw [hsteps]
    simp [EitherKEM.Count.superpositions]
  rw [hΔ]
  exact hasQueryDepth_atomize wires w.circuit w.reversible

/-- The compiled circuit also has query depth `max 3 (usage E).Δ` (allowing `OneWayToHiding.Segments`
even when `(usage E).Δ ∈ {0, 1, 2}`). -/
theorem compileAttacker_hasQueryDepth_max3 {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w wires).circuit.HasQueryDepth (max 3 (EitherKEM.usage E).Δ) :=
  hasQueryDepth_mono (compileAttacker_hasQueryDepth w wires) (le_max_right 3 _)

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
/-- `(usage E).Δ ≤ E.depth` whenever `1 ≤ I.hashLayers`. -/
theorem usage_delta_le_depth {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (hL : 1 ≤ I.hashLayers) :
    (EitherKEM.usage E).Δ ≤ E.depth := by
  have hno := no_restart_of_witness w
  unfold EitherKEM.usage QuantumProgram.depth
  rw [longestPhase_no_restart _ _ hno, longestPhase_no_restart _ _ hno]
  simp only [zero_add]
  have hsum : ∀ l : List (ShannonKEM.KEM.Instruction I (In ⊕ E.Wire) E.Qubit),
      (l.map fun i => min 1 (EitherKEM.Count.superpositions i)).sum ≤
        (l.map ShannonKEM.KEM.Instruction.layers).sum := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : min 1 (EitherKEM.Count.superpositions i) ≤ i.layers := by
        cases i with
        | queries n _ => simp [EitherKEM.Count.superpositions, ShannonKEM.KEM.Instruction.layers]; omega
        | _ => simp [EitherKEM.Count.superpositions, ShannonKEM.KEM.Instruction.layers]
      omega
  exact hsum E.instructions

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
/-- Whenever an `IsOneCircuit` program makes at least one superposition query, its query depth is at least 1. -/
theorem one_le_delta_of_one_le_queries {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (hQ : 1 ≤ (EitherKEM.usage E).Q) :
    1 ≤ (EitherKEM.usage E).Δ := by
  have hno := no_restart_of_witness w
  unfold EitherKEM.usage at hQ ⊢
  rw [longestPhase_no_restart _ _ hno, zero_add]
  suffices h : ∀ l : List (ShannonKEM.KEM.Instruction I (In ⊕ E.Wire) E.Qubit),
      1 ≤ (l.map EitherKEM.Count.superpositions).sum →
      1 ≤ (l.map fun i => min 1 (EitherKEM.Count.superpositions i)).sum from h E.instructions hQ
  intro l
  induction l with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons]
    intro hsum
    by_cases hi : 1 ≤ EitherKEM.Count.superpositions i
    · have : min 1 (EitherKEM.Count.superpositions i) = 1 := Nat.min_eq_left hi
      omega
    · have hi0 : EitherKEM.Count.superpositions i = 0 := by omega
      have hrest := ih (by omega)
      omega

/-- **Cost upper bound** independent of `wires`:
`(compileAttacker w wires).circuit.cost p ≤ (usage E).g + (usage E).steps + (usage E).Q * p.query`. -/
theorem compileAttacker_cost_le {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) (p : Prices) :
    (compileAttacker (I := I) w wires).circuit.cost p ≤
      (EitherKEM.usage E).g + (EitherKEM.usage E).steps + (EitherKEM.usage E).Q * p.query := by
  refine (cost_atomize_le p wires w.circuit w.reversible).trans ?_
  have hQ : (w.circuit.map EitherKEM.Count.superpositions).sum = (EitherKEM.usage E).Q := by
    rw [← queries_atomize (I := I) wires w.circuit w.reversible]
    exact compileAttacker_queries w wires
  have hg : (w.circuit.map ShannonKEM.KEM.Instruction.gateCount).sum ≤ (EitherKEM.usage E).g := by
    simp only [EitherKEM.usage, QuantumProgram.gates, w.instructions_eq, List.map_append, List.sum_append]
    omega
  have hs : (w.circuit.map EitherKEM.Count.steps).sum ≤ (EitherKEM.usage E).steps := by
    simp only [EitherKEM.usage, w.instructions_eq, List.map_append, List.sum_append]
    omega
  rw [hQ]
  omega

/-- Uniform three-runs cost upper bound independent of `wires`. -/
def uniformThreeRunsBound (u : EitherKEM.Usage) (p : Prices) (d : ℕ) : ℝ :=
  3 * ((u.g + u.steps + u.Q * p.query + u.Q * (p.test + 5) + 2 : ℕ) +
    (d : ℝ) ^ (1 / 3 : ℝ) * (p.query + p.side + p.test + 6))

theorem compileAttacker_threeRuns_le {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (wires : Bits (In ⊕ E.Wire)) (p : Prices) (d : ℕ) :
    (compileAttacker (I := I) w wires).threeRuns p d ≤
      uniformThreeRunsBound (EitherKEM.usage E) p d := by
  unfold OneWayToHiding.Attacker.threeRuns OneWayToHiding.Attacker.run uniformThreeRunsBound
  have hQ := compileAttacker_queries (I := I) w wires
  have hc := compileAttacker_cost_le (I := I) w wires p
  rw [hQ]
  have hrun : (compileAttacker (I := I) w wires).circuit.cost p +
      (EitherKEM.usage E).Q * (1 * p.test + 5) + 2 ≤
      (EitherKEM.usage E).g + (EitherKEM.usage E).steps + (EitherKEM.usage E).Q * p.query +
        (EitherKEM.usage E).Q * (p.test + 5) + 2 := by
    simp only [one_mul]; omega
  have hrunR : (((compileAttacker (I := I) w wires).circuit.cost p +
      (EitherKEM.usage E).Q * (1 * p.test + 5) + 2 : ℕ) : ℝ) ≤
      (((EitherKEM.usage E).g + (EitherKEM.usage E).steps + (EitherKEM.usage E).Q * p.query +
        (EitherKEM.usage E).Q * (p.test + 5) + 2 : ℕ) : ℝ) := by exact_mod_cast hrun
  linarith

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
private theorem mean_steps_map [Fintype Q] [DecidableEq Q]
    (O : I.Oracles) (f : State W → ℝ) (steps : List (Step I.toInterface W))
    (tail : List (ShannonKEM.KEM.Instruction I W Q)) (s : State W) (ψ : Ket (Bits Q)) :
    mean O f (steps.map .classical ++ tail) s ψ =
      mean O f tail (steps.foldl (Step.run O) s) ψ := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih => exact ih (Step.run O s step)

/-- **Exact Hilbert-space acceptance equality** for the quantum phase starting from any post-prelude state `s`. -/
theorem compileAttacker_accepts_eq_mean {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (O : I.Oracles)
    (side : OneWayToHiding.Oracle (queryWidth I) (answerWidth I))
    (s : State (In ⊕ E.Wire)) :
    (compileAttacker (I := I) w s.wires).accepts zeros (encodeOracle I (O I.hash)) side =
      mean O (fun s' => if s'.wires ∘ E.output = fun _ => 1 then 1 else 0)
        (w.circuit ++ [.measure 1 (fun _ => w.answer) fun _ => E.output ()]) s zeroState := by
  rw [mean_atomize (I := I) O side _ _ w.circuit w.reversible s zeroState, ketToBool_zeroState]
  set φ := OneWayToHiding.Circuit.op (encodeOracle I (O I.hash)) side
    ((atomize (I := I) w.circuit).map (Atom.compile s.wires)) *ᵥ zeros
  have hmeas : mean O (fun s' => if s'.wires ∘ E.output = fun _ => 1 then 1 else 0)
      [.measure 1 (fun _ => w.answer) fun _ => E.output ()] s (ketOfBool φ) =
      outcomeProb φ (fun z => z w.answer = true) := by
    simp only [mean_measure, mean_nil]
    have hwrite (x : Bits (Fin 1)) :
        ((s.write (fun _ : Fin 1 => E.output ()) x).wires ∘ E.output = fun _ => 1) ↔
        x = fun _ => 1 := by
      have hinj : Function.Injective (fun _ : Fin 1 => E.output ()) :=
        fun a b _ => Subsingleton.elim a b
      constructor
      · intro h
        funext i
        have h0 := congrFun h ()
        simp only [Function.comp_apply, State.write] at h0
        have hext : Function.extend (fun _ : Fin 1 => E.output ()) x s.wires (E.output ()) = x 0 :=
          hinj.extend_apply x s.wires 0
        rw [Subsingleton.elim i 0, ← hext]
        exact h0
      · intro h
        subst h
        funext u
        have hu : u = () := Subsingleton.elim u ()
        subst hu
        simp only [Function.comp_apply, State.write]
        exact hinj.extend_apply (fun _ : Fin 1 => (1 : Bit)) s.wires 0
    rw [Finset.sum_eq_single (fun _ : Fin 1 => (1 : Bit))
      (fun x _ hx => by rw [ite_eq_right (mt (hwrite x).1 hx), mul_zero]) (by simp)]
    rw [ite_eq_left ((hwrite _).2 rfl), mul_one]
    unfold normSq collapse outcomeProb
    rw [← bitsToBool.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcond : (bitsToBool.symm z ∘ (fun _ : Fin 1 => w.answer) = fun _ => 1) ↔ z w.answer = true := by
      constructor
      · intro h
        have h0 := congrFun h 0
        simp only [Function.comp_apply, bitsToBool_symm_apply] at h0
        have := congrArg bitToBool h0
        simpa using this
      · intro h
        funext i
        simp [bitsToBool_symm_apply, h]
    by_cases hc : z w.answer = true
    · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc]; simp [ketOfBool]
    · rw [ite_eq_right (mt hcond.1 hc), ite_eq_right hc]; simp
  exact hmeas.symm

/-- **Full-program exact Hilbert-space equality** for any `IsOneCircuit` program `E`. -/
theorem accepts_eq_compileAttacker {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (O : I.Oracles) (x : Bits In)
    (side : OneWayToHiding.Oracle (queryWidth I) (answerWidth I)) :
    E.accepts O x =
      (compileAttacker (I := I) w (w.steps.foldl (Step.run O) (.start x)).wires).accepts
        zeros (encodeOracle I (O I.hash)) side := by
  unfold QuantumProgram.accepts QuantumProgram.prob
  rw [w.instructions_eq, List.append_assoc, mean_steps_map]
  have hfn : (fun s : State (In ⊕ E.Wire) => @ite ℝ (s.wires ∘ E.output = fun _ => 1)
        (Classical.propDecidable _) 1 0) =
      (fun s' : State (In ⊕ E.Wire) => if s'.wires ∘ E.output = fun _ => 1 then 1 else 0) :=
    funext fun s => by by_cases h : s.wires ∘ E.output = fun _ => 1 <;> simp [h]
  exact (congrArg (fun f => mean O f _ _ _) hfn).trans
    (compileAttacker_accepts_eq_mean (I := I) w O side _).symm

/-! ## Classical prelude stop detector -/

/-- First classical query in `steps` that lies in `Y`, if any. -/
def classicalStop {I : QuantumInterface} {W : Type} (O : I.Oracles) (Y : EitherKEM.QuerySet I) :
    List (Step I.toInterface W) → State W → Option (EitherKEM.Stop I)
  | [], _ => none
  | .ask k query answer :: rest, s =>
    if Y k (s.wires ∘ query) then some ⟨false, k, s.wires ∘ query⟩
    else classicalStop O Y rest (Step.run O s (.ask k query answer))
  | step :: rest, s => classicalStop O Y rest (Step.run O s step)

/-- Deterministic list of all classical queries made by `steps` running with oracle `O`. -/
def askedSteps {I : QuantumInterface} {W : Type} (O : I.Oracles) :
    List (Step I.toInterface W) → State W → List (EitherKEM.Stop I)
  | [], _ => []
  | .ask k query answer :: rest, s =>
    ⟨false, k, s.wires ∘ query⟩ :: askedSteps O rest (Step.run O s (.ask k query answer))
  | step :: rest, s => askedSteps O rest (Step.run O s step)

theorem mem_askedSteps_of_classicalStop {I : QuantumInterface} {W : Type}
    (O : I.Oracles) (Y : EitherKEM.QuerySet I) (steps : List (Step I.toInterface W)) (s : State W)
    {q : EitherKEM.Stop I} (h : classicalStop O Y steps s = some q) :
    q ∈ askedSteps O steps s ∧ Y.Has q := by
  induction steps generalizing s with
  | nil => simp [classicalStop] at h
  | cons step rest ih =>
    cases step with
    | ask k query answer =>
      simp only [classicalStop] at h
      split_ifs at h with hy
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨.head _, hy⟩
      · obtain ⟨hmem, hY⟩ := ih _ h
        exact ⟨.tail _ hmem, hY⟩
    | _ => exact ih _ h

theorem length_askedSteps_eq {I : QuantumInterface} {W Q : Type} (O : I.Oracles)
    (steps : List (Step I.toInterface W)) (s : State W) :
    (askedSteps O steps s).length =
      ((steps.map (ShannonKEM.KEM.Instruction.classical (Q := Q))).map
        fun i => EitherKEM.Count.hashes i + EitherKEM.Count.decapsulations i).sum := by
  induction steps generalizing s with
  | nil => simp [askedSteps]
  | cons step rest ih =>
    cases step with
    | ask k query answer =>
      simp only [askedSteps, List.length_cons, List.map_cons, List.sum_cons,
        EitherKEM.Count.hashes, EitherKEM.Count.decapsulations, ih]
      split_ifs <;> omega
    | _ => simp [askedSteps, EitherKEM.Count.hashes, EitherKEM.Count.decapsulations, ih]

/-- If `classicalStop O Y steps s = none`, then any oracle `O'` agreeing with `O` outside `Y`
produces the exact same post-prelude classical state. -/
theorem foldl_run_eq_of_classicalStop_none {I : QuantumInterface} {W : Type}
    {O O' : I.Oracles} {Y : EitherKEM.QuerySet I}
    (agree : ∀ k q, ¬ Y k q → O' k q = O k q)
    (steps : List (Step I.toInterface W)) (s : State W)
    (hnone : classicalStop O Y steps s = none) :
    steps.foldl (Step.run O') s = steps.foldl (Step.run O) s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | ask k query answer =>
      simp only [classicalStop] at hnone
      by_cases hy : Y k (s.wires ∘ query)
      · simp [hy] at hnone
      · rw [ite_eq_right hy] at hnone
        simp only [List.foldl_cons, Step.run, agree k (s.wires ∘ query) hy]
        exact ih _ hnone
    | _ => exact ih _ hnone

/-- `classicalStop` depends only on `O` outside `Y`. -/
theorem classicalStop_congr {I : QuantumInterface} {W : Type}
    {O O' : I.Oracles} {Y : EitherKEM.QuerySet I}
    (agree : ∀ k q, ¬ Y k q → O' k q = O k q)
    (steps : List (Step I.toInterface W)) (s : State W) :
    classicalStop O' Y steps s = classicalStop O Y steps s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | ask k query answer =>
      simp only [classicalStop]
      split_ifs with hy
      · rfl
      · simp only [Step.run, agree k (s.wires ∘ query) hy]
        exact ih _
    | _ => exact ih _

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
/-- Whenever `classicalStop O Y steps s = some q`, the punctured run of `steps.map .classical ++ tail`
already stops at `q` with probability 1 (for any weight `w` with `0 ≤ w`). -/
theorem classicalStop_le_punctured [Fintype Q] [DecidableEq Q]
    (O : I.Oracles) (Y : EitherKEM.QuerySet I) (w : EitherKEM.Stop I → ℝ)
    (hw0 : ∀ q, 0 ≤ w q) (steps : List (Step I.toInterface W))
    (tail : List (ShannonKEM.KEM.Instruction I W Q)) (s : State W) (ψ : Ket (Bits Q)) :
    (match classicalStop O Y steps s with
      | some q => normSq ψ * w q
      | none => 0) ≤
      EitherKEM.Punctured.punctured O Y.Has (fun _ => 0) w (steps.map .classical ++ tail) s ψ := by
  induction steps generalizing s with
  | nil =>
    simp only [classicalStop, List.map_nil, List.nil_append]
    exact EitherKEM.Punctured.punctured_nonneg O Y.Has tail s ψ (fun _ => le_rfl) hw0
  | cons step rest ih =>
    simp only [List.map_cons, List.cons_append, EitherKEM.Punctured.punctured]
    cases step with
    | ask k query answer =>
      simp only [classicalStop]
      split_ifs with hy
      · have hcaught : EitherKEM.Punctured.caught Y.Has w s (.classical (.ask k query answer)) ψ =
            normSq ψ * w ⟨false, k, s.wires ∘ query⟩ := by
          unfold EitherKEM.Punctured.caught EitherKEM.Punctured.check EitherKEM.Punctured.asked normSq
          simp [hy, Finset.sum_mul]
        rw [hcaught]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          EitherKEM.Punctured.punctured_nonneg O Y.Has _ _ _ (fun _ => le_rfl) hw0)
      · have hcaught : EitherKEM.Punctured.caught Y.Has w s (.classical (.ask k query answer)) ψ = 0 := by
          unfold EitherKEM.Punctured.caught EitherKEM.Punctured.check EitherKEM.Punctured.asked
          simp [hy]
        have hpass : EitherKEM.Punctured.passed Y.Has s (.classical (.ask k query answer)) ψ = ψ := by
          funext z
          unfold EitherKEM.Punctured.passed EitherKEM.Punctured.check EitherKEM.Punctured.asked
          simp [hy]
        rw [hcaught, zero_add, hpass]
        simp only [EitherKEM.Punctured.nextState, EitherKEM.Punctured.nextKet]
        exact (ih (Step.run O s (.ask k query answer))).trans_eq (EitherKEM.Punctured.sum_one_outcome _).symm
    | gate op a b res =>
      have hc : EitherKEM.Punctured.caught Y.Has w s (.classical (.gate op a b res)) ψ = 0 := by
        unfold EitherKEM.Punctured.caught EitherKEM.Punctured.check EitherKEM.Punctured.asked; simp
      have hp : EitherKEM.Punctured.passed Y.Has s (.classical (.gate op a b res)) ψ = ψ := by
        funext z; unfold EitherKEM.Punctured.passed EitherKEM.Punctured.check EitherKEM.Punctured.asked; simp
      rw [hc, zero_add, hp]
      simp only [classicalStop, EitherKEM.Punctured.nextState, EitherKEM.Punctured.nextKet]
      exact (ih _).trans_eq (EitherKEM.Punctured.sum_one_outcome _).symm
    | load m addr word =>
      have hc : EitherKEM.Punctured.caught Y.Has w s (.classical (.load m addr word)) ψ = 0 := by
        unfold EitherKEM.Punctured.caught EitherKEM.Punctured.check EitherKEM.Punctured.asked; simp
      have hp : EitherKEM.Punctured.passed Y.Has s (.classical (.load m addr word)) ψ = ψ := by
        funext z; unfold EitherKEM.Punctured.passed EitherKEM.Punctured.check EitherKEM.Punctured.asked; simp
      rw [hc, zero_add, hp]
      simp only [classicalStop, EitherKEM.Punctured.nextState, EitherKEM.Punctured.nextKet]
      exact (ih _).trans_eq (EitherKEM.Punctured.sum_one_outcome _).symm
    | store m addr word =>
      have hc : EitherKEM.Punctured.caught Y.Has w s (.classical (.store m addr word)) ψ = 0 := by
        unfold EitherKEM.Punctured.caught EitherKEM.Punctured.check EitherKEM.Punctured.asked; simp
      have hp : EitherKEM.Punctured.passed Y.Has s (.classical (.store m addr word)) ψ = ψ := by
        funext z; unfold EitherKEM.Punctured.passed EitherKEM.Punctured.check EitherKEM.Punctured.asked; simp
      rw [hc, zero_add, hp]
      simp only [classicalStop, EitherKEM.Punctured.nextState, EitherKEM.Punctured.nextKet]
      exact (ih _).trans_eq (EitherKEM.Punctured.sum_one_outcome _).symm

omit [Fintype (I.Query I.hash)] [Fintype (I.Answer I.hash)] in
/-- Indicator of a classical prelude stop is bounded by `EitherKEM.stopsAt E O Y x (fun _ => True)`. -/
theorem classicalStop_indicator_le_stopsAt {In : Type} {E : QuantumProgram I In Unit}
    (w : OneCircuitWitness E) (O : I.Oracles) (Y : EitherKEM.QuerySet I) (x : Bits In) :
    (if (classicalStop O Y w.steps (.start x)).isSome then (1 : ℝ) else 0) ≤
      EitherKEM.stopsAt E O Y x (fun _ => True) := by
  rw [EitherKEM.stopsAt_eq, w.instructions_eq, List.append_assoc]
  have h := classicalStop_le_punctured O Y (fun _ => if True then (1 : ℝ) else 0)
    (fun _ => by simp) w.steps (w.circuit ++ [.measure 1 (fun _ => w.answer) fun _ => E.output ()])
    (.start x) zeroState
  rw [normSq_zeroState] at h
  cases hc : classicalStop O Y w.steps (.start x) with
  | none => simpa [hc] using h
  | some q => simpa [hc] using h

end Compiler
end Bridges.OneCircuit

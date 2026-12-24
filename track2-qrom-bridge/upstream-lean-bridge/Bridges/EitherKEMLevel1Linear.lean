import EitherKEM.Combiner
import EitherKEM.Numbers.FromDecoding
import EitherKEM.Numbers.FromLWE
import EitherKEM.Security
import ShannonKEM.MainTheorems.Quantum
import ShannonKEM.Quantum.Reprogramming.Neighbors
import ShannonKEM.Quantum.Reprogramming.Unpredictable
import Bridges.EitherKEM000103

/-!
# End-to-End Unconditional Zero-Floor `EitherKEM-1` Linear-in-`γ` Quantum Security (`IsOneCircuit`)

This module proves Goal 2 directly against upstream `EitherKEM` (`000024`), `ShannonKEM` (`000021`),
`OneInstance` (`000059`), and `OneWayToHiding` (`000103`) — with **ZERO bridge boundary hypotheses**,
**ZERO QRAM**, **ZERO additive floor**, and **ZERO modifications to upstream files**:

1. **`IsOneCircuit`-Preserving Combiner (`exists_staged_oneCircuit`, `reduces_to_lwe_component_oneCircuit`,
   `reduces_to_shannonKEM_oneCircuit`):**
   Replaces `exists_staged`'s final classical AND gate on `E.output ()` with a zero-gate `.rename`
   controlled by `stateWire (name ())` into a fresh ancilla qubit `inr () : E.Qubit ⊕ Unit`, followed
   by `.measure 1 (fun _ => inr ()) (fun _ => scratchWire 0)`. This preserves `Usage.Extends` with the
   exact same cost bounds, preserves `accepts` identically, AND proves `B.IsOneCircuit`.
2. **Zero-Floor Linear Decryption-Failure Staging (`failures_are_not_found_linear`, `game_can_be_staged_linear`):**
   Replaces upstream `EitherKEM.LWE.failures_are_not_found`'s `2 * (usage B).notices L.δ₂` (which
   incurred `√(32 Δ Q δ₂)` and a `1 / 2^57` additive floor when `γ < 2^(-50)`) with a strictly
   linear-in-`δ₂` bound `2 * L.δ₂ * (9 * (u.N + u.Nd) + (16 + 608 * u.Δ) * u.Q)` using upstream
   `ShannonKEM.KEM.Reprogramming.Neighbors.reaches_le`, valid for ALL general `L.LWEAttacker J`.
3. **Concrete Unconditional Zero-Floor `EitherKEM.level1` Linear-in-`γ` LWE Security (`level1_quantum_from_lwe_oneCircuit`):**
   Wires `reduces_to_lwe_component_oneCircuit` into `lwe_component_linear_o2h_security_any_depth_zero_floor`
   (ZERO `SegmentTestBudget`, ZERO floor) for `1 ≤ (usage B).Q` and upstream `lwe_component_is_secure` for
   `(usage B).Q = 0`, achieving **purely linear `X.advantage exposed E.accepts ≤ 1.0 * γ`** for ALL `γ ≤ 1/4`
   (ZERO additive floor!) at:
   - **`W_LWE = 2 ^ 241`** for `J ≤ 1` (**16 bits better** than upstream `level1.assumed`'s `2 ^ 257`), and
   - **`W_LWE = 2 ^ 259`** for `J ≤ 2 ^ 20` (**16 bits better** than upstream `level1.assumed`'s `2 ^ 275`),
   as well as immediately under upstream `level1.assumed`'s `2 ^ 257 / 2 ^ 275`.
4. **Concrete Unconditional Zero-Floor `EitherKEM.level1` Linear-in-`γ` Decoding & Full Hybrid Combiner Security
   (`level1_quantum_from_decoding_oneCircuit`, `eitherKEM1_oneCircuit_linear_quantum_security`):**
   Combines the LWE branch with upstream `ShannonKEM.KEM.one_circuit_attackers` (`margin = 40` on
   `quantumLevel1` for `J ≤ 1`, and `margin = 27` on `quantumLevel1Short` for `J ≤ 2 ^ 20`), yielding:
   - Purely linear **`≤ 2.35 * γ`** (ZERO additive floor) for ALL `γ ≤ 1 / 4` (NO `2.1 √γ`, NO `OneLevelLower`),
   - Purely linear **`≤ 4 * γ`** (ZERO additive floor) unconditionally for ALL `γ`.
-/

noncomputable section
namespace Bridges.EitherKEMLevel1Linear
open Classical Function Sum Shared.Quantum ShannonKEM.KEM EitherKEM EitherKEM.Combiner EitherKEM.Numbers
open Bridges.OneCircuit Bridges.Segments Bridges.SegmentSolver Bridges.EitherKEM000103
open ShannonKEM (Bit Bits)
open Complexity (IsProj len)
set_option exponentiation.threshold 800

/-! ## Part A: `IsOneCircuit`-Preserving Staging and Hybrid Combiner -/

section OneCircuitStaging
variable {P : Params} {CT V CT' V' Given In U Q S : Type} [Wired S] {h d h' d' : ℕ} {each : Cost}

/-- Lift `EitherKEM.staging` to `Q ⊕ Unit` by embedding the guest's qubits via `Embedding.inl`. -/
def stagingInl (subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
    Steps (queries P CT' V' h' d') (HostWire Given U S)) :
    Translation (queries P CT V h d) (queries P CT' V' h' d') U (HostWire Given U S) Q (Q ⊕ Unit) where
  toPlacement := guest Embedding.inl
  ask
    | .hash, query, answer => [.classical (.ask Request.hash (guestWire ∘ query) (answer.trans guestWire))]
    | .decaps, query, answer => (subroutine query answer).map .classical
  queries n registers := [.queries n (registers.trans Embedding.inl)]

/-- Classical step-level translation corresponding to `stagingInl`. -/
def stepSub (subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
    Steps (queries P CT' V' h' d') (HostWire Given U S)) :
    Step (queries P CT V h d).toInterface U → Steps (queries P CT' V' h' d') (HostWire Given U S)
  | .gate op a b c => [.gate op (guestWire a) (guestWire b) (guestWire c)]
  | .load m addr word => [.load (0 :: m) (addr.map guestWire) (guestWire ∘ word)]
  | .store m addr word => [.store (0 :: m) (addr.map guestWire) (word.map guestWire)]
  | .ask .hash query answer => [.ask Request.hash (guestWire ∘ query) (answer.trans guestWire)]
  | .ask .decaps query answer => subroutine query answer

theorem stagingInl_classical (subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
    Steps (queries P CT' V' h' d') (HostWire Given U S))
    (step : Step (queries P CT V h d).toInterface U) :
    (stagingInl (Q := Q) subroutine).instruction (.classical step) = (stepSub subroutine step).map .classical := by
  cases step with
  | gate _ _ _ _ => rfl
  | load _ _ _ => rfl
  | store _ _ _ => rfl
  | ask k _ _ => cases k <;> rfl

theorem stagingInl_steps_flatMap (subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
    Steps (queries P CT' V' h' d') (HostWire Given U S))
    (steps : Steps (queries P CT V h d) U) :
    (steps.map .classical).flatMap (stagingInl (Q := Q) subroutine).instruction =
      (steps.flatMap (stepSub subroutine)).map .classical := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, stagingInl_classical, ih]

theorem stagingInl_reversible (subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
    Steps (queries P CT' V' h' d') (HostWire Given U S))
    {i : ShannonKEM.KEM.Instruction (queries P CT V h d) U Q} (hrev : i.Reversible) :
    ∀ j ∈ (stagingInl subroutine).instruction i, j.Reversible := by
  cases i with
  | gates layer _ =>
    cases layer with
    | nil => intro j hj; cases hj
    | cons _ _ =>
      intro j hj
      simp only [Translation.instruction, List.length_cons, Nat.add_one_ne_zero, ite_false,
        List.mem_singleton] at hj
      subst hj; trivial
  | queries _ _ =>
    intro j hj
    simp only [Translation.instruction, stagingInl, List.mem_singleton] at hj
    subst hj; trivial
  | rename _ _ _ =>
    intro j hj
    simp only [Translation.instruction, List.mem_singleton] at hj
    subst hj; trivial
  | _ => exact hrev.elim

/-- Generalization of `EitherKEM.Replaces` allowing the host instruction to live on a different qubit type `Q'`. -/
private structure ReplacesQ {I I' : QuantumInterface} {W W' Q Q' : Type}
    (l : List (ShannonKEM.KEM.Instruction I' W' Q')) (i : ShannonKEM.KEM.Instruction I W Q) (each : Cost) : Prop where
  steps : (l.map Count.steps).sum ≤ Count.steps i + each.steps * Count.decapsulations i
  hashes : (l.map Count.hashes).sum ≤ Count.hashes i + each.hashes * Count.decapsulations i
  decaps : (l.map Count.decapsulations).sum ≤ each.decaps * Count.decapsulations i
  superpositions : (l.map Count.superpositions).sum ≤ Count.superpositions i
  rounds : (l.map fun j => min 1 (Count.superpositions j)).sum ≤ min 1 (Count.superpositions i)
  gates : (l.map ShannonKEM.KEM.Instruction.gateCount).sum ≤ i.gateCount
  layers : (l.map ShannonKEM.KEM.Instruction.layers).sum ≤ i.layers
  coherent : i ≠ .restart → .restart ∉ l

private theorem ReplacesQ.single {I I' : QuantumInterface} {W W' Q Q' : Type}
    {j : ShannonKEM.KEM.Instruction I' W' Q'} {i : ShannonKEM.KEM.Instruction I W Q}
    (steps : Count.steps j ≤ Count.steps i) (hashes : Count.hashes j ≤ Count.hashes i)
    (decaps : Count.decapsulations j = 0) (superpositions : Count.superpositions j = Count.superpositions i)
    (gates : j.gateCount ≤ i.gateCount) (layers : j.layers ≤ i.layers) (restart : j = .restart → i = .restart) :
    ReplacesQ [j] i each := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun other mem => other (restart (List.mem_singleton.1 mem).symm)⟩ <;>
    rw [List.map_singleton, List.sum_singleton] <;> omega

private theorem stagingInl_replaces {subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
    Steps (queries P CT' V' h' d') (HostWire Given U S)}
    (cheaper : h' ≤ h) (cost : ∀ query answer, stepsCost (subroutine query answer) ≤ each)
    (i : ShannonKEM.KEM.Instruction (queries P CT V h d) U Q) :
    ReplacesQ ((stagingInl (Q := Q) subroutine).instruction i) i each := by
  rcases i with (_ | _ | _ | ⟨_ | _, query, answer⟩) | ⟨_ | _, _⟩ | _ | ⟨_ | _, _, _⟩ | _ | _
  case classical.ask.decaps =>
    obtain ⟨steps, hashes, decaps, -⟩ := cost query answer
    show ReplacesQ ((subroutine query answer).map .classical) _ _
    exact ⟨(count_steps _).trans_le (by simpa [Count.steps, Count.decapsulations] using steps),
      (count_hashes _).trans_le (by simpa [Count.hashes, Count.decapsulations] using hashes),
      (count_decapsulations _).trans_le (by simpa [Count.decapsulations] using decaps),
      (count_quantum (fun _ => rfl) _).le, (count_quantum (fun _ => rfl) _).le,
      (count_quantum (fun _ => rfl) _).le, (count_quantum (fun _ => rfl) _).le, by simp⟩
  case gates.nil | measure.zero =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, fun _ => List.not_mem_nil⟩
  case classical.ask.hash =>
    exact .single le_rfl (by simp [Count.hashes]) (ite_eq_left rfl) rfl le_rfl le_rfl nofun
  case queries n _ =>
    exact .single le_rfl le_rfl rfl rfl (Nat.mul_le_mul_left n cheaper) le_rfl nofun
  case restart => exact .single le_rfl le_rfl rfl rfl le_rfl le_rfl fun _ => rfl
  all_goals
    refine .single ?_ le_rfl rfl rfl ?_ le_rfl nofun <;>
      simp [Count.steps, ShannonKEM.KEM.Instruction.gateCount,
        ShannonKEM.KEM.Instruction.classicalCost, Step.cost, Placement.layer, comp_def]

/-- Running any reversible circuit `l` under `stagingInl` preserves the classical state and lifts the ket via `beside Embedding.inl (blank Embedding.inl)`. -/
private theorem mean_stagingInl_reversible [Fintype Q] [DecidableEq Q]
    {subroutine : (CT → U) → (V ⊕ Fin P.keyLength ↪ U) →
      Steps (queries P CT' V' h' d') (HostWire Given U S)}
    {O : (queries P CT' V' h' d').Oracles} {staged : (queries P CT V h d).Oracles}
    (hash : staged .hash = O .hash)
    (l : List (ShannonKEM.KEM.Instruction (queries P CT V h d) U Q)) (hrev : ∀ i ∈ l, i.Reversible)
    (tail' : List (ShannonKEM.KEM.Instruction (queries P CT' V' h' d') (HostWire Given U S) (Q ⊕ Unit)))
    (tail : List (ShannonKEM.KEM.Instruction (queries P CT V h d) U Q))
    (f' : State (HostWire Given U S) → ℝ) (f : State U → ℝ)
    (st : State (HostWire Given U S))
    (htail : ∀ ψ : Ket (Bits Q),
      mean O f' tail' st (beside Embedding.inl (blank Embedding.inl) ψ) =
        mean staged f tail (guestState st) ψ)
    (ψ : Ket (Bits Q)) :
    mean O f' (l.flatMap (stagingInl subroutine).instruction ++ tail') st
        (beside Embedding.inl (blank Embedding.inl) ψ) =
      mean staged f (l ++ tail) (guestState st) ψ := by
  have outside := isOutside_blank (Embedding.inl : Q ↪ Q ⊕ Unit)
  induction l generalizing ψ with
  | nil => exact htail ψ
  | cons i rest ih =>
    have hi := hrev i (.head _)
    have hrest := ih (fun j hj => hrev j (.tail _ hj))
    rw [List.flatMap_cons, List.append_assoc, List.cons_append]
    cases i with
    | gates gates disjoint =>
      cases gates with
      | nil =>
        show mean O f' (rest.flatMap _ ++ tail') st (beside Embedding.inl (blank Embedding.inl) ψ) =
          mean staged f (rest ++ tail) (guestState st) ψ
        exact hrest ψ
      | cons g gs =>
        show mean O f' (rest.flatMap _ ++ tail') st
            (((stagingInl (h := h) (d := d) subroutine).toPlacement.layer (g :: gs)).foldl
              (fun ψ g => if ∀ w ∈ g.1, st.wires w = 1 then g.2.apply ψ else ψ)
              (beside Embedding.inl (blank Embedding.inl) ψ)) = _
        have hlay := (stagingInl (h := h) (d := d) subroutine).toPlacement.layer_beside outside st (g :: gs) ψ
        exact (congrArg (mean O f' _ st) hlay).trans (hrest _)
    | queries n registers =>
      show mean O f' (rest.flatMap _ ++ tail') st
          (applyQueries (O Request.hash) (Embedding.inl ∘ registers)
            (beside Embedding.inl (blank Embedding.inl) ψ)) =
        mean staged f (rest ++ tail) (guestState st) (applyQueries (staged Request.hash) registers ψ)
      rw [applyQueries_beside outside (O Request.hash) registers ψ, ← hash]
      exact hrest _
    | rename w a b =>
      show mean O f' (rest.flatMap _ ++ tail') st
          (if st.wires (guestWire w) = 1 then fun z => beside Embedding.inl (blank Embedding.inl) ψ (z ∘ Equiv.swap (inl a) (inl b))
           else beside Embedding.inl (blank Embedding.inl) ψ) =
        mean staged f (rest ++ tail) (guestState st)
          (if (guestState st).wires w = 1 then fun z => ψ (z ∘ Equiv.swap a b) else ψ)
      have hgw : st.wires (guestWire w) = (guestState st).wires w := rfl
      rw [hgw]
      by_cases lit : (guestState st).wires w = 1
      · rw [ite_eq_left lit, ite_eq_left lit]
        exact (congrArg (mean O f' _ st) (swap_beside outside a b ψ)).trans (hrest _)
      · rw [ite_eq_right lit, ite_eq_right lit]
        exact hrest ψ
    | _ => exact hi.elim

/-- Tail equality: conditional `.rename` into fresh ancilla `inr ()` followed by `.measure 1`
computes `if ok then (measure wAnswer = 1) else 0` with exact equality! -/
private theorem mean_tail_oneCircuit [Fintype Q] [DecidableEq Q]
    (O : (queries P CT' V' h' d').Oracles) (staged : (queries P CT V h d).Oracles)
    (st : State (HostWire Given U S)) (flagWire : HostWire Given U S)
    (outWire : U) (wAnswer : Q) (ok : Bool)
    (hflag : st.wires flagWire = if ok then 1 else 0) (ψ : Ket (Bits Q)) :
    mean O (fun st' => if st'.wires (scratchWire 0) = 1 then 1 else 0)
        [.rename flagWire (inl wAnswer) (inr ()), .measure 1 (fun _ => inr ()) (fun _ => scratchWire 0)]
        st (beside Embedding.inl (blank Embedding.inl) ψ) =
      if ok then
        mean staged (fun st' => if st'.wires outWire = 1 then 1 else 0)
          [.measure 1 (fun _ => wAnswer) (fun _ => outWire)] (guestState st) ψ
      else 0 := by
  have hmeas_rhs : mean staged (fun st' => if st'.wires outWire = 1 then 1 else 0)
      [.measure 1 (fun _ => wAnswer) (fun _ => outWire)] (guestState st) ψ =
      normSq (collapse (fun _ : Fin 1 => wAnswer) (fun _ => 1) ψ) := by
    simp only [mean]
    have hsum : ∀ x : Bits (Fin 1),
        normSq (collapse (fun _ : Fin 1 => wAnswer) x ψ) *
          (if ((guestState st).write (fun _ : Fin 1 => outWire) x).wires outWire = 1 then (1 : ℝ) else 0) =
        if x = fun _ => 1 then normSq (collapse (fun _ : Fin 1 => wAnswer) (fun _ => 1) ψ) else 0 := by
      intro x
      have hwr : ((guestState st).write (fun _ : Fin 1 => outWire) x).wires outWire = x 0 :=
        (Function.injective_of_subsingleton (fun _ : Fin 1 => outWire)).extend_apply x (guestState st).wires 0
      rw [hwr]
      by_cases hx : x = fun _ => 1
      · subst hx; simp
      · have hx0 : x 0 ≠ 1 := fun h1 => hx (funext fun i => by rw [Fin.eq_zero i, h1])
        simp [hx, hx0]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmeas_lhs : ∀ φ : Ket (Bits (Q ⊕ Unit)),
      mean O (fun st' => if st'.wires (scratchWire 0) = 1 then 1 else 0)
        [.measure 1 (fun _ => inr ()) (fun _ => scratchWire 0)] st φ =
      normSq (collapse (fun _ : Fin 1 => inr ()) (fun _ => 1) φ) := by
    intro φ
    simp only [mean]
    have hsum : ∀ x : Bits (Fin 1),
        normSq (collapse (fun _ : Fin 1 => inr ()) x φ) *
          (if (st.write (fun _ : Fin 1 => scratchWire 0) x).wires (scratchWire 0) = 1 then (1 : ℝ) else 0) =
        if x = fun _ => 1 then normSq (collapse (fun _ : Fin 1 => inr ()) (fun _ => 1) φ) else 0 := by
      intro x
      have hwr : (st.write (fun _ : Fin 1 => scratchWire 0) x).wires (scratchWire 0) = x 0 :=
        (Function.injective_of_subsingleton (fun _ : Fin 1 => scratchWire 0)).extend_apply x st.wires 0
      rw [hwr]
      by_cases hx : x = fun _ => 1
      · subst hx; simp
      · have hx0 : x 0 ≠ 1 := fun h1 => hx (funext fun i => by rw [Fin.eq_zero i, h1])
        simp [hx, hx0]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hblank_iff : ∀ z : Bits (Q ⊕ Unit), (∀ q, (∀ a : Q, Embedding.inl a ≠ q) → z q = 0) ↔ z (inr ()) = 0 := by
    intro z
    constructor
    · intro h; exact h (inr ()) (fun _ => inl_ne_inr)
    · intro h q hq; cases q with
      | inl a => exact (hq a rfl).elim
      | inr u => cases u; exact h
  rw [mean_rename, hmeas_lhs, hflag]
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ite_false, applyRename, zero_ne_one]
    have hzero : collapse (fun _ : Fin 1 => (inr () : Q ⊕ Unit)) (fun _ => 1)
        (beside Embedding.inl (blank Embedding.inl) ψ) = 0 := by
      funext z
      by_cases hz : (z ∘ fun _ : Fin 1 => (inr () : Q ⊕ Unit)) = fun _ => 1
      · rw [collapse, ite_eq_left hz]
        have hz1 : z (inr ()) = 1 := congrFun hz 0
        have hb : blank (Embedding.inl : Q ↪ Q ⊕ Unit) z = 0 := by
          unfold blank
          rw [ite_eq_right (fun h => one_ne_zero (hz1.symm.trans ((hblank_iff z).1 h)))]
        simp [beside, hb]
      · exact ite_eq_right hz
    rw [hzero]; simp [normSq]
  | true =>
    simp only [ite_true, applyRename, hmeas_rhs]
    have hnorm_sw : normSq (collapse (fun _ : Fin 1 => (inr () : Q ⊕ Unit)) (fun _ => 1)
        (fun z => beside Embedding.inl (blank Embedding.inl) ψ (z ∘ Equiv.swap (inl wAnswer) (inr ())))) =
        normSq (collapse (fun _ : Fin 1 => (inl wAnswer : Q ⊕ Unit)) (fun _ => 1)
          (beside Embedding.inl (blank Embedding.inl) ψ)) := by
      have heq : collapse (fun _ : Fin 1 => (inr () : Q ⊕ Unit)) (fun _ => 1)
            (fun u => beside Embedding.inl (blank Embedding.inl) ψ (u ∘ Equiv.swap (inl wAnswer) (inr ()))) =
          (collapse (fun _ : Fin 1 => (inl wAnswer : Q ⊕ Unit)) (fun _ => 1)
            (beside Embedding.inl (blank Embedding.inl) ψ)) ∘
          (Equiv.arrowCongr (Equiv.swap (inl wAnswer) (inr ())) (Equiv.refl Bit)) := by
        funext z
        have he : (Equiv.arrowCongr (Equiv.swap (inl wAnswer) (inr () : Q ⊕ Unit)) (Equiv.refl Bit)) z =
            z ∘ Equiv.swap (inl wAnswer) (inr ()) := by
          funext a; simp [Equiv.arrowCongr]
        simp only [Function.comp_apply, he]
        by_cases h : (z ∘ fun _ : Fin 1 => (inr () : Q ⊕ Unit)) = fun _ => 1
        · have h' : ((z ∘ Equiv.swap (inl wAnswer) (inr ())) ∘ fun _ : Fin 1 => (inl wAnswer : Q ⊕ Unit)) =
              fun _ => 1 := by
            funext i; simpa [Function.comp] using congrFun h i
          rw [collapse, ite_eq_left h, collapse, ite_eq_left h']
        · have h' : ((z ∘ Equiv.swap (inl wAnswer) (inr ())) ∘ fun _ : Fin 1 => (inl wAnswer : Q ⊕ Unit)) ≠
              fun _ => 1 := fun h' => h (by funext i; simpa [Function.comp] using congrFun h' i)
          rw [collapse, ite_eq_right h, collapse, ite_eq_right h']
      rw [heq]
      exact normSq_comp_equiv _ (Equiv.arrowCongr (Equiv.swap (inl wAnswer) (inr ())) (Equiv.refl Bit))
    rw [hnorm_sw, show (fun _ : Fin 1 => (inl wAnswer : Q ⊕ Unit)) =
        Embedding.inl ∘ fun _ : Fin 1 => wAnswer from rfl, collapse_beside, normSq_beside]

/-- **One-circuit-preserving staging (`exists_staged_oneCircuit`):**
Exact analog of `EitherKEM.exists_staged`, additionally proving `B.IsOneCircuit` with the EXACT SAME
`Usage.Extends` cost bounds! -/
theorem exists_staged_oneCircuit [Finite CT] [Fintype V] [Finite Given] [Fintype In]
    (E : QuantumProgram (queries P CT V h d) In Unit) (h1 : E.IsOneCircuit) (cheaper : h' ≤ h)
    {setup : Cost}
    {prepare : (queries P CT' V' h' d').Oracles → Bits Given → S} {ok : S → Bool} {input : S → Bits In}
    {decaps : (queries P CT' V' h' d').Oracles → S → Bits CT → Bits (V ⊕ Fin P.keyLength)}
    (prepares : Routine (queries P CT' V' h' d') (fun O (_ : Unit) => prepare O) setup) (noTables : setup.stored = 0)
    (okWire : IsProj ok) (inputWires : IsProj input) (answers : Routine (queries P CT' V' h' d') decaps each) :
    ∃ B : QuantumProgram (queries P CT' V' h' d') Given Unit,
      B.IsOneCircuit ∧
      (usage B).Extends (usage E) (setup + .gates (each.stored + 2 * len S + Fintype.card In + 7))
        (each + .gates (2 * Fintype.card (V ⊕ Fin P.keyLength))) ∧
      ∀ (O : (queries P CT' V' h' d').Oracles) y (staged : (queries P CT V h d).Oracles),
        staged .hash = O .hash → staged .decaps = decaps O (prepare O y) →
        B.accepts O y = if ok (prepare O y) then E.accepts staged (input (prepare O y)) else 0 := by
  obtain ⟨wSteps, wCircuit, wAnswer, hrev, hE_eq⟩ := h1
  obtain ⟨tables, size, subroutines⟩ := answers.exists_subroutine
  choose subroutine cost answered using subroutines Given (V := In ⊕ E.Wire) (List.Subset.refl tables)
  obtain ⟨first, firstCost, started⟩ := exists_setup E.Wire prepares noTables inputWires tables
  obtain ⟨name, named⟩ := exists_names okWire
  let T := stagingInl (h := h) (d := d) (Q := E.Qubit) subroutine
  let bSteps : Steps (queries P CT' V' h' d') (HostWire Given (In ⊕ E.Wire) S) :=
    first ++ wSteps.flatMap (stepSub subroutine)
  let bCircuit : List (ShannonKEM.KEM.Instruction (queries P CT' V' h' d')
      (HostWire Given (In ⊕ E.Wire) S) (E.Qubit ⊕ Unit)) :=
    wCircuit.flatMap T.instruction ++ [.rename (stateWire (name ())) (inl wAnswer) (inr ())]
  let B : QuantumProgram (queries P CT' V' h' d') Given Unit :=
    { Wire := (In ⊕ E.Wire) ⊕ StateBit S ⊕ ℕ
      Qubit := E.Qubit ⊕ Unit
      output := fun _ => scratchWire 0
      instructions := bSteps.map .classical ++ bCircuit ++ [.measure 1 (fun _ => inr ()) (fun _ => scratchWire 0)] }
  have hB_one : B.IsOneCircuit := by
    refine ⟨bSteps, bCircuit, inr (), fun j hj => ?_, rfl⟩
    simp only [bCircuit, List.mem_append, List.mem_singleton] at hj
    rcases hj with h1 | rfl
    · obtain ⟨i, hi, hji⟩ := List.mem_flatMap.1 h1
      exact stagingInl_reversible subroutine (hrev i hi) j hji
    · trivial
  have hB_instr_eq : B.instructions = first.map .classical ++
      ((wSteps.map ShannonKEM.KEM.Instruction.classical ++ wCircuit).flatMap T.instruction ++
        [.rename (stateWire (name ())) (inl wAnswer) (inr ()),
         .measure 1 (fun _ => inr ()) (fun _ => scratchWire 0)]) := by
    simp only [B, bSteps, bCircuit, List.map_append, List.flatMap_append, List.append_assoc,
      List.singleton_append]
    rw [stagingInl_steps_flatMap (Q := E.Qubit) subroutine wSteps]
  refine ⟨B, hB_one, ?uses, fun O y staged hash decapsulates => ?accepts⟩
  case uses =>
    have one (i) : ReplacesQ (T.instruction i) i _ := stagingInl_replaces cheaper cost i
    have hpre_steps := sum_flatMap_le (l := wSteps.map .classical ++ wCircuit) fun i _ => (one i).steps
    have hpre_hashes := sum_flatMap_le (l := wSteps.map .classical ++ wCircuit) fun i _ => (one i).hashes
    have hpre_decaps := sum_flatMap_le (l := wSteps.map .classical ++ wCircuit) fun i _ => (one i).decaps
    have hpre_sup := sum_flatMap_le (l := wSteps.map .classical ++ wCircuit) fun i _ => (one i).superpositions
    have hpre_gates := sum_flatMap_le (l := wSteps.map .classical ++ wCircuit) fun i _ => (one i).gates
    simp only [List.sum_map_add, List.sum_map_mul_left] at hpre_steps hpre_hashes hpre_decaps
    have hno_rest_B : .restart ∉ (wSteps.map ShannonKEM.KEM.Instruction.classical ++ wCircuit).flatMap T.instruction := by
      intro hmem
      obtain ⟨i, hi, hri⟩ := List.mem_flatMap.1 hmem
      have hne : i ≠ .restart := by
        simp only [List.mem_append, List.mem_map] at hi
        rcases hi with ⟨_, _, rfl⟩ | hc
        · exact fun h => by cases h
        · have hr := hrev i hc; intro h; subst h; exact hr
      exact (one i).coherent hne hri
    have hno_rest_E : ShannonKEM.KEM.Instruction.restart ∉
        wSteps.map ShannonKEM.KEM.Instruction.classical ++ wCircuit := by
      intro hmem
      simp only [List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨_, _, h⟩ | hc
      · cases h
      · exact hrev .restart hc
    have hphase : ∀ (w : ShannonKEM.KEM.Instruction (queries P CT V h d) (In ⊕ E.Wire) E.Qubit → ℕ)
        (w' : ShannonKEM.KEM.Instruction (queries P CT' V' h' d') (HostWire Given (In ⊕ E.Wire) S) (E.Qubit ⊕ Unit) → ℕ),
        (∀ step, w' (.classical step) = 0) →
        w' (.rename (stateWire (name ())) (inl wAnswer) (inr ())) = 0 →
        w' (.measure 1 (fun _ => inr ()) (fun _ => scratchWire 0)) ≤
          w (.measure 1 (fun _ => wAnswer) (fun _ => E.output ())) →
        (∀ i, ((T.instruction i).map w').sum ≤ w i) →
        longestPhase w' 0 B.instructions ≤ longestPhase w 0 E.instructions := by
      intro w w' hcl hren hmea hle
      rw [hB_instr_eq, hE_eq]
      rw [longestPhase_append (by simp), count_quantum hcl, zero_add]
      rw [longestPhase_append hno_rest_B, zero_add]
      simp only [longestPhase, hren, add_zero]
      rw [longestPhase_append hno_rest_E, zero_add]
      simp only [longestPhase]
      exact Nat.add_le_add (sum_flatMap_le fun i _ => hle i) hmea
    rw [Cost.le_iff, ← count_steps (Q := E.Qubit ⊕ Unit), ← count_hashes (Q := E.Qubit ⊕ Unit),
      ← count_decapsulations (Q := E.Qubit ⊕ Unit)] at firstCost
    refine ⟨?_, ?_, ?_, ?_,
      hphase _ _ (fun _ => rfl) rfl le_rfl (fun i => (one i).rounds), ?_,
      hphase _ _ (fun _ => rfl) rfl le_rfl (fun i => (one i).layers)⟩
    · simp only [usage, hB_instr_eq, hE_eq, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Count.steps, Count.decapsulations,
        ShannonKEM.KEM.Instruction.classicalCost, Cost.add_def, Cost.gates, add_zero] at firstCost hpre_steps ⊢
      omega
    · simp only [usage, hB_instr_eq, hE_eq, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Count.hashes, Count.decapsulations,
        Cost.add_def, Cost.gates, add_zero] at firstCost hpre_hashes ⊢
      omega
    · simp only [usage, hB_instr_eq, hE_eq, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Count.decapsulations,
        Cost.add_def, Cost.gates, add_zero] at firstCost hpre_decaps ⊢
      omega
    · have hcq_sup := count_quantum (I := queries P CT' V' h' d') (W := HostWire Given (In ⊕ E.Wire) S)
        (Q := E.Qubit ⊕ Unit) (weight := Count.superpositions) (fun _ => rfl) first
      simp only [usage, hB_instr_eq, hE_eq, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, hcq_sup, Count.superpositions, add_zero] at hpre_sup ⊢
      omega
    · have hcq_g := count_quantum (I := queries P CT' V' h' d') (W := HostWire Given (In ⊕ E.Wire) S)
        (Q := E.Qubit ⊕ Unit) (weight := ShannonKEM.KEM.Instruction.gateCount) (fun _ => rfl) first
      simp only [usage, QuantumProgram.gates, hB_instr_eq, hE_eq, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcq_g,
        ShannonKEM.KEM.Instruction.gateCount, add_zero] at hpre_gates ⊢
      omega
  case accepts =>
    obtain ⟨ready0, start0⟩ := started O y
    generalize prepare O y = s at ready0 start0 decapsulates
    -- Simulate classical prelude `wSteps` step-by-step preserving `Ready` and matching `guestState`.
    have hpre_run : ∀ (steps : Steps (queries P CT V h d) (In ⊕ E.Wire))
        (st : State (HostWire Given (In ⊕ E.Wire) S)), Ready tables s st →
        ∃ st', Ready tables s st' ∧
          guestState st' = steps.foldl (Step.run staged) (guestState st) ∧
          ∀ (rest : List (ShannonKEM.KEM.Instruction (queries P CT' V' h' d')
              (HostWire Given (In ⊕ E.Wire) S) (E.Qubit ⊕ Unit))) f ψ,
            mean O f ((steps.flatMap (stepSub subroutine)).map .classical ++ rest) st ψ =
            mean O f rest st' ψ := by
      intro steps
      induction steps with
      | nil => intro st hr; exact ⟨st, hr, rfl, fun _ _ _ => rfl⟩
      | cons step rest ih =>
        intro st hr
        have hstep : ∃ st₁, Ready tables s st₁ ∧
            guestState st₁ = step.run staged (guestState st) ∧
            ∀ (tail : List (ShannonKEM.KEM.Instruction (queries P CT' V' h' d')
                (HostWire Given (In ⊕ E.Wire) S) (E.Qubit ⊕ Unit))) f ψ,
              mean O f ((stepSub subroutine step).map .classical ++ tail) st ψ =
              mean O f tail st₁ ψ := by
          cases step with
          | gate op a b c =>
            refine ⟨Step.run O st (.gate op (guestWire a) (guestWire b) (guestWire c)),
              hr.write (fun _ : Unit => c) _, ?_, fun _ _ _ => rfl⟩
            exact guestState_write st (fun _ : Unit => c) _
          | load m addr word =>
            refine ⟨Step.run O st (.load (0 :: m) (addr.map guestWire) (guestWire ∘ word)),
              hr.write word _, ?_, fun _ _ _ => rfl⟩
            refine (guestState_write st word _).trans ?_
            simp only [Step.run, guestState, List.map_map]
          | store m addr word =>
            refine ⟨Step.run O st (.store (0 :: m) (addr.map guestWire) (word.map guestWire)),
              hr.stable (qubit := (Embedding.inl : E.Qubit ↪ E.Qubit ⊕ Unit))
                ⟨fun _ _ => rfl, fun a ha => update_of_ne (fun h => ha m (congrArg Prod.fst h).symm) ..⟩,
              ?_, fun _ _ _ => rfl⟩
            refine congrArg (State.mk _) (funext fun a => ?_)
            simp [Step.run, guestState, update_apply, Prod.ext_iff]
          | ask k query answer =>
            cases k with
            | hash =>
              refine ⟨Step.run O st (.ask Request.hash (guestWire ∘ query) (answer.trans guestWire)),
                hr.write answer _, ?_, fun _ _ _ => rfl⟩
              exact (guestState_write st answer _).trans (by rw [← hash]; rfl)
            | decaps =>
              obtain ⟨hr₁, hans⟩ := answered query answer O s st hr
              exact ⟨_, hr₁, hans.trans (by rw [← decapsulates]; rfl), fun _ _ _ => mean_steps ..⟩
        obtain ⟨st₁, hr₁, hg₁, hm₁⟩ := hstep
        obtain ⟨st', hr', hg', hm'⟩ := ih st₁ hr₁
        exact ⟨st', hr', by rw [List.foldl_cons, ← hg₁, hg'], fun tail f ψ => by
          rw [List.flatMap_cons, List.map_append, List.append_assoc]
          exact (hm₁ ..).trans (hm' ..)⟩
    rw [accepts_eq_mean, accepts_eq_mean]
    simp only [hB_instr_eq, hE_eq, List.flatMap_append, List.append_assoc]
    rw [show (wSteps.map ShannonKEM.KEM.Instruction.classical).flatMap T.instruction =
        (wSteps.flatMap (stepSub subroutine)).map .classical from stagingInl_steps_flatMap subroutine wSteps]
    rw [mean_steps]
    obtain ⟨st₁, hready₁, hguest₁, hmean₁⟩ := hpre_run wSteps _ ready0
    dsimp only [runSteps] at hmean₁ hguest₁ start0
    rw [hmean₁, mean_steps]
    rw [start0] at hguest₁
    have hflag : st₁.wires (stateWire (name ())) = if ok s then 1 else 0 :=
      (hready₁.wires _).trans (congrFun (named s) ())
    rw [← beside_zeroState (Embedding.inl : E.Qubit ↪ E.Qubit ⊕ Unit)]
    cases hok : ok s with
    | true =>
      simp only [ite_true]
      rw [hok] at hflag
      rw [mean_stagingInl_reversible hash wCircuit hrev _
        [.measure 1 (fun _ => wAnswer) (fun _ => E.output ())]
        _ (fun st' => if st'.wires (E.output ()) = 1 then 1 else 0) st₁ (fun ψ => by
          simpa only [ite_true] using
            mean_tail_oneCircuit O staged st₁ (stateWire (name ())) (E.output ()) wAnswer true hflag ψ)]
      rw [hguest₁]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [hok] at hflag
      rw [mean_stagingInl_reversible hash wCircuit hrev _ [] _ (fun _ => 0) st₁ (fun ψ => by
        simpa only [Bool.false_eq_true, ite_false, mean_nil, mul_zero] using
          mean_tail_oneCircuit O staged st₁ (stateWire (name ())) (E.output ()) wAnswer false hflag ψ)]
      rw [mean_const, mul_zero]

end OneCircuitStaging

/-! ## `IsOneCircuit`-Preserving Combiner Reductions (Both Orders) -/

section CombinerOneCircuit
open EitherKEM.Combiner

theorem Hybrid.exists_program_oneCircuit {P : Params} {Coins PK CT Coins' PK' CT' Aux Hint In Query : Type}
    {J h d h' τ τ' ν ν' : ℕ}
    [Fintype PK] [Fintype CT] [Fintype PK'] [Fintype CT'] [Finite Hint] [Fintype In] [Finite Query]
    {S : Hybrid P Coins PK CT Coins' PK' CT' Aux} (small : S.IsSmall) (costs : S.other.Costs τ ν)
    (room : τ + 2 ^ 34 ≤ τ' ∧ ν + 1 ≤ ν') (few : J ≤ 2 ^ 20) (short : Fintype.card In ≤ 2 ^ 50)
    (E : QuantumProgram (queries P Query (Unit ⊕ Unit) h d) In Unit) (h1 : E.IsOneCircuit)
    (input : In → Input P (PK ⊕ PK') Hint (CT ⊕ CT') J) (query : CT ⊕ CT' → Query) (valid : Unit ⊕ Unit → Unit ⊕ Unit)
    (cheaper : h' ≤ h) (d' : ℕ)
    {told : Seed × Seed → Bits Hint} (wired : IsProj told) (ω' strings) :
    ∃ B : QuantumProgram (queries P CT Unit h' d') (Input P PK (Fin 320) CT J) Unit,
      B.IsOneCircuit ∧
      (usage B).Stages (usage E) J τ' ν' ∧
      B.accepts = S.attacker (asEve (rewired E.accepts input query valid) told) ω' strings := by
  let I := queries P CT Unit h' d'
  obtain ⟨Stored, _, start, decaps, stored, starts, decapsulates, run⟩ := circuits_for_run costs ω'
  have state := IsProj.id (α := (View P PK CT J × Bool × View P PK' CT' J × Bits Stored) × (Fin J → Key P))
  have views := IsProj.id (α := View P PK CT J × Bool × View P PK' CT' J × Bits Stored)
  have keys := (Hybrid.circuit_for_keys small strings).comp_proj (views.fst.prodMk views.snd.snd.fst)
  have prepares := (((HashCircuit.wires views).prodMk keys).comp
    (.prodMk (.wires isProj_ofInput) (starts.comp_proj (.const ())))).routine (I := I) (S := Unit) Routine.hash
  obtain ⟨pk, ζ, ct, -⟩ := isProj_view.1 state.fst.fst
  obtain ⟨pk', ζ', ct', -⟩ := isProj_view.1 state.fst.snd.snd.fst
  have shown := isProj_comp ((pk.sumElim pk').sumElim <| (wired.comp (ζ.prodMk ζ')).sumElim <|
    IsProj.pi fun p : Fin J × _ => isProj_at (((ct p.1).sumElim (ct' p.1)).sumElim (isProj_at state.snd p.1)) p.2) input
  have opens := (decapsulates.routine (I := I) Routine.hash).reading
    ((state.fst.snd.snd.snd.comp IsProj.id.fst).prodMk (isProj_comp (ι := CT ⊕ CT') IsProj.id.snd inr))
  have answers := (((opens.share (Hybrid.routine_for_answer small few state.fst.fst state.fst.snd.snd.fst)).reading
    (isProj_comp IsProj.id.snd query)).proj
    (isProj_comp .id (Sum.map valid id)))
  obtain ⟨B, hB1, uses, accepts⟩ := exists_staged_oneCircuit E h1 cheaper prepares (by simp)
    state.fst.snd.fst shown answers
  refine ⟨B, hB1, ?_, funext fun O => funext fun y => ?_⟩
  · obtain ⟨steps, hashes, queries, quantum⟩ := uses
    obtain ⟨publicKeys, ciphertexts, length⟩ := small.sizes
    have := Nat.mul_le_mul few ciphertexts
    have := Nat.mul_le_mul few length
    have := Nat.mul_le_mul_right (usage E).Nd length
    have := Nat.mul_le_mul_right ((usage E).Nd + J) room.1
    have := Nat.mul_le_mul_right ((usage E).Nd + J) room.2
    simp at steps hashes queries
    exact ⟨by grind, by grind, queries, quantum⟩
  · rw [accepts O y (twoOracles (O .hash) _) rfl rfl, Hybrid.attacker, Hybrid.reduction,
      Hybrid.staged, Hybrid.play, run]
    dsimp only
    cases (start (O .hash)).1 <;> rfl

theorem Hybrid.reduces_oneCircuit {P : Params} {Coins PK CT Coins' PK' CT' Aux Hint In Query : Type}
    {J h d h' τ τ' ν ν' : ℕ} {δ : ℝ}
    [Fintype PK] [Fintype CT] [Fintype PK'] [Fintype CT'] [Finite Hint] [Fintype In] [Finite Query]
    [Finite Coins] [Nonempty Coins] [Finite Coins'] [Nonempty Coins'] [Finite Aux]
    {S : Hybrid P Coins PK CT Coins' PK' CT' Aux} (small : S.IsSmall) (costs : S.other.Costs τ ν)
    (room : τ + 2 ^ 34 ≤ τ' ∧ ν + 1 ≤ ν') (few : J ≤ 2 ^ 20) (short : Fintype.card In ≤ 2 ^ 50)
    (E : QuantumProgram (queries P Query (Unit ⊕ Unit) h d) In Unit) (h1 : E.IsOneCircuit)
    (input : In → Input P (PK ⊕ PK') Hint (CT ⊕ CT') J) (query : CT ⊕ CT' → Query) (valid : Unit ⊕ Unit → Unit ⊕ Unit)
    (cheaper : h' ≤ h) (d' : ℕ)
    {told : Secrets Coins' J → Seed × Seed → Bits Hint} (wired : ∀ ω', IsProj (told ω')) (long : 20 < P.keyLength)
    (rarely : ∀ σ x, (unif P.Hash).pr (¬ S.hard.Agrees · σ x) ≤ δ) :
    ∃ B : QuantumProgram (queries P CT Unit h' d') (Input P PK (Fin 320) CT J) Unit,
      B.IsOneCircuit ∧
      (usage B).Stages (usage E) J τ' ν' ∧ IgnoresChallenges B.accepts ∧
      S.kem.advantage (S.hint told) (rewired E.accepts input query valid) ≤
        2 * S.hardAdvantage B.accepts + (usage E).combinerError P.keyLength J δ := by
  obtain ⟨ω', strings, advantage⟩ := S.exists_attacker told _ (observer_rewired (observer E) input query valid)
    (few.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) rarely h' d'
  obtain ⟨B, hB1, stages, same⟩ :=
    Hybrid.exists_program_oneCircuit small costs room few short E h1 input query valid cheaper d' (wired ω') ω' strings
  exact ⟨B, hB1, stages, same ▸ ⟨S.attacker_ignoresChallenges _ ω' strings, advantage⟩⟩

/-- **`IsOneCircuit`-preserving `ReducesToShannonKEM`:** -/
theorem reduces_to_shannonKEM_oneCircuit (L : Level) (listed : L ∈ levels) (X : L.Implementation)
    (exposed : Set Part) (hidden : Part.shannon ∉ exposed) (J : ℕ) (few : J ≤ 2 ^ 20)
    (E : L.QuantumAttacker J) (h1 : E.IsOneCircuit) (h : ℕ) (cheaper : h ≤ hashGates) (c : ℕ) :
    ∃ B : QuantumProgram (queries L.code L.code.CiphertextPosition Unit h c) (L.code.Challenge J) Unit,
      B.IsOneCircuit ∧
      (usage B).Stages (usage E) J (9 * L.d / 16) (2 ^ 19) ∧
      X.advantage exposed E.accepts ≤
        2 * X.shannon.advantage (h := h) (d := c) B.accepts + (usage E).combinerError L.κ J L.δ₁ := by
  have : L.Listed := ⟨listed⟩
  have sizes := L.sizes
  obtain ⟨B, hB1, stages, ignores, advantage⟩ := Hybrid.reduces_oneCircuit (τ' := 9 * L.d / 16) (ν' := 2 ^ 19)
    (shannonFirst_small X) (lwe_costs listed X) (by omega) few (input_length few) E h1 id id id cheaper c
    (isProj_told exposed 0) (show 20 < L.κ by omega) (shannon_rarely_fails listed X)
  refine ⟨B, hB1, stages, ?_⟩
  rw [advantage_shannonFirst X _ hidden]
  simp only [Params.Implementation.advantage, ← shannon_game_eq X ignores]
  exact advantage

/-- **`IsOneCircuit`-preserving `ReducesToLWEComponent`:** -/
theorem reduces_to_lwe_component_oneCircuit (L : Level) (listed : L ∈ levels) (X : L.Implementation)
    (exposed : Set Part) (hidden : Part.lwe ∉ exposed) (J : ℕ) (few : J ≤ 2 ^ 20)
    (E : L.QuantumAttacker J) (h1 : E.IsOneCircuit) :
    ∃ B : L.LWEAttacker J,
      B.IsOneCircuit ∧
      (usage B).Stages (usage E) J (514 * L.d) (L.d / 2 ^ 17) ∧
      X.advantage exposed E.accepts ≤ 2 * X.lweAdvantage B + (usage E).combinerError L.κ J L.δ₂ := by
  have : L.Listed := ⟨listed⟩
  have sizes := L.sizes
  obtain ⟨B, hB1, stages, -, advantage⟩ := Hybrid.reduces_oneCircuit (τ' := 514 * L.d) (ν' := L.d / 2 ^ 17)
    (lweFirst_small X) (shannon_costs listed X) (by omega) few (input_length few) E h1 exchangeInput swap swap le_rfl L.d
    (fun ω => (isProj_told exposed ω 0).comp (IsProj.id.snd.prodMk IsProj.id.fst))
    (show 20 < L.κ by omega) (lwe_rarely_fails listed X)
  exact ⟨B, hB1, stages, (advantage_lweFirst X _ hidden).trans_le advantage⟩

end CombinerOneCircuit

/-! ## Part B: Concrete `EitherKEM.level1` Linear-in-`γ` LWE Security -/

section Level1Numbers

/-- Exact linear bound on `weightedSegmentTrun L b J` for a staged LWE attacker. -/
theorem weightedSegmentTrun_staged_le {L : Level} (listed : L ∈ levels) {J : ℕ}
    {E : L.QuantumAttacker J} {b : Usage}
    (stages : b.Stages (usage E) J (514 * L.d) (L.d / 2 ^ 17)) :
    weightedSegmentTrun L b J ≤ 1562 * L.T' E.classicalCost J + 2 ^ 42 * E.gates := by
  obtain ⟨steps, hashes, decapsulations, -, -, (gates : b.g ≤ E.gates), -⟩ := stages
  unfold weightedSegmentTrun runCostSeg
  rw [Level.T', classicalCost_eq E]
  generalize usage E = e at *
  generalize E.gates = g at *
  rcases d_eq L listed with d | d | d <;> simp only [d, hashGates] at steps hashes ⊢ <;> omega

private theorem level1_listed : level1 ∈ levels := .head _

private theorem level1_lam : level1.shannon.lam = 143 := rfl
private theorem level1_m : level1.lwe.m = 256 := rfl
private theorem level1_κ : level1.κ = 256 := rfl
private theorem level1_maxRounds : maxRounds level1 = 2 ^ 66 := by
  unfold maxRounds; norm_num [level1, quantumLevel1]

/-- Exact upper bound on `level1.Φ J` for `J ≤ 1` (`≤ 2^35`) and `J ≤ 2^20` (`≤ 2^53`). -/
theorem level1_Phi_le {J root : ℕ} (hJ : J ≤ root ^ 2) :
    level1.Φ J ≤ 1.816 * 2 ^ 24 * (16 + 16 * (root : ℝ)) ^ 2 := by
  have hsqrt : √(J : ℝ) ≤ root := Real.sqrt_le_iff.2 ⟨root.cast_nonneg, by exact_mod_cast hJ⟩
  have hprod : level1.lwe.ρ ^ level1.lwe.ℓ * (2 : ℝ) ^ (24.04 : ℝ) ≤ 1.816 * 2 ^ 24 := by
    have h1 : level1.lwe.ρ ^ level1.lwe.ℓ ≤ (2 : ℝ) ^ (0.82 : ℝ) := OneInstance.ρ₁_pow_le
    have h2 : (2 : ℝ) ^ (0.82 : ℝ) * (2 : ℝ) ^ (24.04 : ℝ) ≤ 1.816 * 2 ^ 24 := by
      rw [← Real.rpow_add two_pos]; numerical
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg zero_le_two _)).trans h2
  rw [Level.Φ]
  have hΛ : level1.lwe.Λ = (2 : ℝ) ^ (24.04 : ℝ) := rfl
  have hℓA : (level1.ℓA : ℝ) = 16 := by norm_num [Level.ℓA, level1, OneInstance.set₁]
  have hℓB : (OneInstance.ℓB : ℝ) = 16 := by norm_num [OneInstance.ℓB]
  rw [hΛ, hℓA, hℓB, mul_right_comm]
  exact mul_le_mul hprod (by gcongr) (sq_nonneg _) (by positivity)

theorem level1_Phi_one_le {J : ℕ} (hJ : J ≤ 1) : level1.Φ J ≤ 1.816 * 2 ^ 24 * 32 ^ 2 := by
  have h := level1_Phi_le (root := 1) (by simpa using hJ)
  linarith

theorem level1_Phi_many_le {J : ℕ} (hJ : J ≤ 2 ^ 20) : level1.Φ J ≤ 1.816 * 2 ^ 24 * 16400 ^ 2 := by
  have h := level1_Phi_le (root := 1024) (by omega)
  linarith

/-- For every `level1` attacker, `2^60 ≤ T ≤ 2^143 * γ` implies `1 / 2^83 ≤ γ` and `√γ ≤ 2^42 * γ`. -/
private theorem level1_sqrt_le_mul_gamma {T g D : ℕ} (hT : 2 ^ 60 ≤ T) :
    let γ := level1.shannon.keySearch T g D
    1 / 2 ^ 83 ≤ γ ∧ √γ ≤ 2 ^ 42 * γ := by
  intro γ
  have hsteps : (T : ℝ) ≤ 2 ^ 143 * γ := steps_le (L := level1)
  have h60 : (2 : ℝ) ^ 60 ≤ T := by exact_mod_cast hT
  have hγ : (1 : ℝ) / 2 ^ 83 ≤ γ := by linarith
  refine ⟨hγ, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  have hsq : γ ≤ (2 ^ 42 * γ) ^ 2 := by
    have : 1 ≤ 2 ^ 84 * γ := by linarith
    nlinarith
  exact hsq

/-- Linear-in-`γ` bound on `u.combinerError 256 J δ` at `level1` whenever `2^143 * δ ≤ 2^9` (covers BOTH `δ₁` and `δ₂`!). -/
theorem level1_combinerError_linear {J T g D : ℕ} (hJ : J ≤ 2 ^ 20) (hT : 2 ^ 60 ≤ T)
    {u : Usage} {δ : ℝ} (hδ : 2 ^ 143 * δ ≤ 2 ^ 9)
    (hfew : FewQueries level1 u √(level1.shannon.keySearch T g D)) :
    u.combinerError level1.κ J δ ≤ 0.20 * level1.shannon.keySearch T g D := by
  set γ := level1.shannon.keySearch T g D
  have hγ0 : 0 ≤ γ := keySearch_nonneg
  obtain ⟨hγ_lb, hsqrt_le⟩ := level1_sqrt_le_mul_gamma (g := g) (D := D) hT
  have hJR : (J : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  set ε : ℝ := 1 / 2 ^ level1.κ + 1 / 2 ^ 320
  have hε_le : ε ≤ 2 / 2 ^ 256 := by unfold ε; rw [level1_κ]; norm_num
  have hε0 : 0 ≤ ε := by positivity
  have hJε : (2 : ℝ) ^ level1.shannon.lam * (J * ε) ≤ (1 / 2 ^ 46 : ℝ) ^ 2 := by
    have hlam : level1.shannon.lam = 143 := rfl
    rw [hlam]
    have h1 : (J : ℝ) * ε ≤ 2 ^ 20 * (2 / 2 ^ 256) := mul_le_mul hJR hε_le hε0 (by positivity)
    linarith
  have hnot := hfew.notices_le (1 / 2 ^ 46) hJε (by positivity)
  have h1 : 2 * (J : ℝ) * δ ≤ 2 ^ 21 * (2 ^ 9 / 2 ^ 143) := by
    have hδ' : δ ≤ 2 ^ 9 / 2 ^ 143 := by linarith
    have : 0 ≤ (2 : ℝ) * J := by positivity
    nlinarith
  have h2 : 4 * (J : ℝ) ^ 2 * ε ≤ 4 * (2 ^ 20) ^ 2 * (2 / 2 ^ 256) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ (2 ^ 20) ^ 2 := by nlinarith
    nlinarith
  have h3 : 12 * u.notices (J * ε) ≤ 0.19 * γ := by
    have hmul : 12 * (√γ * ((1 / 2 ^ 46 : ℝ) ^ 2 / 2 ^ 13 + (1 / 2 ^ 46 : ℝ) / 4)) ≤
        12 * (2 ^ 42 * γ * ((1 / 2 ^ 46 : ℝ) ^ 2 / 2 ^ 13 + (1 / 2 ^ 46 : ℝ) / 4)) := by
      gcongr
    linarith
  unfold Usage.combinerError
  change 2 * (J : ℝ) * δ + 4 * (J : ℝ) ^ 2 * ε + 12 * u.notices (J * ε) ≤ 0.20 * γ
  linarith

/-! ## Zero-Floor Linear Decryption-Failure Staging (`failures_are_not_found_linear`) -/

section ZeroFloorStaging
open EitherKEM.LWE ShannonKEM.KEM.Reprogramming

/-- Exact evaluation of `queryMass O (9/2) β (fun _ _ => 2)` in terms of `Count.hashes`,
`Count.decapsulations`, and `Count.superpositions` (for ANY general `QuantumProgram`). -/
private theorem queryMass_const_two {I : QuantumInterface} {W Q : Type} [Fintype Q] [DecidableEq Q]
    (O : I.Oracles) (β : ℝ) (l : List (ShannonKEM.KEM.Instruction I W Q)) (s : State W) (ψ : Ket (Bits Q)) :
    queryMass O (9 / 2) β (fun _ _ => 2) l s ψ = normSq ψ *
      (9 * (((l.map Count.hashes).sum : ℕ) + ((l.map Count.decapsulations).sum : ℕ)) +
        2 * β * ((l.map Count.superpositions).sum : ℕ)) := by
  induction l generalizing s ψ with
  | nil => simp [queryMass]
  | cons i l ih =>
    have hown : ownMass (9 / 2) β (fun _ _ => 2) s ψ i = normSq ψ *
        (9 * ((Count.hashes i : ℝ) + (Count.decapsulations i : ℝ)) +
          2 * β * (Count.superpositions i : ℝ)) := by
      rcases i with (_ | _ | _ | ⟨k, _, _⟩) | _ | ⟨n, _⟩ | _ | _ | _
      case classical.ask =>
        by_cases hk : k = I.hash <;> simp [ownMass, Count.hashes, Count.decapsulations, Count.superpositions, hk] <;> ring
      case queries =>
        simp only [ownMass, Count.hashes, Count.decapsulations, Count.superpositions, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, normSq]
        ring
      all_goals simp [ownMass, Count.hashes, Count.decapsulations, Count.superpositions]
    rw [queryMass_cons, stepMean_congr O i s ψ ih, stepMean_normSq, hown]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    ring

private theorem load_const_two {I : QuantumInterface} {In : Type}
    (B : QuantumProgram I In Unit) (O : I.Oracles) (β : ℝ) (x : Bits In) :
    B.load O β (fun _ _ => 2) x =
      9 * (((usage B).N : ℝ) + (usage B).Nd) + 2 * β * (usage B).Q := by
  rw [QuantumProgram.load, queryMass_const_two, normSq_zeroState, one_mul]
  rfl

private theorem queryDepth_eq_usage_delta {I : QuantumInterface} {In : Type}
    (B : QuantumProgram I In Unit) : B.queryDepth = (usage B).Δ := by
  unfold QuantumProgram.queryDepth usage
  congr 1

/-- **Linear-in-`δ₂` Step 2 (`failures_are_not_found_linear`):**
Replaces upstream `EitherKEM.LWE.failures_are_not_found`'s `2 * (usage B).notices L.δ₂`
(which carried `√(32 Δ Q δ₂)`) with the strictly linear bound
`2 * L.δ₂ * (9 * (u.N + u.Nd) + (16 + 608 * u.Δ) * u.Q)`, valid for **EVERY general `L.LWEAttacker J`**
(not even restricted to `IsOneCircuit`!). -/
theorem failures_are_not_found_linear {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ}
    (B : L.LWEAttacker J) {sk : L.ExpandedKey} (secret : ∀ i, sk.vectors i ∈ L.lwe.Ω)
    {x : Fin J → L.Point} (distinct : Injective x) (r) (Γ : Pads L) (H : L.Hash) (key) :
    let v := honest (L.matrix H sk.seed) sk x r
    let hash (F : L.Point → Bits L.CoinPosition) :=
      (coinsAt sk.seed).write H (extend x r fun y => retag Γ y (F y))
    |(unif _).ex (fun F => play X B (L.decrypt sk) v (hash F) key) -
      (unif _).ex fun F => play X B (fromTag Γ) v (hash F) key| ≤
      2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + (16 + 608 * (usage B).Δ) * (usage B).Q) := by
  intro v hash
  set A := L.matrix H sk.seed
  set x_in := input X v key
  let O_dec (F : L.Point → Bits L.CoinPosition) : (Queries L).Oracles :=
    twoOracles (hash F) (answer X (L.decrypt sk) v (hash F))
  let O_tag (F : L.Point → Bits L.CoinPosition) : (Queries L).Oracles :=
    twoOracles (hash F) (answer X (fromTag Γ) v (hash F))
  let fails (y : L.Point) (c : Bits L.CoinPosition) : Prop :=
    L.decrypt sk (L.coreOf A v.pk y c) ≠ y
  let submits (y : L.Point) : (Queries L).QuerySet
    | .hash, _ => False
    | .decaps, ct => fromTag Γ (X.relabel v.pk ct) = y
  let pointInd (y : L.Point) : (Queries L).Weight
    | .hash, q => oneIf ((coinsAt sk.seed).Sees q y)
    | .decaps, ct => oneIf (fromTag Γ (X.relabel v.pk ct) = y)
  have hdec_retag (y : L.Point) (c : Bits L.CoinPosition) :
      L.decrypt sk (L.coreOf A v.pk y (retag Γ y c)) = L.decrypt sk (L.coreOf A v.pk y c) := by
    unfold Level.decrypt Level.coreOf retag withEnd
    simp only [Sum.elim_comp_inl]
    rfl
  -- Step 1: Pointwise difference is bounded by `∑ y, oneIf (fails y (F y)) * B.reaches (O_tag F) (submits y) x_in`.
  have hpt (F : L.Point → Bits L.CoinPosition) :
      |play X B (L.decrypt sk) v (hash F) key - play X B (fromTag Γ) v (hash F) key| ≤
      ∑ y : L.Point, oneIf (fails y (F y)) * B.reaches (O_tag F) (submits y) x_in := by
    let badAll : (Queries L).QuerySet := fun k q => ∃ y : L.Point, fails y (F y) ∧ submits y k q
    have hagree : ∀ k q, ¬ badAll k q → O_dec F k q = O_tag F k q := by
      rintro (_ | _) q hgood
      · simp only [O_dec, O_tag, twoOracles]
      · have hderive : X.derive (hash F) = X.derive H := derive_write_coins ..
        have henc (y) : L.encrypt (hash F) v.pk y =
            ((extend x r fun y' => retag Γ y' (F y')) y ∘ inl,
             L.coreOf A v.pk y ((extend x r fun y' => retag Γ y' (F y')) y)) :=
          encrypt_write_coins (seed := sk.seed) rfl H _ y
        simp only [O_dec, O_tag, twoOracles, answer, hderive]
        generalize hcore : X.relabel v.pk q = core
        by_cases hch : ∃ c, v.core c = core
        · rw [ite_eq_left hch, ite_eq_left hch]
        · set y0 := fromTag Γ core
          have hsub : submits y0 .decaps q := by simp [submits, hcore, y0]
          have hok : ¬ fails y0 (F y0) := fun hf => hgood ⟨y0, hf, hsub⟩
          have htagged (y) (hacc : (L.encrypt (hash F) v.pk y).2 = core) :
              L.coreOf A v.pk y (retag Γ y (F y)) = core := by
            rw [henc] at hacc
            rwa [extend_apply' _ _ _ fun ⟨c, here⟩ =>
              hch ⟨c, by rwa [← here, distinct.extend_apply] at hacc⟩] at hacc
          by_cases hsame : L.decrypt sk core = y0
          · rw [hsame]
          · rw [ite_eq_right fun hacc =>
                hsame ((congrArg (L.decrypt sk) (htagged _ hacc)).symm.trans
                  ((hdec_retag _ _).trans (not_not.1 (by
                    have hy : L.decrypt sk core = y0 := (fromTag_retag Γ A v.pk _ _).symm.trans
                      (congrArg (fromTag Γ) (htagged _ hacc))
                    exact (hsame hy).elim)))),
              ite_eq_right fun hacc =>
                hsame ((congrArg (L.decrypt sk) (htagged _ hacc)).symm.trans
                  ((hdec_retag _ _).trans (not_not.1 hok)))]
    have h1 := B.abs_accepts_sub_le_reaches (O := O_tag F) (O' := O_dec F) (bad := badAll) x_in
      (by simp only [O_dec, O_tag, twoOracles]) hagree
    have h2 := B.reaches_le_sum (O_tag F) (bad := badAll) x_in (fun y k q => fails y (F y) ∧ submits y k q)
      (fun _ _ h => h)
    refine h1.trans (h2.trans (Finset.sum_le_sum fun y _ => ?_))
    by_cases hf : fails y (F y)
    · rw [oneIf_pos hf, one_mul]
      exact le_of_eq (congrArg (B.reaches (O_tag F) · x_in) (funext fun k => funext fun q => propext (and_iff_right hf)))
    · rw [oneIf_neg hf, zero_mul]
      simpa using B.reaches_le_sum (O_tag F) (bad := fun k q => fails y (F y) ∧ submits y k q)
        x_in Fin.elim0 fun _ _ h => (hf h.1).elim
  -- Step 2: Single-neighbor `Neighbors.reaches_le` for `O_tag (update F y c)` vs `O_tag F`!
  set β : ℝ := 8 + 304 * (B.queryDepth : ℝ)
  have hβ_nonneg : 0 ≤ β := by unfold β; positivity
  have hreaches (F : L.Point → Bits L.CoinPosition) (y : L.Point) (c : Bits L.CoinPosition) :
      B.reaches (O_tag (Function.update F y c)) (submits y) x_in ≤
        2 * B.load (O_tag F) β (fun k q => 2 * pointInd y k q) x_in := by
    have hhash_ne (q : Bits L.code.HashInput)
        (hne : O_tag F .hash q ≠ O_tag (Function.update F y c) .hash q) :
        (coinsAt sk.seed).Sees q y := by
      by_contra hnot
      apply hne
      refine (coinsAt sk.seed).write_congr H fun a hsees => ?_
      have hay : a ≠ y := fun h => hnot (h ▸ hsees)
      have hupd : Function.update F y c a = F a := Function.update_of_ne hay c F
      by_cases hxr : ∃ i, x i = a
      · obtain ⟨i, rfl⟩ := hxr
        simp [distinct.extend_apply]
      · rw [extend_apply' _ _ _ hxr, extend_apply' _ _ _ hxr, hupd]
    have hdec_ne (ct : Bits L.CiphertextPosition₂)
        (hne : O_tag F .decaps ct ≠ O_tag (Function.update F y c) .decaps ct) :
        fromTag Γ (X.relabel v.pk ct) = y := by
      by_contra hne_y
      apply hne
      have hderive₁ : X.derive (hash F) = X.derive H := derive_write_coins ..
      have hderive₂ : X.derive (hash (Function.update F y c)) = X.derive H := derive_write_coins ..
      have henc_eq : L.encrypt (hash F) v.pk (fromTag Γ (X.relabel v.pk ct)) =
          L.encrypt (hash (Function.update F y c)) v.pk (fromTag Γ (X.relabel v.pk ct)) := by
        rw [encrypt_write_coins (seed := sk.seed) rfl, encrypt_write_coins (seed := sk.seed) rfl]
        have hupd : Function.update F y c (fromTag Γ (X.relabel v.pk ct)) =
            F (fromTag Γ (X.relabel v.pk ct)) := Function.update_of_ne hne_y c F
        by_cases hxr : ∃ i, x i = fromTag Γ (X.relabel v.pk ct)
        · obtain ⟨i, hi⟩ := hxr
          rw [← hi, distinct.extend_apply, distinct.extend_apply]
        · rw [extend_apply' _ _ _ hxr, extend_apply' _ _ _ hxr, hupd]
      simp only [O_tag, twoOracles, answer, hderive₁, hderive₂, henc_eq]
    have hneigh : Neighbors (Law.pure ()) (O_tag (Function.update F y c)) (fun _ => O_tag F)
        (submits y) 1 (pointInd y) (fun _ => pointInd y) :=
      { pos := one_pos
        σ_nonneg := fun k q => by cases k <;> exact oneIf_nonneg _
        w_nonneg := fun _ k q => by cases k <;> exact oneIf_nonneg _
        single := fun k q => by
          refine Rare.of_pr one_pos (fun _ h => ?_) ?_
          · cases k with
            | hash =>
              rcases h with hsub | hne
              · exact hsub.elim
              · exact (oneIf_pos (hhash_ne q hne)).ge
            | decaps =>
              rcases h with hsub | hne
              · exact (oneIf_pos hsub).ge
              · exact (oneIf_pos (hdec_ne q hne)).ge
          · rw [mul_one]
            cases k with
            | hash =>
              exact (pr_le_oneIf_mul (p := (coinsAt sk.seed).Sees q y)
                (fun _ h => h.elim False.elim (hhash_ne q)) (Law.pr_le_one _ _)).trans_eq (one_mul _)
            | decaps =>
              exact (pr_le_oneIf_mul (p := fromTag Γ (X.relabel v.pk q) = y)
                (fun _ h => h.elim id (hdec_ne q)) (Law.pr_le_one _ _)).trans_eq (one_mul _)
        layer := fun n t => by
          refine Rare.of_pr one_pos (fun _ ⟨i, hi⟩ => ?_) ?_
          · have h1 : (1 : ℝ) ≤ pointInd y .hash (t i) := (oneIf_pos (hhash_ne (t i) hi)).ge
            exact h1.trans (Finset.single_le_sum (f := fun j => pointInd y .hash (t j))
              (fun j _ => oneIf_nonneg _) (Finset.mem_univ i))
          · rw [mul_one]
            by_cases hex : ∃ i, O_tag F .hash (t i) ≠ O_tag (Function.update F y c) .hash (t i)
            · obtain ⟨i, hi⟩ := hex
              have h1 : (1 : ℝ) ≤ ∑ j, pointInd y .hash (t j) :=
                (oneIf_pos (hhash_ne (t i) hi)).ge.trans
                  (Finset.single_le_sum (f := fun j => pointInd y .hash (t j))
                    (fun j _ => oneIf_nonneg _) (Finset.mem_univ i))
              exact (Law.pr_le_one _ _).trans (le_min le_rfl h1)
            · rw [Law.pr_eq_zero _ fun _ h => hex h]
              exact le_min zero_le_one (Finset.sum_nonneg fun j _ => oneIf_nonneg _) }
    have hr := hneigh.reaches_le B x_in (β := β) (by simp [β])
    simp only [Law.ex_pure, ← two_mul] at hr
    exact hr
  -- Step 3: Take expectation over `F`, resample `F y` as independent `c`, apply `decrypt_rarely_fails`, sum over `y`!
  have hmain : (unif (L.Point → Bits L.CoinPosition)).ex
      (fun F => ∑ y : L.Point, oneIf (fails y (F y)) * B.reaches (O_tag F) (submits y) x_in) ≤
      2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + (16 + 608 * (usage B).Δ) * (usage B).Q) := by
    rw [Law.ex_sum]
    have hy (y : L.Point) : (unif (L.Point → Bits L.CoinPosition)).ex
        (fun F => oneIf (fails y (F y)) * B.reaches (O_tag F) (submits y) x_in) ≤
        (unif (L.Point → Bits L.CoinPosition)).ex fun F =>
          2 * L.δ₂ * B.load (O_tag F) β (fun k q => 2 * pointInd y k q) x_in := by
      have hres := congrArg (·.ex (fun F : L.Point → Bits L.CoinPosition =>
        oneIf (fails y (F y)) * B.reaches (O_tag F) (submits y) x_in))
        ((isPart_update (K := fun _ => Bits L.CoinPosition) y).law_eq fun ω => ω)
      rw [law_id] at hres
      simp only [Law.ex_bind, ex_law] at hres
      rw [hres]
      refine Law.ex_mono _ fun F => ?_
      have hstep : (unif (Bits L.CoinPosition)).ex
          (fun c => oneIf (fails y (Function.update F y c y)) *
            B.reaches (O_tag (Function.update F y c)) (submits y) x_in) ≤
          (unif (Bits L.CoinPosition)).ex
            (fun c => oneIf (fails y c) * (2 * B.load (O_tag F) β (fun k q => 2 * pointInd y k q) x_in)) := by
        refine Law.ex_mono _ fun c => ?_
        rw [Function.update_self]
        exact mul_le_mul_of_nonneg_left (hreaches F y c) (oneIf_nonneg _)
      refine hstep.trans ?_
      rw [Law.ex_mul_const, ex_oneIf]
      have hfail : (unif (Bits L.CoinPosition)).pr (fails y) ≤ L.δ₂ := decrypt_rarely_fails A secret y
      have hload0 : 0 ≤ B.load (O_tag F) β (fun k q => 2 * pointInd y k q) x_in :=
        B.load_nonneg (O_tag F) x_in hβ_nonneg fun k q =>
          mul_nonneg (by norm_num) (by cases k <;> exact oneIf_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hfail (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hload0)
      linarith
    refine (Finset.sum_le_sum fun y _ => hy y).trans ?_
    rw [← Law.ex_sum]
    refine Law.ex_le_const _ fun F => ?_
    rw [← Finset.mul_sum, B.sum_load]
    have hsum_le : ∀ k q, (∑ y : L.Point, 2 * pointInd y k q) ≤ 2 := by
      intro k q
      rw [← Finset.mul_sum]
      refine mul_le_of_le_one_right (by norm_num) ?_
      cases k with
      | hash => exact sum_oneIf_le_one fun a b ha hb => Region.Sees.unique ha hb
      | decaps => exact sum_oneIf_le_one fun a b ha hb => ha.symm.trans hb
    have hmono := B.load_mono (O_tag F) x_in hβ_nonneg hsum_le
    rw [load_const_two] at hmono
    dsimp only [β] at hmono
    rw [queryDepth_eq_usage_delta] at hmono
    have hd2_nonneg : 0 ≤ L.δ₂ := δ₂_mem.1
    have hbound : 2 * L.δ₂ * B.load (O_tag F) β (fun k q => ∑ y : L.Point, 2 * pointInd y k q) x_in ≤
        2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + 2 * (8 + 304 * ((usage B).Δ : ℝ)) * (usage B).Q) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  exact (Law.abs_ex_sub_le _ hpt).trans hmain

/-- Linear-in-`δ₂` Steps 2 and 3 for fixed challenges. -/
theorem reading_the_tags_linear {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ}
    (B : L.LWEAttacker J) {sk : L.ExpandedKey} (secret : ∀ i, sk.vectors i ∈ L.lwe.Ω)
    {x : Fin J → L.Point} (distinct : Injective x) (r preKey) :
    |(unif L.Hash).ex (fun H => (unif (L.Point → Bits L.CoinPosition)).ex fun F =>
        let v := honest (L.matrix H sk.seed) sk x r
        play X B (L.decrypt sk) v ((coinsAt sk.seed).write H (extend x r F)) (keys X v H preKey)) -
      (unif (Pads L)).ex fun Γ => (unif L.Hash).ex fun H => fromTags X B sk x r preKey Γ (L.matrix H sk.seed) H| ≤
    1 / 2 ^ 336 +
      2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + (16 + 608 * (usage B).Δ) * (usage B).Q) := by
  rw [Law.ex_congr (unif (Pads L)) fun Γ => (coinsAt sk.seed).ex_write _, Law.ex_comm (unif (Pads L))]
  unfold fromTags keys planted retagged
  simp only [Region.read_write, Region.write_write, matrix_write_coins, derive_write_coins]
  refine Law.abs_ex_sub_le_const _ fun H => ?_
  have failures := (unif (Pads L)).abs_ex_sub_le_const fun Γ =>
    failures_are_not_found_linear X B secret distinct r Γ H fun c =>
      X.derive H (honest (L.matrix H sk.seed) sk x r).pk (preKey c) ((honest (L.matrix H sk.seed) sk x r).core c)
  refine (abs_sub_le ..).trans (add_le_add ?_ failures)
  exact tags_look_random (fun F => play X B _ _ ((coinsAt sk.seed).write H (extend x r F)) _) fun _ => play_mem_Icc ..

/-- Linear-in-`δ₂` staging without the secret key. -/
theorem without_secret_key_linear {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ}
    (B : L.LWEAttacker J) {sk : L.ExpandedKey} (secret : ∀ i, sk.vectors i ∈ L.lwe.Ω)
    (few : J ≤ 2 ^ 20) (real : Bool) :
    |(unif L.Hash).ex (withKey X B real sk) - staged X B real sk| ≤
      2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + (16 + 608 * (usage B).Δ) * (usage B).Q) +
      1 / 2 ^ 279 := by
  have hd2_nonneg : 0 ≤ L.δ₂ := δ₂_mem.1
  have repeats := rarely_repeats (ι := L.PointPosition) few (by simp)
  unfold withKey
  rw [Law.ex_comm]
  refine (abs_ex_sub_le_of_bad _ (¬ Injective ·)
    (ε := 1 / 2 ^ 336 +
      2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + (16 + 608 * (usage B).Δ) * (usage B).Q) + 1 / 2 ^ 700)
    (by positivity) (fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => play_mem_Icc ..)
    (fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ => ex_mem_Icc fun _ =>
      ex_mem_Icc fun _ => play_mem_Icc ..)
    fun x distinct => ?_).trans (by linarith)
  replace distinct := not_not.1 distinct
  rw [Law.ex_comm]
  refine Law.abs_ex_sub_le_const _ fun other => ?_
  refine le_of_eq_of_le (congrArg (|· - _|) ?_) <| Law.abs_ex_sub_le_const _ fun r => (abs_sub_le ..).trans <|
    add_le_add (reading_the_tags_linear X B secret distinct r (if real then fun c => r c ∘ inl else other))
      (Law.abs_ex_sub_le_const _ fun Γ => matrix_can_be_programmed sk.seed _ fun _ _ => play_mem_Icc ..)
  rw [(coinsAt sk.seed).ex_write, Law.ex_comm (unif (Fin J → Bits L.CoinPosition))]
  refine Law.ex_congr _ fun H => Eq.trans ?_ ((ex_plant distinct fun F r =>
    play X B (L.decrypt sk) (honest (L.matrix H sk.seed) sk x r) ((coinsAt sk.seed).write H F)
      (keys X (honest (L.matrix H sk.seed) sk x r) H (if real then fun c => r c ∘ inl else other))).trans
    (Law.ex_comm ..))
  unfold keys encrypted
  have publicKey (F) : L.publicKey ((coinsAt sk.seed).write H F) sk = keyFor (L.matrix H sk.seed) sk := by
    rw [Level.publicKey, matrix_write_coins, keyFor]
  simp only [publicKey, derive_write_coins, encrypt_write_coins (pk := keyFor _ sk) (seed := sk.seed) rfl]
  rfl

/-- **Zero-Floor Linear-in-`δ₂` Steps 0 to 3 (`game_can_be_staged_linear`):**
Strictly replaces `2 * (usage B).notices L.δ₂` in upstream `EitherKEM.LWE.game_can_be_staged`
with the linear term `2 * L.δ₂ * (9 * (u.N + u.Nd) + (16 + 608 * u.Δ) * u.Q)` for ANY general `B`. -/
theorem game_can_be_staged_linear {L : Level} [L.Listed] (X : L.Implementation) {J : ℕ}
    (B : L.LWEAttacker J) (few : J ≤ 2 ^ 20) (real : Bool) :
    |game X B real - (unif Seed).ex fun ζ => (unif Seed).ex fun seed =>
      (L.lwe.sample.iid (Fin L.ℓA)).ex fun e => staged X B real ⟨seed, e, ζ⟩| ≤
    2 * L.δ₂ * (9 * (((usage B).N : ℝ) + (usage B).Nd) + (16 + 608 * (usage B).Δ) * (usage B).Q) +
      3 * (usage B).notices (1 / 2 ^ 300) + 1 / 2 ^ 278 := by
  have tags := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    ((L.lwe.sample.iid (Fin L.ℓA)).abs_ex_sub_le fun _ => le_rfl).trans <| Law.ex_le_const_support _ fun e drawn =>
      without_secret_key_linear X B (sk := ⟨seed, e, ζ⟩)
        (fun i => (OneInstance.sampler.1 _ L.lwe_listed _ (Law.mem_support_pi.1 drawn i)).1) few real
  refine ((abs_sub_le ..).trans <| add_le_add (preKeys_in_place_of_keys X B few real) <|
    (abs_sub_le ..).trans (add_le_add (independent_key X B real) tags)).trans ?_
  linarith

/-- **Zero-Floor Unconditional Linear-O2H LWE Component Security (`lwe_component_linear_o2h_security_any_depth_zero_floor`):**
Identical to `lwe_component_linear_o2h_security_any_depth`, except replacing `4 * u.notices L.δ₂` with
the strictly linear `4 * L.δ₂ * (9 * (u.N + u.Nd) + (16 + 608 * u.Δ) * u.Q)` (eliminating `√(δ₂)` completely!). -/
theorem lwe_component_linear_o2h_security_any_depth_zero_floor {L : Level} [L.Listed]
    (X : L.Implementation) {J : ℕ} {B : L.LWEAttacker J} (h1 : B.IsOneCircuit)
    (hQ : 1 ≤ (usage B).Q) (few : J ≤ 2 ^ 20)
    {W : ℕ} (positive : 0 < W) (small : W ≤ L.lwe.Wmax)
    (hard : L.LWEIsQuantumHard W ∨ (B.gates = 0 ∧ L.LWEIsHard W)) :
    let u := usage B
    let d := max 3 u.Δ
    let Λ := segmentLoss d (le_max_left 3 _)
    let ω := √(L.Φ J * L.Trun u J / W)
    let ω_seg := √(L.Φ J * weightedSegmentTrun L u J / W)
    let α := √(4 * L.lwe.ρ ^ L.lwe.ℓ * J / 2 ^ L.lwe.m)
    let p_fa := ((((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * u.Q + ((J - 1 : ℕ) : ℝ)) *
      (1 / 2 ^ L.lwe.m))
    0 < Λ ∧ Λ < 25 * (d : ℝ) ^ (2 / 3 : ℝ) ∧
    X.lweAdvantage B ≤
      (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
      Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 +
      4 * L.δ₂ * (9 * ((u.N : ℝ) + u.Nd) + (16 + 608 * u.Δ) * u.Q) +
      6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270 := by
  intro u d Λ ω ω_seg α p_fa
  let w := OneCircuitWitness.ofIsOneCircuit h1
  have hsQ : segmentCount d (le_max_left 3 _) ≤ u.Q := segmentCount_max3_le_queries hQ
  refine ⟨segmentLoss_pos _, segmentLoss_lt _, ?_⟩
  have hstaged_seed (seed ζ : Seed) :
      |(L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B true ⟨seed, e, ζ⟩) -
        (L.lwe.sample.iid (Fin L.ℓA)).ex (fun e => staged X B false ⟨seed, e, ζ⟩)| ≤
        (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 +
        Λ * (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 := by
    have hlin := weighted_staged_linear_advantage_bound X w d (le_max_left 3 _)
      (fun wires => compileAttacker_hasQueryDepth_max3 (I := Queries L) w wires) seed ζ
    have hclass_sqrt := rarely_stops X B few positive small hard seed ζ false
    simp only [Usage.checked, Bool.false_eq_true, ite_false] at hclass_sqrt
    have hclass : stopChance X B seed ζ false ≤ (α * √(u.N + u.Nd + u.Q) + ω) ^ 2 :=
      (Real.sqrt_le_iff.1 hclass_sqrt).2
    have hseg_sqrt := weightedSegment_rarely_stops X w d (le_max_left 3 _) hsQ few positive small hard seed ζ
    have hseg : weightedSegmentStopChance X w d (le_max_left 3 _) seed ζ ≤
        (√(L.lwe.ρ ^ L.lwe.ℓ * J * p_fa) + ω_seg) ^ 2 :=
      (Real.sqrt_le_iff.1 hseg_sqrt).2
    have hmul := mul_le_mul_of_nonneg_left hseg (segmentLoss_pos (le_max_left 3 u.Δ)).le
    linarith
  have hstaged := (unif Seed).abs_ex_sub_le_const fun ζ => (unif Seed).abs_ex_sub_le_const fun seed =>
    hstaged_seed seed ζ
  have h0 := game_can_be_staged_linear X B few true
  have h1' := game_can_be_staged_linear X B few false
  refine ((abs_sub_le ..).trans <| add_le_add h0 <| (abs_sub_le ..).trans <|
    add_le_add hstaged ((abs_sub_comm ..).trans_le h1')).trans ?_
  linarith

end ZeroFloorStaging

/-- Exact strictly linear bound on `8 * level1.δ₂ * (9 * (u.N + u.Nd) + (16 + 608 * u.Δ) * u.Q)`
(`≤ 0.001 * γ` with **ZERO additive floor** for ALL `γ`!). -/
private theorem level1_eight_linear_delta2_le {T g D : ℕ} (hT : 2 ^ 60 ≤ T) {u : Usage}
    (hfew : FewQueries level1 u √(level1.shannon.keySearch T g D)) :
    let γ := level1.shannon.keySearch T g D
    8 * level1.δ₂ * (9 * ((u.N : ℝ) + u.Nd) + (16 + 608 * u.Δ) * u.Q) ≤ 0.001 * γ := by
  intro γ
  have hγ0 : 0 ≤ γ := keySearch_nonneg
  obtain ⟨hγ_lb, hsqrt_le⟩ := level1_sqrt_le_mul_gamma (g := g) (D := D) hT
  have hd2_le : level1.δ₂ ≤ 1 / 2 ^ 202 := by
    have hd2 : level1.δ₂ = 1 / 2 ^ (202.3 : ℝ) := rfl
    rw [hd2]; numerical
  have hqB : (u.N + u.Nd + u.Q : ℝ) ≤ 2 ^ 128 * √γ := by
    have := hfew.queries; rw [level1_lam] at this; linarith
  have hq_lin : (u.N + u.Nd + u.Q : ℝ) ≤ 2 ^ 170 * γ := by linarith
  have hΔQ : (u.Δ * u.Q : ℝ) ≤ 2 ^ 134 * γ := by
    have := hfew.rounds
    rw [level1_lam, Real.sq_sqrt hγ0] at this; linarith
  have hterm : 9 * ((u.N : ℝ) + u.Nd) + (16 + 608 * u.Δ) * u.Q ≤
      16 * (u.N + u.Nd + u.Q : ℝ) + 608 * (u.Δ * u.Q : ℝ) := by
    have hN0 : (0 : ℝ) ≤ u.N := Nat.cast_nonneg _
    have hNd0 : (0 : ℝ) ≤ u.Nd := Nat.cast_nonneg _
    linarith
  have hsum_lin : 9 * ((u.N : ℝ) + u.Nd) + (16 + 608 * u.Δ) * u.Q ≤ (16 * 2 ^ 170 + 608 * 2 ^ 134) * γ := by
    linarith
  have h0 : 0 ≤ 9 * ((u.N : ℝ) + u.Nd) + (16 + 608 * u.Δ) * u.Q := by positivity
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hd2_le (by positivity : (0 : ℝ) ≤ 8))
    hsum_lin h0 (by positivity)
  linarith

/-- **MAIN GOAL-2 ZERO-FLOOR LWE THEOREM (`level1_quantum_from_lwe_oneCircuit`):**
Unconditional **ZERO-FLOOR** linear-in-`γ` LWE security on `EitherKEM.level1` for ANY `IsOneCircuit`
attacker `E` (ZERO `SegmentTestBudget`, ZERO QRAM, ZERO additive floor, NO `2.1 √γ`, NO `OneLevelLower`!).
Holds for ANY `W_LWE` with:
- `2 ^ 241 ≤ W_LWE` when `J ≤ 1` (16 bits below upstream `level1.assumed`'s `2 ^ 257`), or
- `2 ^ 259 ≤ W_LWE` when `J ≤ 2 ^ 20` (16 bits below upstream `level1.assumed`'s `2 ^ 275`). -/
theorem level1_quantum_from_lwe_oneCircuit (X : level1.Implementation)
    {exposed : Set Part} (secret : Part.lwe ∉ exposed)
    {J W_LWE D : ℕ} (deep : 2 ^ 40 ≤ D)
    (small : W_LWE ≤ level1.lwe.Wmax) (hard : level1.LWEIsQuantumHard W_LWE)
    (covered : (J ≤ 1 ∧ 2 ^ 241 ≤ W_LWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ W_LWE))
    (E : level1.QuantumAttacker J) (h1 : E.IsOneCircuit) (depth : E.depth ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 1.0 * γ := by
  intro γ cheap
  have hmost : J ≤ 2 ^ 20 := by rcases covered with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hWpos : 0 < W_LWE := by rcases covered with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hPhiW : level1.Φ J / (W_LWE : ℝ) ≤ 1.816 * 2 ^ 24 * 16400 ^ 2 / 2 ^ 259 := by
    have hPhi0 : 0 ≤ level1.Φ J := Φ_nonneg level1_listed
    rcases covered with ⟨hJ1, hW1⟩ | ⟨hJ20, hW20⟩
    · have hP := level1_Phi_one_le hJ1
      have hWR : (2 : ℝ) ^ 241 ≤ W_LWE := by exact_mod_cast hW1
      have hdiv : level1.Φ J / (W_LWE : ℝ) ≤ (1.816 * 2 ^ 24 * 32 ^ 2) / 2 ^ 241 :=
        div_le_div₀ (by positivity) hP (by positivity) hWR
      exact hdiv.trans (by norm_num)
    · have hP := level1_Phi_many_le hJ20
      have hWR : (2 : ℝ) ^ 259 ≤ W_LWE := by exact_mod_cast hW20
      exact div_le_div₀ (by positivity) hP (by positivity) hWR
  obtain ⟨B, hB1, stages, combiner⟩ := reduces_to_lwe_component_oneCircuit level1 level1_listed X exposed secret J hmost E h1
  obtain ⟨hTrun, queriesB⟩ := staged_costs level1_listed stages
  have hWSeg := weightedSegmentTrun_staged_le level1_listed stages
  obtain ⟨-, -, -, gatesB, layersB⟩ := stages.rest
  set T := level1.T' E.classicalCost J
  set g := E.gates
  set u := usage B
  have hγ0 : 0 ≤ γ := keySearch_nonneg
  have hT60 : 2 ^ 60 ≤ T := (paysForQueries level1_listed E).2
  have hstepsT : (T : ℝ) ≤ 2 ^ 143 * γ := steps_le (L := level1)
  obtain ⟨hγ_lb, hsqrt_le⟩ := level1_sqrt_le_mul_gamma (T := T) (g := g) (D := D) hT60
  have smallE : FewQueries level1 (usage E) √γ :=
    fewQueries_quantum E level1_listed le_rfl depth (paysForQueries level1_listed E) deep cheap
  have smallB : FewQueries level1 u √γ :=
    fewQueries_quantum B level1_listed gatesB (layersB.trans depth) queriesB deep cheap
  have hcomb : (usage E).combinerError level1.κ J level1.δ₂ ≤ 0.20 * γ :=
    level1_combinerError_linear hmost hT60 (δ₂_le level1_listed |>.trans (by norm_num)) smallE
  have h8d2_lin := level1_eight_linear_delta2_le hT60 smallB
  have h6_300 : 2 * (6 * u.notices (1 / 2 ^ 300) + 1 / 2 ^ 270) ≤ 0.001 * γ := by
    have hr300 : (2 : ℝ) ^ level1.shannon.lam * (1 / 2 ^ 300) ≤ (1 / 2 ^ 78 : ℝ) ^ 2 := by
      have hlam : level1.shannon.lam = 143 := rfl
      rw [hlam]; norm_num
    have hn300 := smallB.notices_le (1 / 2 ^ 78) hr300 (by positivity)
    have hmul : 12 * (√γ * ((1 / 2 ^ 78 : ℝ) ^ 2 / 2 ^ 13 + (1 / 2 ^ 78 : ℝ) / 4)) ≤
        12 * (2 ^ 42 * γ * ((1 / 2 ^ 78 : ℝ) ^ 2 / 2 ^ 13 + (1 / 2 ^ 78 : ℝ) / 4)) := by gcongr
    linarith
  have hg_lin : (g : ℝ) ≤ 2 ^ 126 * γ := by
    have hD40 : (2 : ℝ) ^ 40 ≤ D := by exact_mod_cast deep
    rcases limited level1_listed T g D with hgd | hg2
    · have hlam : level1.shannon.lam = 143 := rfl
      rw [hlam] at hgd
      have : (g : ℝ) * 2 ^ 40 ≤ (g : ℝ) * D := mul_le_mul_of_nonneg_left hD40 (Nat.cast_nonneg g)
      linarith
    · have hlam : level1.shannon.lam = 143 := rfl
      rw [hlam] at hg2
      have hsq : (g : ℝ) ≤ 2 ^ 84 * √γ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt hγ0]; linarith
      linarith
  have hTrun_lin : (level1.Trun u J : ℝ) ≤ 2 ^ 169 * γ := by
    have h1' : (level1.Trun u J : ℝ) ≤ 533 * T + 2 ^ 42 * g := by exact_mod_cast hTrun
    linarith
  have hω2_le : level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ) ≤ 0.001 * γ := by
    have h1' : level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ) =
        (level1.Φ J / (W_LWE : ℝ)) * (level1.Trun u J : ℝ) := by ring
    rw [h1']
    have hmul : (level1.Φ J / (W_LWE : ℝ)) * (level1.Trun u J : ℝ) ≤
        (1.816 * 2 ^ 24 * 16400 ^ 2 / 2 ^ 259) * (2 ^ 169 * γ) :=
      mul_le_mul hPhiW hTrun_lin (Nat.cast_nonneg _) (by positivity)
    linarith
  have hα2_le : 4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m *
      (u.N + u.Nd + u.Q : ℝ) ≤ 0.001 * γ := by
    have hρ := ρ_pow_le level1_listed
    have hJR : (J : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hmost
    have hm : level1.lwe.m = 256 := rfl
    have hqB : (u.N + u.Nd + u.Q : ℝ) ≤ 2 ^ 128 * √γ := by
      have := smallB.queries; rw [level1_lam] at this; linarith
    have hq_lin : (u.N + u.Nd + u.Q : ℝ) ≤ 2 ^ 170 * γ := by linarith
    have hcoef : 4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m ≤ 4 * 8 * 2 ^ 20 / 2 ^ 256 := by
      rw [hm]
      have h1' : 4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) ≤ 4 * 8 * 2 ^ 20 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 4)) hJR
          (Nat.cast_nonneg J) (by positivity)
        linarith
      linarith
    have hmul := mul_le_mul hcoef hq_lin (by positivity) (by positivity)
    linarith
  -- Case split on whether `B` makes any superposed hash queries!
  by_cases hQ0 : u.Q = 0
  · -- Zero superposed queries: `u.Δ = 0`, so `u.notices level1.δ₂` ALREADY has ZERO `√` term!
    have : level1.Listed := ⟨level1_listed⟩
    have hΔ0 : u.Δ = 0 := Nat.le_zero.1 ((usage_bounds B).2.1.trans hQ0.le)
    have hcomp := lwe_component_is_secure level1 level1_listed X J hmost B W_LWE hWpos small (.inl hard)
    change X.lweAdvantage B ≤ Level.lweBound level1 u J W_LWE at hcomp
    dsimp only [Level.lweBound] at hcomp
    have h8d2_cl : 8 * u.notices level1.δ₂ ≤ 0.001 * γ := by
      unfold Usage.notices
      rw [hΔ0, hQ0]
      simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
      have hd2_le : level1.δ₂ ≤ 1 / 2 ^ 202 := by
        have hd2 : level1.δ₂ = 1 / 2 ^ (202.3 : ℝ) := rfl
        rw [hd2]; numerical
      have hqB : (u.N + u.Nd + u.Q : ℝ) ≤ 2 ^ 128 * √γ := by
        have := smallB.queries; rw [level1_lam] at this; linarith
      rw [hQ0, Nat.cast_zero, add_zero] at hqB
      have hq_lin : (u.N + u.Nd : ℝ) ≤ 2 ^ 170 * γ := by linarith
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hq_lin (by positivity : (0 : ℝ) ≤ 32))
        hd2_le (EitherKEM.LWE.δ₂_mem (L := level1)).1 (by positivity)
      linarith
    rw [hΔ0] at hcomp
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero] at hcomp
    have hρ0 : 0 ≤ level1.lwe.ρ ^ level1.lwe.ℓ := pow_nonneg level1.lwe.ρ_nonneg _
    set α := √(4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m)
    set ω := √(level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ))
    have hsq1 : (α * √(u.N + u.Nd + u.Q : ℝ) + ω) ^ 2 ≤
        2 * (4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m * (u.N + u.Nd + u.Q : ℝ)) +
        2 * (level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ)) := by
      have h2 := sq_nonneg (α * √(u.N + u.Nd + u.Q : ℝ) - ω)
      have ha2 : (α * √(u.N + u.Nd + u.Q : ℝ)) ^ 2 =
          4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m * (u.N + u.Nd + u.Q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ0) (Nat.cast_nonneg _)) (by positivity)),
          Real.sq_sqrt (by positivity)]
      have hw2 : ω ^ 2 = level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (Φ_nonneg level1_listed) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      linarith
    linarith
  · -- `1 ≤ u.Q`: apply our zero-floor unconditional `lwe_component_linear_o2h_security_any_depth_zero_floor`!
    have : level1.Listed := ⟨level1_listed⟩
    have hQ1 : 1 ≤ u.Q := Nat.pos_of_ne_zero hQ0
    have hΔ1 : 1 ≤ u.Δ := one_le_delta_of_one_le_queries (OneCircuitWitness.ofIsOneCircuit hB1) hQ1
    have hΔ_max : (u.Δ : ℝ) ≤ 2 ^ 66 := by
      have := smallB.rounds_le level1_listed (usage_bounds B).2.1 cheap
      rwa [level1_maxRounds] at this
    set d := max 3 u.Δ
    have hd_ge3 : 3 ≤ d := le_max_left 3 _
    have hd_le_3Δ : (d : ℝ) ≤ 3 * (u.Δ : ℝ) := by
      have : d ≤ 3 * u.Δ := max_le (by omega) (by omega)
      exact_mod_cast this
    have hd_le_66 : (d : ℝ) ≤ 2 ^ 66 := by
      have h3 : (3 : ℝ) ≤ 2 ^ 66 := by norm_num
      have hmax : (d : ℝ) = max (3 : ℝ) (u.Δ : ℝ) := by exact_mod_cast (Nat.cast_max 3 u.Δ)
      rw [hmax]
      exact max_le h3 hΔ_max
    have hd_23_le_44 : (d : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ 44 := by
      calc (d : ℝ) ^ (2 / 3 : ℝ) ≤ ((2 : ℝ) ^ (66 : ℝ)) ^ (2 / 3 : ℝ) := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg d) ?_ (by norm_num)
            exact_mod_cast hd_le_66
        _ = (2 : ℝ) ^ ((66 : ℝ) * (2 / 3 : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = 2 ^ 44 := by norm_num
    have hd_23_le_d : (d : ℝ) ^ (2 / 3 : ℝ) ≤ d := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      calc (d : ℝ) ^ (2 / 3 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
        _ = d := Real.rpow_one _
    have hd_13_le_d : (d : ℝ) ^ (1 / 3 : ℝ) ≤ d := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      calc (d : ℝ) ^ (1 / 3 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
        _ = d := Real.rpow_one _
    obtain ⟨hΛpos, hΛlt, hlwe⟩ :=
      lwe_component_linear_o2h_security_any_depth_zero_floor X hB1 hQ1 hmost hWpos small (.inl hard)
    set Λ := segmentLoss d (le_max_left 3 _)
    set ω := √(level1.Φ J * level1.Trun u J / W_LWE)
    set ω_seg := √(level1.Φ J * weightedSegmentTrun level1 u J / W_LWE)
    set α := √(4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m)
    set p_fa := ((((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * u.Q + ((J - 1 : ℕ) : ℝ)) *
      (1 / 2 ^ level1.lwe.m))
    have hΛ_44 : Λ ≤ 25 * 2 ^ 44 := by linarith
    have hΛ_3Δ : Λ ≤ 75 * (u.Δ : ℝ) := by linarith
    have hΔg : (u.Δ * g : ℝ) ≤ 2 ^ 151 * γ := by
      have hdg := rounds_mul_gates_le (T := T) B level1_listed gatesB (layersB.trans depth)
      rw [level1_lam] at hdg
      change (u.Δ : ℝ) * (g : ℝ) ≤ 2 ^ 8 * (2 ^ 143 * γ) at hdg
      linarith
    have hΛ_Trun : Λ * (weightedSegmentTrun level1 u J : ℝ) ≤ 43850 * 2 ^ 187 * γ := by
      have hws : (weightedSegmentTrun level1 u J : ℝ) ≤ 1562 * T + 2 ^ 42 * g := by exact_mod_cast hWSeg
      have h1' : Λ * (1562 * (T : ℝ)) ≤ 25 * 2 ^ 44 * (1562 * (2 ^ 143 * γ)) :=
        mul_le_mul hΛ_44 (by linarith) (by positivity) (by positivity)
      have h2' : Λ * (2 ^ 42 * (g : ℝ)) ≤ 75 * 2 ^ 42 * (2 ^ 151 * γ) := by
        calc Λ * (2 ^ 42 * (g : ℝ)) ≤ (75 * (u.Δ : ℝ)) * (2 ^ 42 * (g : ℝ)) :=
              mul_le_mul_of_nonneg_right hΛ_3Δ (by positivity)
          _ = 75 * 2 ^ 42 * ((u.Δ : ℝ) * g) := by ring
          _ ≤ 75 * 2 ^ 42 * (2 ^ 151 * γ) := mul_le_mul_of_nonneg_left hΔg (by positivity)
      have hmul : Λ * (weightedSegmentTrun level1 u J : ℝ) ≤ Λ * (1562 * T + 2 ^ 42 * g) :=
        mul_le_mul_of_nonneg_left hws hΛpos.le
      linarith
    have h4Λω2 : 4 * (Λ * ω_seg ^ 2) ≤ 0.35 * γ := by
      have hsq : ω_seg ^ 2 = level1.Φ J * (weightedSegmentTrun level1 u J : ℝ) / (W_LWE : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (Φ_nonneg level1_listed) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      rw [hsq]
      have hre : 4 * (Λ * (level1.Φ J * (weightedSegmentTrun level1 u J : ℝ) / (W_LWE : ℝ))) =
          4 * (level1.Φ J / (W_LWE : ℝ)) * (Λ * (weightedSegmentTrun level1 u J : ℝ)) := by ring
      rw [hre]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hPhiW (by positivity : (0 : ℝ) ≤ 4))
        hΛ_Trun (mul_nonneg hΛpos.le (Nat.cast_nonneg _)) (by positivity)
      linarith
    have hρ0 : 0 ≤ level1.lwe.ρ ^ level1.lwe.ℓ := pow_nonneg level1.lwe.ρ_nonneg _
    have hpfa0 : 0 ≤ p_fa := by unfold p_fa; positivity
    have h4Λfa : 4 * (Λ * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa)) ≤ 0.001 * γ := by
      have hρ := ρ_pow_le level1_listed
      have hJR : (J : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hmost
      have hJm1 : ((J - 1 : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast (Nat.sub_le J 1).trans hmost
      have hΔQ : (u.Δ * u.Q : ℝ) ≤ 2 ^ 134 * γ := by
        have := smallB.rounds
        rw [level1_lam, Real.sq_sqrt hγ0] at this; linarith
      have hd_lin : (d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8 ≤ 36 * (u.Δ : ℝ) := by
        have h1Δ : (1 : ℝ) ≤ u.Δ := by exact_mod_cast hΔ1
        linarith
      have hnum : ((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * u.Q + ((J - 1 : ℕ) : ℝ) ≤
          37 * 2 ^ 134 * γ := by
        have h1' : ((d : ℝ) + 8 * (d : ℝ) ^ (1 / 3 : ℝ) + 8) * (u.Q : ℝ) ≤ 36 * (u.Δ * u.Q : ℝ) := by
          have := mul_le_mul_of_nonneg_right hd_lin (Nat.cast_nonneg u.Q)
          linarith
        linarith
      have hpfa_le : p_fa ≤ 37 * 2 ^ 134 * γ / 2 ^ 256 := by
        unfold p_fa
        rw [level1_m, mul_one_div]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have hcoef : 4 * (Λ * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ))) ≤ 4 * (25 * 2 ^ 44 * (8 * 2 ^ 20)) := by
        have hρJ : level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) ≤ 8 * 2 ^ 20 :=
          mul_le_mul hρ hJR (Nat.cast_nonneg J) (by norm_num)
        have hΛρJ : Λ * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ)) ≤ 25 * 2 ^ 44 * (8 * 2 ^ 20) :=
          mul_le_mul hΛ_44 hρJ (mul_nonneg hρ0 (Nat.cast_nonneg J)) (by positivity)
        linarith
      have hre : 4 * (Λ * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa)) =
          4 * (Λ * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ))) * p_fa := by ring
      rw [hre]
      have hmul := mul_le_mul hcoef hpfa_le hpfa0 (by positivity)
      linarith
    have hsq1 : (α * √(u.N + u.Nd + u.Q : ℝ) + ω) ^ 2 ≤
        2 * (4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m * (u.N + u.Nd + u.Q : ℝ)) +
        2 * (level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ)) := by
      have h2 := sq_nonneg (α * √(u.N + u.Nd + u.Q : ℝ) - ω)
      have ha2 : (α * √(u.N + u.Nd + u.Q : ℝ)) ^ 2 =
          4 * level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) / 2 ^ level1.lwe.m * (u.N + u.Nd + u.Q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ0) (Nat.cast_nonneg _)) (by positivity)),
          Real.sq_sqrt (by positivity)]
      have hw2 : ω ^ 2 = level1.Φ J * (level1.Trun u J : ℝ) / (W_LWE : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (Φ_nonneg level1_listed) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      linarith
    have hsq2 : (√(level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa) + ω_seg) ^ 2 ≤
        2 * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa) + 2 * ω_seg ^ 2 := by
      have h2 := sq_nonneg (√(level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa) - ω_seg)
      have hfa2 : √(level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa) ^ 2 =
          level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg hρ0 (Nat.cast_nonneg J)) hpfa0)
      linarith
    have hΛsq2 : Λ * (√(level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa) + ω_seg) ^ 2 ≤
        2 * (Λ * (level1.lwe.ρ ^ level1.lwe.ℓ * (J : ℝ) * p_fa)) + 2 * (Λ * ω_seg ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsq2 hΛpos.le
      linarith
    linarith

/-- Immediate zero-floor corollary under upstream `level1.assumed`'s `2^257` (`J ≤ 1`) and `2^275` (`J ≤ 2^20`). -/
theorem level1_quantum_from_lwe_assumed_oneCircuit {W : AssumedCosts} (assumed : W ∈ level1.assumed)
    (X : level1.Implementation) {exposed : Set Part} (secret : Part.lwe ∉ exposed)
    {J D : ℕ} (few : J ≤ W.ciphertexts) (deep : 2 ^ 40 ≤ D)
    (hard : level1.LWEIsQuantumHard (2 ^ W.quantumLWE))
    (E : level1.QuantumAttacker J) (h1 : E.IsOneCircuit) (depth : E.depth ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 1.0 * γ := by
  have hsmall := (assumed_le level1 level1_listed W assumed).2.2
  have hcov : (J ≤ 1 ∧ 2 ^ 241 ≤ 2 ^ W.quantumLWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ 2 ^ W.quantumLWE) := by
    rcases List.mem_pair.1 assumed with rfl | rfl
    · exact .inl ⟨few, Nat.pow_le_pow_right (by decide) (by decide)⟩
    · exact .inr ⟨few, Nat.pow_le_pow_right (by decide) (by decide)⟩
  exact level1_quantum_from_lwe_oneCircuit X secret deep hsmall hard hcov E h1 depth

/-! ## Part C: Decoding Branch & Full End-to-End Zero-Floor `EitherKEM-1` Linear-in-`γ` Hybrid Combiner Theorem -/

/-- **Decoding branch (`level1_quantum_from_decoding_oneCircuit`):**
Combines `reduces_to_shannonKEM_oneCircuit` directly with upstream `ShannonKEM.KEM.one_circuit_attackers`
(`margin = 40` on `quantumLevel1` for `J ≤ 1`, and `margin = 27` on `quantumLevel1Short` for `J ≤ 2^20`),
giving **PURELY LINEAR `≤ 2.35 * γ`** with **ZERO additive floor**! -/
theorem level1_quantum_from_decoding_oneCircuit (X : level1.Implementation)
    {exposed : Set Part} (secret : Part.shannon ∉ exposed)
    {J D : ℕ} (deep : 2 ^ 40 ≤ D)
    (hard : (J ≤ 1 ∧ quantumLevel1.Assumption 40 D) ∨ (J ≤ 2 ^ 20 ∧ quantumLevel1Short.Assumption 27 D))
    (E : level1.QuantumAttacker J) (h1 : E.IsOneCircuit) (depth : E.depth ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 2.35 * γ := by
  intro γ cheap
  have hmost : J ≤ 2 ^ 20 := by rcases hard with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨B, hB1, stages, combiner⟩ :=
    reduces_to_shannonKEM_oneCircuit level1 level1_listed X exposed secret J hmost E h1 hashGates le_rfl level1.shannon.d
  obtain ⟨steps, hashes, decapsulations, -, -, gatesB, layersB⟩ := stages
  have work : B.classicalCost + level1.shannon.d * J ≤ E.classicalCost + level1.d * J + 2 ^ 56 + 2 ^ 49 := by
    rw [classicalCost_eq E, classicalCost_eq B]
    generalize usage B = b at *
    generalize usage E = e at *
    have hsd : level1.shannon.d = level1.d / 256 := shannon_d_eq level1 level1_listed
    have hd1 : level1.d = 2 ^ 39 := rfl
    simp only [hsd, hd1, hashGates] at steps ⊢
    omega
  have shallow : QuantumLevel.D' (L := level1.shannon) B ≤ D := max_le (layersB.trans depth) deep
  have search : QuantumLevel.γ' (L := level1.shannon) B ≤ 1.07 * γ := keySearch_le_mul (by norm_num)
    (by
      have := (Nat.cast_le (α := ℝ)).2 work
      push_cast [QuantumLevel.T', Level.T'] at this ⊢
      linarith [(by positivity : (0 : ℝ) ≤ E.classicalCost + level1.d * J)]) gatesB shallow
  have hcomp : X.shannon.advantage (h := hashGates) (d := level1.shannon.d) B.accepts ≤
      QuantumLevel.γ' (L := level1.shannon) B := by
    obtain ⟨one1, many1, -, -, -, -⟩ := ShannonKEM.KEM.one_circuit_attackers
    rcases hard with ⟨hJ1, hAss⟩ | ⟨hJ20, hAss⟩
    · have hAss' : quantumLevel1.Assumption (40 + 0) (QuantumLevel.D' (L := quantumLevel1) B) :=
        fun p mem M within => hAss p mem M (within.trans (min_le_min_right _
          (mul_le_mul_of_nonneg_left (Nat.cast_le.2 shallow) (by positivity))))
      have hb := one1 X.shannon J hJ1 B 0 hAss' hB1
      rw [pow_zero, one_mul] at hb
      exact hb
    · have hAss' : quantumLevel1Short.Assumption (27 + 0) (QuantumLevel.D' (L := quantumLevel1Short) B) :=
        fun p mem M within => hAss p mem M (within.trans (min_le_min_right _
          (mul_le_mul_of_nonneg_left (Nat.cast_le.2 shallow) (by positivity))))
      have hb := many1 X.shannon J hJ20 B 0 hAss' hB1
      rw [pow_zero, one_mul] at hb
      exact hb
  have smallE : FewQueries level1 (usage E) √γ :=
    fewQueries_quantum E level1_listed le_rfl depth (paysForQueries level1_listed E) deep cheap
  have hcomb : (usage E).combinerError level1.κ J level1.δ₁ ≤ 0.20 * γ :=
    level1_combinerError_linear hmost (paysForQueries level1_listed E).2 (δ₁_le level1_listed) smallE
  have hγ0 : 0 ≤ γ := keySearch_nonneg
  linarith

/-- **FULL END-TO-END ZERO-FLOOR `EitherKEM-1` LINEAR-IN-`γ` HYBRID COMBINER THEOREM
(`eitherKEM1_oneCircuit_linear_quantum_security`):**
If EITHER:
- ShannonKEM decoding is hard (`quantumLevel1.Assumption 40 D` for `J ≤ 1`, or `quantumLevel1Short.Assumption 27 D`
  for `J ≤ 2 ^ 20`) and `.shannon ∉ exposed`, OR
- LWE is quantum-hard at `W_LWE` (`2 ^ 241 ≤ W_LWE ≤ Wmax` for `J ≤ 1`, or `2 ^ 259 ≤ W_LWE ≤ Wmax`
  for `J ≤ 2 ^ 20` — 16 full bits better than upstream `level1.assumed`'s `2 ^ 257 / 2 ^ 275`!) and `.lwe ∉ exposed`,

then EVERY `IsOneCircuit` quantum attacker `E` against `EitherKEM.level1` satisfies:
- **`X.advantage exposed E.accepts ≤ 2.35 * γ`** for ALL `γ ≤ 1 / 4` (**ZERO ADDITIVE FLOOR!**), AND
- **`X.advantage exposed E.accepts ≤ 4 * γ`** unconditionally for ALL `γ` (**ZERO ADDITIVE FLOOR!**)!

**NO `2.1 √γ` square-root loss, NO `1 / 2^57` floor, NO `OneLevelLower`, ZERO `SegmentTestBudget`, ZERO QRAM!** -/
theorem eitherKEM1_oneCircuit_linear_quantum_security (X : level1.Implementation)
    {exposed : Set Part} {J W_LWE D : ℕ} (deep : 2 ^ 40 ≤ D)
    (either :
      (((J ≤ 1 ∧ quantumLevel1.Assumption 40 D) ∨ (J ≤ 2 ^ 20 ∧ quantumLevel1Short.Assumption 27 D)) ∧
        Part.shannon ∉ exposed) ∨
      (((J ≤ 1 ∧ 2 ^ 241 ≤ W_LWE) ∨ (J ≤ 2 ^ 20 ∧ 2 ^ 259 ≤ W_LWE)) ∧
        W_LWE ≤ level1.lwe.Wmax ∧ level1.LWEIsQuantumHard W_LWE ∧ Part.lwe ∉ exposed))
    (E : level1.QuantumAttacker J) (h1 : E.IsOneCircuit) (depth : E.depth ≤ D) :
    let γ := level1.shannon.keySearch (level1.T' E.classicalCost J) E.gates D
    (γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 2.35 * γ) ∧
    X.advantage exposed E.accepts ≤ 4 * γ := by
  intro γ
  have hcheap : γ ≤ 1 / 4 → X.advantage exposed E.accepts ≤ 2.35 * γ := by
    intro cheap
    rcases either with ⟨hdec, hsec⟩ | ⟨hcov, hsmall, hlwe, hsec⟩
    · exact level1_quantum_from_decoding_oneCircuit X hsec deep hdec E h1 depth cheap
    · have h := level1_quantum_from_lwe_oneCircuit X hsec deep hsmall hlwe hcov E h1 depth cheap
      have hγ0 : 0 ≤ γ := keySearch_nonneg
      linarith
  refine ⟨hcheap, ?_⟩
  rcases le_total γ (1 / 4) with cheap | costly
  · have hγ0 : 0 ≤ γ := keySearch_nonneg
    linarith [hcheap cheap]
  · have hle1 : X.advantage exposed E.accepts ≤ 1 := advantage_le_one X exposed E
    linarith

end Level1Numbers
end Bridges.EitherKEMLevel1Linear

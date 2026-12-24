import QuantumSponge.Hashing.Sponge
import QuantumSponge.Hashing.Padding
import QuantumSponge.Games.Composition
import QuantumSponge.Games.Numbers

/-! # Companion Bridge: Upstream `000094` Quantum Sponge Indifferentiability at Cat-1 `SHAKE256 + 64 B pk_hash`

Instantiates upstream `QuantumSponge.sponge_is_indifferentiable`, `QuantumSponge.composition`, and
`QuantumSponge.search_games` (`000094-sponge-quantum-indifferentiable`) directly on upstream
`QuantumSponge.SHA3.shake256.mode` (`r = 1088` bits = 136 B, `c = 512` bits) at the Category-1
`SHAKE256 + 64 B pk_hash` cost budget (`k = 32,887` native sponge blocks/proof + `2,378` one-time
`pk_hash` blocks at `q = 2^64` proofs, plus conservative `2k - 1` cost `65,766 * 2^64 + 4,755`).

Zero `sorry`, zero custom axioms. -/

noncomputable section

namespace Bridges.QuantumSpongeCat1

open QuantumSponge Shared.Quantum
set_option exponentiation.threshold 600

/-- Native `000094` sponge-evaluation budget for `2^64` Category-1 proofs with `SHAKE256 + 64 B pk_hash`
(`k = 32,887` sponge blocks per proof plus `2,378` one-time `pk_hash` blocks). -/
def cat1NativeCost : ℕ := 32887 * 2 ^ 64 + 2378

/-- Conservative `2k - 1` budget for `2^64` Category-1 proofs with `SHAKE256 + 64 B pk_hash`. -/
def cat1ConservativeCost : ℕ := 65766 * 2 ^ 64 + 4755

/-- The FIPS 202 `SHAKE256` padding rule `pad101 1088 (M ++ [1, 1, 1, 1])` is sponge-compliant. -/
theorem spongeCompliant_shake256 :
    SpongeCompliant (fun M => pad101 1088 (M ++ SHA3.shake256.suffix)) where
  ne_nil M := (spongeCompliant_pad101 (by omega : 0 < 1088)).ne_nil (M ++ SHA3.shake256.suffix)
  eq_of_append M M' j h :=
    List.append_cancel_right
      ((spongeCompliant_pad101 (by omega : 0 < 1088)).eq_of_append
        (M ++ SHA3.shake256.suffix) (M' ++ SHA3.shake256.suffix) j h)

/-- Upstream `SHA3.shake256.mode` (`r = 1088, c = 512`) is indifferentiable from a random oracle
with capacity `512` and `3` hash queries per simulator call. -/
theorem shake256_indifferentiable :
    Indifferentiable bothWays SHA3.shake256.mode (capacity := 512) (queries := 3) :=
  sponge_is_indifferentiable 1088 512 0
    (fun M => pad101 1088 (M ++ SHA3.shake256.suffix)) ⊤
    (by omega) spongeCompliant_shake256

/-- Concrete `15 * theta 512 q ≤ 2^(-133)` bound for all `q ≤ cat1NativeCost` (`≈ 2^(-133.59)`). -/
theorem fifteen_theta_cat1_native_le {q : ℕ} (hq : q ≤ cat1NativeCost) :
    15 * theta 512 q ≤ 1 / (2 : ℝ) ^ 133 := by
  have hq_real : (q : ℝ) ≤ 32888 * (2 : ℝ) ^ 64 := by
    have hnat : q ≤ 32888 * 2 ^ 64 := hq.trans (by unfold cat1NativeCost; omega)
    exact_mod_cast hnat
  have hq4_real : (q : ℝ) + 4 ≤ 32888 * (2 : ℝ) ^ 64 := by
    have hnat : q + 4 ≤ 32888 * 2 ^ 64 := by unfold cat1NativeCost at hq; omega
    exact_mod_cast hnat
  have hbound : 225 * ((q : ℝ) ^ 2 * ((q : ℝ) + 4)) * (2 : ℝ) ^ 266 ≤ (2 : ℝ) ^ 512 := by
    calc
      225 * ((q : ℝ) ^ 2 * ((q : ℝ) + 4)) * (2 : ℝ) ^ 266
        ≤ 225 * ((32888 * (2 : ℝ) ^ 64) ^ 2 * (32888 * (2 : ℝ) ^ 64)) * (2 : ℝ) ^ 266 := by gcongr
      _ ≤ (2 : ℝ) ^ 512 := by norm_num
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, theta_sq, one_div_pow, ← pow_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h15 : (15 : ℝ) ^ 2 = 225 := by norm_num
  have h266 : (133 : ℕ) * 2 = 266 := by norm_num
  rw [h15, h266]
  linarith

/-- Concrete `15 * theta 512 q ≤ 2^(-132)` bound for all `q ≤ cat1ConservativeCost` (`≈ 2^(-132.09)`). -/
theorem fifteen_theta_cat1_conservative_le {q : ℕ} (hq : q ≤ cat1ConservativeCost) :
    15 * theta 512 q ≤ 1 / (2 : ℝ) ^ 132 := by
  have hq_real : (q : ℝ) ≤ 65767 * (2 : ℝ) ^ 64 := by
    have hnat : q ≤ 65767 * 2 ^ 64 := hq.trans (by unfold cat1ConservativeCost; omega)
    exact_mod_cast hnat
  have hq4_real : (q : ℝ) + 4 ≤ 65767 * (2 : ℝ) ^ 64 := by
    have hnat : q + 4 ≤ 65767 * 2 ^ 64 := by unfold cat1ConservativeCost at hq; omega
    exact_mod_cast hnat
  have hbound : 225 * ((q : ℝ) ^ 2 * ((q : ℝ) + 4)) * (2 : ℝ) ^ 264 ≤ (2 : ℝ) ^ 512 := by
    calc
      225 * ((q : ℝ) ^ 2 * ((q : ℝ) + 4)) * (2 : ℝ) ^ 264
        ≤ 225 * ((65767 * (2 : ℝ) ^ 64) ^ 2 * (65767 * (2 : ℝ) ^ 64)) * (2 : ℝ) ^ 264 := by gcongr
      _ ≤ (2 : ℝ) ^ 512 := by norm_num
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, theta_sq, one_div_pow, ← pow_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h15 : (15 : ℝ) ^ 2 = 225 := by norm_num
  have h264 : (132 : ℕ) * 2 = 264 := by norm_num
  rw [h15, h264]
  linarith

/-- Concrete search-game additive error `288 * q^2 * (q + 4) / 2^512 ≤ 2^(-266)` for `q ≤ cat1NativeCost`. -/
theorem search_error_cat1_native_le {q : ℕ} (hq : q ≤ cat1NativeCost) :
    288 * (q : ℝ) ^ 2 * ((q : ℝ) + 4) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 266 := by
  have hq_real : (q : ℝ) ≤ 32888 * (2 : ℝ) ^ 64 := by
    have hnat : q ≤ 32888 * 2 ^ 64 := hq.trans (by unfold cat1NativeCost; omega)
    exact_mod_cast hnat
  have hq4_real : (q : ℝ) + 4 ≤ 32888 * (2 : ℝ) ^ 64 := by
    have hnat : q + 4 ≤ 32888 * 2 ^ 64 := by unfold cat1NativeCost at hq; omega
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    288 * (q : ℝ) ^ 2 * ((q : ℝ) + 4) * (2 : ℝ) ^ 266
      ≤ 288 * (32888 * (2 : ℝ) ^ 64) ^ 2 * (32888 * (2 : ℝ) ^ 64) * (2 : ℝ) ^ 266 := by gcongr
    _ ≤ 1 * (2 : ℝ) ^ 512 := by norm_num

/-- Concrete search-game additive error `288 * q^2 * (q + 4) / 2^512 ≤ 2^(-263)` for `q ≤ cat1ConservativeCost`. -/
theorem search_error_cat1_conservative_le {q : ℕ} (hq : q ≤ cat1ConservativeCost) :
    288 * (q : ℝ) ^ 2 * ((q : ℝ) + 4) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 263 := by
  have hq_real : (q : ℝ) ≤ 65767 * (2 : ℝ) ^ 64 := by
    have hnat : q ≤ 65767 * 2 ^ 64 := hq.trans (by unfold cat1ConservativeCost; omega)
    exact_mod_cast hnat
  have hq4_real : (q : ℝ) + 4 ≤ 65767 * (2 : ℝ) ^ 64 := by
    have hnat : q + 4 ≤ 65767 * 2 ^ 64 := by unfold cat1ConservativeCost at hq; omega
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    288 * (q : ℝ) ^ 2 * ((q : ℝ) + 4) * (2 : ℝ) ^ 263
      ≤ 288 * (65767 * (2 : ℝ) ^ 64) ^ 2 * (65767 * (2 : ℝ) ^ 64) * (2 : ℝ) ^ 263 := by gcongr
    _ ≤ 1 * (2 : ℝ) ^ 512 := by norm_num

/-- **Cat-1 `SHAKE256 + 64 B pk_hash` Indifferentiability Bound (Distinguishers):**
Instantiates upstream `QuantumSponge.sponge_is_indifferentiable` on `SHA3.shake256.mode`.
A single simulator `S` making at most `3` hash queries per call keeps distinguishing advantage
at most `2^(-133)` for every distinguisher up to the native Cat-1 `2^64`-proof budget (`k = 32,887`),
and at most `2^(-132)` up to the conservative `2k - 1` budget (`65,766`). -/
theorem cat1_shake256_pkhash_distinguisher_bound :
    ∃ S : Simulator ((Bool × Word 1600) × Word 1600) SHA3.shake256.mode.length,
      (∀ t, S.queries t ≤ 3 ∧ SHA3.shake256.mode.cost (S.requests t) ≤ t + 1) ∧
      (∀ D : HashDistinguisher ((Bool × Word 1600) × Word 1600) (List Bit),
        D.cost 1 SHA3.shake256.mode.cost ≤ cat1NativeCost →
        |pReal SHA3.shake256.mode (.oracle bothWays) D - pIdeal S D| ≤ 1 / (2 : ℝ) ^ 133) ∧
      (∀ D : HashDistinguisher ((Bool × Word 1600) × Word 1600) (List Bit),
        D.cost 1 SHA3.shake256.mode.cost ≤ cat1ConservativeCost →
        |pReal SHA3.shake256.mode (.oracle bothWays) D - pIdeal S D| ≤ 1 / (2 : ℝ) ^ 132) := by
  obtain ⟨S, hqueries, hbounds⟩ := shake256_indifferentiable
  refine ⟨S, hqueries, ?_, ?_⟩
  · intro D hD
    exact (hbounds cat1NativeCost D hD).2.trans (fifteen_theta_cat1_native_le le_rfl)
  · intro D hD
    exact (hbounds cat1ConservativeCost D hD).2.trans (fifteen_theta_cat1_conservative_le le_rfl)

/-- Helper: `Distinguisher.untilReply` preserves nonnegativity. -/
private theorem untilReply_nonneg {Q F W : Type} [Fintype Q] [Fintype F] [Fintype W]
    (O : Op F)
    (rest : ∀ (V : Type) [Fintype V], Distinguisher Q (fun _ : Unit => F) (Q × V) → Ket ((Q × V) × W) → ℝ)
    (hrest : ∀ (V : Type) [Fintype V] (A : Distinguisher Q (fun _ : Unit => F) (Q × V)) (ψ : Ket ((Q × V) × W)),
      0 ≤ rest V A ψ)
    {V : Type} [Fintype V] (A : Distinguisher Q (fun _ : Unit => F) V) (ψ : Ket (V × W)) :
    0 ≤ A.untilReply O rest ψ := by
  induction A with
  | output _ => exact le_rfl
  | measure M _ next ih => exact Finset.sum_nonneg fun i _ => ih i _
  | call next => exact hrest _ next ψ
  | hash _ next ih => exact ih _

/-- Helper: `Distinguisher.playFrom` is always nonnegative. -/
private theorem playFrom_nonneg {Q F Kind : Type} [Fintype Q] [Fintype F]
    {R : Kind → Type} [∀ κ, Fintype (R κ)]
    (H : ∀ κ, Op (R κ)) (O : Op F)
    {W : Type} [Fintype W] (game : Distinguisher Q R W)
    (V : Type) [Fintype V] (A : Distinguisher Q (fun _ : Unit => F) (Q × V)) (ψ : Ket (W × V)) :
    0 ≤ game.playFrom H O V A ψ := by
  induction game generalizing V with
  | output b =>
    dsimp [Distinguisher.playFrom]
    split_ifs
    · exact normSq_nonneg ψ
    · exact le_rfl
  | measure M _ next ih => exact Finset.sum_nonneg fun i _ => ih i V A _
  | call next ih => exact untilReply_nonneg O _ (fun V' _ A' χ => ih V' A' (handOver χ)) A (handOver ψ)
  | hash _ next ih => exact ih V A _

/-- **Cat-1 `SHAKE256 + 64 B pk_hash` Single-Stage Composition & Search-Game Bound:**
Instantiates upstream `QuantumSponge.composition` and `QuantumSponge.search_games` directly on
`SHA3.shake256.mode`. For any adversary `A` with `A.queries ≤ T` and any single-stage game `game`
with `game.cost 0 SHA3.shake256.mode.cost ≤ q` and `T + q ≤ cat1NativeCost`, there is an oracle-only
adversary `B` with `B.queries ≤ 3 * T` and `SHA3.shake256.mode.cost requests ≤ T` such that:
1. Decision advantage: `|p_real - p_ideal| ≤ 2^(-133)`, AND
2. Search-game bound (square root eliminated): `p_real ≤ 2 * p_ideal + 2^(-266)`. -/
theorem cat1_shake256_pkhash_composition_and_search
    {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : Adversary Q ((Bool × Word 1600) × Word 1600)) (T : ℕ) (hA : A.queries ≤ T) :
    ∃ (requests : Finset (List Bit × ℕ)) (B : Adversary Q (HashRegister requests)),
      B.queries ≤ 3 * T ∧ SHA3.shake256.mode.cost requests ≤ T ∧
      ∀ (q : ℕ) (game : HashDistinguisher Q (List Bit)),
        game.cost 0 SHA3.shake256.mode.cost ≤ q → T + q ≤ cat1NativeCost →
        let pRealGame := (unif (Equiv.Perm (Word 1600))).ex fun φ =>
          game.success (hashQuery SHA3.shake256.mode.length (SHA3.shake256.mode.hash φ)) A
            (standardOracle (bothWays φ))
        let pIdealGame := ∫ H,
          game.success (hashQuery SHA3.shake256.mode.length H) B
            (hashQuery SHA3.shake256.mode.length H requests) ∂randomOracle (List Bit)
        |pRealGame - pIdealGame| ≤ 1 / (2 : ℝ) ^ 133 ∧
        pRealGame ≤ 2 * pIdealGame + 1 / (2 : ℝ) ^ 266 := by
  obtain ⟨requests, B, hB, hreq, hcomp⟩ :=
    composition (Equiv.Perm (Word 1600)) (Bool × Word 1600) (List Bit) Q
      1600 512 3 bothWays SHA3.shake256.mode shake256_indifferentiable A T hA
  refine ⟨requests, B, hB, hreq, fun q game hq hbudget => ?_⟩
  have hwb := hcomp q game hq
  have hp_ideal_nonneg :
      0 ≤ ∫ H, game.success (hashQuery SHA3.shake256.mode.length H) B
        (hashQuery SHA3.shake256.mode.length H requests) ∂randomOracle (List Bit) :=
    MeasureTheory.integral_nonneg fun H => playFrom_nonneg _ _ game Unit B (ket ((), ()))
  refine ⟨hwb.2.trans (fifteen_theta_cat1_native_le hbudget), ?_⟩
  have hsearch := search_games 512 (T + q) _ _ hp_ideal_nonneg hwb
  have herr := search_error_cat1_native_le hbudget
  linarith

end Bridges.QuantumSpongeCat1

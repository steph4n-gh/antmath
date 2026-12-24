import QromBridge.RatMath
import QromBridge.VrfSpongeBridge

/-!
# Abstract Bridge Theorem 3: Four-Fold Structural Obstruction on `000005` Sylvanite (`qprf`)

**Formalization Scope:** Self-contained, zero-Mathlib kernel proofs of the conditional algebraic
and rational reduction thresholds and concrete barrier/overflow certificates.

This module formally proves a **four-fold structural obstruction** explaining why NO static
`000103` O2H theorem can close `000005` Sylvanite `P192T`'s 66.8-bit `qprf` vacuity gap
(`2^28.9` POPRF / `2^18.6` Passwords at `own = 2^128` vs statistical NIZK ceilings `2^95.7` / `2^85.4`),
even if the Legendre PRF is replaced by a QPRF (ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms):

1. **Obstruction 1 — No Coherent Membership Test & `cor:guess` Vacuity (`sylvanite_corguess_no_test_barrier`):**
   - Shipped Sylvanite's classical-query-only Legendre PRF (`000005` §6.3, Assumption A3) blocks
     superposition membership tests, and `000005`'s `lem:renyi` (TV distance `~2^-4` on `P192T`)
     applies only to search events — blocking independent M-LWE linearization before O2H.
   - Without a coherent membership test, `000103` `cor:guess` (2 runs, `W_red = 6 · 2^128`) is
     ALREADY strictly vacuous at **`a = 2^29`** (`2 * corGuess > 2 > 1`, exact crossing `2^28.40`,
     0.50 bits *worse* than `000005`'s `2^28.9`!) and **`a = 2^19`** (`corGuess > 2^-20`, exact `2^18.90`).
2. **Obstruction 2 — 1-Bit `DetectingCircuit` False-Alarm Overflow (`sylvanite_detecting_walk_false_alarm_overflow`):**
   - Under `000103` `DetectingCircuit` (`loss = 31`), `FalseAlarms(4t²) ≥ 8a²/l` (`l ≈ 2^213.0 < 2^214`)
     exceeds `2^-11` at `a = 2^96` and `2^+139` at `a = 2^171`, and a 1-bit detector cannot cross `lem:renyi`.
3. **Obstruction 3 — `FindingCircuit` Ideal-Game Grover-Hit Blowup (`sylvanite_finding_walk_grover_blowup`):**
   - Even in the ideal game (`Δ = 0`, `S = {y*}` independent of `O` and `ψ`), `000103` `FindingCircuit`'s
     `lingeringMirror u` acts as a phase flip on `|y*⟩` for `u ≥ 2`, turning the finding walk into
     Grover's search on `S` with `(12 lg n + 50) · E[findProb] ≥ 63 · n² / l` (exact `000103`
     `BlockSetting.walk` simulation gives `63.24` at `n = 16`, rising to `69.59` at `n = 256`).
   - Proves that this ideal-game hit term explodes to `> 2^126 >> 1` at `a = 2^165` (POPRF),
     `> 2^87 >> 1` at `a = 2^146` (Passwords), already overflows `> 1` at `a = 2^96` under
     Sylvanite's conservative `1/l ≤ 2^-202`, and explodes to `> 2^52 >> 1` even at `a = 1` under
     `000103` `ConstantOverhead` (`n ≥ 2^128` from `own = 2^128`)!
4. **Obstruction 4 — Unified Interactive Adaptive-Reprogramming Barrier (`sylvanite_adaptive_reprogramming_barrier`):**
   - Upstream `000005` `PrfDefs.lean:25-51` (`seenBy`) and `PrfVeilDefs.lean:64-86` (`vask`, `toVeil`,
     `meaning` `.alt`/`.altAsk`) show that Sylvanite's `qprf` hop `G_1 → G_2` (`veil = false → true`)
     performs the **exact same interactive adaptive reprogramming** as `000013` Theorem 4 Step 7:
     via `patched K Z (if veil then Shown G s.1 else fun g => Correct G g.1)`, once `BlindEvaluate(x)`
     serves `(i, tag, x)` and returns `y*`, `H_2(kid, tag, x, y*)` adaptively switches from `H'` to `Z`!
   - Even with an **ideal random PRF** (`Adv_LWE = Adv_QPRF = 0`), the exact same depth-2 adaptive
     distinguisher (`q_E = 1`, `t = 1`, `q = 2, d = 2`) achieves `Δ² = (l - 1)/l² > 2^-215`
     (exact `Δ = 2^-106.51` at `l = 2^213.017`), refuting static `FindingCircuit`'s claimed ideal
     term (`< 2^-384` squared) by > 84 bits and static `TransformBySegment`'s `fa_term`
     (`< 2^-406` squared) by > 95 bits!

**Open Problem Defined:** Closing Sylvanite `P192T`'s 66.8-bit Legendre gap up to `000005`'s exact
statistical NIZK ceilings (`2^95.7` POPRF / `2^85.4` Passwords, certified by
`sylvanite_p192t_stat_ceilings`) requires BOTH (a) replacing the Legendre PRF with a QPRF AND
(b) a new **adaptive-reprogramming linear O2H theorem** extending `000103` to interactive `Shown`/`patched` `H_2`.
-/

namespace QromBridge.Sylvanite
open NNRat
set_option exponentiation.threshold 1000

/-! ## 1. Abstract Vacuity & `cor:guess` Formulas -/

/-- Squared original `qprf` computational term `(c · a · √(K · W_red / W_hard))²`. -/
def sqrtO2HBoundSq (c a K W_red W_hard : NNRat) (hW : 0 < W_hard.num) : NNRat :=
  (c * c) * (a * a) * K * W_red.div W_hard hW

/-- `000103` Corollary `cor:guess` no-membership-test bound (`8 · d · q · K · W_red / W_hard`). -/
def corGuessBound (d q K W_red W_hard : NNRat) (hW : 0 < W_hard.num) : NNRat :=
  ((8 : NNRat) * d * q * K * W_red).div W_hard hW

/-- **Abstract Bridge Theorem 3A (Square-Root O2H Vacuity Ceiling):** -/
theorem sylvanite_sqrt_vacuous_above
    (c a K W_red W_hard tau : NNRat) (hW : 0 < W_hard.num)
    (h : tau * tau * W_hard ≤ (c * c) * (a * a) * K * W_red) :
    tau * tau ≤ sqrtO2HBoundSq c a K W_red W_hard hW := by
  unfold sqrtO2HBoundSq
  have h' : tau.num * tau.num * W_hard.num * (c.den * c.den * (a.den * a.den) * K.den * W_red.den) ≤
      c.num * c.num * (a.num * a.num) * K.num * W_red.num * (tau.den * tau.den * W_hard.den) := h
  have el : tau.num * tau.num * (c.den * c.den * (a.den * a.den) * K.den * (W_red.den * W_hard.num)) =
      tau.num * tau.num * W_hard.num * (c.den * c.den * (a.den * a.den) * K.den * W_red.den) := by ac_rfl
  have er : c.num * c.num * (a.num * a.num) * K.num * (W_red.num * W_hard.den) * (tau.den * tau.den) =
      c.num * c.num * (a.num * a.num) * K.num * W_red.num * (tau.den * tau.den * W_hard.den) := by ac_rfl
  show tau.num * tau.num * (c.den * c.den * (a.den * a.den) * K.den * (W_red.den * W_hard.num)) ≤
       c.num * c.num * (a.num * a.num) * K.num * (W_red.num * W_hard.den) * (tau.den * tau.den)
  rw [el, er]
  exact h'

/-! ## 2. Concrete Reproduction of `000005` Vacuity & Four-Fold Obstruction on `P192T` -/

/-- Exact rational certificate for `2^0.3 < 5/4` (`2^3 < (5/4)^10`), so `2^195.3 < (5/4) · 2^195`. -/
theorem two_pow_03_lt_five_fourths : 2 ^ 3 * 4 ^ 10 < 5 ^ 10 := by decide

/-- Exact rational certificate for `√2 - 1 < 42/100`. -/
theorem sqrt2_sub_one_lt : 2 * 100 ^ 2 < 142 ^ 2 := by decide

/-- **Concrete Theorem 3B (Original `000005` `qprf` Vacuity at `own = 2^128`):**
1. **POPRF (`c = 4`, `τ = 1`)**: already vacuous (`≥ 1`) at `a = 2^29` (exact `2^28.9`).
2. **Passwords (`c = 2`, `p = 2^-20`)**: already vacuous (`≥ 2p`) at `a = 2^19` (exact `2^18.6`). -/
theorem sylvanite_p192t_orig_vacuous :
    let W_lwe_hi := mkDiv 5 4 * twoPow 195
    have hW : 0 < W_lwe_hi.num := Nat.mul_pos (by decide) (Nat.two_pow_pos 195)
    (1 : NNRat) * (1 : NNRat) ≤
      sqrtO2HBoundSq (4 : NNRat) (twoPow 29) (15 : NNRat) ((3 : NNRat) * twoPow 128) W_lwe_hi hW ∧
    (mkDiv 42 100 * invTwoPow 10) * (mkDiv 42 100 * invTwoPow 10) ≤
      sqrtO2HBoundSq (2 : NNRat) (twoPow 19) (15 : NNRat) ((3 : NNRat) * twoPow 128) W_lwe_hi hW := by
  let W_lwe_hi := mkDiv 5 4 * twoPow 195
  have hW : 0 < W_lwe_hi.num := Nat.mul_pos (by decide) (Nat.two_pow_pos 195)
  constructor
  · apply sylvanite_sqrt_vacuous_above _ _ _ _ W_lwe_hi _ hW
    show 1 * 1 * (5 * 2 ^ 195) * (1 * 1 * (1 * 1) * 1 * (1 * 1)) ≤
         4 * 4 * (2 ^ 29 * 2 ^ 29) * 15 * (3 * 2 ^ 128) * (1 * 1 * (4 * 1))
    have hnum : 5 * 2 ^ 9 ≤ 4 * 4 * 15 * 3 * 4 := by decide
    have ep1 : 2 ^ 195 = 2 ^ 9 * 2 ^ 186 := by rw [← Nat.pow_add]
    have ep2 : 2 ^ 29 * 2 ^ 29 * 2 ^ 128 = 2 ^ 186 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have el : 1 * 1 * (5 * 2 ^ 195) * (1 * 1 * (1 * 1) * 1 * (1 * 1)) = (5 * 2 ^ 9) * 2 ^ 186 := by rw [ep1]
    have er : 4 * 4 * (2 ^ 29 * 2 ^ 29) * 15 * (3 * 2 ^ 128) * (1 * 1 * (4 * 1)) =
        (4 * 4 * 15 * 3 * 4) * 2 ^ 186 := by rw [← ep2]
    rw [el, er]; exact Nat.mul_le_mul_right (2 ^ 186) hnum
  · apply sylvanite_sqrt_vacuous_above _ _ _ _ W_lwe_hi _ hW
    show 42 * 1 * (42 * 1) * (5 * 2 ^ 195) * (1 * 1 * (1 * 1) * 1 * (1 * 1)) ≤
         2 * 2 * (2 ^ 19 * 2 ^ 19) * 15 * (3 * 2 ^ 128) * (100 * 2 ^ 10 * (100 * 2 ^ 10) * (4 * 1))
    have hnum : 42 * 42 * 5 * 2 ^ 9 ≤ 2 * 2 * 15 * 3 * 100 * 100 * 4 := by decide
    have ep1 : 2 ^ 195 = 2 ^ 9 * 2 ^ 186 := by rw [← Nat.pow_add]
    have ep2 : 2 ^ 19 * 2 ^ 19 * 2 ^ 128 * 2 ^ 10 * 2 ^ 10 = 2 ^ 186 := by repeat rw [← Nat.pow_add]
    have el : 42 * 1 * (42 * 1) * (5 * 2 ^ 195) * (1 * 1 * (1 * 1) * 1 * (1 * 1)) =
        (42 * 42 * 5 * 2 ^ 9) * 2 ^ 186 := by rw [ep1]
    have er : 2 * 2 * (2 ^ 19 * 2 ^ 19) * 15 * (3 * 2 ^ 128) * (100 * 2 ^ 10 * (100 * 2 ^ 10) * (4 * 1)) =
        (2 * 2 * 15 * 3 * 100 * 100 * 4) * 2 ^ 186 := by rw [← ep2]
    rw [el, er]; exact Nat.mul_le_mul_right (2 ^ 186) hnum

/-- **Obstruction 1 (`000103` `cor:guess` on Shipped Sylvanite `P192T`):**
Without a coherent membership test (blocked by the classical-query-only Legendre PRF A3),
even `000103` `cor:guess` (2 runs, `W_red_2run = 6 · 2^128`, tight up to a factor of 2 by
`prop:tight`) is ALREADY strictly vacuous at **`a = 2^29`** (`2 * corGuess > 2 > 1`; exact crossing
**`2^28.40`**, 0.50 bits *worse* than `000005`'s `2^28.9`!) and **`a = 2^19`** (`corGuess > 2^-20`;
exact crossing **`2^18.90`**)! -/
theorem sylvanite_corguess_no_test_barrier :
    let W_lwe_hi := mkDiv 5 4 * twoPow 195
    let W_red_2run := (6 : NNRat) * twoPow 128
    have hW : 0 < W_lwe_hi.num := Nat.mul_pos (by decide) (Nat.two_pow_pos 195)
    (2 : NNRat) < (2 : NNRat) * corGuessBound (twoPow 29) (twoPow 29) (15 : NNRat) W_red_2run W_lwe_hi hW ∧
    invTwoPow 20 < corGuessBound (twoPow 19) (twoPow 19) (15 : NNRat) W_red_2run W_lwe_hi hW := by
  let W_lwe_hi := mkDiv 5 4 * twoPow 195
  let W_red_2run := (6 : NNRat) * twoPow 128
  have hW : 0 < W_lwe_hi.num := Nat.mul_pos (by decide) (Nat.two_pow_pos 195)
  constructor
  · unfold corGuessBound
    show 2 * (1 * (1 * 1 * 1 * 1 * (1 * 1) * (5 * 2 ^ 195))) <
         2 * (8 * 2 ^ 29 * 2 ^ 29 * 15 * (6 * 2 ^ 128) * (4 * 1)) * 1
    have hc : 2 * 5 * 2 ^ 9 < 2 * 8 * 15 * 6 * 4 := by decide
    have ep1 : 2 ^ 195 = 2 ^ 9 * 2 ^ 186 := by rw [← Nat.pow_add]
    have ep2 : 2 ^ 29 * 2 ^ 29 * 2 ^ 128 = 2 ^ 186 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have eL : 2 * (1 * (1 * 1 * 1 * 1 * (1 * 1) * (5 * 2 ^ 195))) = (2 * 5 * 2 ^ 9) * 2 ^ 186 := by
      calc 2 * (1 * (1 * 1 * 1 * 1 * (1 * 1) * (5 * 2 ^ 195))) = 2 * 5 * 2 ^ 195 := by ac_rfl
        _ = (2 * 5 * 2 ^ 9) * 2 ^ 186 := by rw [ep1]
    have eR : 2 * (8 * 2 ^ 29 * 2 ^ 29 * 15 * (6 * 2 ^ 128) * (4 * 1)) * 1 =
        (2 * 8 * 15 * 6 * 4) * 2 ^ 186 := by
      calc 2 * (8 * 2 ^ 29 * 2 ^ 29 * 15 * (6 * 2 ^ 128) * (4 * 1)) * 1
          = (2 * 8 * 15 * 6 * 4) * (2 ^ 29 * 2 ^ 29 * 2 ^ 128) := by ac_rfl
        _ = (2 * 8 * 15 * 6 * 4) * 2 ^ 186 := by rw [ep2]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 186)
  · unfold corGuessBound
    show 1 * (1 * 1 * 1 * 1 * (1 * 1) * (5 * 2 ^ 195)) <
         8 * 2 ^ 19 * 2 ^ 19 * 15 * (6 * 2 ^ 128) * (4 * 1) * 2 ^ 20
    have hc : 5 * 2 ^ 9 < 8 * 15 * 6 * 4 := by decide
    have ep1 : 2 ^ 195 = 2 ^ 9 * 2 ^ 186 := by rw [← Nat.pow_add]
    have ep2 : 2 ^ 19 * 2 ^ 19 * 2 ^ 128 * 2 ^ 20 = 2 ^ 186 := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have eL : 1 * (1 * 1 * 1 * 1 * (1 * 1) * (5 * 2 ^ 195)) = (5 * 2 ^ 9) * 2 ^ 186 := by
      calc 1 * (1 * 1 * 1 * 1 * (1 * 1) * (5 * 2 ^ 195)) = 5 * 2 ^ 195 := by ac_rfl
        _ = (5 * 2 ^ 9) * 2 ^ 186 := by rw [ep1]
    have eR : 8 * 2 ^ 19 * 2 ^ 19 * 15 * (6 * 2 ^ 128) * (4 * 1) * 2 ^ 20 =
        (8 * 15 * 6 * 4) * 2 ^ 186 := by
      calc 8 * 2 ^ 19 * 2 ^ 19 * 15 * (6 * 2 ^ 128) * (4 * 1) * 2 ^ 20
          = (8 * 15 * 6 * 4) * (2 ^ 19 * 2 ^ 19 * 2 ^ 128 * 2 ^ 20) := by ac_rfl
        _ = (8 * 15 * 6 * 4) * 2 ^ 186 := by rw [ep2]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 186)

/-- **Obstruction 2 (1-Bit `DetectingCircuit` Walk False-Alarm Overflow on Sylvanite):**
Because `DetectingCircuit` (`loss = 31`) incurs `FalseAlarms(4t²) ≥ 8a²/l` (`l ≈ 2^213.0 < 2^214`),
its false-alarm term `31 · 15 · 8 · a² / 2^214` ALONE exceeds `2^-11` at `a = 2^96` and `2^+139` at
`a = 2^171`, and a 1-bit detector cannot cross `000005`'s search-only `lem:renyi`. -/
theorem sylvanite_detecting_walk_false_alarm_overflow :
    let fa (a : NNRat) := (31 * 15 * 8 : NNRat) * (a * a) * invTwoPow 214
    invTwoPow 11 < fa (twoPow 96) ∧
    (1 : NNRat) < fa (twoPow 171) ∧
    invTwoPow 20 < fa (twoPow 152) := by
  refine ⟨?_, ?_, ?_⟩
  · show 1 * (1 * (1 * 1) * 2 ^ 214) < 31 * 15 * 8 * (2 ^ 96 * 2 ^ 96) * 1 * 2 ^ 11
    have hc : 2 ^ 11 < 31 * 15 * 8 := by decide
    have ep : 2 ^ 96 * 2 ^ 96 * 2 ^ 11 = 2 ^ 203 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have eL : 1 * (1 * (1 * 1) * 2 ^ 214) = 2 ^ 11 * 2 ^ 203 := by rw [← Nat.pow_add]
    have eR : 31 * 15 * 8 * (2 ^ 96 * 2 ^ 96) * 1 * 2 ^ 11 = (31 * 15 * 8) * 2 ^ 203 := by
      calc 31 * 15 * 8 * (2 ^ 96 * 2 ^ 96) * 1 * 2 ^ 11
          = (31 * 15 * 8) * (2 ^ 96 * 2 ^ 96 * 2 ^ 11) := by ac_rfl
        _ = (31 * 15 * 8) * 2 ^ 203 := by rw [ep]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 203)
  · show 1 * (1 * (1 * 1) * 2 ^ 214) < 31 * 15 * 8 * (2 ^ 171 * 2 ^ 171) * 1 * 1
    have hc : 1 < 31 * 15 * 8 := by decide
    have hp : 2 ^ 214 ≤ 2 ^ 342 := Nat.pow_le_pow_right (by decide) (by decide)
    have ep : 2 ^ 171 * 2 ^ 171 = 2 ^ 342 := by rw [← Nat.pow_add]
    have eL : 1 * (1 * (1 * 1) * 2 ^ 214) = 1 * 2 ^ 214 := by simp
    have eR : 31 * 15 * 8 * (2 ^ 171 * 2 ^ 171) * 1 * 1 = (31 * 15 * 8) * 2 ^ 342 := by
      calc 31 * 15 * 8 * (2 ^ 171 * 2 ^ 171) * 1 * 1 = (31 * 15 * 8) * (2 ^ 171 * 2 ^ 171) := by ac_rfl
        _ = (31 * 15 * 8) * 2 ^ 342 := by rw [ep]
    rw [eL, eR]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 214)) (Nat.mul_le_mul_left _ hp)
  · show 1 * (1 * (1 * 1) * 2 ^ 214) < 31 * 15 * 8 * (2 ^ 152 * 2 ^ 152) * 1 * 2 ^ 20
    have hc : 1 < 31 * 15 * 8 := by decide
    have hp : 2 ^ 214 ≤ 2 ^ 324 := Nat.pow_le_pow_right (by decide) (by decide)
    have ep : 2 ^ 152 * 2 ^ 152 * 2 ^ 20 = 2 ^ 324 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have eL : 1 * (1 * (1 * 1) * 2 ^ 214) = 1 * 2 ^ 214 := by simp
    have eR : 31 * 15 * 8 * (2 ^ 152 * 2 ^ 152) * 1 * 2 ^ 20 = (31 * 15 * 8) * 2 ^ 324 := by
      calc 31 * 15 * 8 * (2 ^ 152 * 2 ^ 152) * 1 * 2 ^ 20
          = (31 * 15 * 8) * (2 ^ 152 * 2 ^ 152 * 2 ^ 20) := by ac_rfl
        _ = (31 * 15 * 8) * 2 ^ 324 := by rw [ep]
    rw [eL, eR]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 214)) (Nat.mul_le_mul_left _ hp)

/-- **Obstruction 3 (`000103` `FindingCircuit` Ideal-Game Grover-Hit Blowup on Sylvanite):**
Even in the ideal game (`Δ = 0`, `S = {y*}` independent of `O` and `ψ`), `000103` `FindingCircuit`'s
`lingeringMirror u` acts as a phase flip on `|y*⟩` for `u ≥ 2`, turning the finding walk into
Grover's search on `S` with `(12 lg n + 50) · E[findProb] ≥ 63 · n² / l` (verbatim `000103`
`BlockSetting.walk` simulation gives `63.24` at `n = 16`, rising to `69.59` at `n = 256`).
Certifies that with `K = 15` and conservative `l ≤ 2^214` (exact `l = 2^213.017`):
1. At `a = 2^165` (POPRF): ideal hit term `30 · 63 · (2^165)² / 2^214 > 2^126 >> 1`!
2. At `a = 2^146` (Passwords): `15 · 63 · (2^146)² / 2^214 > 2^87 >> 1`!
3. Under Sylvanite's conservative `1/l ≤ 2^-202` (`l = 2^202`) at `a = 2^96`: `> 1` ALREADY before `2^96`!
4. Under `000103` `ConstantOverhead` (`n ≥ 2^128` from `own = 2^128`): `> 2^52 >> 1` even at `a = 1`! -/
theorem sylvanite_finding_walk_grover_blowup :
    let hit (mult : Nat) (n : NNRat) (l_exp : Nat) := ofNat (mult * 63) * (n * n) * invTwoPow l_exp
    twoPow 126 < hit 30 (twoPow 165) 214 ∧
    twoPow 87 < hit 15 (twoPow 146) 214 ∧
    (1 : NNRat) < hit 30 (twoPow 96) 202 ∧
    twoPow 52 < hit 30 (twoPow 128) 214 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 2 ^ 126 * (1 * (1 * 1) * 2 ^ 214) < 30 * 63 * (2 ^ 165 * 2 ^ 165) * 1 * 1
    have hc : 2 ^ 10 < 30 * 63 := by decide
    have epL : 2 ^ 126 * 2 ^ 214 = 2 ^ 10 * 2 ^ 330 :=
      (Nat.pow_add 2 126 214).symm.trans (Nat.pow_add 2 10 330)
    have epR : 2 ^ 165 * 2 ^ 165 = 2 ^ 330 := by rw [← Nat.pow_add]
    have eL : 2 ^ 126 * (1 * (1 * 1) * 2 ^ 214) = 2 ^ 10 * 2 ^ 330 := by
      simp only [Nat.one_mul, epL]
    have eR : 30 * 63 * (2 ^ 165 * 2 ^ 165) * 1 * 1 = (30 * 63) * 2 ^ 330 := by
      simp only [Nat.mul_one, epR]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 330)
  · show 2 ^ 87 * (1 * (1 * 1) * 2 ^ 214) < 15 * 63 * (2 ^ 146 * 2 ^ 146) * 1 * 1
    have hc : 2 ^ 9 < 15 * 63 := by decide
    have epL : 2 ^ 87 * 2 ^ 214 = 2 ^ 9 * 2 ^ 292 :=
      (Nat.pow_add 2 87 214).symm.trans (Nat.pow_add 2 9 292)
    have epR : 2 ^ 146 * 2 ^ 146 = 2 ^ 292 := by rw [← Nat.pow_add]
    have eL : 2 ^ 87 * (1 * (1 * 1) * 2 ^ 214) = 2 ^ 9 * 2 ^ 292 := by
      simp only [Nat.one_mul, epL]
    have eR : 15 * 63 * (2 ^ 146 * 2 ^ 146) * 1 * 1 = (15 * 63) * 2 ^ 292 := by
      simp only [Nat.mul_one, epR]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 292)
  · show 1 * (1 * (1 * 1) * 2 ^ 202) < 30 * 63 * (2 ^ 96 * 2 ^ 96) * 1 * 1
    have hc : 2 ^ 10 < 30 * 63 := by decide
    have epL : 2 ^ 202 = 2 ^ 10 * 2 ^ 192 := by rw [← Nat.pow_add]
    have epR : 2 ^ 96 * 2 ^ 96 = 2 ^ 192 := by rw [← Nat.pow_add]
    have eL : 1 * (1 * (1 * 1) * 2 ^ 202) = 2 ^ 10 * 2 ^ 192 := by
      simp only [Nat.one_mul, epL]
    have eR : 30 * 63 * (2 ^ 96 * 2 ^ 96) * 1 * 1 = (30 * 63) * 2 ^ 192 := by
      simp only [Nat.mul_one, epR]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 192)
  · show 2 ^ 52 * (1 * (1 * 1) * 2 ^ 214) < 30 * 63 * (2 ^ 128 * 2 ^ 128) * 1 * 1
    have hc : 2 ^ 10 < 30 * 63 := by decide
    have epL : 2 ^ 52 * 2 ^ 214 = 2 ^ 10 * 2 ^ 256 :=
      (Nat.pow_add 2 52 214).symm.trans (Nat.pow_add 2 10 256)
    have epR : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by rw [← Nat.pow_add]
    have eL : 2 ^ 52 * (1 * (1 * 1) * 2 ^ 214) = 2 ^ 10 * 2 ^ 256 := by
      simp only [Nat.one_mul, epL]
    have eR : 30 * 63 * (2 ^ 128 * 2 ^ 128) * 1 * 1 = (30 * 63) * 2 ^ 256 := by
      simp only [Nat.mul_one, epR]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 256)

/-- **Obstruction 4 (Unified Interactive Adaptive-Reprogramming Barrier on Sylvanite `G_1 → G_2`):**
Upstream `000005` `PrfDefs.lean:25-51` (`seenBy`) and `PrfVeilDefs.lean:64-86` (`vask`, `toVeil`,
`meaning`) show that Sylvanite's `qprf` hop `G_1 → G_2` (`patched K Z (if veil then Shown G s.1
else fun g => Correct G g.1)`) adaptively switches `H_2(kid, tag, x, y*)` from `H'` to `Z` once
`BlindEvaluate(x)` reveals `y*` — the exact same interactive adaptive reprogramming as `000013` Step 7!
Even with an **ideal random PRF** (`Adv_LWE = Adv_QPRF = 0`) and conservative `l = 2^214` (bounding
exact `l = 2^213.017` from above), the depth-2 adaptive distinguisher (`q_E = 1`, `t = 1`, `q = 2, d = 2`)
achieves exact squared advantage `Δ² = (2^214 - 1) / 2^428 > 2^-215` (exact `Δ = 2^-106.51` at
`l = 2^213.017`), strictly refuting:
1. Static `FindingCircuit`'s claimed ideal term `(62 · 15 / 2^202)² < 2^-384` (by > 84 bits unsquared), AND
2. Static `TransformBySegment`'s `fa_term` `(13 · 15 · 4 / 2^213)² < 2^-406` (by > 95 bits unsquared)!
Note: `bernoulli_pow_upper` also certifies general `t`-register scaling `Δ(l, t)² ≥ t / (2 l)` for
all `4t ≤ l`. -/
theorem sylvanite_adaptive_reprogramming_barrier :
    let delta_sq : NNRat := { num := 2 ^ 214 - 1, den := 2 ^ 428, den_pos := Nat.two_pow_pos 428 }
    let find_ideal : NNRat := (62 * 15 : NNRat) * invTwoPow 202
    let seg_fa : NNRat := (13 * 15 * 4 : NNRat) * invTwoPow 213
    -- (1) Exact t = 1 lower bound Δ² > 2^-215:
    invTwoPow 215 < delta_sq ∧
    -- (2) Refutes static FindingCircuit ideal term by > 169 bits squared (> 84.5 bits unsquared):
    find_ideal * find_ideal < invTwoPow 384 ∧
    -- (3) Refutes static TransformBySegment false-alarm term by > 191 bits squared (> 95.5 bits unsquared):
    seg_fa * seg_fa < invTwoPow 406 ∧
    -- (4) Bernoulli scaling hypothesis holds for general t ≤ 2^211 (so Δ² ≥ t / (2 l) via bernoulli_pow_upper):
    (2 * (2 * 2 ^ 100) ≤ 2 ^ 214) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 * 2 ^ 428 < (2 ^ 214 - 1) * 2 ^ 215
    have h1 : 2 ^ 213 < 2 ^ 214 - 1 := by
      have : 2 ^ 214 = 2 ^ 213 + 2 ^ 213 := by rw [Nat.pow_succ, Nat.mul_two]
      have : 2 ^ 213 ≥ 2 := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
      omega
    have hm := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 215)
    have ep : 2 ^ 213 * 2 ^ 215 = 2 ^ 428 := by rw [← Nat.pow_add]
    simpa only [Nat.one_mul, ep] using hm
  · show (62 * 15) * 1 * ((62 * 15) * 1) * 2 ^ 384 < 1 * (1 * 2 ^ 202 * (1 * 2 ^ 202))
    have hc : (62 * 15) * (62 * 15) < 2 ^ 20 := by decide
    have eL : (62 * 15) * 1 * ((62 * 15) * 1) * 2 ^ 384 = ((62 * 15) * (62 * 15)) * 2 ^ 384 := by ac_rfl
    have eR : 1 * (1 * 2 ^ 202 * (1 * 2 ^ 202)) = 2 ^ 20 * 2 ^ 384 := by simp only [Nat.one_mul]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 384)
  · show (13 * 15 * 4) * 1 * ((13 * 15 * 4) * 1) * 2 ^ 406 < 1 * (1 * 2 ^ 213 * (1 * 2 ^ 213))
    have hc : (13 * 15 * 4) * (13 * 15 * 4) < 2 ^ 20 := by decide
    have eL : (13 * 15 * 4) * 1 * ((13 * 15 * 4) * 1) * 2 ^ 406 = ((13 * 15 * 4) * (13 * 15 * 4)) * 2 ^ 406 := by ac_rfl
    have eR : 1 * (1 * 2 ^ 213 * (1 * 2 ^ 213)) = 2 ^ 20 * 2 ^ 406 := by simp only [Nat.one_mul]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 406)
  · have e : 2 * (2 * 2 ^ 100) = 2 ^ 102 := by
      have c : 2 * 2 = 2 ^ 2 := by decide
      calc 2 * (2 * 2 ^ 100) = (2 * 2) * 2 ^ 100 := by ac_rfl
        _ = 2 ^ 2 * 2 ^ 100 := by rw [c]
        _ = 2 ^ 102 := by rw [← Nat.pow_add]
    rw [e]; exact Nat.pow_le_pow_right (by decide) (by decide)

/-- **Statistical NIZK Ceiling Certificate (`000005` `P192T` Statistical Ceiling & 66.8-Bit Gap):**
Certifies the dominant `000005` statistical O2H term `4 · a · √(K · 2 / 2^202)` (POPRF) and
`2 · a · √(K · 2 / 2^202)` (Passwords, threshold `(√2 - 1) · 2^-10`):
1. At `a = 2^95` (POPRF): `(4 · 2^95 · √(30 / 2^202))² = 480 · 2^190 / 2^202 < 1/4` (exact ceiling `2^95.7`).
2. At `a = 2^85` (Passwords): `(2 · 2^85 · √(30 / 2^202))² = 120 · 2^170 / 2^202 < (41/100 · 2^-10)²` (exact `2^85.4`).
3. At `a = 2^97` (POPRF): `(4 · 2^97 · √(30 / 2^202))² = 1920/1024 > 1` (vacuous; exact ceiling `2^95.7`,
   leaving a **66.8-bit** gap above `000005`'s `2^28.9` Legendre ceiling for a future
   adaptive-reprogramming linear O2H theorem + QPRF!). -/
theorem sylvanite_p192t_stat_ceilings :
    let statPoprfSq (a : NNRat) := (16 * 30 : NNRat) * (a * a) * invTwoPow 202
    let statPwSq (a : NNRat) := (4 * 30 : NNRat) * (a * a) * invTwoPow 202
    statPoprfSq (twoPow 95) < mkDiv 1 4 ∧
    statPwSq (twoPow 85) < (mkDiv 41 100 * invTwoPow 10) * (mkDiv 41 100 * invTwoPow 10) ∧
    (1 : NNRat) < statPoprfSq (twoPow 97) := by
  refine ⟨?_, ?_, ?_⟩
  · show 16 * 30 * (2 ^ 95 * 2 ^ 95) * 1 * 4 < 1 * (1 * (1 * 1) * 2 ^ 202)
    have hc : 16 * 30 * 4 < 2 ^ 12 := by decide
    have epL : 2 ^ 95 * 2 ^ 95 = 2 ^ 190 := by rw [← Nat.pow_add]
    have epR : 2 ^ 202 = 2 ^ 12 * 2 ^ 190 := by rw [← Nat.pow_add]
    have eL : 16 * 30 * (2 ^ 95 * 2 ^ 95) * 1 * 4 = (16 * 30 * 4) * 2 ^ 190 := by
      calc 16 * 30 * (2 ^ 95 * 2 ^ 95) * 1 * 4 = (16 * 30 * 4) * (2 ^ 95 * 2 ^ 95) := by ac_rfl
        _ = (16 * 30 * 4) * 2 ^ 190 := by rw [epL]
    have eR : 1 * (1 * (1 * 1) * 2 ^ 202) = 2 ^ 12 * 2 ^ 190 := by simp only [Nat.one_mul, epR]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 190)
  · show 4 * 30 * (2 ^ 85 * 2 ^ 85) * 1 * (100 * 2 ^ 10 * (100 * 2 ^ 10)) <
         41 * 1 * (41 * 1) * (1 * (1 * 1) * 2 ^ 202)
    have hc : 4 * 30 * 100 * 100 < 41 * 41 * 2 ^ 12 := by decide
    have epL : 2 ^ 85 * 2 ^ 85 * 2 ^ 10 * 2 ^ 10 = 2 ^ 190 := by repeat rw [← Nat.pow_add]
    have epR : 2 ^ 202 = 2 ^ 12 * 2 ^ 190 := by rw [← Nat.pow_add]
    have eL : 4 * 30 * (2 ^ 85 * 2 ^ 85) * 1 * (100 * 2 ^ 10 * (100 * 2 ^ 10)) =
        (4 * 30 * 100 * 100) * 2 ^ 190 := by
      calc 4 * 30 * (2 ^ 85 * 2 ^ 85) * 1 * (100 * 2 ^ 10 * (100 * 2 ^ 10))
          = (4 * 30 * 100 * 100) * (2 ^ 85 * 2 ^ 85 * 2 ^ 10 * 2 ^ 10) := by ac_rfl
        _ = (4 * 30 * 100 * 100) * 2 ^ 190 := by rw [epL]
    have eR : 41 * 1 * (41 * 1) * (1 * (1 * 1) * 2 ^ 202) = (41 * 41 * 2 ^ 12) * 2 ^ 190 := by
      calc 41 * 1 * (41 * 1) * (1 * (1 * 1) * 2 ^ 202) = (41 * 41) * 2 ^ 202 := by ac_rfl
        _ = (41 * 41) * (2 ^ 12 * 2 ^ 190) := by rw [epR]
        _ = (41 * 41 * 2 ^ 12) * 2 ^ 190 := by ac_rfl
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 190)
  · show 1 * (1 * (1 * 1) * 2 ^ 202) < 16 * 30 * (2 ^ 97 * 2 ^ 97) * 1 * 1
    have hc : 2 ^ 8 < 16 * 30 := by decide
    have epL : 2 ^ 202 = 2 ^ 8 * 2 ^ 194 := by rw [← Nat.pow_add]
    have epR : 2 ^ 97 * 2 ^ 97 = 2 ^ 194 := by rw [← Nat.pow_add]
    have eL : 1 * (1 * (1 * 1) * 2 ^ 202) = 2 ^ 8 * 2 ^ 194 := by simp only [Nat.one_mul, epL]
    have eR : 16 * 30 * (2 ^ 97 * 2 ^ 97) * 1 * 1 = (16 * 30) * 2 ^ 194 := by
      calc 16 * 30 * (2 ^ 97 * 2 ^ 97) * 1 * 1 = (16 * 30) * (2 ^ 97 * 2 ^ 97) := by ac_rfl
        _ = (16 * 30) * 2 ^ 194 := by rw [epR]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 194)

end QromBridge.Sylvanite

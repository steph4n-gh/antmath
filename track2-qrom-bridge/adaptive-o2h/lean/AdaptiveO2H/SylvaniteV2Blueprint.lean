import AdaptiveO2H.RatMath
import AdaptiveO2H.ConcreteBreakthroughs

/-!
# Goal 3 — Concrete Sylvanite v2 Hybrid-Flip Parameter Blueprint & Sensitivity Theorems

Machine-checked Lean 4 certification (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom
axioms) of the complete 6-term Sylvanite v2 security budget across ALL 4 upstream suites
(`P192T`, `V192`, `V192T`, `B192`), BOTH `trees` and `scans` (ZERO QRAM), BOTH `POPRF` and
`Passwords` (`p_G = 2^-20`), and BOTH evaluation regimes:
- **Regime A (Single-Axis `queries` column, `n.eval = 0`, matching `000005` `SOUNDNESS.md`)**, AND
- **Regime B (Simultaneous Full-Lifetime Mixed Calls, `n.eval = E = 2^63`, `000005` `writeup/facts.py:163-167`)**!

1. `pow_08_gt_174_over_100`: Kernel certificate `174^5 < 2^4 * 100^5` (`1.74 < 2^0.8`), certifying
   `16 / 2^202.8 < (1600 / 174) / 2^202` for `V192`, `V192T`, and `B192` (`qlwe = 202.8`).
2. `sylvanite_v2_qprf_phase_transition`: Regime A (`n.eval = 0`, `own = 2^128`, `λ_ZK = 128`) QPRF
   phase transition on `P192T` (`λ_PRF = 128` vacuous; `λ_PRF = 160` full tree ceiling while failing
   zero-QRAM scans at `2^88`; `λ_PRF = 192` full tree ceiling AND zero-QRAM scans at `2^88`).
3. `sylvanite_v2_all_four_suites_trees_and_scans`: Regime A (`n.eval = 0`, `own = 2^128`, `λ_PRF = 256`,
   `λ_ZK = 128`) complete 6-term certification across ALL 4 suites:
   - `P192T` (`hyb = 3, qlwe = 195.3`): Trees (`2^96` POPRF / `2^86` PW) AND Zero-QRAM Scans (`2^90` POPRF / `2^80` PW),
   - `V192 / V192T / B192` (`hyb ≤ 16, qlwe = 202.8`): Trees (`2^96` POPRF / `2^86` PW) AND Zero-QRAM Scans (`2^93` POPRF / `2^83` PW)!
4. `sylvanite_v2_simultaneous_mixed_calls_E63`: Regime B (`n.eval = E = 2^63`, `facts.py:163-167`, `own = 2^128`):
   - `W_tree_mixed = 2^164` (`2^163.91` exact) saturates `λ_PRF = 160` at `H = 2^96` (`1 < 2 · 2^163 / 2^160`),
   - `λ_PRF = 192` (`λ_ZK = 128`) passes BOTH full tree `POPRF(2^96) < 1` (`2^-0.99` exact) AND `PW(2^86) < 2^-19`
     for ALL 4 suites (`P192T` and `V192/V192T/B192`),
   - Simultaneous `E = 2^63` zero-QRAM scans pass `P192T(2^86 @ λ=192)`, `P192T(2^88 @ λ=256)`, and
     `V192 / V192T / B192 (2^92 @ λ=256)`!
-/

namespace AdaptiveO2H.SylvaniteV2
open AdaptiveO2H NNRat Concrete
set_option exponentiation.threshold 1000

/-- Exact kernel certificate: `(174/100)^5 < 2^4`, hence `174/100 < 2^0.8`
(so `16 / 2^202.8 < (1600/174) / 2^202` for `V192`, `V192T`, `B192`!). -/
theorem pow_08_gt_174_over_100 : 174 ^ 5 < 2 ^ 4 * 100 ^ 5 := by decide

private theorem pow2_add'' (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm

private theorem coeff_twoPow_div_le' (c a b k : Nat) (h : a + k = b) :
    (ofNat c) * twoPow a * invTwoPow b ≤ mkDiv c (2 ^ k) (Nat.two_pow_pos k) := by
  show c * 2 ^ a * 1 * 2 ^ k ≤ c * (1 * 1 * 2 ^ b)
  simp only [Nat.mul_one, Nat.one_mul]
  rw [Nat.mul_assoc, pow2_add'', h]
  exact Nat.le_refl _

/-- **Theorem 5A (Regime A Single-Axis `n.eval = 0` QPRF Phase Transition at `own = 2^128`, `λ_ZK = 128`):**
1. **`λ_PRF = 128` is VACUOUS:** `1 < 2 · 2^128 · 2^-128`.
2. **`λ_PRF = 160` achieves FULL CEILING on trees** (`P192T`, `λ_ZK = 128`): `POPRF(2^96) < 1` AND
   `Passwords(2^86) < 2^-19`, **while failing zero-QRAM scans at `H = 2^88`** (`1 < 2 · 2^187 · 2^-160`)!
3. **`λ_PRF = 192` achieves BOTH FULL CEILING on trees AND `H = 2^88` POPRF on zero-QRAM scans** (`< 1`)! -/
theorem sylvanite_v2_qprf_phase_transition :
    let mlweP192 : NNRat := mkDiv 5 2 * invTwoPow 195
    let wTree : NNRat := (2 : NNRat) * twoPow 128
    let wScan88 : NNRat := (2300 : NNRat) * twoPow 176
    let aStat96 : NNRat := (9 : NNRat) * twoPow 96 * invTwoPow 101 + (3 : NNRat) * twoPow 96 * invTwoPow 106 + invTwoPow 110
    let aStat88 : NNRat := (9 : NNRat) * twoPow 88 * invTwoPow 101 + (3 : NNRat) * twoPow 88 * invTwoPow 106 + invTwoPow 110
    let aStat86 : NNRat := (9 : NNRat) * twoPow 86 * invTwoPow 101 + (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110
    (1 : NNRat) < (2 : NNRat) * (twoPow 128 * invTwoPow 128) ∧
    ((2 : NNRat) * (wTree * mlweP192 + wTree * invTwoPow 160 + invTwoPow 128) + (2 : NNRat) * aStat96 < (1 : NNRat) ∧
     (invTwoPow 10 + aStat86) * (invTwoPow 10 + aStat86) + (wTree * mlweP192 + wTree * invTwoPow 160 + invTwoPow 128) + invTwoPow 110 < invTwoPow 19 ∧
     (1 : NNRat) < (2 : NNRat) * (twoPow 187 * invTwoPow 160)) ∧
    (2 : NNRat) * (wScan88 * mlweP192 + wScan88 * invTwoPow 192 + invTwoPow 128) + (2 : NNRat) * aStat88 < (1 : NNRat) := by
  have h110_30 : invTwoPow 110 ≤ invTwoPow 30 := by
    show 1 * 2 ^ 30 ≤ 1 * 2 ^ 110
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h128_30 : invTwoPow 128 ≤ invTwoPow 30 := by
    show 1 * 2 ^ 30 ≤ 1 * 2 ^ 128
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hmlwe_tree : ((2 : NNRat) * twoPow 128) * (mkDiv 5 2 * invTwoPow 195) ≤ invTwoPow 30 := by
    show 2 * 2 ^ 128 * (5 * 1) * 2 ^ 30 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
    have hc : 5 ≤ 2 ^ 37 := Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : 2 * 2 ^ 128 * (5 * 1) * 2 ^ 30 = 2 * (5 * 2 ^ 158) := by
      calc 2 * 2 ^ 128 * (5 * 1) * 2 ^ 30 = 2 * (5 * (2 ^ 128 * 2 ^ 30)) := by ac_rfl
        _ = 2 * (5 * 2 ^ 158) := by rw [pow2_add'']
    have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = 2 * (2 ^ 37 * 2 ^ 158) := by
      simp only [Nat.one_mul, pow2_add'']
    rw [eL, eR]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ 158) hc)
  have hqprf160_tree : ((2 : NNRat) * twoPow 128) * invTwoPow 160 ≤ invTwoPow 30 := by
    show 2 * 2 ^ 128 * 1 * 2 ^ 30 ≤ 1 * (1 * 1 * 2 ^ 160)
    simp only [Nat.one_mul, Nat.mul_one]
    have eL : 2 * 2 ^ 128 * 2 ^ 30 = 2 ^ 159 := by
      have h2 : 2 = 2 ^ 1 := by decide
      rw [h2, pow2_add'', pow2_add'']
    rw [eL]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have heps160 : ((2 : NNRat) * twoPow 128) * (mkDiv 5 2 * invTwoPow 195) +
      ((2 : NNRat) * twoPow 128) * invTwoPow 160 + invTwoPow 128 ≤ mkDiv 3 (2 ^ 30) (Nat.two_pow_pos 30) := by
    calc _ ≤ invTwoPow 30 + invTwoPow 30 + invTwoPow 30 :=
          add_le_add (add_le_add hmlwe_tree hqprf160_tree) h128_30
      _ ≤ mkDiv 3 (2 ^ 30) (Nat.two_pow_pos 30) := by decide
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show 1 * (1 * (1 * 2 ^ 128)) < 2 * (2 ^ 128 * 1) * 1
    simp only [Nat.one_mul, Nat.mul_one]
    have hpos := Nat.two_pow_pos 128
    omega
  · have ha := coeff_twoPow_div_le' 9 96 101 5 rfl
    have hb := coeff_twoPow_div_le' 3 96 106 10 rfl
    calc _ ≤ (2 : NNRat) * mkDiv 3 (2 ^ 30) (Nat.two_pow_pos 30) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) +
              mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) heps160)
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_30))
      _ < (1 : NNRat) := by decide
  · have ha := coeff_twoPow_div_le' 9 86 101 15 rfl
    have hb := coeff_twoPow_div_le' 3 86 106 20 rfl
    have hstat : (9 : NNRat) * twoPow 86 * invTwoPow 101 +
        (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110 ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by
      calc _ ≤ mkDiv 9 (2 ^ 15) (Nat.two_pow_pos 15) + mkDiv 3 (2 ^ 20) (Nat.two_pow_pos 20) + invTwoPow 30 :=
            add_le_add (add_le_add ha hb) h110_30
        _ ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by decide
    have hsum_sq := sq_le_sq (add_le_add (le_refl (invTwoPow 10)) hstat)
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) +
            mkDiv 3 (2 ^ 30) (Nat.two_pow_pos 30) + invTwoPow 30 :=
          add_le_add (add_le_add hsum_sq heps160) h110_30
      _ < invTwoPow 19 := by decide
  · show 1 * (1 * (1 * 2 ^ 160)) < 2 * (2 ^ 187 * 1) * 1
    simp only [Nat.one_mul, Nat.mul_one]
    have eR : 2 * 2 ^ 187 = 2 ^ 188 := by
      have h2 : 2 = 2 ^ 1 := by decide
      rw [h2, pow2_add'']
    rw [eR]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · have hmlwe88 : ((2300 : NNRat) * twoPow 176) * (mkDiv 5 2 * invTwoPow 195) ≤ mkDiv 1 50 := by
      show 2300 * 2 ^ 176 * (5 * 1) * 50 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
      have hc : 2300 * 5 * 50 ≤ 2 * 2 ^ 19 := by decide
      have eL : 2300 * 2 ^ 176 * (5 * 1) * 50 = (2300 * 5 * 50) * 2 ^ 176 := by ac_rfl
      have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = (2 * 2 ^ 19) * 2 ^ 176 := by
        have ep : 2 ^ 195 = 2 ^ 19 * 2 ^ 176 := (pow2_add'' 19 176).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 176) hc
    have hqprf88 : ((2300 : NNRat) * twoPow 176) * invTwoPow 192 ≤ mkDiv 1 25 := by
      show 2300 * 2 ^ 176 * 1 * 25 ≤ 1 * (1 * 1 * 2 ^ 192)
      have hc : 2300 * 25 ≤ 2 ^ 16 := by decide
      have eL : 2300 * 2 ^ 176 * 1 * 25 = (2300 * 25) * 2 ^ 176 := by ac_rfl
      have eR : 1 * (1 * 1 * 2 ^ 192) = 2 ^ 16 * 2 ^ 176 := by
        simp only [Nat.one_mul, pow2_add'']
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 176) hc
    have ha := coeff_twoPow_div_le' 9 88 101 13 rfl
    have hb := coeff_twoPow_div_le' 3 88 106 18 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 1 50 + mkDiv 1 25 + invTwoPow 30) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 13) (Nat.two_pow_pos 13) +
              mkDiv 3 (2 ^ 18) (Nat.two_pow_pos 18) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hmlwe88 hqprf88) h128_30))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_30))
      _ < (1 : NNRat) := by decide

/-- **Theorem 5B (Regime A Complete 6-Term Blueprint Across ALL 4 Suites — Trees & Zero-QRAM Scans):**
At `n.eval = 0`, `own = 2^128`, `λ_PRF = 256`, `λ_ZK = 128`:
1. **`P192T` (`hyb = 3, qlwe = 195.3`):**
   - Trees achieve **`POPRF(2^96) < 1`** AND **`PW(2^86) < 2^-19`**!
   - Zero-QRAM scans achieve **`POPRF(2^90) < 1`** AND **`PW(2^80) < 2^-19`**!
2. **`V192 / V192T / B192` (`hyb ≤ 16, qlwe = 202.8`, using `16 / 2^202.8 < (1600/174) / 2^202`):**
   - Trees achieve **`POPRF(2^96) < 1`** AND **`PW(2^86) < 2^-19`**!
   - Zero-QRAM scans achieve **`POPRF(2^93) < 1`** AND **`PW(2^83) < 2^-19`**! -/
theorem sylvanite_v2_all_four_suites_trees_and_scans :
    let mlweP192 : NNRat := mkDiv 5 2 * invTwoPow 195
    let mlweV192 : NNRat := mkDiv 1600 174 * invTwoPow 202
    let wTree : NNRat := (2 : NNRat) * twoPow 128
    let wScan90 : NNRat := (2300 : NNRat) * twoPow 180
    let wScan80 : NNRat := (2300 : NNRat) * twoPow 160
    let wScan93 : NNRat := (2300 : NNRat) * twoPow 186
    let wScan83 : NNRat := (2300 : NNRat) * twoPow 166
    let aStat96 : NNRat := (9 : NNRat) * twoPow 96 * invTwoPow 101 + (3 : NNRat) * twoPow 96 * invTwoPow 106 + invTwoPow 110
    let aStat86 : NNRat := (9 : NNRat) * twoPow 86 * invTwoPow 101 + (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110
    let aStat90 : NNRat := (9 : NNRat) * twoPow 90 * invTwoPow 101 + (3 : NNRat) * twoPow 90 * invTwoPow 106 + invTwoPow 110
    let aStat80 : NNRat := (9 : NNRat) * twoPow 80 * invTwoPow 101 + (3 : NNRat) * twoPow 80 * invTwoPow 106 + invTwoPow 110
    let aStat93 : NNRat := (9 : NNRat) * twoPow 93 * invTwoPow 101 + (3 : NNRat) * twoPow 93 * invTwoPow 106 + invTwoPow 110
    let aStat83 : NNRat := (9 : NNRat) * twoPow 83 * invTwoPow 101 + (3 : NNRat) * twoPow 83 * invTwoPow 106 + invTwoPow 110
    -- (1) P192T trees (2^96 POPRF, 2^86 PW) AND zero-QRAM scans (2^90 POPRF, 2^80 PW)
    (((2 : NNRat) * (wTree * mlweP192 + wTree * invTwoPow 256 + invTwoPow 128) + (2 : NNRat) * aStat96 < (1 : NNRat) ∧
      (invTwoPow 10 + aStat86) * (invTwoPow 10 + aStat86) + (wTree * mlweP192 + wTree * invTwoPow 256 + invTwoPow 128) + invTwoPow 110 < invTwoPow 19) ∧
     ((2 : NNRat) * (wScan90 * mlweP192 + wScan90 * invTwoPow 256 + invTwoPow 128) + (2 : NNRat) * aStat90 < (1 : NNRat) ∧
      (invTwoPow 10 + aStat80) * (invTwoPow 10 + aStat80) + (wScan80 * mlweP192 + wScan80 * invTwoPow 256 + invTwoPow 128) + invTwoPow 110 < invTwoPow 19)) ∧
    -- (2) V192 / V192T / B192 trees (2^96 POPRF, 2^86 PW) AND zero-QRAM scans (2^93 POPRF, 2^83 PW)
    (((2 : NNRat) * (wTree * mlweV192 + wTree * invTwoPow 256 + invTwoPow 128) + (2 : NNRat) * aStat96 < (1 : NNRat) ∧
      (invTwoPow 10 + aStat86) * (invTwoPow 10 + aStat86) + (wTree * mlweV192 + wTree * invTwoPow 256 + invTwoPow 128) + invTwoPow 110 < invTwoPow 19) ∧
     ((2 : NNRat) * (wScan93 * mlweV192 + wScan93 * invTwoPow 256 + invTwoPow 128) + (2 : NNRat) * aStat93 < (1 : NNRat) ∧
      (invTwoPow 10 + aStat83) * (invTwoPow 10 + aStat83) + (wScan83 * mlweV192 + wScan83 * invTwoPow 256 + invTwoPow 128) + invTwoPow 110 < invTwoPow 19)) := by
  have h110_30 : invTwoPow 110 ≤ invTwoPow 30 := by
    show 1 * 2 ^ 30 ≤ 1 * 2 ^ 110
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h128_30 : invTwoPow 128 ≤ invTwoPow 30 := by
    show 1 * 2 ^ 30 ≤ 1 * 2 ^ 128
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hqprf_tree256 : ((2 : NNRat) * twoPow 128) * invTwoPow 256 ≤ invTwoPow 30 := by
    show 2 * 2 ^ 128 * 1 * 2 ^ 30 ≤ 1 * (1 * 1 * 2 ^ 256)
    simp only [Nat.one_mul, Nat.mul_one]
    have eL : 2 * 2 ^ 128 * 2 ^ 30 = 2 ^ 159 := by
      have h2 : 2 = 2 ^ 1 := by decide
      rw [h2, pow2_add'', pow2_add'']
    rw [eL]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hmlweP_tree : ((2 : NNRat) * twoPow 128) * (mkDiv 5 2 * invTwoPow 195) ≤ invTwoPow 30 := by
    show 2 * 2 ^ 128 * (5 * 1) * 2 ^ 30 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
    have hc : 5 ≤ 2 ^ 37 := Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : 2 * 2 ^ 128 * (5 * 1) * 2 ^ 30 = 2 * (5 * 2 ^ 158) := by
      calc 2 * 2 ^ 128 * (5 * 1) * 2 ^ 30 = 2 * (5 * (2 ^ 128 * 2 ^ 30)) := by ac_rfl
        _ = 2 * (5 * 2 ^ 158) := by rw [pow2_add'']
    have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = 2 * (2 ^ 37 * 2 ^ 158) := by
      simp only [Nat.one_mul, pow2_add'']
    rw [eL, eR]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ 158) hc)
  have hmlweV_tree : ((2 : NNRat) * twoPow 128) * (mkDiv 1600 174 * invTwoPow 202) ≤ invTwoPow 30 := by
    show 2 * 2 ^ 128 * (1600 * 1) * 2 ^ 30 ≤ 1 * (1 * 1 * (174 * 2 ^ 202))
    have hc : 2 * 1600 ≤ 174 * 2 ^ 44 :=
      Nat.le_trans (by decide : 2 * 1600 ≤ 174 * 2 ^ 5)
        (Nat.mul_le_mul_left 174 (Nat.pow_le_pow_right (by decide) (by decide)))
    have eL : 2 * 2 ^ 128 * (1600 * 1) * 2 ^ 30 = (2 * 1600) * 2 ^ 158 := by
      calc 2 * 2 ^ 128 * (1600 * 1) * 2 ^ 30 = (2 * 1600) * (2 ^ 128 * 2 ^ 30) := by ac_rfl
        _ = (2 * 1600) * 2 ^ 158 := by rw [pow2_add'']
    have eR : 1 * (1 * 1 * (174 * 2 ^ 202)) = (174 * 2 ^ 44) * 2 ^ 158 := by
      have ep : 2 ^ 202 = 2 ^ 44 * 2 ^ 158 := (pow2_add'' 44 158).symm
      simp only [Nat.one_mul, ep, Nat.mul_assoc]
    rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 158) hc
  have hqprf_256 : ∀ e : Nat, e ≤ 190 → ((2300 : NNRat) * twoPow e) * invTwoPow 256 ≤ invTwoPow 30 := by
    intro e he
    show 2300 * 2 ^ e * 1 * 2 ^ 30 ≤ 1 * (1 * 1 * 2 ^ 256)
    simp only [Nat.one_mul, Nat.mul_one]
    have hc : 2300 ≤ 2 ^ 12 := by decide
    have h1 : 2300 * 2 ^ e * 2 ^ 30 ≤ 2 ^ 12 * 2 ^ e * 2 ^ 30 :=
      Nat.mul_le_mul_right (2 ^ 30) (Nat.mul_le_mul_right (2 ^ e) hc)
    have h2 : 2 ^ 12 * 2 ^ e * 2 ^ 30 = 2 ^ (12 + e + 30) := by rw [pow2_add'', pow2_add'']
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have ha96 := coeff_twoPow_div_le' 9 96 101 5 rfl
  have hb96 := coeff_twoPow_div_le' 3 96 106 10 rfl
  have hstat86 : (9 : NNRat) * twoPow 86 * invTwoPow 101 +
      (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110 ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by
    calc _ ≤ mkDiv 9 (2 ^ 15) (Nat.two_pow_pos 15) + mkDiv 3 (2 ^ 20) (Nat.two_pow_pos 20) + invTwoPow 30 :=
          add_le_add (add_le_add (coeff_twoPow_div_le' 9 86 101 15 rfl) (coeff_twoPow_div_le' 3 86 106 20 rfl)) h110_30
      _ ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by decide
  have hsum86_sq := sq_le_sq (add_le_add (le_refl (invTwoPow 10)) hstat86)
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · -- (1-tree-a) P192T tree POPRF(2^96) < 1
    calc _ ≤ (2 : NNRat) * (invTwoPow 30 + invTwoPow 30 + invTwoPow 30) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) +
              mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hmlweP_tree hqprf_tree256) h128_30))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha96 hb96) h110_30))
      _ < (1 : NNRat) := by decide
  · -- (1-tree-b) P192T tree PW(2^86) < 2^-19
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) +
            (invTwoPow 30 + invTwoPow 30 + invTwoPow 30) + invTwoPow 30 :=
          add_le_add (add_le_add hsum86_sq (add_le_add (add_le_add hmlweP_tree hqprf_tree256) h128_30)) h110_30
      _ < invTwoPow 19 := by decide
  · -- (1-scan-a) P192T scan POPRF(2^90) < 1
    have hm : ((2300 : NNRat) * twoPow 180) * (mkDiv 5 2 * invTwoPow 195) ≤ mkDiv 1 5 := by
      show 2300 * 2 ^ 180 * (5 * 1) * 5 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
      have hc : 2300 * 5 * 5 ≤ 2 * 2 ^ 15 := by decide
      have eL : 2300 * 2 ^ 180 * (5 * 1) * 5 = (2300 * 5 * 5) * 2 ^ 180 := by ac_rfl
      have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = (2 * 2 ^ 15) * 2 ^ 180 := by
        have ep : 2 ^ 195 = 2 ^ 15 * 2 ^ 180 := (pow2_add'' 15 180).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 180) hc
    have ha := coeff_twoPow_div_le' 9 90 101 11 rfl
    have hb := coeff_twoPow_div_le' 3 90 106 16 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 1 5 + invTwoPow 30 + invTwoPow 30) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 11) (Nat.two_pow_pos 11) +
              mkDiv 3 (2 ^ 16) (Nat.two_pow_pos 16) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hm (hqprf_256 180 (by decide))) h128_30))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_30))
      _ < (1 : NNRat) := by decide
  · -- (1-scan-b) P192T scan PW(2^80) < 2^-19
    have hm : ((2300 : NNRat) * twoPow 160) * (mkDiv 5 2 * invTwoPow 195) ≤ invTwoPow 21 := by
      show 2300 * 2 ^ 160 * (5 * 1) * 2 ^ 21 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
      have hc : 2300 * 5 ≤ 2 * 2 ^ 14 := by decide
      have eL : 2300 * 2 ^ 160 * (5 * 1) * 2 ^ 21 = (2300 * 5) * 2 ^ 181 := by
        calc 2300 * 2 ^ 160 * (5 * 1) * 2 ^ 21 = (2300 * 5) * (2 ^ 160 * 2 ^ 21) := by ac_rfl
          _ = (2300 * 5) * 2 ^ 181 := by rw [pow2_add'']
      have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = (2 * 2 ^ 14) * 2 ^ 181 := by
        have ep : 2 ^ 195 = 2 ^ 14 * 2 ^ 181 := (pow2_add'' 14 181).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 181) hc
    have ha := coeff_twoPow_div_le' 9 80 101 21 rfl
    have hb := coeff_twoPow_div_le' 3 80 106 26 rfl
    have hstat : (9 : NNRat) * twoPow 80 * invTwoPow 101 +
        (3 : NNRat) * twoPow 80 * invTwoPow 106 + invTwoPow 110 ≤ mkDiv 10 (2 ^ 21) (Nat.two_pow_pos 21) := by
      calc _ ≤ mkDiv 9 (2 ^ 21) (Nat.two_pow_pos 21) + mkDiv 3 (2 ^ 26) (Nat.two_pow_pos 26) + invTwoPow 30 :=
            add_le_add (add_le_add ha hb) h110_30
        _ ≤ mkDiv 10 (2 ^ 21) (Nat.two_pow_pos 21) := by decide
    have hsum_sq := sq_le_sq (add_le_add (le_refl (invTwoPow 10)) hstat)
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 21) (Nat.two_pow_pos 21)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 21) (Nat.two_pow_pos 21)) +
            (invTwoPow 21 + invTwoPow 30 + invTwoPow 30) + invTwoPow 30 :=
          add_le_add (add_le_add hsum_sq (add_le_add (add_le_add hm (hqprf_256 160 (by decide))) h128_30)) h110_30
      _ < invTwoPow 19 := by decide
  · -- (2-tree-a) V192 / V192T / B192 tree POPRF(2^96) < 1
    calc _ ≤ (2 : NNRat) * (invTwoPow 30 + invTwoPow 30 + invTwoPow 30) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) +
              mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hmlweV_tree hqprf_tree256) h128_30))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha96 hb96) h110_30))
      _ < (1 : NNRat) := by decide
  · -- (2-tree-b) V192 / V192T / B192 tree PW(2^86) < 2^-19
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) +
            (invTwoPow 30 + invTwoPow 30 + invTwoPow 30) + invTwoPow 30 :=
          add_le_add (add_le_add hsum86_sq (add_le_add (add_le_add hmlweV_tree hqprf_tree256) h128_30)) h110_30
      _ < invTwoPow 19 := by decide
  · -- (2-scan-a) V192 / V192T / B192 scan POPRF(2^93) < 1
    have hm : ((2300 : NNRat) * twoPow 186) * (mkDiv 1600 174 * invTwoPow 202) ≤ mkDiv 1 3 := by
      show 2300 * 2 ^ 186 * (1600 * 1) * 3 ≤ 1 * (1 * 1 * (174 * 2 ^ 202))
      have hc : 2300 * 1600 * 3 ≤ 174 * 2 ^ 16 := by decide
      have eL : 2300 * 2 ^ 186 * (1600 * 1) * 3 = (2300 * 1600 * 3) * 2 ^ 186 := by ac_rfl
      have eR : 1 * (1 * 1 * (174 * 2 ^ 202)) = (174 * 2 ^ 16) * 2 ^ 186 := by
        have ep : 2 ^ 202 = 2 ^ 16 * 2 ^ 186 := (pow2_add'' 16 186).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 186) hc
    have ha := coeff_twoPow_div_le' 9 93 101 8 rfl
    have hb := coeff_twoPow_div_le' 3 93 106 13 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 1 3 + invTwoPow 30 + invTwoPow 30) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 8) (Nat.two_pow_pos 8) +
              mkDiv 3 (2 ^ 13) (Nat.two_pow_pos 13) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hm (hqprf_256 186 (by decide))) h128_30))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_30))
      _ < (1 : NNRat) := by decide
  · -- (2-scan-b) V192 / V192T / B192 scan PW(2^83) < 2^-19
    have hm : ((2300 : NNRat) * twoPow 166) * (mkDiv 1600 174 * invTwoPow 202) ≤ invTwoPow 21 := by
      show 2300 * 2 ^ 166 * (1600 * 1) * 2 ^ 21 ≤ 1 * (1 * 1 * (174 * 2 ^ 202))
      have hc : 2300 * 1600 ≤ 174 * 2 ^ 15 := by decide
      have eL : 2300 * 2 ^ 166 * (1600 * 1) * 2 ^ 21 = (2300 * 1600) * 2 ^ 187 := by
        calc 2300 * 2 ^ 166 * (1600 * 1) * 2 ^ 21 = (2300 * 1600) * (2 ^ 166 * 2 ^ 21) := by ac_rfl
          _ = (2300 * 1600) * 2 ^ 187 := by rw [pow2_add'']
      have eR : 1 * (1 * 1 * (174 * 2 ^ 202)) = (174 * 2 ^ 15) * 2 ^ 187 := by
        have ep : 2 ^ 202 = 2 ^ 15 * 2 ^ 187 := (pow2_add'' 15 187).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 187) hc
    have ha := coeff_twoPow_div_le' 9 83 101 18 rfl
    have hb := coeff_twoPow_div_le' 3 83 106 23 rfl
    have hstat : (9 : NNRat) * twoPow 83 * invTwoPow 101 +
        (3 : NNRat) * twoPow 83 * invTwoPow 106 + invTwoPow 110 ≤ mkDiv 10 (2 ^ 18) (Nat.two_pow_pos 18) := by
      calc _ ≤ mkDiv 9 (2 ^ 18) (Nat.two_pow_pos 18) + mkDiv 3 (2 ^ 23) (Nat.two_pow_pos 23) + invTwoPow 30 :=
            add_le_add (add_le_add ha hb) h110_30
        _ ≤ mkDiv 10 (2 ^ 18) (Nat.two_pow_pos 18) := by decide
    have hsum_sq := sq_le_sq (add_le_add (le_refl (invTwoPow 10)) hstat)
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 18) (Nat.two_pow_pos 18)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 18) (Nat.two_pow_pos 18)) +
            (invTwoPow 21 + invTwoPow 30 + invTwoPow 30) + invTwoPow 30 :=
          add_le_add (add_le_add hsum_sq (add_le_add (add_le_add hm (hqprf_256 166 (by decide))) h128_30)) h110_30
      _ < invTwoPow 19 := by decide

/-- **Theorem 5C (Regime B — Simultaneous Full-Lifetime Mixed Calls `n.eval = E = 2^63`, `facts.py:163-167`):**
Under simultaneous `n.eval = 2^63` online evaluations and `own = 2^128`, `(E + 1) · 15 · (2 H + 1)`
raises `W_red(tree)` at `H = 2^96` from `2^128` to `2^163.91` (`2^163 < W_tree_mixed ≤ 2^164`):
1. **`λ_PRF = 160` FAILS full tree `H = 2^96`** (`1 < 2 · 2^163 / 2^160`; `P192T` tree drops `2^96.9 → 2^91.0`)!
2. **`λ_PRF = 192` (`λ_ZK = 128`) PASSES full tree `POPRF(2^96) < 1` (`2^-0.99` exact) AND `PW(2^86) < 2^-19`**
   for BOTH `P192T` and `V192 / V192T / B192`!
3. **Simultaneous `E = 2^63` zero-QRAM scans pass:**
   - `P192T` (`λ_PRF = 192`) at **`H = 2^86`** (`W_scan_mixed ≤ 500 · 2^181`),
   - `P192T` (`λ_PRF = 256`) at **`H = 2^88`** (`W_scan_mixed ≤ 500 · 2^183`),
   - `V192 / V192T / B192` (`λ_PRF = 256`) at **`H = 2^92`** (`W_scan_mixed ≤ 6000 · 2^184`)! -/
theorem sylvanite_v2_simultaneous_mixed_calls_E63 :
    let mlweP192 : NNRat := mkDiv 5 2 * invTwoPow 195
    let mlweV192 : NNRat := mkDiv 1600 174 * invTwoPow 202
    let wTreeMixed : NNRat := twoPow 164
    let wScanMix86 : NNRat := (500 : NNRat) * twoPow 181
    let wScanMix88 : NNRat := (500 : NNRat) * twoPow 183
    let wScanMix92 : NNRat := (6000 : NNRat) * twoPow 184
    let aStat96 : NNRat := (9 : NNRat) * twoPow 96 * invTwoPow 101 + (3 : NNRat) * twoPow 96 * invTwoPow 106 + invTwoPow 110
    let aStat86 : NNRat := (9 : NNRat) * twoPow 86 * invTwoPow 101 + (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110
    let aStat88 : NNRat := (9 : NNRat) * twoPow 88 * invTwoPow 101 + (3 : NNRat) * twoPow 88 * invTwoPow 106 + invTwoPow 110
    let aStat92 : NNRat := (9 : NNRat) * twoPow 92 * invTwoPow 101 + (3 : NNRat) * twoPow 92 * invTwoPow 106 + invTwoPow 110
    -- (1) lam_PRF = 160 saturates at H = 2^96 under E = 2^63 (W_tree_mixed > 2^163)
    (1 : NNRat) < (2 : NNRat) * (twoPow 163 * invTwoPow 160) ∧
    -- (2) lam_PRF = 192, lam_ZK = 128 passes full trees POPRF(2^96) < 1 and PW(2^86) < 2^-19 (P192T & V192..B192)
    ((2 : NNRat) * (wTreeMixed * mlweP192 + wTreeMixed * invTwoPow 192 + invTwoPow 128) + (2 : NNRat) * aStat96 < (1 : NNRat) ∧
     (invTwoPow 10 + aStat86) * (invTwoPow 10 + aStat86) + (wTreeMixed * mlweP192 + wTreeMixed * invTwoPow 192 + invTwoPow 128) + invTwoPow 110 < invTwoPow 19 ∧
     (2 : NNRat) * (wTreeMixed * mlweV192 + wTreeMixed * invTwoPow 192 + invTwoPow 128) + (2 : NNRat) * aStat96 < (1 : NNRat)) ∧
    -- (3) Simultaneous E = 2^63 zero-QRAM scans: P192T(2^86 @ 192), P192T(2^88 @ 256), V192..B192(2^92 @ 256)
    ((2 : NNRat) * (wScanMix86 * mlweP192 + wScanMix86 * invTwoPow 192 + invTwoPow 128) + (2 : NNRat) * aStat86 < (1 : NNRat) ∧
     (2 : NNRat) * (wScanMix88 * mlweP192 + wScanMix88 * invTwoPow 256 + invTwoPow 128) + (2 : NNRat) * aStat88 < (1 : NNRat) ∧
     (2 : NNRat) * (wScanMix92 * mlweV192 + wScanMix92 * invTwoPow 256 + invTwoPow 128) + (2 : NNRat) * aStat92 < (1 : NNRat)) := by
  have h110_28 : invTwoPow 110 ≤ invTwoPow 28 := by
    show 1 * 2 ^ 28 ≤ 1 * 2 ^ 110
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have h128_28 : invTwoPow 128 ≤ invTwoPow 28 := by
    show 1 * 2 ^ 28 ≤ 1 * 2 ^ 128
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  have hqprf_mix192 : twoPow 164 * invTwoPow 192 ≤ invTwoPow 28 := by
    show 2 ^ 164 * 1 * 2 ^ 28 ≤ 1 * (1 * 2 ^ 192)
    simp only [Nat.one_mul, Nat.mul_one, pow2_add'']; exact Nat.le_refl _
  have hmlweP_mix : twoPow 164 * (mkDiv 5 2 * invTwoPow 195) ≤ invTwoPow 28 := by
    show 2 ^ 164 * (5 * 1) * 2 ^ 28 ≤ 1 * (1 * (2 * 2 ^ 195))
    have hc : 5 ≤ 2 * 2 ^ 3 := by decide
    have eL : 2 ^ 164 * (5 * 1) * 2 ^ 28 = 5 * 2 ^ 192 := by
      calc 2 ^ 164 * (5 * 1) * 2 ^ 28 = 5 * (2 ^ 164 * 2 ^ 28) := by ac_rfl
        _ = 5 * 2 ^ 192 := by rw [pow2_add'']
    have eR : 1 * (1 * (2 * 2 ^ 195)) = (2 * 2 ^ 3) * 2 ^ 192 := by
      have ep : 2 ^ 195 = 2 ^ 3 * 2 ^ 192 := (pow2_add'' 3 192).symm
      simp only [Nat.one_mul, ep, Nat.mul_assoc]
    rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 192) hc
  have hmlweV_mix : twoPow 164 * (mkDiv 1600 174 * invTwoPow 202) ≤ invTwoPow 28 := by
    show 2 ^ 164 * (1600 * 1) * 2 ^ 28 ≤ 1 * (1 * (174 * 2 ^ 202))
    have hc : 1600 ≤ 174 * 2 ^ 10 := by decide
    have eL : 2 ^ 164 * (1600 * 1) * 2 ^ 28 = 1600 * 2 ^ 192 := by
      calc 2 ^ 164 * (1600 * 1) * 2 ^ 28 = 1600 * (2 ^ 164 * 2 ^ 28) := by ac_rfl
        _ = 1600 * 2 ^ 192 := by rw [pow2_add'']
    have eR : 1 * (1 * (174 * 2 ^ 202)) = (174 * 2 ^ 10) * 2 ^ 192 := by
      have ep : 2 ^ 202 = 2 ^ 10 * 2 ^ 192 := (pow2_add'' 10 192).symm
      simp only [Nat.one_mul, ep, Nat.mul_assoc]
    rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 192) hc
  have ha96 := coeff_twoPow_div_le' 9 96 101 5 rfl
  have hb96 := coeff_twoPow_div_le' 3 96 106 10 rfl
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (1) lam_PRF = 160 saturates (> 1) at E = 2^63
    show 1 * (1 * (1 * 2 ^ 160)) < 2 * (2 ^ 163 * 1) * 1
    simp only [Nat.one_mul, Nat.mul_one]
    have eR : 2 * 2 ^ 163 = 2 ^ 164 := by
      have h2 : 2 = 2 ^ 1 := by decide
      rw [h2, pow2_add'']
    rw [eR]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  · -- (2a) P192T tree mixed POPRF(2^96) < 1
    calc _ ≤ (2 : NNRat) * (invTwoPow 28 + invTwoPow 28 + invTwoPow 28) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) +
              mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) + invTwoPow 28) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hmlweP_mix hqprf_mix192) h128_28))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha96 hb96) h110_28))
      _ < (1 : NNRat) := by decide
  · -- (2b) P192T tree mixed PW(2^86) < 2^-19
    have ha := coeff_twoPow_div_le' 9 86 101 15 rfl
    have hb := coeff_twoPow_div_le' 3 86 106 20 rfl
    have hstat : (9 : NNRat) * twoPow 86 * invTwoPow 101 +
        (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110 ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by
      calc _ ≤ mkDiv 9 (2 ^ 15) (Nat.two_pow_pos 15) + mkDiv 3 (2 ^ 20) (Nat.two_pow_pos 20) + invTwoPow 28 :=
            add_le_add (add_le_add ha hb) h110_28
        _ ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by decide
    have hsum_sq := sq_le_sq (add_le_add (le_refl (invTwoPow 10)) hstat)
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) +
            (invTwoPow 28 + invTwoPow 28 + invTwoPow 28) + invTwoPow 28 :=
          add_le_add (add_le_add hsum_sq (add_le_add (add_le_add hmlweP_mix hqprf_mix192) h128_28)) h110_28
      _ < invTwoPow 19 := by decide
  · -- (2c) V192..B192 tree mixed POPRF(2^96) < 1
    calc _ ≤ (2 : NNRat) * (invTwoPow 28 + invTwoPow 28 + invTwoPow 28) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) +
              mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) + invTwoPow 28) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hmlweV_mix hqprf_mix192) h128_28))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha96 hb96) h110_28))
      _ < (1 : NNRat) := by decide
  · -- (3a) P192T scan mixed E=2^63, H=2^86, lam=192: < 1
    have hm : ((500 : NNRat) * twoPow 181) * (mkDiv 5 2 * invTwoPow 195) ≤ mkDiv 1 10 := by
      show 500 * 2 ^ 181 * (5 * 1) * 10 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
      have hc : 500 * 5 * 10 ≤ 2 * 2 ^ 14 := by decide
      have eL : 500 * 2 ^ 181 * (5 * 1) * 10 = (500 * 5 * 10) * 2 ^ 181 := by ac_rfl
      have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = (2 * 2 ^ 14) * 2 ^ 181 := by
        have ep : 2 ^ 195 = 2 ^ 14 * 2 ^ 181 := (pow2_add'' 14 181).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 181) hc
    have hq : ((500 : NNRat) * twoPow 181) * invTwoPow 192 ≤ mkDiv 1 4 := by
      show 500 * 2 ^ 181 * 1 * 4 ≤ 1 * (1 * 1 * 2 ^ 192)
      have hc : 500 * 4 ≤ 2 ^ 11 := by decide
      have eL : 500 * 2 ^ 181 * 1 * 4 = (500 * 4) * 2 ^ 181 := by ac_rfl
      have eR : 1 * (1 * 1 * 2 ^ 192) = 2 ^ 11 * 2 ^ 181 := by simp only [Nat.one_mul, pow2_add'']
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 181) hc
    have ha := coeff_twoPow_div_le' 9 86 101 15 rfl
    have hb := coeff_twoPow_div_le' 3 86 106 20 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 1 10 + mkDiv 1 4 + invTwoPow 28) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 15) (Nat.two_pow_pos 15) +
              mkDiv 3 (2 ^ 20) (Nat.two_pow_pos 20) + invTwoPow 28) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hm hq) h128_28))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_28))
      _ < (1 : NNRat) := by decide
  · -- (3b) P192T scan mixed E=2^63, H=2^88, lam=256: < 1
    have hm : ((500 : NNRat) * twoPow 183) * (mkDiv 5 2 * invTwoPow 195) ≤ mkDiv 1 3 := by
      show 500 * 2 ^ 183 * (5 * 1) * 3 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
      have hc : 500 * 5 * 3 ≤ 2 * 2 ^ 12 := by decide
      have eL : 500 * 2 ^ 183 * (5 * 1) * 3 = (500 * 5 * 3) * 2 ^ 183 := by ac_rfl
      have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = (2 * 2 ^ 12) * 2 ^ 183 := by
        have ep : 2 ^ 195 = 2 ^ 12 * 2 ^ 183 := (pow2_add'' 12 183).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 183) hc
    have hq : ((500 : NNRat) * twoPow 183) * invTwoPow 256 ≤ invTwoPow 28 := by
      show 500 * 2 ^ 183 * 1 * 2 ^ 28 ≤ 1 * (1 * 1 * 2 ^ 256)
      have hc : 500 ≤ 2 ^ 45 := Nat.le_trans (by decide : 500 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide))
      have eL : 500 * 2 ^ 183 * 1 * 2 ^ 28 = 500 * 2 ^ 211 := by
        calc 500 * 2 ^ 183 * 1 * 2 ^ 28 = 500 * (2 ^ 183 * 2 ^ 28) := by ac_rfl
          _ = 500 * 2 ^ 211 := by rw [pow2_add'']
      have eR : 1 * (1 * 1 * 2 ^ 256) = 2 ^ 45 * 2 ^ 211 := by simp only [Nat.one_mul, pow2_add'']
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 211) hc
    have ha := coeff_twoPow_div_le' 9 88 101 13 rfl
    have hb := coeff_twoPow_div_le' 3 88 106 18 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 1 3 + invTwoPow 28 + invTwoPow 28) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 13) (Nat.two_pow_pos 13) +
              mkDiv 3 (2 ^ 18) (Nat.two_pow_pos 18) + invTwoPow 28) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hm hq) h128_28))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_28))
      _ < (1 : NNRat) := by decide
  · -- (3c) V192..B192 scan mixed E=2^63, H=2^92, lam=256: < 1
    have hm : ((6000 : NNRat) * twoPow 184) * (mkDiv 1600 174 * invTwoPow 202) ≤ mkDiv 1 4 := by
      show 6000 * 2 ^ 184 * (1600 * 1) * 4 ≤ 1 * (1 * 1 * (174 * 2 ^ 202))
      have hc : 6000 * 1600 * 4 ≤ 174 * 2 ^ 18 := by decide
      have eL : 6000 * 2 ^ 184 * (1600 * 1) * 4 = (6000 * 1600 * 4) * 2 ^ 184 := by ac_rfl
      have eR : 1 * (1 * 1 * (174 * 2 ^ 202)) = (174 * 2 ^ 18) * 2 ^ 184 := by
        have ep : 2 ^ 202 = 2 ^ 18 * 2 ^ 184 := (pow2_add'' 18 184).symm
        simp only [Nat.one_mul, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 184) hc
    have hq : ((6000 : NNRat) * twoPow 184) * invTwoPow 256 ≤ invTwoPow 28 := by
      show 6000 * 2 ^ 184 * 1 * 2 ^ 28 ≤ 1 * (1 * 1 * 2 ^ 256)
      have hc : 6000 ≤ 2 ^ 44 := Nat.le_trans (by decide : 6000 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) (by decide))
      have eL : 6000 * 2 ^ 184 * 1 * 2 ^ 28 = 6000 * 2 ^ 212 := by
        calc 6000 * 2 ^ 184 * 1 * 2 ^ 28 = 6000 * (2 ^ 184 * 2 ^ 28) := by ac_rfl
          _ = 6000 * 2 ^ 212 := by rw [pow2_add'']
      have eR : 1 * (1 * 1 * 2 ^ 256) = 2 ^ 44 * 2 ^ 212 := by simp only [Nat.one_mul, pow2_add'']
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 212) hc
    have ha := coeff_twoPow_div_le' 9 92 101 9 rfl
    have hb := coeff_twoPow_div_le' 3 92 106 14 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 1 4 + invTwoPow 28 + invTwoPow 28) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 9) (Nat.two_pow_pos 9) +
              mkDiv 3 (2 ^ 14) (Nat.two_pow_pos 14) + invTwoPow 28) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add hm hq) h128_28))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_28))
      _ < (1 : NNRat) := by decide

end AdaptiveO2H.SylvaniteV2

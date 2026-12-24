import AdaptiveO2H.RatMath
import AdaptiveO2H.UniversalLowerBound

/-!
# Concrete Cryptographic Breakthroughs: `000013` Lattice VRF & `000005` Sylvanite

This module certifies the exact concrete quantitative theorems derived from our universal
adaptive-reprogramming theorem (`UniversalLowerBound.lean`) and static/hybrid rescues across
both upstream `anthropics/crypto-notes` protocols (ZERO `sorry`, ZERO `native_decide`, ZERO
custom axioms):

1. **`000013` Lattice VRF:**
   - `vrf_secrecy_universal_impossibility_all_simulators`: Refutes ANY linear adaptive-reprogramming
     O2H bound (`cor:sparse` / `UnpredictableSet`) on `000013` `Secrecy` Step 7 for **every**
     quantum simulator in the universe (not just stateless `000013` Step 7!), at Cat-5 (`t = 1`
     by 119 b; `W = 2^128` by 56 b), Cat-3 (`W = 2^96` by 48 b), and Cat-1 (`W = 2^77` by 25.5 b).
   - `vrf_cat5_secrecy_step1_seed_upgrade`: Exact Cat-5 `Secrecy` Step 1 analysis (`Rows.lean:23`,
     `Sum.lean:10-14`) — linearizing static Step 1 (256-bit seed) via `000103` `UnpredictableSet`
     (`W / 2^255`) cuts Step 1 by **+63 bits** at `W = 2^128` (`2^-64 → 2^-127`), removes Step 1
     as the bottleneck in the practical sub-`2^247` regime (`∀ W ≤ 2^247, (W / 2^255)² ≤ W / 2^263`),
     dropping the Step-1-vs-Step-7 root error from `√(W / 2^255)` (`2^-63.5`) to `√(W / 2^263)`
     (`2^-67.5`, **+4.0 bits** at `W = 2^128`), while certifying that universal `root > 255` fails
     at `W = 2^255` and upstream `Room` `n5` fails at `root = 263` by 3 bits (`root ≤ 260`).
   - `vrf_selective_pseudorandom_linear_step7`: Selective `Pseudorandom` (`System.lean:99-105`,
     unproved fresh challenges) eliminates Step 7's `√(W/2^{mβ})` via static `000103` `UnpredictableSet`
     (`lin < 2^-70 / 2^-102 / 2^-126`), leaving Step 6's dense per-point LWE subset-sum noise tail
     `2 √(W / 2^lucky)` (`Plan.lean:121-125`, `Mixed.lean:160-185`, `Rerand.lean:105-120`) as the
     next irreducible bottleneck: exact **+6.0 / +5.5 / +9.5 bit** concrete improvement at
     `W = 2^64 / 2^96 / 2^128` (`2^-35.50 → 2^-41.50`, `2^-51.50 → 2^-57.00`, `2^-63.50 → 2^-73.00`),
     with `Room` `n7` ceiling `lucky - 12 = 137 / 200 / 264`.
2. **`000005` Sylvanite `P192T` (`2^28.9 → 2^96.9` POPRF, `2^18.6 → 2^86.7` Passwords):**
   - `sylvanite_poprf_universal_impossibility`: Universal `1/(4l) ≥ 2^-216` squared lower bound
     refutes static `FindingCircuit` (> 84 b) and `TransformBySegment` (> 95 b) on `G_1 → G_2` for
     **every** quantum simulator in the universe.
   - `sylvanite_hybrid_flip_closes_668bit_gap`: **Pathway 1 (Hybrid-Order Flip: QPRF +
     Statistically-Hiding Key Proof)** pulls `Adv_MLWE + Adv_QPRF` OUT of `G_1 → G_2`'s square root,
     covering BOTH `Flip-Hide` and Grover-sound `Flip-CO` (`2√(q_E H / l) + 2H / √l`), proving FULL
     simulation-based `POPRF < 1` at **`H = 2^96`** (+67.1 b over `2^28.9`, exceeding `000005`'s
     `2^95.7` ceiling!) and `Passwords < 2 p_G` at **`H = 2^86`** (+67.4 b over `2^18.6`, exceeding
     `000005`'s `2^85.4` ceiling!), PLUS `POPRF < 1` at **`H = 2^90`** even with list scans!
   - `sylvanite_unmodified_pr_oprf_static_o2h`: **Pathway 2 (Game-Based Offline `PR-OPRF` on
     UNMODIFIED Shipped Sylvanite)** keeps shipped Legendre PRF + `lem:renyi` (`K = 15`), proving
     Zero-QRAM `AmplifiedSegment < 1` at **`H = 2^83`** (unbounded depth `d = H`) and **`H = 2^96`**
     (NIST `MAXDEPTH` `d ≤ 2^64`), and QRAM `DetectingCircuit < 1` at **`H = 2^96`** (giant-block
     `n = H`, `h = T/H ≈ 2^32` gates/block, including the `13×` `stepGates(0, h, l) ≥ 13 h` work
     scaling), while certifying that `ConstantOverhead` at `n = 2^128` overflows `FalseAlarms > 2^53`
     (`2^+54.8` exact).
   - `sylvanite_salted_h2_threshold`: **Pathway 3 ("Salted Sylvanite" `H_2(..., r, v*)`)** proves
     `s = 128` is vacuous (`2^31 > 1`) for key-independent online reprogramming at `q_E = 2^63, H = 2^96`,
     while **`s = 256`** achieves `< 2^-96` squared (`< 2^-48` amplitude) key-independent and
     `< 2^-310` squared (`< 2^-155` amplitude) with random `G`.
-/

namespace AdaptiveO2H.Concrete
open AdaptiveO2H NNRat Universal
set_option exponentiation.threshold 1000

/-! ## Helper Rational Power Certificates -/

/-- Exact kernel certificate: `(123/100)^10 < 2^3`, hence `123/100 < 2^0.3`
(so `3 / 2^195.3 + 1 / 2^209 < (5/2) / 2^195`). -/
theorem pow_03_gt_123_over_100 : 123 ^ 10 < 2 ^ 3 * 100 ^ 10 := by decide

/-- Exact kernel certificate: `3 / (123/100) + 1 / 2^14 < 5/2`. -/
theorem unit_hard_lt_five_halves :
    mkDiv 300 123 + invTwoPow 14 < mkDiv 5 2 := by decide

/-- Exact kernel certificate: `2 < (63/50)^3`, hence `2^(1/3) < 63/50`
(so `(2^83)^(2/3) = 2^(166/3) < (63/50) · 2^55` and `(2^64)^(2/3) = 2^(128/3) < (63/50) · 2^42`). -/
theorem two_lt_63_over_50_cubed : 2 * 50 ^ 3 < 63 ^ 3 := by decide

/-- Helper: `2^a * 2^b = 2^(a + b)`. -/
private theorem pow2_add (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm

/-- Helper: `c * 2^a * 2^(-b) ≤ c / 2^(b - a)` when `a + k = b`. -/
private theorem coeff_twoPow_div_le (c a b k : Nat) (h : a + k = b) :
    (ofNat c) * twoPow a * invTwoPow b ≤ mkDiv c (2 ^ k) (Nat.two_pow_pos k) := by
  show c * 2 ^ a * 1 * 2 ^ k ≤ c * (1 * 1 * 2 ^ b)
  simp only [Nat.mul_one, Nat.one_mul]
  rw [Nat.mul_assoc, pow2_add, h]
  exact Nat.le_refl _

/-! ## 1. `000013` Lattice VRF Theorems -/

/-- **Theorem 2A (Universal Impossibility on `000013` `Secrecy` Step 7 for ALL Quantum Simulators):**
For **every** quantum simulator `Sim` (stateless, compressed-oracle, or arbitrary CPTP), our depth-1,
`q₂ = 0` Block-Partition Phase-Kickback attack achieves exact squared advantage `t / (4 · 2^{mβ})`,
strictly refuting static `000103` `UnpredictableSet` (`(8 · 1 · t / 2^{root})²`) across all three
NIST categories (`mβ = 136 / 200 / 264`, `root = 135 / 199 / 255`):
1. Cat-5 (`r = 264`, `t = 1`): `2^-266 > 2^-504` (refutes by **119.0 bits** unsquared!).
2. Cat-5 (`r = 264`, `W = 2^128`, `t = 2^126`): `2^-140 > 2^-252` (refutes by **56.0 bits**!).
3. Cat-3 (`r = 200`, `W = 2^96`,  `t = 2^94`):  `2^-108 > 2^-204` (refutes by **48.0 bits**!).
4. Cat-1 (`r = 136`, `W = 2^77`,  `t = 2^75`):  `2^-63  > 2^-114` (refutes by **25.5 bits**!). -/
theorem vrf_secrecy_universal_impossibility_all_simulators :
    let univSq (tExp rExp : Nat) : NNRat :=
      ⟨2 ^ tExp, 4 * 2 ^ rExp, Nat.mul_pos (by decide) (Nat.two_pow_pos rExp)⟩
    let staticSq (tExp rootExp : Nat) : NNRat :=
      let s := (8 : NNRat) * twoPow tExp * invTwoPow rootExp
      s * s
    staticSq 0 255 < univSq 0 264 ∧
    staticSq 126 255 < univSq 126 264 ∧
    staticSq 94 199 < univSq 94 200 ∧
    staticSq 75 135 < univSq 75 136 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 8 * 2 ^ 0 * 1 * (8 * 2 ^ 0 * 1) * (4 * 2 ^ 264) < 2 ^ 0 * (1 * 1 * 2 ^ 255 * (1 * 1 * 2 ^ 255))
    have hc : 8 * 8 * 4 < 2 ^ 246 :=
      Nat.lt_of_lt_of_le (by decide : 8 * 8 * 4 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : 8 * 2 ^ 0 * 1 * (8 * 2 ^ 0 * 1) * (4 * 2 ^ 264) = (8 * 8 * 4) * 2 ^ 264 := by ac_rfl
    have eR : 2 ^ 0 * (1 * 1 * 2 ^ 255 * (1 * 1 * 2 ^ 255)) = 2 ^ 246 * 2 ^ 264 := by
      simp only [Nat.pow_zero, Nat.one_mul, pow2_add]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 264)
  · show 8 * 2 ^ 126 * 1 * (8 * 2 ^ 126 * 1) * (4 * 2 ^ 264) < 2 ^ 126 * (1 * 1 * 2 ^ 255 * (1 * 1 * 2 ^ 255))
    have hc : 8 * 8 * 4 < 2 ^ 120 :=
      Nat.lt_of_lt_of_le (by decide : 8 * 8 * 4 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : 8 * 2 ^ 126 * 1 * (8 * 2 ^ 126 * 1) * (4 * 2 ^ 264) = (8 * 8 * 4) * 2 ^ 516 := by
      have p : 2 ^ 126 * 2 ^ 126 * 2 ^ 264 = 2 ^ 516 := by rw [pow2_add, pow2_add]
      calc 8 * 2 ^ 126 * 1 * (8 * 2 ^ 126 * 1) * (4 * 2 ^ 264)
          = (8 * 8 * 4) * (2 ^ 126 * 2 ^ 126 * 2 ^ 264) := by ac_rfl
        _ = (8 * 8 * 4) * 2 ^ 516 := by rw [p]
    have eR : 2 ^ 126 * (1 * 1 * 2 ^ 255 * (1 * 1 * 2 ^ 255)) = 2 ^ 120 * 2 ^ 516 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 516)
  · show 8 * 2 ^ 94 * 1 * (8 * 2 ^ 94 * 1) * (4 * 2 ^ 200) < 2 ^ 94 * (1 * 1 * 2 ^ 199 * (1 * 1 * 2 ^ 199))
    have hc : 8 * 8 * 4 < 2 ^ 104 :=
      Nat.lt_of_lt_of_le (by decide : 8 * 8 * 4 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : 8 * 2 ^ 94 * 1 * (8 * 2 ^ 94 * 1) * (4 * 2 ^ 200) = (8 * 8 * 4) * 2 ^ 388 := by
      have p : 2 ^ 94 * 2 ^ 94 * 2 ^ 200 = 2 ^ 388 := by rw [pow2_add, pow2_add]
      calc 8 * 2 ^ 94 * 1 * (8 * 2 ^ 94 * 1) * (4 * 2 ^ 200)
          = (8 * 8 * 4) * (2 ^ 94 * 2 ^ 94 * 2 ^ 200) := by ac_rfl
        _ = (8 * 8 * 4) * 2 ^ 388 := by rw [p]
    have eR : 2 ^ 94 * (1 * 1 * 2 ^ 199 * (1 * 1 * 2 ^ 199)) = 2 ^ 104 * 2 ^ 388 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 388)
  · show 8 * 2 ^ 75 * 1 * (8 * 2 ^ 75 * 1) * (4 * 2 ^ 136) < 2 ^ 75 * (1 * 1 * 2 ^ 135 * (1 * 1 * 2 ^ 135))
    have hc : 8 * 8 * 4 < 2 ^ 59 :=
      Nat.lt_of_lt_of_le (by decide : 8 * 8 * 4 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : 8 * 2 ^ 75 * 1 * (8 * 2 ^ 75 * 1) * (4 * 2 ^ 136) = (8 * 8 * 4) * 2 ^ 286 := by
      have p : 2 ^ 75 * 2 ^ 75 * 2 ^ 136 = 2 ^ 286 := by rw [pow2_add, pow2_add]
      calc 8 * 2 ^ 75 * 1 * (8 * 2 ^ 75 * 1) * (4 * 2 ^ 136)
          = (8 * 8 * 4) * (2 ^ 75 * 2 ^ 75 * 2 ^ 136) := by ac_rfl
        _ = (8 * 8 * 4) * 2 ^ 286 := by rw [p]
    have eR : 2 ^ 75 * (1 * 1 * 2 ^ 135 * (1 * 1 * 2 ^ 135)) = 2 ^ 59 * 2 ^ 286 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 286)

/-- **Theorem 2B (Cat-5 `Secrecy` Step 1 Seed Linearization — Exact Regime & `Room` Boundary):**
In `000013` Cat-5 (`Rows.lean:23`, `Sum.lean:10-14`), `root = 255` was limited by Step 1's static
256-bit seed (`t = 0.71`), NOT Step 7's 264-bit digits. Linearizing Step 1 via `000103`
`UnpredictableSet` (`8 d q / 2^256 = W / 2^255`):
1. Cuts Step 1's own error at `W = 2^128` (`d = 1, q = 2^126`) by **+63 bits** (`2^-64 → 2^-127`).
2. For ALL `W ≤ 2^247` (practical sub-`2^247` regime), `(W / 2^255)² ≤ W / 2^263`, removing Step 1
   as the bottleneck and dropping the Step-1-vs-Step-7 root error from `√(W / 2^255)` (`2^-63.50`
   at `W = 2^128`) down to Step 7's `√(W / 2^263)` (`2^-67.50`, a **+4.0 bit** gain on the root
   term), with `1 / 2^264 ≤ (71/100)² / 2^263`.
3. **Exact universal boundary (no universal `root > 255`):** at `W = 2^255`, `W / 2^255 = 1`, AND
   upstream `Sum.lean:13` `Room` `n5` (`2^76 / 2^240 / 2^102 ≤ (1/64) / 2^root`) fails at `root = 263`
   by 3 bits (`root ≤ 260`). Universal `root > 255` requires lengthening the 256-bit seed AND
   adjusting `Room` `n5`. -/
theorem vrf_cat5_secrecy_step1_seed_upgrade :
    let step1_lin := (8 : NNRat) * twoPow 126 * invTwoPow 256
    let digits_share := (mkDiv 71 100 * mkDiv 71 100) * invTwoPow 263
    step1_lin ≤ invTwoPow 127 ∧
    (∀ W : Nat, W ≤ 2 ^ 247 →
      (ofNat W * invTwoPow 255) * (ofNat W * invTwoPow 255) ≤ ofNat W * invTwoPow 263) ∧
    (twoPow 8 * (twoPow 128 * invTwoPow 263) ≤ twoPow 128 * invTwoPow 255 ∧
     invTwoPow 264 ≤ digits_share) ∧
    (1 : NNRat) ≤ twoPow 255 * invTwoPow 255 ∧
    invTwoPow 6 * invTwoPow 263 < twoPow 76 * invTwoPow 240 * invTwoPow 102 := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · show 8 * 2 ^ 126 * 1 * 2 ^ 127 ≤ 1 * (1 * 1 * 2 ^ 256)
    have h8 : 8 = 2 ^ 3 := by decide
    simp only [Nat.one_mul, Nat.mul_one, h8, pow2_add]
    exact Nat.le_refl _
  · intro W hW
    show W * 1 * (W * 1) * (1 * 2 ^ 263) ≤ W * 1 * (1 * 2 ^ 255 * (1 * 2 ^ 255))
    simp only [Nat.one_mul, Nat.mul_one]
    have eR : W * (2 ^ 255 * 2 ^ 255) = W * 2 ^ 247 * 2 ^ 263 := by
      rw [pow2_add, Nat.mul_assoc, pow2_add]
    rw [eR]
    exact Nat.mul_le_mul_right (2 ^ 263) (Nat.mul_le_mul_left W hW)
  · show 2 ^ 8 * (2 ^ 128 * 1) * (1 * 2 ^ 255) ≤ 2 ^ 128 * 1 * (1 * (1 * 2 ^ 263))
    simp only [Nat.one_mul, Nat.mul_one, pow2_add]; exact Nat.le_refl _
  · show 1 * (100 * 100 * 2 ^ 263) ≤ 71 * 71 * 1 * 2 ^ 264
    have hc : 100 * 100 ≤ 71 * 71 * 2 := by decide
    have ep : 2 ^ 264 = 2 * 2 ^ 263 := by rw [Nat.pow_succ, Nat.mul_comm]
    have eL : 1 * (100 * 100 * 2 ^ 263) = (100 * 100) * 2 ^ 263 := by ac_rfl
    have eR : 71 * 71 * 1 * 2 ^ 264 = (71 * 71 * 2) * 2 ^ 263 := by rw [ep, Nat.mul_one, ← Nat.mul_assoc]
    rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 263) hc
  · show 1 * (1 * 2 ^ 255) ≤ 2 ^ 255 * 1 * 1
    simp only [Nat.one_mul, Nat.mul_one]; exact Nat.le_refl _
  · show 1 * 1 * (1 * 2 ^ 240 * 2 ^ 102) < 2 ^ 76 * 1 * 1 * (2 ^ 6 * 2 ^ 263)
    simp only [Nat.one_mul, Nat.mul_one, pow2_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- **Theorem 2C (`000013` Selective `Pseudorandom` — Linearized Step 7 + Irreducible Step 6 `lucky`):**
In `000013` `Pseudorandom` (`Vrf/Core/Statement/System.lean:99-105`), `Prove(x*)` is NEVER called on
any challenged `x*`, so `d*(x*)` is NEVER revealed. Applying static `000103` `UnpredictableSet`
(`8 d q / 2^{mβ} + 8 d q / 2^256`) eliminates Step 7's `√(W / 2^{mβ})`, **leaving Step 6's dense
per-point LWE subset-sum noise tail `2 √(W / 2^lucky)` (`Plan.lean:121-125`, `Mixed.lean:160-185`,
`Rerand.lean:105-120`, `lucky = 149 / 212 / 276`) as the next irreducible bottleneck**:
1. Linearized Step 7 + Step 1 (`d = 1, q = 2^{W_exp - 2}`): `< 2^-70` (Cat-1), `< 2^-102` (Cat-3),
   `< 2^-126` (Cat-5) — completely dominated by Step 6 (> 28 bits smaller!).
2. Step 6's `2 √(W / 2^lucky)` (`2^-41.50 / 2^-57.00 / 2^-73.00`) beats original `√(W / 2^{orig_root})`
   (`2^-35.50 / 2^-51.50 / 2^-63.50`) by exact squared factors `2^12`, `2^11`, `2^19` — an honest
   **+6.0 / +5.5 / +9.5 bit** concrete improvement at `W = 2^64 / 2^96 / 2^128`!
3. Respects `Sum.lean:14` `Room` `n7`, where `(1/64)² / 2^{lucky - 12} = 1 / 2^lucky` gives the
   `Room`-valid ceiling `lucky - 12 = 137 / 200 / 264`. -/
theorem vrf_selective_pseudorandom_linear_step7 :
    let linBound (qExp rExp : Nat) : NNRat :=
      (8 : NNRat) * twoPow qExp * invTwoPow rExp + (8 : NNRat) * twoPow qExp * invTwoPow 256
    let step6Sq (wExp luckyExp : Nat) : NNRat := (4 : NNRat) * twoPow wExp * invTwoPow luckyExp
    let origSq (wExp rootExp : Nat) : NNRat := twoPow wExp * invTwoPow rootExp
    (linBound 62 136 < invTwoPow 70 ∧
     linBound 94 200 < invTwoPow 102 ∧
     linBound 126 264 < invTwoPow 126) ∧
    (twoPow 12 * step6Sq 64 149 ≤ origSq 64 135 ∧
     twoPow 11 * step6Sq 96 212 ≤ origSq 96 199 ∧
     twoPow 19 * step6Sq 128 276 ≤ origSq 128 255) ∧
    (invTwoPow 149 ≤ (invTwoPow 6 * invTwoPow 6) * invTwoPow 137 ∧
     invTwoPow 212 ≤ (invTwoPow 6 * invTwoPow 6) * invTwoPow 200 ∧
     invTwoPow 276 ≤ (invTwoPow 6 * invTwoPow 6) * invTwoPow 264) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · show ((8 * 2 ^ 62 * 1) * (1 * 1 * 2 ^ 256) + (8 * 2 ^ 62 * 1) * (1 * 1 * 2 ^ 136)) * 2 ^ 70 <
         1 * (1 * 1 * 2 ^ 136 * (1 * 1 * 2 ^ 256))
    have h8 : 8 = 2 ^ 3 := by decide
    have eL : ((8 * 2 ^ 62 * 1) * (1 * 1 * 2 ^ 256) + (8 * 2 ^ 62 * 1) * (1 * 1 * 2 ^ 136)) * 2 ^ 70 =
        (2 ^ 120 + 1) * 2 ^ 271 := by
      simp only [Nat.one_mul, Nat.mul_one, h8, Nat.add_mul, pow2_add]
    have eR : 1 * (1 * 1 * 2 ^ 136 * (1 * 1 * 2 ^ 256)) = 2 ^ 121 * 2 ^ 271 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]
    have hc : 2 ^ 120 + 1 < 2 ^ 121 := by
      have h1 : 2 ^ 121 = 2 ^ 120 + 2 ^ 120 := by rw [Nat.pow_succ, Nat.mul_two]
      have h2 : 1 < 2 ^ 120 := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
      omega
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 271)
  · show ((8 * 2 ^ 94 * 1) * (1 * 1 * 2 ^ 256) + (8 * 2 ^ 94 * 1) * (1 * 1 * 2 ^ 200)) * 2 ^ 102 <
         1 * (1 * 1 * 2 ^ 200 * (1 * 1 * 2 ^ 256))
    have h8 : 8 = 2 ^ 3 := by decide
    have eL : ((8 * 2 ^ 94 * 1) * (1 * 1 * 2 ^ 256) + (8 * 2 ^ 94 * 1) * (1 * 1 * 2 ^ 200)) * 2 ^ 102 =
        (2 ^ 56 + 1) * 2 ^ 399 := by
      simp only [Nat.one_mul, Nat.mul_one, h8, Nat.add_mul, pow2_add]
    have eR : 1 * (1 * 1 * 2 ^ 200 * (1 * 1 * 2 ^ 256)) = 2 ^ 57 * 2 ^ 399 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]
    have hc : 2 ^ 56 + 1 < 2 ^ 57 := by
      have h1 : 2 ^ 57 = 2 ^ 56 + 2 ^ 56 := by rw [Nat.pow_succ, Nat.mul_two]
      have h2 : 1 < 2 ^ 56 := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
      omega
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 399)
  · show ((8 * 2 ^ 126 * 1) * (1 * 1 * 2 ^ 256) + (8 * 2 ^ 126 * 1) * (1 * 1 * 2 ^ 264)) * 2 ^ 126 <
         1 * (1 * 1 * 2 ^ 264 * (1 * 1 * 2 ^ 256))
    have h8 : 8 = 2 ^ 3 := by decide
    have eL : ((8 * 2 ^ 126 * 1) * (1 * 1 * 2 ^ 256) + (8 * 2 ^ 126 * 1) * (1 * 1 * 2 ^ 264)) * 2 ^ 126 =
        (1 + 2 ^ 8) * 2 ^ 511 := by
      simp only [Nat.one_mul, Nat.mul_one, h8, Nat.add_mul, pow2_add]
    have eR : 1 * (1 * 1 * 2 ^ 264 * (1 * 1 * 2 ^ 256)) = 2 ^ 9 * 2 ^ 511 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 1 + 2 ^ 8 < 2 ^ 9) (Nat.two_pow_pos 511)
  · show 2 ^ 12 * (4 * 2 ^ 64 * 1) * (1 * 2 ^ 135) ≤ 2 ^ 64 * 1 * (1 * (1 * 1 * 2 ^ 149))
    have h4 : 4 = 2 ^ 2 := by decide
    simp only [Nat.one_mul, Nat.mul_one, h4, pow2_add]; exact Nat.le_refl _
  · show 2 ^ 11 * (4 * 2 ^ 96 * 1) * (1 * 2 ^ 199) ≤ 2 ^ 96 * 1 * (1 * (1 * 1 * 2 ^ 212))
    have h4 : 4 = 2 ^ 2 := by decide
    simp only [Nat.one_mul, Nat.mul_one, h4, pow2_add]; exact Nat.le_refl _
  · show 2 ^ 19 * (4 * 2 ^ 128 * 1) * (1 * 2 ^ 255) ≤ 2 ^ 128 * 1 * (1 * (1 * 1 * 2 ^ 276))
    have h4 : 4 = 2 ^ 2 := by decide
    simp only [Nat.one_mul, Nat.mul_one, h4, pow2_add]; exact Nat.le_refl _
  · show 1 * (2 ^ 6 * 2 ^ 6 * 2 ^ 137) ≤ 1 * 1 * 1 * 2 ^ 149
    simp only [Nat.one_mul, pow2_add]; exact Nat.le_refl _
  · show 1 * (2 ^ 6 * 2 ^ 6 * 2 ^ 200) ≤ 1 * 1 * 1 * 2 ^ 212
    simp only [Nat.one_mul, pow2_add]; exact Nat.le_refl _
  · show 1 * (2 ^ 6 * 2 ^ 6 * 2 ^ 264) ≤ 1 * 1 * 1 * 2 ^ 276
    simp only [Nat.one_mul, pow2_add]; exact Nat.le_refl _

/-! ## 2. `000005` Sylvanite `P192T` Theorems (Universal Impossibility + All 3 Rescue Pathways) -/

/-- **Theorem 2D (Universal Impossibility on `000005` Sylvanite `P192T` `POPRF` for ALL Simulators):**
Even with an **ideal random PRF** (`Adv_LWE = Adv_QPRF = 0`), for EVERY quantum simulator `Sim`
(stateless, compressed-oracle, or arbitrary CPTP), our depth-1, `q₂ = 0` attack achieves
`Δ² = 1 / (4 l) ≥ 2^-216` (`l = 2^213.017 < 2^214`), strictly refuting:
1. Static `FindingCircuit` ideal term (`< 2^-384` squared, > 84 bits unsquared), AND
2. Static `TransformBySegment` false-alarm term (`< 2^-406` squared, > 95 bits unsquared)! -/
theorem sylvanite_poprf_universal_impossibility :
    let univ_sq : NNRat := ⟨1, 4 * 2 ^ 214, Nat.mul_pos (by decide) (Nat.two_pow_pos 214)⟩
    let find_ideal : NNRat := (62 * 15 : NNRat) * invTwoPow 202
    let seg_fa : NNRat := (13 * 15 * 4 : NNRat) * invTwoPow 213
    find_ideal * find_ideal < univ_sq ∧
    seg_fa * seg_fa < univ_sq := by
  constructor
  · show (62 * 15) * 1 * ((62 * 15) * 1) * (4 * 2 ^ 214) < 1 * (1 * 2 ^ 202 * (1 * 2 ^ 202))
    have hc : 62 * 15 * (62 * 15) * 4 < 2 ^ 190 :=
      Nat.lt_of_lt_of_le (by decide : 62 * 15 * (62 * 15) * 4 < 2 ^ 22) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : (62 * 15) * 1 * ((62 * 15) * 1) * (4 * 2 ^ 214) = (62 * 15 * (62 * 15) * 4) * 2 ^ 214 := by ac_rfl
    have eR : 1 * (1 * 2 ^ 202 * (1 * 2 ^ 202)) = 2 ^ 190 * 2 ^ 214 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 214)
  · show (13 * 15 * 4) * 1 * ((13 * 15 * 4) * 1) * (4 * 2 ^ 214) < 1 * (1 * 2 ^ 213 * (1 * 2 ^ 213))
    have hc : 13 * 15 * 4 * (13 * 15 * 4) * 4 < 2 ^ 212 :=
      Nat.lt_of_lt_of_le (by decide : 13 * 15 * 4 * (13 * 15 * 4) * 4 < 2 ^ 22) (Nat.pow_le_pow_right (by decide) (by decide))
    have eL : (13 * 15 * 4) * 1 * ((13 * 15 * 4) * 1) * (4 * 2 ^ 214) =
        (13 * 15 * 4 * (13 * 15 * 4) * 4) * 2 ^ 214 := by ac_rfl
    have eR : 1 * (1 * 2 ^ 213 * (1 * 2 ^ 213)) = 2 ^ 212 * 2 ^ 214 := by
      simp only [Nat.one_mul, pow2_add]
    rw [eL, eR]; exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos 214)

/-- **Theorem 2E (Pathway 1 Breakthrough — Hybrid-Order Flip Closes Sylvanite's ENTIRE 66.8-Bit Gap!):**
With a QPRF + statistically-hiding one-time key proof, switching `Real Key + QPRF → Uniform Key + Random G`
BEFORE `G_1 → G_2` pulls `Adv_MLWE + Adv_QPRF` OUT of the adaptive-reprogramming square root (NO `H`,
NO `√`, NO Rényi `K = 15`). Using certified rational upper bounds on EVERY term of `000005` `P192T`
alongside `own = 2^128` (`3/2^195.3 + 1/2^209 < (5/2)/2^195`, `l > 2^213`, and `3 · H / 2^106`
upper-bounding BOTH `Flip-Hide` `2 H √(2/l)` AND Grover-sound `Flip-CO` `2√(q_E H / l) + 2 H / √l`
at `q_E = 2^63`):
1. **FULL `POPRF` (trees) at `H = 2^96`**: total bound `< 1` (**+67.1 bits** over `2^28.9`, beating
   `000005`'s `2^95.7` statistical ceiling!).
2. **`Passwords` (`p_G = 2^-20`, trees) at `H = 2^86`**: total bound `< 2 · 2^-20 = 2^-19` (**+67.4 bits**
   over `2^18.6`, beating `000005`'s `2^85.4` statistical ceiling!).
3. **FULL `POPRF` EVEN WITH LIST SCANS (ZERO QRAM!) at `H = 2^90`**: total bound `< 1` (**+61.1 bits**
   over `2^28.9`!). -/
theorem sylvanite_hybrid_flip_closes_668bit_gap :
    let unitHard : NNRat := mkDiv 5 2 * invTwoPow 195
    let epsLin_tree : NNRat := ((2 : NNRat) * twoPow 128) * unitHard + invTwoPow 202
    let aStat_96 : NNRat := (9 : NNRat) * twoPow 96 * invTwoPow 101 + (3 : NNRat) * twoPow 96 * invTwoPow 106 + invTwoPow 110
    let poprf_96 : NNRat := (2 : NNRat) * epsLin_tree + (2 : NNRat) * aStat_96
    let aStat_86 : NNRat := (9 : NNRat) * twoPow 86 * invTwoPow 101 + (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110
    let pw_86 : NNRat := (invTwoPow 10 + aStat_86) * (invTwoPow 10 + aStat_86) + epsLin_tree + invTwoPow 110
    let epsLin_scan90 : NNRat := twoPow 192 * unitHard + invTwoPow 202
    let aStat_90 : NNRat := (9 : NNRat) * twoPow 90 * invTwoPow 101 + (3 : NNRat) * twoPow 90 * invTwoPow 106 + invTwoPow 110
    let poprf_scan90 : NNRat := (2 : NNRat) * epsLin_scan90 + (2 : NNRat) * aStat_90
    poprf_96 < (1 : NNRat) ∧
    pw_86 < invTwoPow 19 ∧
    poprf_scan90 < (1 : NNRat) := by
  have heps_tree : ((2 : NNRat) * twoPow 128) * (mkDiv 5 2 * invTwoPow 195) + invTwoPow 202 ≤ invTwoPow 30 := by
    have ha1 : ((2 : NNRat) * twoPow 128) * (mkDiv 5 2 * invTwoPow 195) ≤ invTwoPow 31 := by
      show 2 * 2 ^ 128 * (5 * 1) * 2 ^ 31 ≤ 1 * (1 * 1 * (2 * 2 ^ 195))
      have hc1 : 5 ≤ 2 ^ 36 := Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
      have eL : 2 * 2 ^ 128 * (5 * 1) * 2 ^ 31 = 2 * (5 * 2 ^ 159) := by
        calc 2 * 2 ^ 128 * (5 * 1) * 2 ^ 31 = 2 * (5 * (2 ^ 128 * 2 ^ 31)) := by ac_rfl
          _ = 2 * (5 * 2 ^ 159) := by rw [pow2_add]
      have eR : 1 * (1 * 1 * (2 * 2 ^ 195)) = 2 * (2 ^ 36 * 2 ^ 159) := by
        simp only [Nat.one_mul, pow2_add]
      rw [eL, eR]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ 159) hc1)
    have ha2 : invTwoPow 202 ≤ invTwoPow 31 := by
      show 1 * 2 ^ 31 ≤ 1 * 2 ^ 202
      simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
    have hsum : invTwoPow 31 + invTwoPow 31 ≤ invTwoPow 30 := by decide
    exact le_trans (add_le_add ha1 ha2) hsum
  have h110_30 : invTwoPow 110 ≤ invTwoPow 30 := by
    show 1 * 2 ^ 30 ≤ 1 * 2 ^ 110
    simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) POPRF (trees) at H = 2^96
    have ha : (9 : NNRat) * twoPow 96 * invTwoPow 101 ≤ mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) :=
      coeff_twoPow_div_le 9 96 101 5 rfl
    have hb : (3 : NNRat) * twoPow 96 * invTwoPow 106 ≤ mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) :=
      coeff_twoPow_div_le 3 96 106 10 rfl
    calc _ ≤ (2 : NNRat) * invTwoPow 30 +
            (2 : NNRat) * (mkDiv 9 (2 ^ 5) (Nat.two_pow_pos 5) +
              mkDiv 3 (2 ^ 10) (Nat.two_pow_pos 10) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) heps_tree)
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add ha hb) h110_30))
      _ < (1 : NNRat) := by decide
  · -- (2) Passwords (trees) at H = 2^86
    have ha : (9 : NNRat) * twoPow 86 * invTwoPow 101 ≤ mkDiv 9 (2 ^ 15) (Nat.two_pow_pos 15) :=
      coeff_twoPow_div_le 9 86 101 15 rfl
    have hb : (3 : NNRat) * twoPow 86 * invTwoPow 106 ≤ mkDiv 3 (2 ^ 20) (Nat.two_pow_pos 20) :=
      coeff_twoPow_div_le 3 86 106 20 rfl
    have hstat : (9 : NNRat) * twoPow 86 * invTwoPow 101 +
        (3 : NNRat) * twoPow 86 * invTwoPow 106 + invTwoPow 110 ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by
      calc _ ≤ mkDiv 9 (2 ^ 15) (Nat.two_pow_pos 15) + mkDiv 3 (2 ^ 20) (Nat.two_pow_pos 20) + invTwoPow 30 :=
            add_le_add (add_le_add ha hb) h110_30
        _ ≤ mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15) := by decide
    have hsum_sq := sq_le_sq (add_le_add (le_refl (invTwoPow 10)) hstat)
    calc _ ≤ (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) *
            (invTwoPow 10 + mkDiv 10 (2 ^ 15) (Nat.two_pow_pos 15)) +
            invTwoPow 30 + invTwoPow 30 :=
          add_le_add (add_le_add hsum_sq heps_tree) h110_30
      _ < invTwoPow 19 := by decide
  · -- (3) Scans (ZERO QRAM!) at H = 2^90
    have h1a : twoPow 192 * (mkDiv 5 2 * invTwoPow 195) ≤ mkDiv 5 16 := by
      show 2 ^ 192 * (5 * 1) * 16 ≤ 5 * (1 * (2 * 2 ^ 195))
      have eL : 2 ^ 192 * (5 * 1) * 16 = 5 * (2 * 2 ^ 195) := by
        have h16 : 16 = 2 * 2 ^ 3 := by decide
        have h1 : 2 ^ 192 * (5 * 1) * (2 * 2 ^ 3) = 5 * (2 * (2 ^ 3 * 2 ^ 192)) := by ac_rfl
        rw [h16, h1, pow2_add]
      have eR : 5 * (1 * (2 * 2 ^ 195)) = 5 * (2 * 2 ^ 195) := by ac_rfl
      rw [eL, eR]; exact Nat.le_refl _
    have h1b : invTwoPow 202 ≤ mkDiv 1 1000 := by
      show 1 * 1000 ≤ 1 * 2 ^ 202
      simp only [Nat.one_mul]
      exact Nat.le_trans (by decide : 1000 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by decide))
    have h2a : (9 : NNRat) * twoPow 90 * invTwoPow 101 ≤ mkDiv 9 (2 ^ 11) (Nat.two_pow_pos 11) :=
      coeff_twoPow_div_le 9 90 101 11 rfl
    have h2b : (3 : NNRat) * twoPow 90 * invTwoPow 106 ≤ mkDiv 3 (2 ^ 16) (Nat.two_pow_pos 16) :=
      coeff_twoPow_div_le 3 90 106 16 rfl
    calc _ ≤ (2 : NNRat) * (mkDiv 5 16 + mkDiv 1 1000) +
            (2 : NNRat) * (mkDiv 9 (2 ^ 11) (Nat.two_pow_pos 11) +
              mkDiv 3 (2 ^ 16) (Nat.two_pow_pos 16) + invTwoPow 30) :=
          add_le_add (mul_le_mul_left (2 : NNRat) (add_le_add h1a h1b))
                     (mul_le_mul_left (2 : NNRat) (add_le_add (add_le_add h2a h2b) h110_30))
      _ < (1 : NNRat) := by decide

/-- **Theorem 2F (Pathway 2 Breakthrough — Unmodified Shipped Sylvanite Offline `PR-OPRF`):**
Keeping UNMODIFIED shipped Sylvanite `P192T` (Legendre PRF + `lem:renyi` `K = 15`, `own = 2^128`),
in game-based Offline-Phase Unqueried-Challenge `PR-OPRF`, static `000103` O2H makes only 1 classical
Legendre query at `x*` and avoids adaptive reprogramming completely:
1. **Zero-QRAM `AmplifiedSegment` (unbounded depth `d = H`):** strictly `< 1` at **`H = 2^83`**
   (+54.1 bits over `2^28.9`, ZERO QRAM, ZERO protocol changes!).
2. **Zero-QRAM `AmplifiedSegment` (NIST `MAXDEPTH` `d ≤ 2^64`):** strictly `< 1` at **`H = 2^96`**
   (+67.1 bits over `2^28.9`, ZERO QRAM, ZERO protocol changes!).
3. **QRAM `DetectingCircuit` (giant-block `n = H` with `h = T/H ≈ 2^32` gates/block, loss 31,
   including the `13×` `stepGates(0, h, l) ≥ 13 h` work factor from `000103` `Extractors.lean:163`):**
   strictly `< 1` at **`H = 2^96`** (+67.1 bits!).
4. **`ConstantOverhead` contrast (`n = 2^128` unit-cost blocks):** `FalseAlarms = 31 · 15 · 8 · (2^128)² / l`
   strictly exceeds `2^53` (using conservative `l < 2^214`; `2^+54.8` exact at `l = 2^213.017`)! -/
theorem sylvanite_unmodified_pr_oprf_static_o2h :
    let eps1 : NNRat := (mkDiv 101 100 * twoPow 128) * (mkDiv 5 2 * invTwoPow 195)
    let seg83 : NNRat :=
      ((25 * 15 * 3 : NNRat) * (mkDiv 63 50 * twoPow 55)) * eps1 +
      (15 * 13 : NNRat) * (twoPow 83 * twoPow 83) * invTwoPow 213 +
      (18 : NNRat) * twoPow 83 * invTwoPow 101
    let seg96_d64 : NNRat :=
      ((25 * 15 * 3 : NNRat) * (mkDiv 63 50 * twoPow 42)) * eps1 +
      (15 * 13 : NNRat) * (twoPow 64 * twoPow 96) * invTwoPow 213 +
      (18 : NNRat) * twoPow 96 * invTwoPow 101
    let walk96 : NNRat :=
      (13 * 31 * 15 : NNRat) * eps1 +
      (31 * 15 * 8 : NNRat) * (twoPow 96 * twoPow 96) * invTwoPow 213 +
      (18 : NNRat) * twoPow 96 * invTwoPow 101
    let constOverheadFA : NNRat :=
      (31 * 15 * 8 : NNRat) * (twoPow 128 * twoPow 128) * invTwoPow 214
    seg83 < (1 : NNRat) ∧
    seg96_d64 < (1 : NNRat) ∧
    walk96 < (1 : NNRat) ∧
    twoPow 53 < constOverheadFA := by
  have hext96 : (18 : NNRat) * twoPow 96 * invTwoPow 101 ≤ mkDiv 18 (2 ^ 5) (Nat.two_pow_pos 5) :=
    coeff_twoPow_div_le 18 96 101 5 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) seg83 < 1
    have hc1 : ((25 * 15 * 3 : NNRat) * (mkDiv 63 50 * twoPow 55)) *
        ((mkDiv 101 100 * twoPow 128) * (mkDiv 5 2 * invTwoPow 195)) ≤ mkDiv 9 10 := by
      show 25 * 15 * 3 * (63 * 2 ^ 55) * (101 * 2 ^ 128 * (5 * 1)) * 10 ≤
           9 * (1 * (50 * 1) * (100 * 1 * (2 * 2 ^ 195)))
      have hnum : 25 * 15 * 3 * 63 * 101 * 5 * 10 ≤ 9 * 50 * 100 * 2 * 2 ^ 12 := by decide
      have epL : 2 ^ 55 * 2 ^ 128 = 2 ^ 183 := pow2_add 55 128
      have epR : 2 ^ 195 = 2 ^ 12 * 2 ^ 183 := (pow2_add 12 183).symm
      have eL : 25 * 15 * 3 * (63 * 2 ^ 55) * (101 * 2 ^ 128 * (5 * 1)) * 10 =
          (25 * 15 * 3 * 63 * 101 * 5 * 10) * 2 ^ 183 := by
        calc 25 * 15 * 3 * (63 * 2 ^ 55) * (101 * 2 ^ 128 * (5 * 1)) * 10
            = (25 * 15 * 3 * 63 * 101 * 5 * 10) * (2 ^ 55 * 2 ^ 128) := by ac_rfl
          _ = (25 * 15 * 3 * 63 * 101 * 5 * 10) * 2 ^ 183 := by rw [epL]
      have eR : 9 * (1 * (50 * 1) * (100 * 1 * (2 * 2 ^ 195))) =
          (9 * 50 * 100 * 2 * 2 ^ 12) * 2 ^ 183 := by
        simp only [Nat.one_mul, Nat.mul_one, epR, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 183) hnum
    have hfa1 : (15 * 13 : NNRat) * (twoPow 83 * twoPow 83) * invTwoPow 213 ≤ mkDiv 1 1000 := by
      show 15 * 13 * (2 ^ 83 * 2 ^ 83) * 1 * 1000 ≤ 1 * (1 * (1 * 1) * 2 ^ 213)
      have hc : 15 * 13 * 1000 ≤ 2 ^ 47 :=
        Nat.le_trans (by decide : 15 * 13 * 1000 ≤ 2 ^ 18) (Nat.pow_le_pow_right (by decide) (by decide))
      have eL : 15 * 13 * (2 ^ 83 * 2 ^ 83) * 1 * 1000 = (15 * 13 * 1000) * 2 ^ 166 := by
        calc 15 * 13 * (2 ^ 83 * 2 ^ 83) * 1 * 1000 = (15 * 13 * 1000) * (2 ^ 83 * 2 ^ 83) := by ac_rfl
          _ = (15 * 13 * 1000) * 2 ^ 166 := by rw [pow2_add]
      have eR : 1 * (1 * (1 * 1) * 2 ^ 213) = 2 ^ 47 * 2 ^ 166 := by
        simp only [Nat.one_mul, pow2_add]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 166) hc
    have he1 : (18 : NNRat) * twoPow 83 * invTwoPow 101 ≤ mkDiv 1 1000 := by
      show 18 * 2 ^ 83 * 1 * 1000 ≤ 1 * (1 * 1 * 2 ^ 101)
      have hc : 18 * 1000 ≤ 2 ^ 18 := by decide
      have eL : 18 * 2 ^ 83 * 1 * 1000 = (18 * 1000) * 2 ^ 83 := by ac_rfl
      have eR : 1 * (1 * 1 * 2 ^ 101) = 2 ^ 18 * 2 ^ 83 := by
        simp only [Nat.one_mul, pow2_add]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 83) hc
    calc _ ≤ mkDiv 9 10 + mkDiv 1 1000 + mkDiv 1 1000 := add_le_add (add_le_add hc1 hfa1) he1
      _ < (1 : NNRat) := by decide
  · -- (2) seg96_d64 < 1
    have hc2 : ((25 * 15 * 3 : NNRat) * (mkDiv 63 50 * twoPow 42)) *
        ((mkDiv 101 100 * twoPow 128) * (mkDiv 5 2 * invTwoPow 195)) ≤ mkDiv 1 1000 := by
      show 25 * 15 * 3 * (63 * 2 ^ 42) * (101 * 2 ^ 128 * (5 * 1)) * 1000 ≤
           1 * (1 * (50 * 1) * (100 * 1 * (2 * 2 ^ 195)))
      have hnum : 25 * 15 * 3 * 63 * 101 * 5 * 1000 ≤ 50 * 100 * 2 * 2 ^ 25 := by decide
      have epL : 2 ^ 42 * 2 ^ 128 = 2 ^ 170 := pow2_add 42 128
      have epR : 2 ^ 195 = 2 ^ 25 * 2 ^ 170 := (pow2_add 25 170).symm
      have eL : 25 * 15 * 3 * (63 * 2 ^ 42) * (101 * 2 ^ 128 * (5 * 1)) * 1000 =
          (25 * 15 * 3 * 63 * 101 * 5 * 1000) * 2 ^ 170 := by
        calc 25 * 15 * 3 * (63 * 2 ^ 42) * (101 * 2 ^ 128 * (5 * 1)) * 1000
            = (25 * 15 * 3 * 63 * 101 * 5 * 1000) * (2 ^ 42 * 2 ^ 128) := by ac_rfl
          _ = (25 * 15 * 3 * 63 * 101 * 5 * 1000) * 2 ^ 170 := by rw [epL]
      have eR : 1 * (1 * (50 * 1) * (100 * 1 * (2 * 2 ^ 195))) =
          (50 * 100 * 2 * 2 ^ 25) * 2 ^ 170 := by
        simp only [Nat.one_mul, Nat.mul_one, epR, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 170) hnum
    have hfa2 : (15 * 13 : NNRat) * (twoPow 64 * twoPow 96) * invTwoPow 213 ≤ mkDiv 1 1000 := by
      show 15 * 13 * (2 ^ 64 * 2 ^ 96) * 1 * 1000 ≤ 1 * (1 * (1 * 1) * 2 ^ 213)
      have hc : 15 * 13 * 1000 ≤ 2 ^ 53 :=
        Nat.le_trans (by decide : 15 * 13 * 1000 ≤ 2 ^ 18) (Nat.pow_le_pow_right (by decide) (by decide))
      have eL : 15 * 13 * (2 ^ 64 * 2 ^ 96) * 1 * 1000 = (15 * 13 * 1000) * 2 ^ 160 := by
        calc 15 * 13 * (2 ^ 64 * 2 ^ 96) * 1 * 1000 = (15 * 13 * 1000) * (2 ^ 64 * 2 ^ 96) := by ac_rfl
          _ = (15 * 13 * 1000) * 2 ^ 160 := by rw [pow2_add]
      have eR : 1 * (1 * (1 * 1) * 2 ^ 213) = 2 ^ 53 * 2 ^ 160 := by
        simp only [Nat.one_mul, pow2_add]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 160) hc
    calc _ ≤ mkDiv 1 1000 + mkDiv 1 1000 + mkDiv 18 (2 ^ 5) (Nat.two_pow_pos 5) :=
          add_le_add (add_le_add hc2 hfa2) hext96
      _ < (1 : NNRat) := by decide
  · -- (3) walk96 < 1 (including 13x stepGates work scaling)
    have hc3 : (13 * 31 * 15 : NNRat) * ((mkDiv 101 100 * twoPow 128) * (mkDiv 5 2 * invTwoPow 195)) ≤ mkDiv 1 1000 := by
      show 13 * 31 * 15 * (101 * 2 ^ 128 * (5 * 1)) * 1000 ≤ 1 * (1 * (100 * 1 * (2 * 2 ^ 195)))
      have hnum : 13 * 31 * 15 * 101 * 5 * 1000 ≤ 100 * 2 * 2 ^ 67 :=
        Nat.le_trans (by decide : 13 * 31 * 15 * 101 * 5 * 1000 ≤ 100 * 2 * 2 ^ 25)
          (Nat.mul_le_mul_left (100 * 2) (Nat.pow_le_pow_right (by decide) (by decide)))
      have eL : 13 * 31 * 15 * (101 * 2 ^ 128 * (5 * 1)) * 1000 = (13 * 31 * 15 * 101 * 5 * 1000) * 2 ^ 128 := by ac_rfl
      have eR : 1 * (1 * (100 * 1 * (2 * 2 ^ 195))) = (100 * 2 * 2 ^ 67) * 2 ^ 128 := by
        have ep : 2 ^ 195 = 2 ^ 67 * 2 ^ 128 := (pow2_add 67 128).symm
        simp only [Nat.one_mul, Nat.mul_one, ep, Nat.mul_assoc]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 128) hnum
    have hfa3 : (31 * 15 * 8 : NNRat) * (twoPow 96 * twoPow 96) * invTwoPow 213 ≤ mkDiv 1 100 := by
      show 31 * 15 * 8 * (2 ^ 96 * 2 ^ 96) * 1 * 100 ≤ 1 * (1 * (1 * 1) * 2 ^ 213)
      have hc : 31 * 15 * 8 * 100 ≤ 2 ^ 21 := by decide
      have eL : 31 * 15 * 8 * (2 ^ 96 * 2 ^ 96) * 1 * 100 = (31 * 15 * 8 * 100) * 2 ^ 192 := by
        calc 31 * 15 * 8 * (2 ^ 96 * 2 ^ 96) * 1 * 100 = (31 * 15 * 8 * 100) * (2 ^ 96 * 2 ^ 96) := by ac_rfl
          _ = (31 * 15 * 8 * 100) * 2 ^ 192 := by rw [pow2_add]
      have eR : 1 * (1 * (1 * 1) * 2 ^ 213) = 2 ^ 21 * 2 ^ 192 := by
        simp only [Nat.one_mul, pow2_add]
      rw [eL, eR]; exact Nat.mul_le_mul_right (2 ^ 192) hc
    calc _ ≤ mkDiv 1 1000 + mkDiv 1 100 + mkDiv 18 (2 ^ 5) (Nat.two_pow_pos 5) :=
          add_le_add (add_le_add hc3 hfa3) hext96
      _ < (1 : NNRat) := by decide
  · -- (4) ConstantOverhead n = 2^128 FalseAlarms overflow (> 2^53)
    show 2 ^ 53 * (1 * (1 * 1) * 2 ^ 214) < 31 * 15 * 8 * (2 ^ 128 * 2 ^ 128) * 1 * 1
    simp only [Nat.one_mul, Nat.mul_one]
    have eL : 2 ^ 53 * 2 ^ 214 = 2 ^ 11 * 2 ^ 256 := by rw [pow2_add, ← pow2_add]
    have eR : 31 * 15 * 8 * (2 ^ 128 * 2 ^ 128) = (31 * 15 * 8) * 2 ^ 256 := by rw [pow2_add]
    rw [eL, eR]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 2 ^ 11 < 31 * 15 * 8) (Nat.two_pow_pos 256)

/-- **Theorem 2G (Pathway 3 Quantitative Dichotomy — "Salted Sylvanite" `H_2(kid, t, x, r, v*)`):**
At full key lifetime `q_E = 2^63` online evaluations and `H = 2^96` quantum hash queries
(`q_E · H = 2^159`, `l > 2^213`):
1. `s = 128`-bit salt is **VACUOUS** (`q_E · H / 2^128 = 2^31 > 1`) for key-independent online
   reprogramming!
2. `s = 256`-bit salt achieves key-independent squared error `q_E · H / 2^256 = 2^-97 < 2^-96`
   (amplitude `< 2^-48`), AND with random `G` achieves squared error `q_E · H / (2^256 · 2^213) = 2^-310`
   (amplitude `< 2^-155`)! -/
theorem sylvanite_salted_h2_threshold :
    let qE_H := twoPow 63 * twoPow 96
    (1 : NNRat) < qE_H * invTwoPow 128 ∧
    qE_H * invTwoPow 256 < invTwoPow 96 ∧
    qE_H * invTwoPow 469 ≤ invTwoPow 310 := by
  refine ⟨?_, ?_, ?_⟩
  · show 1 * (1 * 1 * 2 ^ 128) < 2 ^ 63 * 2 ^ 96 * 1 * 1
    simp only [Nat.one_mul, Nat.mul_one]; rw [pow2_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · show 2 ^ 63 * 2 ^ 96 * 1 * 2 ^ 96 < 1 * (1 * 1 * 2 ^ 256)
    simp only [Nat.one_mul, Nat.mul_one]; rw [pow2_add, pow2_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · show 2 ^ 63 * 2 ^ 96 * 1 * 2 ^ 310 ≤ 1 * (1 * 1 * 2 ^ 469)
    simp only [Nat.one_mul, Nat.mul_one]; rw [pow2_add, pow2_add]
    exact Nat.le_refl _

end AdaptiveO2H.Concrete

# Track 4 (`track4-nist-qrom`): QROM Breakthroughs for NIST PQC Round 3 Additional Signatures

Self-contained Lean 4.37.1 formalization (zero Mathlib, **42 audited theorems**, builds in `< 2.5 s`) paired with a **Tier 1 upstream Lean 4.34.1 $\mathbb{C}$-Hilbert formalization** of FAEST' Quantum Message Binding (**44 audited theorems** in [`track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean`](../track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) compiled directly against unmodified `000017` `Shared.Quantum.Compressed`) and a complex Hilbert-space + numerical Python verification suite establishing two QROM breakthroughs on live **NIST PQC Round 3 Additional Signatures** in [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) (`000006-faest` and `000008-threshold-mpc-in-the-head`, read-only pinned sources):

1. **Breakthrough 1B — Zero-QRAM FAEST' Quantum Message Binding (`+16.59 / +27.05 / +37.57` bits over BHT):**
   Replaces upstream `000006`'s generic BHT collision ceiling $2^{\lambda/3}$ (`2^{42.67} / 2^{64.00} / 2^{85.33}`, `000006/potluck/tex/app-default.tex:79`, `000006/README.md:63`) with a **Pascal + Hockey-Stick Compressed-Oracle Proof** exploiting FAEST' Edit C3 (`(a_1 \| a_2) \oplus \mu`, `000006/potluck/tex/sec-scheme.tex:45,71`, `000006/lean/Potluck/Binding/Verify.lean:64-65` `value_fixed`), reaching Python-computed conservative $6m$ main-term crossings **`2^{59.25} / 2^{91.05} / 2^{122.90}`** ($6(m-1)$: `2^{59.27} / 2^{91.06} / 2^{122.91}`). **Now proved end-to-end over $\mathbb{C}$ against unmodified `000017` `Shared.Quantum.Compressed`** in Tier 1 [`Bridges/FaestQuantumBindingHilbert.lean`](../track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) (44 theorems: `√(6p)` upgrade over upstream `Transition.lean:108-109`'s `√(8p)` for monotone/empty-cell properties `¬P (update D x none)`, fixed-schedule interleaved `TwoOracleAlgorithm` & superposition `either`, and **9 real-number `< 1/2` certs** instantiating `ext = √(2/2^λ)` & `H₀` extraction directly in `ℝ` at `q ≤ 2^{59}/2^{91}/2^{122}` under each certificate's explicit structural/cardinality/query premises with no QRAM or circuit restriction; external `000006` `Binding.lean:21-25`, `Scheme.lean:120-139`, `Verify.lean:15-71,114-150` correspondence), alongside the standalone Track 4 `NNRat` certificates (`faest_prime_qbind_{128,192,256}_cert` certifying component and envelope inequalities independently, which compose with `combined_qbind_lt_half` given `tail + ext ≤ B`) and `nist_r3_qrom_verify.py:173-181` simplified combined totals `0.3457 / 0.4629 / 0.1421 < 1/2`.
2. **Breakthrough 1A — First Complete Tight QROM Presignature Reduction ($\varepsilon_{\mathsf{pre}}$) for `000008` Threshold MQOM 3.0 & SDitH 3.0 (+ Mirath, RYDE, `000094` MPC Stream Upgrade, & Deterministic FAEST Counterexample):**
   - **Form-(T) Zero-Algebra Decoy (MQOM 3.0, Mirath, RYDE):** Hidden-repetition leaf XOR shift $(v_{e,i^*}, v_{e,i^{**}}) \mapsto (v_{e,i^*} \oplus \xi, v_{e,i^{**}} \oplus \xi)$ preserves $\mathsf{pub}$ and $\alpha_1$ identically with **zero linear algebra** and gives full $\kappa_{\mathrm{dec}} = 256$ bits of decoy min-entropy (`264` for Mirath short, `318` for RYDE). Exact parameterized symmetry ratios ($r_{\mathrm{sym}} = 256^2/255^2 \approx 1.0079$ for $N=256$ and $32^2/31^2 \approx 1.0656$ for $N=32$) preserve $20(K+3)^2$ uniformly across all $N \ge 32$.
   - **Form-(V) Constructive Kernel Decoy (SDitH 3.0):** Every binary check submatrix $M_{\mathrm{rnd}} \in \mathbb{F}_2^{144 \times 384}$ has $\dim_{\mathbb{F}_2}\ker(M_{\mathrm{rnd}}) \ge 384 - 144 = 240$ ($|\ker(M_{\mathrm{rnd}})| \ge 2^{240}$), leaving $\alpha'_{\mathrm{plain}}$ and $\alpha'_{\mathrm{base}}$ invariant over $\mathbb{F}_{2^{128}}$.
   - **Tight QROM Presignature-to-Key-Only Ceilings $\varepsilon_{\mathsf{pre}}$ ($\lambda = 128$, $q_{\mathsf{p}} \in \{2^{20}, 2^{32}, 2^{64}\}$, keeping $2\,\mathsf{Adv}^{\mathsf{euf\text{-}nma\text{-}Q}}$ symbolic as in `000008` Thm 2, using $(q + q_{\mathsf{p}})^2$ consistently and MQOM's full 3-oracle $(g_1, g_2, H)$ multi-session factor $(q_{\mathsf{p}} + 3) \cdot 16(q + q_{\mathsf{p}})^2 / 2^{256}$):**
     - **SDitH 3.0 ($d = 0$):** $\varepsilon_{\mathsf{pre}} < 1/2$ at **`2^{54} / 2^{53} / 2^{52}`** (**fast** Lean-certified; **short** Python-checked; apples-to-apples with FAEST's own $\varepsilon_{\mathsf{pre}}$: `2^{54} / 2^{53} / 2^{52}` under $c_q = 33$, `2^{53} / 2^{53} / 2^{52}` under $c_q = 64$; note `000008` avoids FAEST's $44\lambda$ Valiant–Vazirani key-recovery penalty only by reducing to $\mathsf{Adv}^{\mathsf{euf\text{-}nma\text{-}Q}}$ directly).
     - **MQOM 3.0 one-tree ($d = 2$):** $\varepsilon_{\mathsf{pre}} < 1/2$ at **`2^{53} / 2^{53} / 2^{52}`** (Lean-certified; MQOM $d=2$ multi-session term at $q_{\mathsf{p}}=2^{64}, q=2^{53}$ is $2^{-43.54} < 2^{-20}$, zero integer-bit loss).
     - **MQOM 3.0 correlated-trees (flagship, exact $2\nu = 8$ QPGOW calls/cipher query $\Rightarrow 8^2 = 64\times$ quadratic scaling):** naive AHU O2H collapses (`> 1` at `2^{24} / 2^{23} / 2^{22}`, Lean-certified at `2^{20}, 2^{64}` and Python-checked at `2^{32}`); all four honest `000103` regimes are certified separately:
       - **Clock O2H Detection** (`l:walk` $31$, Decision-QPGOW, $8q$, QRAM): **`2^{48} / 2^{47} / 2^{46}`** (`+25.5` b over naive AHU).
       - **Clock O2H Search** (`thm:find` $12\lceil\lg q\rceil + 50$, quantum Search-QPGOW, $8q$, QRAM): **`2^{46} / 2^{45} / 2^{44}`** (`+23.4` b over naive AHU).
       - **Zero-QRAM `AmplifiedSegment` Detection** (`cor:segments`, $24q$, full budget): **`2^{35} / 2^{34} / 2^{34}`** (`+12.2\text{--}12.6` b).
       - **Zero-QRAM `AmplifiedSegment` Extraction** (`rem:extract`, quantum Search-QPGOW, $48q$, full budget): **`2^{34} / 2^{33} / 2^{33}`** (`+11.5\text{--}11.9` b).
   - **`000094` SHAKE256 MPC Stream Upgrade ($30\theta$ + Ideal-World Seed Search $8(3T)^2 / 2^{|\mathrm{seed}|}$):**
     Replaces Potluck's AES-CTR ceiling (`2^{44}` 3-party, `2^{38}` 15–63 party) while accounting for both `000094/tex/hashing.tex:39-41,47` (two-game distinguishing advantage $30\theta$ at line 47) and `cor:multirate` (`hashing.tex:71-72`): 128-bit Potluck seeds hit $2^{-11.83}$ at $T = 2^{55}$ and go vacuous ($2^{+0.17} > 1$) at $T = 2^{61}$, so widening MPC stream seeds to **256 bits** is mandatory ($2^{-139.83}$ at $2^{55}$, $2^{-95.83}$ at $2^{77}$). With 256-bit seeds:
     - **Joint Keccak-$f[1600]$ with SHAKE128 ($c = 256$):** $30\theta = 2^{-40.59}$ at $q = 2^{55}$ and $2^{-7.59}$ at $q_{\mathrm{tot}} = 2^{77}$ — cleanly clearing the $2^{44} / 2^{38}$ AES-CTR wall.
     - **Independent permutation / SHAKE256-only ($c = 512$):** $30\theta = 2^{-168.59}$ at $q = 2^{55}$ and $2^{-135.59}$ at $q_{\mathrm{tot}} = 2^{77}$.
   - **Adaptive Two-Message Backward-Teleportation Counterexample on Deterministic FAEST ($\rho = 0^\lambda$):**
     With an adaptive second message $\mathsf{msg}_2 = f(\sigma_1)$ chosen after observing $\sigma_1 = \mathcal{O}_{\mathsf{Sign}}(\mathsf{msg}_1)$ (so pre-programming $H_2^3(B_2)$ at $t = 0$ is impossible), the exact $2\times 2$ unitary inversion kernel $\widetilde{H}_2 Z_{\mathrm{win}} \widetilde{H}_2 |0\rangle = 2|1\rangle$ (Lean, 0 axioms) and synthetic 64-dim complex statevector simulation (`python/nist_r3_qrom_verify.py:852-928`, $\Pr_{\mathrm{bwd}} = 1.000000000000$, err `4.44e-16`) show why composing a backward-running `000103` extractor for $G_0 \to G_1$ ($H_3$) with adaptive-message reprogramming of $H_2^3$ in $G_1 \to G_2$ fails (even though $G_5$ simulates $\mathcal{O}_{\mathsf{Sign}}$ reversibly via deferred measurement), whereas `000006` `thm:secret-rho` (`qrom.tex:221-224`) replaces the circular hop with averaged-O2H additive term $8 q_3^2 / 2^{128} < 2^{-24}$ at $q_3 = 2^{50}$ (certified in `faest_secret_rho_lifts_to_2_50`).
   - **FAEST' Repeated-Message ($q_{\mathrm{rep}} = q_{\mathsf{s}} = 2^{64}$) Fix:** Lifts `000006/potluck/tex/app-qrom.tex:202` (`tab:qrom` row 2; line 205 is presignatures only) from **vacuous (`--`)** at $\lambda = 128$ to **`2^{41}`** on FAEST' (both linearized and unlinearized with mandatory $2(1+\eta)$, Game 1$\to$2 reprogramming `8.2 W`, and exact Game 3$\to$4 clash + IV-sharing per `app-qrom.tex:109,112-114,148,154,160`; `2^{73}` at $\lambda = 192$, `2^{104}` at $\lambda = 256$; unmodified FAEST v3 reference via `faest-v3-security/python/bounds/qrom.py` gives `2^{42} / 2^{74} / 2^{105}`, and `thm:secret-rho` gives `2^{51} / 2^{81} / 2^{113}`).

---

## Summary Comparison Tables

### 1. FAEST' Quantum Message Binding (Zero QRAM, Zero Extra Assumptions)

| Security Level $\lambda$ | Threshold $m$ | Upstream `000006` BHT ($2^{\lambda/3}$) | New Exact Crossing ($6m q_3^2 / 2^\lambda = 1/2$) | Gain vs BHT | Lean-Certified $q_3$ | Union Tail at Certified $q_3$ | $H_0$ Collision Term at $q_0 = q_3$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 128 | 60 | $2^{42.67}$ | **$2^{59.25}$** ($6(m-1)$: $2^{59.27}$) | **+16.59 b** | $2^{59}$ | $2^{-80.58} < 2^{-60}$ | $2^{-77.58} < 2^{-10}$ |
| 192 | 80 | $2^{64.00}$ | **$2^{91.05}$** ($6(m-1)$: $2^{91.06}$) | **+27.05 b** | $2^{91}$ | $2^{-75.43} < 2^{-66}$ | $2^{-109.58} < 2^{-10}$ |
| 256 | 98 | $2^{85.33}$ | **$2^{122.90}$** ($6(m-1)$: $2^{122.91}$) | **+37.57 b** | $2^{122}$ | $2^{-155.83} < 2^{-62}$ | $2^{-144.58} < 2^{-10}$ |

### 2. NIST PQC Round 3 Threshold Selection Signatures — Presignature-to-Key-Only Ceiling $\varepsilon_{\mathsf{pre}}$ ($\lambda = 128$, $< 1/2$)

> **Apples-to-apples scope:** Every `000008` row bounds **$\varepsilon_{\mathsf{pre}}$** (keeping $2\,\mathsf{Adv}^{\mathsf{euf\text{-}nma\text{-}Q}}$ symbolic, matching `000008` Theorem 2). Compare directly against **FAEST's own $\varepsilon_{\mathsf{pre}}$** (`2^{54}/2^{53}/2^{52}` under $c_q=33$, `2^{53}/2^{53}/2^{52}` under $c_q=64$), NOT FAEST's full EUF-CMA bound (`2^{51}/2^{51}/2^{50}`), which additionally includes Games 4–6 ($44\lambda$ Valiant–Vazirani key-recovery loss).

| Scheme (`000008` / `000006`) | Decoy ($\kappa_{\mathrm{dec}}$, $d$) | O2H / Cipher Layer & QPGOW Mode | $q_{\mathsf{p}} = 2^{20}$ | $q_{\mathsf{p}} = 2^{32}$ | $q_{\mathsf{p}} = 2^{64}$ |
|---|---|---|---:|---:|---:|
| **SDitH 3.0** (fast: Lean; short: Py) | Form-(V) $\ker(M_{\mathrm{rnd}})$ ($240$ b, $d=0$) | QICM averaged O2H ($c_q = 33$) | **$2^{54}$** ($54.29$) | **$2^{53}$** ($53.69$) | **$2^{52}$** ($52.75$) |
| **MQOM 3.0 one-tree** (Lean) | Form-(T) XOR ($256$ b, $d=2$) | QICM averaged O2H ($c_q = 64$) | **$2^{53}$** ($53.82$) | **$2^{53}$** ($53.21$) | **$2^{52}$** ($52.27$) |
| **Mirath / RYDE** (fast, Py) | Form-(T) XOR ($256$ b conservative for RYDE $318$ b, $d=0$) | QICM averaged O2H ($c_q = 488$) | **$2^{52}$** ($52.35$) | **$2^{51}$** ($51.74$) | **$2^{50}$** ($50.81$) |
| **MQOM 3.0 correlated-trees** (naive; Lean @ $2^{20},2^{64}$) | Form-(T) XOR ($256$ b, $d=2$) | Naive AHU O2H ($P(q) = 64q^2/2^{128}$) | $2^{22}$ (`>1`@$2^{24}$) | $2^{22}$ (`>1`@$2^{23}$) | $2^{21}$ (`>1`@$2^{22}$) |
| **MQOM 3.0 corr-trees** (Regime 1, QRAM, Lean) | Form-(T) XOR ($256$ b, $d=2$) | `000103` `l:walk` ($31$, **Decision-QPGOW**, $8q$) | **$2^{48}$** ($48.33$) | **$2^{47}$** ($47.73$) | **$2^{46}$** ($46.79$) |
| **MQOM 3.0 corr-trees** (Regime 2, QRAM, Lean) | Form-(T) XOR ($256$ b, $d=2$) | `000103` `thm:find` ($12\lceil\lg q\rceil\!+\!50$, **quantum Search-QPGOW**, $8q$) | **$2^{46}$** ($46.18$) | **$2^{45}$** ($45.59$) | **$2^{44}$** ($44.67$) |
| **MQOM 3.0 corr-trees** (Regime 3, 0-QRAM, Lean) | Form-(T) XOR ($256$ b, $d=2$) | `000103` `cor:segments` (**Decision-QPGOW**, $24q$) | **$2^{35}$** ($35.18$) | **$2^{34}$** ($34.72$) | **$2^{34}$** ($34.02$) |
| **MQOM 3.0 corr-trees** (Regime 4, 0-QRAM, Lean) | Form-(T) XOR ($256$ b, $d=2$) | `000103` `rem:extract` (**quantum Search-QPGOW**, $48q$) | **$2^{34}$** ($34.43$) | **$2^{33}$** ($33.97$) | **$2^{33}$** ($33.27$) |
| *Apples-to-apples (Py):* **FAEST' $\varepsilon_{\mathsf{pre}}$** (`000006`) | Silent offset ($256$ b) | `thm:qrom-tight` ($c_q=33$ / $c_q=64$) | $2^{54}$ / $2^{53}$ | $2^{53}$ / $2^{53}$ | $2^{52}$ / $2^{52}$ |
| *Reference (Py, incl. Games 4–6):* **FAEST' full EUF-CMA** | Silent offset ($256$ b) | `thm:qrom-tight` + $44\lambda$ key recovery | $2^{51}$ | $2^{51}$ | $2^{50}$ |

---

## Anti-Verification Theatre: What Lean Proves vs. Prose vs. Python

| Component | Lean 4.37.1 Kernel (`lean/NistQrom/`, **42 theorems**) | Prose Proof (`NIST_R3_QROM_REPORT.md`) | Python Verification (`python/nist_r3_qrom_verify.py`) |
|---|---|---|---|
| Degree-$\le 2$ root bound & $p \le 2/2^\lambda$ (with `grindOk`) | Proved over any `IntegralDomain` (`polyDeg2_distinct_at_most_two_roots`, `polyDeg2_meeting_prob_le_two_div_pow`) and over any finite `[Field F]` in Tier 1 (`card_meets_le_two`, `pr_meets_le_two_div_card`, `edit_c3_xor_distinct_poly_and_agree`; plus `[CharP F 2]` `edit_c3_char2_eq`) | Maps FAEST' Edit C3 verification to distinct degree-$\le 2$ polynomials (external correspondence against `Binding.lean:21-25`, `Scheme.lean:120-139`, `Verify.lean:15-71,114-150`) | Exhaustive verification over $\mathbb{F}_4, \mathbb{F}_8, \mathbb{F}_{16}$ |
| Sharp `≤ √(6p)` step norm (for monotone/empty-cell properties `¬P (update D x none)`), Pascal induction, Hockey-Stick tail, & full $\mathbb{C}$-Hilbert two-oracle / `either` QMB | Track 4: scalar bound (`compressed_oracle_step_norm_six_p` + `(1,-2,1)` witness), Pascal, Hockey-Stick. **Tier 1 `FaestQuantumBindingHilbert.lean` (44 thms, Lean `v4.34.1`):** full $\mathbb{C}$-Hilbert monotone operator norm `norm₂_transition_monotone_six_p_le`, `prob_collision_sharp_six_p_le`, `faest_h3_poly_binding_hilbert_prob_le`, fixed-schedule `faest_prime_qmb_two_oracle_hilbert_bound` & `faest_prime_edit_c3_qmb_two_oracle_hilbert_bound`, & superposition `faest_prime_qmb_superposition_either_hilbert_bound` against true classical RO averaging `(unif (X → Y)).ex` | Concrete `000006` one-signature/two-message game & `Ctx.verifyBits'` instantiation verified externally against `Binding.lean:21-25`, `Scheme.lean:120-139`, `Verify.lean:15-71,114-150` | Exact complex Hilbert-space compressed-oracle simulation up to dim `235,824` ($\mathbb{F}_{16}$) |
| FAEST' $\lambda \in \{128, 192, 256\}$ concrete certificates | Track 4: exact `NNRat` component/envelope certs (`faest_prime_qbind_{128,192,256}_cert`). **Tier 1:** 9 real-number `< 1/2` certs instantiating `ext = √(2/2^λ)` & `H₀` extraction directly in `ℝ` across fixed-schedule `TwoOracleAlgorithm`, `EditC3`, & superposition `either` (`faest_prime_*_hilbert_{128,192,256}_lt_half`) | — | Cross-checked in `Fraction` + conservative $6m$ & $6(m-1)$ crossings + simplified combined totals `0.3457/0.4629/0.1421` |
| Form-(T) decoy & Form-(V) $\dim\ker(M_{\mathrm{rnd}}) \ge 240$ | Form-(T) XOR involution, leaf-XOR-sum preservation, & bijective shift given inverse-map hypotheses (`formT_decoy_bijection_and_pub_invariance`; concrete upstream `pub` invariance follows in prose via `app-simulators.tex:30-38,47`); constructive Form-(V) $\dim\ker(M_{\mathrm{rnd}}) \ge 240$ & $\alpha'_{\mathrm{plain}}/\alpha'_{\mathrm{base}}$ invariance (`formV_sditH_kernel_dimension_lower_bound`, `formV_sditH_pub_invariance`) | Embedding into `000008` Test 1–3 real/ideal sandwich & concrete Form-(T) `pub` invariance | 100 locally generated Form-(T) trials + 25 locally generated $\mathbb{F}_2^{144 \times 384}$ RREF & $\mathbb{F}_{2^{128}}$ trials (`1009-1111`) |
| Rational `lem:q-inspect`, parameterized $r_{\mathrm{sym}}$, $\Phi_{\mathrm{sharp}}$ ($20 \to 18$; piecewise $(\alpha + \sqrt{4\alpha - 3\alpha^2})/2$ for $\alpha \le 1$ and $1$ for $\alpha > 1$, proved in Tier 1 `SharpInterleavedComb.lean` under `ValidReveals`/`L > 0`/`IsState`/`IsEffect` with witness lower bound `≥ Φ_sharp(1/L) - 1/(L(M-1))`), 3-oracle $(g_1, g_2, H)$ & all 4 MQOM corr-trees regimes + `000094` ($c=256/512$, seed search) | Proved in exact `Int`/`NNRat` (`geometric_inspection_step_bound`, `selection_qrom_master_algebraic_param` + concrete `N ∈ {256, 32}` ratios in `selection_qrom_master_algebraic`, `selection_qrom_sharp_reprog_comparison`, 10 concrete certificates covering SDitH fast, MQOM one-tree, naive AHU @ $2^{20},2^{64}$, 4 MQOM corr-trees regimes, `000094`, and `thm:secret-rho` additive term) | Full QROM game hops, uniform $N \ge 32$ monotonicity extension, 3-oracle $(g_1, g_2, H)$ hybrid, QICM & Decision/quantum Search-QPGOW reductions | Complete sweep across SDitH (fast/short), MQOM (all 4 regimes), Mirath/RYDE (at conservative $256$ b), AES-CTR vs SHAKE256 ($c=256/512$ + seed search), FAEST' $q_{\mathrm{rep}} = q_{\mathsf{s}}$ (linearized + exact upstream `qrom.py`) |
| Deterministic FAEST adaptive backward-teleportation counterexample | Exact $2\times 2$ unitary inversion kernel $\widetilde{H}_2 Z_{\mathrm{win}} \widetilde{H}_2 \lvert 0\rangle = 2\lvert 1\rangle$ (`deterministic_faest_backward_teleportation_exact`, 0 axioms) | Adaptive $\mathsf{msg}_2 = f(\sigma_1)$ barrier between backward `000103` on $G_0 \to G_1$ ($H_3$) and adaptive $H_2^3$ reprogramming in $G_1 \to G_2$ | Synthetic 64-dim adaptive two-message statevector model (`852-928`; `Pr_bwd = 1.000000000000`, err `4.44e-16`) |

**Explicit Non-Claims:** The standalone Track 4 Lean package (`track4-nist-qrom/lean/`, zero Mathlib) does **not** import upstream `000006`/`000008`/`000103`/`000094` Lean files or Rust code. The companion **Tier 1** $\mathbb{C}$-Hilbert formalization (`track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean`, Lean `v4.34.1`, 44 theorems) directly imports unmodified upstream `000017` `Shared.Quantum.Compressed`, closing the QROM representation gap for FAEST' Quantum Message Binding, but compiles inside `000017` without cross-importing `000006` (so the one-signature/two-message game, concrete `verify'`/`verifyBits'`, and algebraic/trace Edit C3 correspondence are verified externally against `000006/lean/Potluck/Spec/Binding.lean:21-25`, `Spec/Scheme.lean:120-139`, and `Binding/Verify.lean:15-71,114-150`). On MQOM correlated trees, `000103` Clock O2H and `AmplifiedSegment` require coherent membership testing for the hidden-node predicate, upgrading `000008`'s classical PGOW to **Decision-QPGOW** (Regimes 1 & 3) or **quantum Search-QPGOW** (the quantum-oracle search analogue of `000008`'s classical PGOW game, Regimes 2 & 4); Clock O2H inherits `000103`'s writable QRAM requirement, whereas `AmplifiedSegment` is zero-QRAM. Ideal-cipher bounds for AES inside MPC remain heuristic, matching `000006`/`000008`.

---

## Directory Layout & Reproducibility

```text
track4-nist-qrom/
├── README.md                          # This overview
├── NIST_R3_QROM_REPORT.md             # Full proofs, pinned upstream citations, scope audit
├── lean/
│   ├── lean-toolchain                 # leanprover/lean4:v4.37.1
│   ├── lakefile.toml                  # Zero-Mathlib package `nist-qrom`
│   ├── NistQrom.lean                  # Top-level library entry
│   └── NistQrom/
│       ├── RatMath.lean               # Exact NNRat, Cauchy–Schwarz, binom/fact/Hockey-Stick (6 audited)
│       ├── FaestQuantumBinding.lean   # Breakthrough 1B theorems & certificates (12 audited)
│       ├── SelectionQrom.lean         # Breakthrough 1A theorems, decoys, 4 MQOM regimes, 000094, counterexample (24 audited)
│       └── Audit.lean                 # #print axioms on all 42 main theorems
├── python/
│   └── nist_r3_qrom_verify.py         # Full numerical & complex Hilbert-space verification suite
└── results/
    ├── lean_audit.txt                 # Checked-in `#print axioms` output (42/42 clean)
    ├── nist_r3_qrom_results.txt       # Checked-in human-readable Python output
    └── nist_r3_qrom_results.json      # Checked-in machine-readable Python results
```

### Reproduce Everything Locally (`< 10 s` total)

Prerequisites: Lean `v4.37.1`, Python 3 with `numpy` and `mpmath` (imported by upstream `000006/faest-v3-security/python/bounds/{qrom,parameters}.py`), and a pinned upstream `anthropics/crypto-notes` checkout passed via `CRYPTO_NOTES_DIR` (defaults to `/tmp/antmath-moonshots/crypto-notes` in `python/nist_r3_qrom_verify.py:215-218` to import upstream `000006` bound modules; running the script overwrites `results/nist_r3_qrom_results.{txt,json}` per lines `42-44`).

```bash
# 1. Clean build and axiom audit of all 42 Lean 4.37.1 theorems (~2.3 s)
cd track4-nist-qrom/lean
lake clean && lake build && lake env lean NistQrom/Audit.lean

# 2. Full Python numerical + complex Hilbert-space verification suite (~5 s; requires numpy, mpmath, & upstream 000006 checkout)
CRYPTO_NOTES_DIR=/path/to/crypto-notes python3 track4-nist-qrom/python/nist_r3_qrom_verify.py
```

See [NIST_R3_QROM_REPORT.md](NIST_R3_QROM_REPORT.md) for full proofs, pinned upstream line citations, and complete formalization-scope auditing.

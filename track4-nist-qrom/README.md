# Track 4 — NIST PQC Round 3 QROM Breakthroughs (`FAEST'` & `000008` MQOM 3.0 / SDitH 3.0)

[**Full Technical Report**](NIST_R3_QROM_REPORT.md) · [**Summary Tables**](#summary-comparison-tables) · [**Formalization Scope**](#anti-verification-theatre-lean-vs-prose-vs-python) · [**Reproduce Locally**](#directory-layout--reproducibility) · [**Soundness**](../SOUNDNESS.md)

> [!NOTE]
> Self-contained Lean `v4.37.1` formalization (zero Mathlib, **42 audited theorems**, builds in `< 2.5 s`) paired with a **Tier 1 upstream Lean `v4.34.1` `ℂ`-Hilbert formalization** of FAEST' Quantum Message Binding (**44 audited theorems** in [`Bridges/FaestQuantumBindingHilbert.lean`](../track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) compiled directly against unmodified `000017` `Shared.Quantum.Compressed`) and a complex Hilbert-space + numerical verification suite ([`nist_r3_qrom_verify.py`](python/nist_r3_qrom_verify.py)) targeting [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) (`000006-faest` & `000008-threshold-mpc-in-the-head`).

---

## Breakthroughs

### Breakthrough 1B — Zero-QRAM FAEST' Quantum Message Binding (`+16.59 / +27.05 / +37.57 bits` over BHT)

Replaces upstream `000006`'s generic BHT collision ceiling `2^(λ/3)` (`2⁴²·⁶⁷ / 2⁶⁴·⁰⁰ / 2⁸⁵·³³`, `000006/potluck/tex/app-default.tex:79`, `000006/README.md:63`) with a **Pascal + Hockey-Stick Compressed-Oracle Proof** exploiting FAEST' Edit C3 (`(a₁ ‖ a₂) ⊕ μ`, `sec-scheme.tex:45,71`, `Verify.lean:64-65` `value_fixed`):

- **Python conservative `6m` crossings:** **`2⁵⁹·²⁵ / 2⁹¹·⁰⁵ / 2¹²²·⁹⁰`** (`6(m−1)`: `2⁵⁹·²⁷ / 2⁹¹·⁰⁶ / 2¹²²·⁹¹`).
- **End-to-end `ℂ`-Hilbert Tier 1 formalization (`44` theorems, Lean `v4.34.1`):** [`Bridges/FaestQuantumBindingHilbert.lean`](../track2-qrom-bridge/upstream-lean-bridge/Bridges/FaestQuantumBindingHilbert.lean) upgrades upstream `Transition.lean:108-109` from `√(8p)` to sharp `√(6p)` for monotone/empty-cell properties (`¬P (update D x none)`), covers both fixed-schedule interleaved `TwoOracleAlgorithm` and superposition `either` queries against true uniform classical RO averaging, and proves **9 real-number `< 1/2` certificates** instantiating `ext = √(2/2^λ)` & `H₀` extraction directly in `ℝ` at `q ≤ 2⁵⁹ / 2⁹¹ / 2¹²²` under each certificate's explicit structural/cardinality/query premises (no QRAM or circuit restriction; external `000006` `Binding.lean:21-25`, `Scheme.lean:120-139`, `Verify.lean:15-71,114-150` correspondence).
- **Standalone Track 4 `NNRat` certs + Python simulation (`12` theorems):** `faest_prime_qbind_{128,192,256}_cert` certify component and envelope inequalities independently (composing with `combined_qbind_lt_half` given `tail + ext ≤ B`); `nist_r3_qrom_verify.py:173-181` evaluates simplified combined totals `0.3457 / 0.4629 / 0.1421 < 1/2` and simulates the compressed oracle up to `𝔽₁₆` (dim `235,824`).

### Breakthrough 1A — First Complete Tight QROM Presignature Reduction (`ε_pre`) for `000008`

- **Form-(T) Zero-Algebra Decoy (`MQOM 3.0`, `Mirath`, `RYDE`):** Hidden-repetition leaf XOR shift `(v_{e,i*}, v_{e,i**}) ↦ (v_{e,i*} ⊕ ξ, v_{e,i**} ⊕ ξ)` preserves `pub` and `α₁` identically with **zero linear algebra** (`κ_dec = 256 b`, `264 b` Mirath short, `318 b` RYDE). Parameterized symmetry ratios (`r_sym = 256²/255² ≈ 1.0079` for `N = 256`, `32²/31² ≈ 1.0656` for `N = 32`) preserve `20(K+3)²` uniformly across `N ≥ 32`.
- **Form-(V) Constructive Kernel Decoy (`SDitH 3.0`):** Every binary check submatrix `M_rnd ∈ 𝔽₂^(144 × 384)` has `dim ker(M_rnd) ≥ 240` (`|ker(M_rnd)| ≥ 2²⁴⁰`), leaving `α'_plain` and `α'_base` invariant over `𝔽_(2¹²⁸)`.
- **Tight QROM `ε_pre` Ceilings (`λ = 128`, `q_p ∈ {2²⁰, 2³², 2⁶⁴}`, consistent `(q + q_p)²`, MQOM `d = 2` 3-oracle `(g₁, g₂, H)` factor `(q_p + 3)·16(q + q_p)²/2²⁵⁶`):**
  - **SDitH 3.0 (`d = 0`):** **`2⁵⁴ / 2⁵³ / 2⁵²`** (fast Lean; short Python — apples-to-apples with FAEST' `ε_pre`)
  - **MQOM 3.0 one-tree (`d = 2`):** **`2⁵³ / 2⁵³ / 2⁵²`** (Lean; multi-session term `2⁻⁴³·⁵⁴` at `2⁶⁴`, zero integer-bit loss)
  - **MQOM 3.0 correlated-trees (`2ν = 8 ⇒ 64×` quadratic QPGOW scaling):** rescued from naive AHU collapse (`> 1` at `2²⁴ / 2²³ / 2²²`) across all 4 honest `000103` regimes (all Lean-certified): Clock Detection **`2⁴⁸ / 2⁴⁷ / 2⁴⁶`** (`+25.5 b`), Clock Search **`2⁴⁶ / 2⁴⁵ / 2⁴⁴`** (`+23.4 b`), zero-QRAM `AmplifiedSegment` Detection **`2³⁵ / 2³⁴ / 2³⁴`**, and Extraction **`2³⁴ / 2³³ / 2³³`**.
- **Companion `000094` / `000006` Results:**
  - **`000094` SHAKE256 MPC Stream Upgrade:** `30θ` (`hashing.tex:39-41,47`) + mandatory **256-bit seed widening** (`128`-bit seeds go vacuous at `T = 2⁶¹`; `256`-bit seeds give `2⁻¹³⁹·⁸³` at `2⁵⁵` and `2⁻⁹⁵·⁸³` at `2⁷⁷`); clears Potluck's `2⁴⁴ / 2³⁸` AES-CTR wall under both joint Keccak-`f[1600]` (`c = 256`: `2⁻⁴⁰·⁵⁹ / 2⁻⁷·⁵⁹`) and independent permutation (`c = 512`: `2⁻¹⁶⁸·⁵⁹ / 2⁻¹³⁵·⁵⁹`).
  - **Adaptive Two-Message Deterministic-FAEST Counterexample (`ρ = 0^λ`):** With adaptive `msg₂ = f(σ₁)`, Lean proves the exact `2×2` unitary kernel `H̃₂ Z_win H̃₂ |0⟩ = 2|1⟩` (`0` axioms) and `nist_r3_qrom_verify.py:852-928` simulates a synthetic 64-dim model (`Pr_bwd = 1.0`, err `4.44e-16`), showing why backward `000103` on `G₀ → G₁` (`H₃`) fails against adaptive `H₂³` reprogramming in `G₁ → G₂`; `faest_secret_rho_lifts_to_2_50` certifies `thm:secret-rho`'s averaged-O2H additive term `8 q₃² / 2¹²⁸ < 2⁻²⁴` at `q₃ = 2⁵⁰`.
  - **FAEST' Repeated-Message (`q_rep = q_s = 2⁶⁴`) Fix:** Lifts `000006/potluck/tex/app-qrom.tex:202` (`tab:qrom` row 2; line 205 is presignatures only) from vacuous (`--`) to **`2⁴¹`** on FAEST' (`2⁷³` at `192`, `2¹⁰⁴` at `256`; unmodified FAEST v3 ref `2⁴² / 2⁷⁴ / 2¹⁰⁵`; `thm:secret-rho` `2⁵¹ / 2⁸¹ / 2¹¹³`).

---

## Summary Comparison Tables

### 1. FAEST' Quantum Message Binding (Zero QRAM, Zero Extra Assumptions)

| Level `λ` | Threshold `m` | Upstream BHT `2^(λ/3)` | Python `6m` Crossing | Gain vs BHT | Lean-Cert `q₃` | Union Tail @ `q₃` | `H₀` @ `q₀ = q₃` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 60 | `2⁴²·⁶⁷` | **`2⁵⁹·²⁵`** (`6(m−1)`: `2⁵⁹·²⁷`) | **+16.59 b** | `2⁵⁹` | `2⁻⁸⁰·⁵⁸ < 2⁻⁶⁰` | `2⁻⁷⁷·⁵⁸ < 2⁻¹⁰` |
| 192 | 80 | `2⁶⁴·⁰⁰` | **`2⁹¹·⁰⁵`** (`6(m−1)`: `2⁹¹·⁰⁶`) | **+27.05 b** | `2⁹¹` | `2⁻⁷⁵·⁴³ < 2⁻⁶⁶` | `2⁻¹⁰⁹·⁵⁸ < 2⁻¹⁰` |
| 256 | 98 | `2⁸⁵·³³` | **`2¹²²·⁹⁰`** (`6(m−1)`: `2¹²²·⁹¹`) | **+37.57 b** | `2¹²²` | `2⁻¹⁵⁵·⁸³ < 2⁻⁶²` | `2⁻¹⁴⁴·⁵⁸ < 2⁻¹⁰` |

### 2. NIST PQC Round 3 Threshold Selection Signatures — `ε_pre < 1/2` (`λ = 128`)

> [!NOTE]
> **Apples-to-apples scope:** Every `000008` row bounds `ε_pre` (keeping `2 Adv^{euf-nma-Q}` symbolic, matching `000008` Theorem 2). Compare directly against **FAEST's own `ε_pre`** (`2⁵⁴/2⁵³/2⁵²` under `c_q = 33`, `2⁵³/2⁵³/2⁵²` under `c_q = 64`), not FAEST's full EUF-CMA bound (`2⁵¹/2⁵¹/2⁵⁰`), which unfolds the `44λ` Valiant–Vazirani key-recovery penalty in Games 4–6.

| Scheme (`000008` / `000006`) | Decoy (`κ_dec`, `d`) | O2H / Cipher Layer & QPGOW Mode | `q_p = 2²⁰` | `q_p = 2³²` | `q_p = 2⁶⁴` |
| --- | --- | --- | ---: | ---: | ---: |
| **SDitH 3.0** (fast: Lean; short: Py) | Form-(V) `ker(M_rnd)` (`240 b`, `d = 0`) | QICM averaged O2H (`c_q = 33`) | **`2⁵⁴`** (`54.29`) | **`2⁵³`** (`53.69`) | **`2⁵²`** (`52.75`) |
| **MQOM 3.0 one-tree** (Lean) | Form-(T) XOR (`256 b`, `d = 2`) | QICM averaged O2H (`c_q = 64`) | **`2⁵³`** (`53.82`) | **`2⁵³`** (`53.21`) | **`2⁵²`** (`52.27`) |
| **Mirath / RYDE** (fast, Py) | Form-(T) XOR (`256 b` conserv. for RYDE `318 b`, `d = 0`) | QICM averaged O2H (`c_q = 488`) | **`2⁵²`** (`52.35`) | **`2⁵¹`** (`51.74`) | **`2⁵⁰`** (`50.81`) |
| MQOM 3.0 corr-trees (naive; Lean @ `2²⁰, 2⁶⁴`) | Form-(T) XOR (`256 b`, `d = 2`) | Naive AHU O2H (`64 q² / 2¹²⁸`) | `2²²` (`>1` @ `2²⁴`) | `2²²` (`>1` @ `2²³`) | `2²¹` (`>1` @ `2²²`) |
| **MQOM 3.0 corr-trees** (R1, QRAM, Lean) | Form-(T) XOR (`256 b`, `d = 2`) | `000103` `l:walk` (`31`, **Decision-QPGOW**, `8q`) | **`2⁴⁸`** (`48.33`) | **`2⁴⁷`** (`47.73`) | **`2⁴⁶`** (`46.79`) |
| **MQOM 3.0 corr-trees** (R2, QRAM, Lean) | Form-(T) XOR (`256 b`, `d = 2`) | `000103` `thm:find` (`12⌈lg q⌉+50`, **Search-QPGOW**, `8q`) | **`2⁴⁶`** (`46.18`) | **`2⁴⁵`** (`45.59`) | **`2⁴⁴`** (`44.67`) |
| **MQOM 3.0 corr-trees** (R3, 0-QRAM, Lean) | Form-(T) XOR (`256 b`, `d = 2`) | `000103` `cor:segments` (**Decision-QPGOW**, `24q`) | **`2³⁵`** (`35.18`) | **`2³⁴`** (`34.72`) | **`2³⁴`** (`34.02`) |
| **MQOM 3.0 corr-trees** (R4, 0-QRAM, Lean) | Form-(T) XOR (`256 b`, `d = 2`) | `000103` `rem:extract` (**Search-QPGOW**, `48q`) | **`2³⁴`** (`34.43`) | **`2³³`** (`33.97`) | **`2³³`** (`33.27`) |
| *Apples-to-apples (Py):* **FAEST' `ε_pre`** | Silent offset (`256 b`) | `thm:qrom-tight` (`c_q = 33` / `64`) | `2⁵⁴` / `2⁵³` | `2⁵³` / `2⁵³` | `2⁵²` / `2⁵²` |
| *Reference (Py, incl. G4–G6):* **FAEST' EUF-CMA** | Silent offset (`256 b`) | `thm:qrom-tight` + `44λ` key recovery | `2⁵¹` | `2⁵¹` | `2⁵⁰` |

---

## Anti-Verification Theatre: Lean vs. Prose vs. Python

| Component | Lean Kernel | Prose (`NIST_R3_QROM_REPORT.md`) | Python (`nist_r3_qrom_verify.py`) |
| --- | --- | --- | --- |
| **Degree-`≤ 2` root bound & Edit C3** | Track 4 `IntegralDomain` + Tier 1 any finite `[Field F]` (`card_meets_le_two`, `pr_meets_le_two_div_card`, `edit_c3_xor_distinct_poly_and_agree`; `[CharP F 2]` `edit_c3_char2_eq`) | External `000006` correspondence (`Binding.lean:21-25`, `Scheme.lean:120-139`, `Verify.lean:15-71,114-150`) | Exhaustive check over `𝔽₄, 𝔽₈, 𝔽₁₆` |
| **Monotone `√(6p)`, Pascal, Hockey-Stick & two-oracle / `either` QMB** | **Tier 1 (44 thms, `v4.34.1`):** `norm₂_transition_monotone_six_p_le` (`¬P (update D x none)`), `prob_collision_sharp_six_p_le`, `faest_h3_poly_binding_hilbert_prob_le`, fixed-schedule `TwoOracleAlgorithm` & superposition `either` vs. classical RO averaging; Track 4 scalar/Pascal/Hockey-Stick | Concrete `000006` game & `Ctx.verifyBits'` instantiation verified externally | Exact complex Hilbert-space compressed-oracle sim up to `𝔽₁₆` (dim `235,824`) |
| **FAEST' `λ ∈ {128,192,256}` certs** | **Tier 1:** 9 `ℝ` `< 1/2` certs instantiating `ext = √(2/2^λ)` & `H₀` extraction; **Track 4:** 3 `NNRat` component/envelope certs | — | `Fraction` check + `6m`/`6(m−1)` crossings + simplified totals `0.3457 / 0.4629 / 0.1421` |
| **Form-(T) & Form-(V) decoys** | Form-(T) XOR involution, leaf-XOR-sum preservation & bijective shift given inverse-map hypotheses (`formT_decoy_bijection_and_pub_invariance`); Form-(V) `dim ker(M_rnd) ≥ 240` & `α'_plain/α'_base` invariance | `000008` Test 1–3 sandwich & concrete Form-(T) `pub` invariance (`app-simulators.tex:30-38,47`) | 100 Form-(T) + 25 `𝔽₂^(144×384)` RREF / `𝔽_(2¹²⁸)` random trials (`1009-1111`) |
| **`lem:q-inspect`, `r_sym`, `Φ_sharp` (`20 → 18`), 4 MQOM regimes & `000094`** | `Int`/`NNRat` proofs (`geometric_inspection_step_bound`, `selection_qrom_master_algebraic_param` + concrete `N ∈ {256, 32}` in `selection_qrom_master_algebraic`, `selection_qrom_sharp_reprog_comparison`, 10 concrete certs; `Φ_sharp` piecewise `(α + √(4α−3α²))/2` for `α ≤ 1` & `1` for `α > 1` proved in Tier 1 `SharpInterleavedComb.lean` under `ValidReveals`/`L>0`/`IsState`/`IsEffect` with witness `≥ Φ_sharp(1/L) − 1/(L(M−1))`) | Full QROM game hops, uniform `N ≥ 32` monotonicity extension, 3-oracle `(g₁, g₂, H)` hybrid, QICM & Decision/quantum Search-QPGOW reductions | Complete sweep across SDitH, MQOM (4 regimes), Mirath/RYDE (`256 b`), SHAKE256 (`c = 256/512` + seeds), FAEST' `q_rep = q_s` |
| **Deterministic FAEST backward teleportation** | Exact `2×2` unitary kernel `H̃₂ Z_win H̃₂ |0⟩ = 2|1⟩` (`deterministic_faest_backward_teleportation_exact`, 0 axioms) | Adaptive `msg₂ = f(σ₁)` barrier between backward `000103` (`G₀ → G₁`, `H₃`) and adaptive `H₂³` reprogramming (`G₁ → G₂`) | Synthetic 64-dim adaptive two-message model (`852-928`; `Pr_bwd = 1.0`, err `4.44e-16`) |

> [!WARNING]
> **Explicit Non-Claims:** The standalone Track 4 Lean package (`track4-nist-qrom/lean/`, zero Mathlib) does **not** import upstream `000006`/`000008`/`000103`/`000094` Lean files or Rust code. The companion **Tier 1** `ℂ`-Hilbert formalization (`Bridges/FaestQuantumBindingHilbert.lean`, Lean `v4.34.1`, 44 theorems) directly imports unmodified upstream `000017` `Shared.Quantum.Compressed`, closing the QROM representation gap for FAEST' Quantum Message Binding, but compiles inside `000017` without cross-importing `000006` (so the one-signature/two-message game, concrete `verify'`/`verifyBits'`, and algebraic/trace Edit C3 correspondence are verified externally against `000006/lean/Potluck/Spec/Binding.lean:21-25`, `Spec/Scheme.lean:120-139`, and `Binding/Verify.lean:15-71,114-150`). On MQOM correlated trees, `000103` Clock O2H and `AmplifiedSegment` require coherent membership testing for the hidden-node predicate, upgrading `000008`'s classical PGOW to **Decision-QPGOW** (Regimes 1 & 3) or **quantum Search-QPGOW** (the quantum-oracle search analogue of `000008`'s classical PGOW game, Regimes 2 & 4); Clock O2H inherits `000103`'s writable QRAM requirement, whereas `AmplifiedSegment` is zero-QRAM. Ideal-cipher bounds for AES inside MPC remain heuristic, matching `000006`/`000008`.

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

### Reproduce Locally (`< 10 s` total)

Prerequisites: Lean `v4.37.1`, Python 3 with `numpy` and `mpmath` (imported by upstream `000006/faest-v3-security/python/bounds/{qrom,parameters}.py`), and a pinned upstream `anthropics/crypto-notes` checkout passed via `CRYPTO_NOTES_DIR` (defaults to `/tmp/antmath-moonshots/crypto-notes` in `python/nist_r3_qrom_verify.py:215-218`; running the script overwrites `results/nist_r3_qrom_results.{txt,json}` per lines `42-44`).

```bash
# 1. Clean build and axiom audit of all 42 Lean 4.37.1 theorems (~2.3 s)
cd track4-nist-qrom/lean
lake clean && lake build && lake env lean NistQrom/Audit.lean

# 2. Full Python numerical + complex Hilbert-space verification suite (~5 s)
CRYPTO_NOTES_DIR=/path/to/crypto-notes python3 track4-nist-qrom/python/nist_r3_qrom_verify.py
```

See [`NIST_R3_QROM_REPORT.md`](NIST_R3_QROM_REPORT.md) for full proofs, pinned upstream line citations, and complete formalization-scope auditing.

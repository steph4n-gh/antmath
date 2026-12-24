# Bridging Disconnected QROM Proofs in `anthropics/crypto-notes`

**Track 2 Technical Report — Exact Quantitative Models, Formal Obstructions, and Kernel-Verified Lean 4 Reduction Proofs**

> **Pinned Upstream Revision:** [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (Dec. 22, 2026; dual-licensed MIT / CC0 1.0; PRs and issues disabled).
>
> **Explicit Lean 4 Formalization Scope:** Our self-contained, zero-Mathlib Lean 4 library (`lean/`, **26 audited main theorems**, zero `sorry`, zero `native_decide`, zero custom axioms) proves the **conditional algebraic/rational reduction inequalities, universal attacker runtime bounds, and concrete counterexample/overflow certificates**. It does **not** import upstream `Shared.Quantum` Hilbert-space circuits; end-to-end circuit wiring inside `000017/lean/bridges/` remains future work (roadmap in Section 1).

---

## Executive Summary

Auditing all 223 notes of `anthropics/crypto-notes` reveals a structural disconnect between its applied post-quantum constructions (**`000024` EitherKEM**, **`000013` Lattice VRF**, **`000005` Sylvanite PQ-VOPRF**) and its sharp QROM theory (**`000103` Walk & `AmplifiedSegment` O2H**, **`000060` quantum decoding search-to-decision**, **`000094` tight quantum sponge indifferentiability**).

Auditing the exact upstream hypotheses (static vs. adaptive reprogramming, 1-bit detection vs. value extraction, walk false alarms and ideal-game Grover amplification, and Rényi divergence search-only compatibility) yields a sharp **static vs. adaptive dichotomy**:

1. **Two Unconditional Zero-QRAM Wins (Static-Oracle Schemes):**
   - **`000024` EitherKEM:** Pairing `000021` `OneCircuitAttackers` with **ZERO-QRAM `000103` `AmplifiedSegment` / `TransformBySegment`** (`OneWayToHiding/Statements.lean:99`, 3 runs, outputting `E.finds μ` directly at 1 membership test to $M$ per query per `000024` Step 4/6, independent of $J$) yields strict linear-in-$\gamma$ AES-128 security ($\mathrm{adv} \le 1.0\gamma$) directly at **`EitherKEM-1` (1,452,411 B = 1.45 MB)** instead of **`EitherKEM-3` (3,138,884 B = 3.14 MB)** — saving **1,686,473 B (53.7%)** and cutting required quantum LWE hardness by **19 bits** (`2^257 / 2^275 -> 2^238 / 2^256`, exact `237.07 / 255.07` over the full continuous boundary including the $D = 194g/H$ ridge; universal Lean bounds `2^241 / 2^259` decoupled, `2^239 / 2^257` joint). Further `000059`-verified LWE shrinking (`n = 2048, η = 2`) trims another **53.2 kB** (`1.40 MB` total, failure $\le 2^{-744.6}$, $W = 2^{233}/2^{251}$, `core-SVP qu = 424`, 1.69× margin).
   - **`000013` Cat-1 Sponge (`000094`):** Replacing `SHAKE128 + full pk` (`2^-5.05` native $k$ / `2^-3.56` conservative $2k-1$ after $2^{64}$ proofs) with **`SHAKE256 + 64 B pk_hash`** (retaining full 311,040 B `pk_prefix` in $A_7$ for Theorem 1 uniqueness) boosts `000094` quantum sponge security to **`2^-133.59`** native $k$ / **`2^-132.09`** conservative $2k-1$ (**+128.5 bits apples-to-apples**) while cutting sponge blocks by **21.7%** at **0 B** proof overhead.
2. **Walk-Mode Obstructions on `000024` EitherKEM:**
   - Serialized `000103` Theorem 15.5 (`thm:fo-walk` as stated: `250 Q^2 / 2^m`) overflows `> 1` at EitherKEM-3 (`2^{+18.19} / 2^{+37.19}`) and EitherKEM-5 (`2^{+67.45} / 2^{+86.45}`); serialized Level-1 $p_{\text{unif}}$ reaches `2^-32.6` (violating `2^-90 * γ` by 57.4 bits); and 1-bit `DetectingCircuit` cannot instantiate `000059` `HybridArgumentFor` for $J \ge 2$.
   - Parallel-layer `BlockSetting` can avoid false-alarm overflow via $W_b = \lceil Q/\Delta \rceil$ sub-layer splitting ($\le 2^{-90.71}$), **but** this splitting is not proved in `000103`'s `TransformByWalk`, still requires QRAM, and 1-bit `DetectingCircuit` still breaks `HybridArgumentFor`. Zero-QRAM `AmplifiedSegment` avoids all obstructions (`fa_seg <= 2^-98.48` at all 3 levels, 0 QRAM, direct `E.finds μ`).
3. **Unified Adaptive-Reprogramming Barrier Across BOTH `000013` Step 7 AND `000005` Sylvanite (`G_1 -> G_2`):**
   - **`000013` Theorem 4 Step 7:** Per `000013` `params.json` and `Secrecy/{Sum,Rows}.lean:23`, Step 7's secret digit string `d*` has exact length $m\beta = \mathbf{136}$ (Cat-1, $4\times 34$), $\mathbf{200}$ (Cat-3, $8\times 25$), and $\mathbf{264}$ (Cat-5, $8\times 33$; Cat-5's $2^{-255}$ root comes from Step 1's static 256-bit seed, which admits `cor:sparse`, whereas Step 7 is adaptive!). Because Step 7 adaptively reprograms `H(2, (pk, x, d*))` upon `Prove(x)` and reveals `d*`, our depth-2 quantum distinguisher achieves exact advantage $\Delta(r,t) = \frac{1}{2}\sqrt{1 - (1 - 2/2^r)^{2t}} \approx \sqrt{t / 2^r}$, refuting static `cor:sparse` by **+116.3 bits** at Cat-5 $t = 1$ ($r = 264$: $2^{-132.00}$ vs $2^{-248.32}$), **+56.0 bits** at Cat-5 $W = 2^{128}$ ($2^{-70.00}$ vs $2^{-126.00}$), and **+25.5 bits** at Cat-1 $W = 2^{77}$ ($2^{-31.50}$ vs $2^{-57.00}$), while `000013`'s $\sqrt{W / 2^r}$ survives!
   - **`000005` Sylvanite (`qprf`) — Four-Fold Structural Obstruction:** Every static `000103` extractor fails on Sylvanite `P192T` ($K=15$, $l = 2^{213.017}$), even if the Legendre PRF is replaced by a QPRF:
     1. *Legendre PRF & `cor:guess` vacuity:* A3 blocks coherent testing (`cor:guess` hits vacuity at **`2^{28.40}`** POPRF — 0.50 b worse than `000005`'s `2^{28.9}` — and `2^{18.90}` Passwords), and `lem:renyi` (TV $\sim 2^{-4}$, search events only) blocks independent M-LWE linearization.
     2. *1-bit `DetectingCircuit` false-alarm overflow:* incompatible with `lem:renyi` and overflows to `2^{+141.84}` at $a = 2^{171}$ (`2^{-8.16}` at $2^{96}$).
     3. *`FindingCircuit` (`thm:find`) ideal-game Grover-hit blowup:* even at $\Delta = 0$, `lingeringMirror u` ($u \ge 2$) turns `FindingCircuit` into Grover search on $\mathcal{S}$ with $(12\lg n + 50)\mathbb{E}[\mathrm{findProb}] \ge 63.24\,n^2/l$ at $n=16$ rising to $69.59\,n^2/l$ at $n=256$ (verbatim `000103` `BlockSetting.walk` simulation), exploding to $\ge 2^{+128.01}$ at $a=2^{165}$, $\ge 2^{+89.01}$ at $a=2^{146}$, $> 1$ ($2^{+0.43}$) before $2^{95.7}$ under $l=2^{202}$, and $\ge 2^{+54.01}$ under `ConstantOverhead` ($n = 2^{128}$).
     4. *Interactive adaptive reprogramming on `G_1 -> G_2` (`patched` / `Shown G s`):* upstream `000005` `PrfDefs.lean:25-51` and `PrfVeilDefs.lean:64-86` show `G_1 -> G_2` (`patched K Z (if veil then Shown G s.1 else fun g => Correct G g.1)`) performs the **exact same** interactive adaptive reprogramming of `H_2` as `000013` Step 7 on `BlindEvaluate(x)`. Even with an **ideal random PRF** ($\mathrm{Adv}_{\text{LWE}} = \mathrm{Adv}_{\text{QPRF}} = 0$), our depth-2 attack ($q_{\mathsf{E}}=1, t=1, d=2$) gets $\Delta = 2^{-106.51}$, refuting static `FindingCircuit` (`2^{-192.14}`) by **+85.6 bits** and static `TransformBySegment` (`2^{-203.41}`) by **+96.9 bits**! Closing Sylvanite's 66.8-bit gap ($2^{28.9} \to 2^{95.7}$ POPRF, $2^{18.6} \to 2^{85.4}$ Passwords) requires **both** a QPRF **and** a new adaptive-reprogramming linear O2H theorem.

### Key Artifacts in `track2-qrom-bridge/`

- **Paper:** [`paper/bridging_qrom_silos.pdf`](paper/bridging_qrom_silos.pdf) ([LaTeX source](paper/bridging_qrom_silos.tex))
- **Reference Copies:** [`python/checks.py`](python/checks.py), [`python/estimate.py`](python/estimate.py), [`results/eitherkem_original.txt`](results/eitherkem_original.txt)
- **Quantitative Models & Outputs:**
  - [`python/eitherkem_tight.py`](python/eitherkem_tight.py) -> [`results/eitherkem_tight_results.txt`](results/eitherkem_tight_results.txt), [`results/eitherkem_tight_results.json`](results/eitherkem_tight_results.json)
  - [`python/silo1_qrom_rescue.py`](python/silo1_qrom_rescue.py) -> [`results/silo1_qrom_rescue_results.txt`](results/silo1_qrom_rescue_results.txt), [`results/silo1_qrom_rescue_results.json`](results/silo1_qrom_rescue_results.json)
- **Machine-Checked Lean 4 Formal Bridge (`lean/`, 26 audited main theorems):**
  - [`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lean-toolchain`](lean/lean-toolchain), [`lean/QromBridge.lean`](lean/QromBridge.lean)
  - [`lean/QromBridge/RatMath.lean`](lean/QromBridge/RatMath.lean)
  - [`lean/QromBridge/EitherKEMBridge.lean`](lean/QromBridge/EitherKEMBridge.lean) (12 audited theorems)
  - [`lean/QromBridge/VrfSpongeBridge.lean`](lean/QromBridge/VrfSpongeBridge.lean) (7 audited theorems)
  - [`lean/QromBridge/SylvaniteBridge.lean`](lean/QromBridge/SylvaniteBridge.lean) (7 audited theorems)
  - [`lean/QromBridge/Audit.lean`](lean/QromBridge/Audit.lean) -> [`results/lean_audit.txt`](results/lean_audit.txt)

---

## 1. Upstream Architecture & Plug-In Roadmap (`000017/lean/bridges/`)

All three upstream Lean ecosystems (`000005`, `000013`, and `000017`–`000103` at commit `a9d52cd52f43`) compile on `leanprover/lean4:v4.34.1`:
- **`000024` EitherKEM & `000103` O2H** both already import `Shared.Quantum.Definitions.States`. Upstream `000103/lean/OneWayToHiding/Statements.lean:99` (`AmplifiedSegment`) **already formalizes value extraction (`E.finds μ`)** at 1 membership test per query with 1-bit flags and zero QRAM. Wiring `EitherKEM` inside `000017/lean/bridges/EitherKEM000103.lean` requires: (A) embedding `IsOneCircuit` `QuantumProgram` instances into `OneWayToHiding.Attacker` (`memory := 0`), (B) replacing `EitherKEM.LWE.NeedsAStop` with `AmplifiedSegment` (using `000024` Step 4's 1-query membership test to $M$ so `HybridArgumentFor` receives the hit index $c \in \mathrm{Fin}\,J$), and (C) updating `EitherKEM.Statements.QuantumSecurity` to drop `2.1 √γ` and `OneLevelLower`.
- **`000013` Sponge (`000094`)** imports `QuantumSponge.SpongeIsIndifferentiable` into `Witness/Sponge.lean` after updating `H` to `SHAKE256` + cached 64-byte `pk_hash`.
- **`000005` Sylvanite** cannot be rescued by static `000103` even with a QPRF; closing its 66.8-bit gap requires BOTH replacing the Legendre PRF with a QPRF AND proving a new adaptive-reprogramming linear O2H theorem for interactive `Shown`/`patched` `H_2`.

---

## 2. `000024` EitherKEM: Zero-QRAM `AmplifiedSegment` & Walk Analysis

Executed and asserted in [`python/eitherkem_tight.py`](python/eitherkem_tight.py) (including the exact continuous boundary ridge $D = 194\,g/H$):

### 2.1 Zero-QRAM `AmplifiedSegment` / `TransformBySegment` vs. Walk Modes

| Parameter Set | $J$ | Orig `000024` ($2.1\sqrt{\gamma}$) | **Zero-QRAM Segment** ($\le 1.0\gamma$) | LWE Savings | Core-SVP `qu` / $W_{\max}$ | Walk Serial FA ($250Q^2/2^m$) | Walk Split FA ($W_b{=}\lceil Q/\Delta\rceil$) | Segment FA ($13\Delta Q/2^m$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **EitherKEM-1** (1.45 MB, $m=256$) | 1 | $2^{257}$ | **$2^{238}$** ($237.07$) | **−19 b** | $2^{706}$ / $2^{326}$ | $2^{-46.62}$ | — | $2^{-118.29}$ |
| **EitherKEM-1** (1.45 MB, $m=256$) | $2^{20}$ | $2^{275}$ | **$2^{256}$** ($255.07$) | **−19 b** | $2^{706}$ / $2^{326}$ | $2^{-27.62}$ ($p_{\text{unif}}{=}2^{-32.6}$) | $2^{-92.94}$* | **$2^{-99.29}$** |
| **EitherKEM-3** (3.14 MB, $m=320$) | 1 | $2^{351}$ | **$2^{321}$** ($320.28$) | **−30 b** | $2^{944}$ / $2^{459}$ | **$2^{+18.19}$ (OVF)** | — | $2^{-117.48}$ |
| **EitherKEM-3** (3.14 MB, $m=320$) | $2^{20}$ | $2^{368}$ | **$2^{338}$** ($337.94$) | **−30 b** | $2^{944}$ / $2^{459}$ | **$2^{+37.19}$ (OVF)** | $2^{-90.71}$* | **$2^{-98.48}$** |
| **EitherKEM-5** (5.95 MB, $m=400$) | 1 | $2^{450}$ | **$2^{409}$** ($408.94$) | **−41 b** | $2^{1209}$ / $2^{558}$ | **$2^{+67.45}$ (OVF)** | — | $2^{-132.21}$ |
| **EitherKEM-5** (5.95 MB, $m=400$) | $2^{20}$ | $2^{467}$ | **$2^{427}$** ($426.23$) | **−40 b** | $2^{1209}$ / $2^{558}$ | **$2^{+86.45}$ (OVF)** | $2^{-104.57}$* | **$2^{-113.21}$** |

*\*Sub-layer splitting ($W_b = \lceil Q/\Delta \rceil$) avoids Walk false-alarm overflow, but is not proved in `000103`'s `TransformByWalk`, still requires QRAM, and 1-bit `DetectingCircuit` still breaks `000059` `HybridArgumentFor` for $J \ge 2$.*

All six Lean 4 preconditions of `eitherkem1_segment_end_to_end_discharged_J20` are satisfied across the full continuous Level-1 boundary (including the $D = 194\,g/H$ ridge, classical-heavy `g -> 0`, and small-`g` `Delta >= 2^14`):
- $\max(Z / \gamma) = 2^{+137.52} \le 2^{138}$
- $\max(p_{\text{unif,seg}} / \gamma) = 2^{-101.39} \le 2^{-90}$ (including classical query term $4 \rho_\ell (J+1) N \cdot 2^{-256}$)
- $\max(\text{fa}_{\text{seg}} / \gamma) = 2^{-99.29} \le 2^{-25}$
- $\max(\text{tail} / \gamma) = 2^{-64.78} \le 2^{-60}$
- $\max(\Delta) = 2^{+66.10} \le 2^{66.2}$
- $\max(T_{\text{ext}} / T_{\text{run}}) = 3.000931 \le 3.02$ (charging `000024` Step 6's $2^{12}$ classical steps/gate on segment-boundary control gates, with the 1-query membership test to $M$ already accounted for in $T_{\text{run}}$ per `000024` Step 4/6).

### 2.2 `000059`-Verified LWE Shrinking for EitherKEM-1 (Zero-QRAM Segment)

Every candidate passes all upstream `000059/code/constants.py` and `000024/code/checks.py` constraints (`success > 0.5007`, `bad <= 0.01`, overflow `< 2^-700`, `products < 2^36.7`):

| $n$ | $\eta$ | $n_0$ | $r_0$ | $\lg\Lambda$ | Fail $\delta_2$ | LWE Size (B) | Total KEM (B) | % of SK | Segment $W$ ($J{=}1/2^{20}$) | $W_{\max}$ | Core-SVP `qu` | Margin (`SVP/Seg20`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
| 3072 | 3 | 2838 | 3110 | 26.44 | $2^{-210.1}$ | 160,472 | 1,452,411 | 12.4% | $2^{240} / 2^{258}$ | $2^{300}$ | 690 | 2.67× |
| 2560 | 3 | 2346 | 2598 | 25.96 | $2^{-255.0}$ | 133,848 | 1,425,787 | 10.4% | $2^{239} / 2^{257}$ | $2^{301}$ | 558 | 2.17× |
| 2048 | 3 | 1854 | 2086 | 25.41 | $2^{-321.9}$ | 107,224 | 1,399,163 | 8.3% | $2^{238} / 2^{256}$ | $2^{301}$ | 429 | 1.68× |
| **2048** | **2** | **1914** | **2086** | **19.46** | **$2^{-744.6}$** | **107,224** | **1,399,163** | **8.3%** | **$2^{233} / 2^{251}$** | **$2^{303}$** | **424** | **1.69×** |
| 1792 | 2 | 1662 | 1830 | 19.27 | $2^{-828.6}$ | 93,912 | 1,385,851 | 7.3% | $2^{232} / 2^{250}$ | $2^{303}$ | 361 | 1.44× |
| 1536 | 2 | 1414 | 1574 | 19.00 | $2^{-912.5}$ | 80,600 | 1,372,539 | 6.2% | $2^{232} / 2^{250}$ | $2^{303}$ | 299 | 1.20× |

---

## 3. `000013` Lattice VRF & `000005` Sylvanite Results

Executed and asserted in [`python/silo1_qrom_rescue.py`](python/silo1_qrom_rescue.py):

### 3.1 `000013` Theorem 4 Step 7 Adaptive-Reprogramming Barrier

Exact $2^r$-dimensional complex statevector simulations ($r = 4, 6, 8, 10$, max error $< 5.6 \times 10^{-17}$) verify $\Delta(r, t) = \frac{1}{2}\sqrt{1 - (1 - 2/2^r)^{2t}}$ for the depth-2 adaptive distinguisher against Step 7 (`Prove(x)` reprograms $H(2,(\pk,x,d^*))$ and reveals $d^*$ of exact length $m\beta = 136 / 200 / 264$ bits):

| Scenario ($d=2, N_r=1, h=10$) | Actual Attack $\Delta$ | Static `000103` `cor:sparse` | Static `000103` Walk | `000013` Orig $\sqrt{W/2^r}$ | Refutes `cor:sparse` By |
|---|---:|---:|---:|---:|---:|
| Cat-5 Step 7 ($r=8\times 33=264$), $t=1$ ($q=2$) | **$2^{-132.00}$** | $2^{-248.32}$ | $2^{-244.36}$ | $2^{-124.66}$ (survives) | **+116.3 bits** |
| Cat-5 Step 7 ($r=264$), $W=2^{128}$ ($t=2^{124}$) | **$2^{-70.00}$** | $2^{-126.00}$ | $2^{-122.05}$ | $2^{-63.50}$ (survives) | **+56.0 bits** |
| Cat-3 Step 7 ($r=200$), $W=2^{96}$ ($t=2^{92}$) | **$2^{-54.00}$** | $2^{-102.00}$ | $2^{-98.05}$ | $2^{-51.50}$ (survives) | **+48.0 bits** |
| Cat-1 Step 7 ($r=136$), $W=2^{64}$ ($t=2^{60}$) | **$2^{-38.00}$** | $2^{-70.00}$ | $2^{-66.05}$ | $2^{-35.50}$ (survives) | **+32.0 bits** |
| Cat-1 Step 7 ($r=136$), $W=2^{77}$ ($t=2^{73}$) | **$2^{-31.50}$** | $2^{-57.00}$ | $2^{-53.05}$ | $2^{-29.00}$ (survives) | **+25.5 bits** |

### 3.2 `000094` Tight Sponge Composition on `000013` Lattice VRF (Unconditional Win)

| Category & Hash Design | `k_proof(t=3)` | `2k - 1` | `000012` ($2k-1$) | `000094` ($k$ native) | `000094` ($2k-1$) | Verdict ($2^{64}$ proofs) |
|---|---:|---:|---:|---:|---:|---|
| Cat-1: Shipped `SHAKE128 + full pk` | 42,019 | 84,030 | $2^{-3.88}$ | $2^{-5.05}$ | $2^{-3.56}$ | Near-void ($> 2^{-4}$) |
| Cat-1: `SHAKE256 + full pk` | 51,903 | 103,798 | $2^{-131.42}$ | $2^{-132.60}$ | $2^{-131.10}$ | Safe, +23.5% blocks |
| **Cat-1: `SHAKE256 + 64 B pk_hash`** | **32,887** | **65,766** | **$2^{-132.41}$** | **$2^{-133.59}$** | **$2^{-132.09}$** | **+128.5 b (apples-to-apples) & −21.7% blocks** |
| Cat-3: `SHAKE256 + 64 B pk_hash` | 68,093 | 136,178 | $2^{-130.83}$ | $2^{-132.01}$ | $2^{-130.51}$ | −36.7% blocks vs shipped |
| Cat-5: `SHAKE256 + 64 B pk_hash` | 109,547 | 219,086 | $2^{-129.80}$ | $2^{-130.98}$ | $2^{-129.48}$ | −31.6% blocks vs shipped |

### 3.3 `000005` Sylvanite `qprf`: Four-Fold Structural Obstruction Summary

Verbatim reproduction of `000005/SOUNDNESS.md` confirms `P192T` statistical ceilings of **`2^{95.7}`** (POPRF) / **`2^{85.4}`** (Passwords) versus **`2^{28.9}`** / **`2^{18.6}`** at $\text{own}=2^{128}$ (a **66.8-bit** gap). All four static `000103` pathways fail:

| Obstruction | Exact Quantitative Evidence (`silo1_qrom_rescue.py`, `P192T`, $K=15$, $l=2^{213.017}$) |
|---|---|
| **1. Legendre PRF + `cor:guess` vacuity + `lem:renyi`** | `cor:guess` crosses at **`2^{28.40}`** POPRF (**−0.50 b worse** than `000005` `2^{28.9}`) and **`2^{18.90}`** Passwords; `lem:renyi` (TV $\sim 2^{-4}$) applies only to search events. |
| **2. 1-Bit `DetectingCircuit` Walk overflow** | `31·K·8·a^2/l` reaches `2^{-8.16}` at $a=2^{96}$ and explodes to **`2^{+141.84}`** at $a=2^{171}$ (plus 1-bit breaks `lem:renyi`). |
| **3. `FindingCircuit` (`thm:find`) Grover-hit blowup** | Verbatim `000103` `BlockSetting.walk` simulation ($\Delta=0$): $(12\lg n+50)\mathbb{E}[\mathrm{findProb}]\cdot L / n^2 = 63.24$ ($n=16$) $\to 68.17$ ($n=64$) $\to \mathbf{69.59}$ ($n=256$). Ideal-game hit explodes to **`2^{+128.01}`** ($a=2^{165}$), **`2^{+89.01}`** ($a=2^{146}$), **`2^{+0.43}`** ($a=2^{95.7}$, $l=2^{202}$), and **`2^{+54.01}`** (`ConstantOverhead` $n=2^{128}$). |
| **4. Interactive adaptive reprogramming on `G_1 -> G_2`** | `patched` / `Shown G s` (`PrfDefs.lean:25-51`, `PrfVeilDefs.lean:64-86`) switches $H_2$ from $H'$ to $Z$ on `BlindEvaluate`. Even with an **ideal QPRF**, depth-2 attack ($q_{\mathsf{E}}=1, t=1, d=2$) achieves $\Delta = \mathbf{2^{-106.51}}$, refuting static `FindingCircuit` (`2^{-192.14}`) by **+85.6 b** and static `TransformBySegment` (`2^{-203.41}`) by **+96.9 b**. |

---

## 4. Machine-Checked Lean 4 Formal Bridge (`lean/`, 26 Audited Theorems)

Full build and `#print axioms` verification is stored verbatim in [`results/lean_audit.txt`](results/lean_audit.txt) (`lake clean && lake build && lake env lean QromBridge/Audit.lean` — 13 jobs, 0 warnings, 0 errors, zero `sorryAx`, zero `Lean.ofReduceBool`/`native_decide`, zero custom axioms).

### Bridge Module 1 — [`lean/QromBridge/EitherKEMBridge.lean`](lean/QromBridge/EitherKEMBridge.lean) (12 Audited Theorems)
- [`eitherkem_lwe_linear_security`](lean/QromBridge/EitherKEMBridge.lean#L134), [`eitherkem_combiner_linear_either_branch`](lean/QromBridge/EitherKEMBridge.lean#L150)
- [`Level1Attacker.Trun_le`](lean/QromBridge/EitherKEMBridge.lean#L288), [`eitherkem1_sizes_exact`](lean/QromBridge/EitherKEMBridge.lean#L320), [`segment_loss_bound_level1`](lean/QromBridge/EitherKEMBridge.lean#L342), [`eitherkem1_segment_coeff_lt`](lean/QromBridge/EitherKEMBridge.lean#L361), [`eitherkem1_discharge_secondary`](lean/QromBridge/EitherKEMBridge.lean#L382)
- [`eitherkem1_segment_end_to_end_discharged_J1`](lean/QromBridge/EitherKEMBridge.lean#L604), [`eitherkem1_segment_end_to_end_discharged_J20`](lean/QromBridge/EitherKEMBridge.lean#L645)
- [`thm_fo_walk_serialized_overflow_vs_segment`](lean/QromBridge/EitherKEMBridge.lean#L691), [`eitherkem1_walk_punif_violates_budget`](lean/QromBridge/EitherKEMBridge.lean#L766), [`onebit_detector_breaks_hybrid_uniformAt`](lean/QromBridge/EitherKEMBridge.lean#L797)

### Bridge Module 2 — [`lean/QromBridge/VrfSpongeBridge.lean`](lean/QromBridge/VrfSpongeBridge.lean) (7 Audited Theorems)
- [`vrf_cat5_orig_collapse`](lean/QromBridge/VrfSpongeBridge.lean#L62), [`bernoulli_pow_upper`](lean/QromBridge/VrfSpongeBridge.lean#L86), [`vrf_adaptive_reprogramming_t1_refutation`](lean/QromBridge/VrfSpongeBridge.lean#L119), [`vrf_adaptive_reprogramming_cat5_and_cat1_barrier`](lean/QromBridge/VrfSpongeBridge.lean#L179)
- [`sponge_proof_costs_exact`](lean/QromBridge/VrfSpongeBridge.lean#L295), [`sponge_cat1_shake128_gt_inv2_4`](lean/QromBridge/VrfSpongeBridge.lean#L304), [`sponge_cat1_shake256_pkhash_lt_inv2_132`](lean/QromBridge/VrfSpongeBridge.lean#L348)

### Bridge Module 3 — [`lean/QromBridge/SylvaniteBridge.lean`](lean/QromBridge/SylvaniteBridge.lean) (7 Audited Theorems)
- [`sylvanite_sqrt_vacuous_above`](lean/QromBridge/SylvaniteBridge.lean#L67), [`sylvanite_p192t_orig_vacuous`](lean/QromBridge/SylvaniteBridge.lean#L94)
- [`sylvanite_corguess_no_test_barrier`](lean/QromBridge/SylvaniteBridge.lean#L132), [`sylvanite_detecting_walk_false_alarm_overflow`](lean/QromBridge/SylvaniteBridge.lean#L178), [`sylvanite_finding_walk_grover_blowup`](lean/QromBridge/SylvaniteBridge.lean#L225), [`sylvanite_adaptive_reprogramming_barrier`](lean/QromBridge/SylvaniteBridge.lean#L285), [`sylvanite_p192t_stat_ceilings`](lean/QromBridge/SylvaniteBridge.lean#L331)

---

## 5. Model Hypotheses & Limitations

1. **Formalization Boundary:** The 26 Lean 4 theorems verify conditional algebraic/rational reduction inequalities and counterexample/overflow certificates without importing upstream `Shared.Quantum` Hilbert-space circuits.
2. **Zero-QRAM Extraction:** Upstream `000103` `AmplifiedSegment` (`Statements.lean:99`) requires **zero QRAM**, uses 1-bit flags, and takes 1 membership test to $M$ per query (already charged in `000024` Step 4/6).
3. **Unitary Circuits:** `000103` assumes unitary reversible circuits (`000021` `IsOneCircuit`, or deferred-measurement purification expanding qubit width).
4. **`000060` Parallel Width:** Avoiding `000021`'s $+17{,}920$-column lengthening via `000060` requires decoding hardness against $O(L / \varepsilon)$-wide circuits; keeping `000021` `OneCircuitAttackers` avoids unbounded width while delivering 1.45 MB EitherKEM-1.
5. **`000094` Simulator Gates:** `QuantumSponge.EfficientComposition` incurs $\tilde{O}(T^2(r+c))$ simulator gates when composing with computational assumptions.

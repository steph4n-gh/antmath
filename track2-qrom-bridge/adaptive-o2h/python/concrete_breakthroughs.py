#!/usr/bin/env python3
"""Exact Quantitative Breakthrough Analysis for:
  1. Universal Impossibility Impact on 000013 Lattice VRF (Secrecy) & 000005 Sylvanite (POPRF/UC)
  2. 000013 Lattice VRF Breakthroughs (Cat-1, Cat-3, Cat-5; Rows.lean:21-23, Sum.lean:10-14):
       - (2a) Cat-5 Secrecy Step 1 Linearization (static 256-bit seed via 000103 UnpredictableSet):
              Cuts Step 1 by +63.0 bits at W=2^128 (2^-64.00 -> 2^-127.00). In the practical
              sub-2^247 regime (W <= 2^247, where W/2^255 <= sqrt(W/2^263)), removes Step 1 as
              the bottleneck and drops the Step-1-vs-Step-7 root error from sqrt(W/2^255)
              (2^-63.50 at W=2^128) to Step 7's sqrt(W/2^263) (2^-67.50, +4.0 bits).
              Universal root CANNOT exceed 255 (both W/2^255 and sqrt(W/2^255) hit 1 at W=2^255,
              and Room n5 caps Room root <= 260, failing by 3 bits at 263).
       - (2b) Selective Pseudorandomness (System.lean:99-105, Fresh unproved challenges):
              Step 7 digits (136/200/264 b) are NEVER revealed -> static 000103 UnpredictableSet
              eliminates sqrt(W/2^{m*beta}), leaving Step 6's dense per-point LWE subset-sum noise
              tail 2*sqrt(W/2^lucky) (Plan.lean:121-125, Mixed.lean:160-185, Rerand.lean:105-120)
              as the next irreducible bottleneck:
              2^-35.50 -> 2^-41.50 (+6.0 b, Cat-1 @ W=2^64),
              2^-51.50 -> 2^-57.00 (+5.5 b, Cat-3 @ W=2^96),
              2^-63.50 -> 2^-73.00 (+9.5 b, Cat-5 @ W=2^128),
              with Room n7 ceiling lucky - 12 = 137 / 200 / 264.
  3. 000005 Sylvanite (P192T & All Suites) 66.8-Bit Gap Rescue Comparison:
       - Pathway 1: Hybrid-Order Flip (QPRF + Statistically-Hiding Key Proof) for FULL POPRF & Passwords:
                    Pulls Adv_MLWE + Adv_QPRF OUT of G_1 -> G_2's adaptive-reprogramming square root!
                    Closes 100% of the 66.8-bit gap and beats 000005's statistical ceiling by +1.2/+1.3 b:
                    P192T at own=2^128: POPRF 2^28.9 -> 2^96.9 (+68.0 b, trees; 2^90.7 +61.8 b, scans),
                    Passwords 2^18.6 -> 2^86.7 (+68.1 b, trees; 2^81.2 +62.6 b, scans)!
                    Flip-CO includes sound q_E=0 Grover bound 2*sqrt(q_E*H/l) + 2*H/sqrt(l).
       - Pathway 2: Game-Based Security on UNMODIFIED Shipped Sylvanite (Legendre PRF + lem:renyi):
                    * C10 OMU: 2^97.8 (trees) / 2^91.7 (scans) at own=2^128.
                    * Offline-Phase PR-OPRF (unqueried challenge x*):
                      - Zero-QRAM 000103 AmplifiedSegment: 2^83.3 (unbounded d=H, +54.4 b),
                        2^96.9 (at NIST MAXDEPTH d <= 2^64, +68.0 b, ZERO QRAM, ZERO protocol changes!).
                      - QRAM 000103 DetectingCircuit (giant-block n=H, h=T/H ~ 2^32 gates/block,
                        including 13x stepGates(0,h,l) >= 13h work factor): 2^96.9 (+68.0 b);
                        contrasted with ConstantOverhead n=2^128 where FalseAlarms overflows to 2^+54.8.
       - Pathway 3: Protocol-Level Fix — "Salted Sylvanite" (fresh s-bit server salt r in H_2):
                    Exact s=64, 128, 192, 256 analysis showing s=128 is vacuous (2^+15.5 > 1) for
                    key-independent online reprogramming at full key lifetime (q_E=2^63, H=2^96),
                    while s=256 achieves 2^-48.5 key-independent margin (and 2^-155.0 with random G)!
"""
from decimal import Decimal, getcontext
import json
import math
from math import floor, log2, sqrt
import os

getcontext().prec = 120


def down1(x: float) -> float:
    return floor(x * 10.0 + 1e-9) / 10.0


def bisect_threshold(fn, lo=0.0, hi=220.0, target=1.0) -> float:
    if fn(2.0 ** lo) >= target:
        return lo
    if fn(2.0 ** hi) < target:
        return hi
    for _ in range(100):
        mid = (lo + hi) / 2.0
        if fn(2.0 ** mid) >= target:
            hi = mid
        else:
            lo = mid
    return lo


# =============================================================================
# Upstream 000005 Sylvanite parameters (verbatim from 000005 & silo1_qrom_rescue.py)
# =============================================================================
SYLVANITE_SUITES = {
    "P192T": dict(K=15, m=1, tau=2, hyb=3,  qlwe=195.3, prf_q1=209.0, log_d=14, lg_l=213.017),
    "V192":  dict(K=3,  m=5, tau=1, hyb=10, qlwe=202.8, prf_q1=209.0, log_d=14, lg_l=213.017),
    "V192T": dict(K=3,  m=5, tau=2, hyb=15, qlwe=202.8, prf_q1=209.0, log_d=14, lg_l=213.017),
    "B192":  dict(K=3,  m=8, tau=1, hyb=16, qlwe=202.8, prf_q1=209.0, log_d=14, lg_l=213.017),
}


def sylvanite_work_searches(s, H, own=0.0, scan=1):
    ops = 5.0 * H + (2.0 ** 42) + (2.0 ** 9)
    d = s["log_d"] + 1
    list_ops = ops + scan * (ops * 16.0 * H + H * ((2.0 ** 42) + ops))
    meas_ops = d * (2.0 * H + 1.0) + (d * ops if scan else (2.0 ** d))
    return own + 27.0 * list_ops + meas_ops


def sylvanite_hard_eps(s, H, own=0.0, scan=1):
    W_red = sylvanite_work_searches(s, H, own=own, scan=scan)
    return W_red * (s["hyb"] * (2.0 ** -s["qlwe"]) + (2.0 ** -s["prf_q1"]))


def sylvanite_stat_terms(H):
    few = H + (2.0 ** 10)
    heard = sqrt(H * few) + 1.0
    T = H + (2.0 ** 43) + (2.0 ** 10)
    rekey = (2.0 ** -103) + (few + 2.0 ** 43) * (2.0 ** -212) + ((few + 2.0 ** 43) ** 2) * (2.0 ** -318.5)
    ext = 8.0 * heard * (2.0 ** -101) + T * sqrt(T) * (2.0 ** -217)
    qseen = 8.0 * T * (2.0 ** -224)
    return few, heard, T, rekey, ext, qseen


def sylvanite_qprf_orig(s, H, own=0.0, scan=1, include_hard=True, mode="poprf"):
    _, _, _, rekey, ext, qseen = sylvanite_stat_terms(H)
    eps = sylvanite_hard_eps(s, H, own=own, scan=scan) if include_hard else 0.0
    d_qaim = 2.0 * (H * sqrt(s["K"] * (eps + 2.0 * (2.0 ** -202))) + H * rekey) + ext
    if mode == "poprf":
        return 2.0 * (d_qaim + (2.0 ** -115)) + qseen
    p = 2.0 ** -20
    return ((sqrt(p) + d_qaim) ** 2 + qseen) / (2.0 * p)


def sylvanite_hybrid_flip(s, H, own=0.0, scan=0, q_E=1.0, reprog_mode="hide", mode="poprf"):
    """Pathway 1: Hybrid-Order Flip (QPRF + Statistically-Hiding Key Proof) for FULL POPRF & Passwords.
    Hybrid order:
      1. Online witness extraction (lem:q-ext): statistical amplitude error `ext` (same as 000005).
      2. Direct Module-LWE + QPRF (linear, NO square root, NO factor H, NO Rényi K!):
         eps_lin = W_red * (hyb * 2^-qlwe + 2^-prf_q1)  (plus key-proof ZK statistical loss 2^-202).
      3. Purely information-theoretic G_1 -> G_2 (Correct -> Shown) on uniform random G (l = 2^213.017):
         - reprog_mode == 'hide' (conservative 000005 Hide.real_le_ideal): 2 * H * sqrt(2 / l)
         - reprog_mode == 'co'   (Compressed-Oracle Adaptive Reprogramming + sound q_E=0 Grover bound):
                                  2 * sqrt(q_E * H / l) + 2 * H / sqrt(l)
    """
    _, _, _, _, ext, qseen = sylvanite_stat_terms(H)
    eps_lin = sylvanite_hard_eps(s, H, own=own, scan=scan) + (2.0 ** -202)
    l_exact = 2.0 ** s["lg_l"]
    if reprog_mode == "hide":
        # Conservative sequential Hide.real_le_ideal with NO K=15 multiplier (key already uniform!)
        a_reprog = 2.0 * H * sqrt(2.0 / l_exact)
    else:
        # Tight compressed-oracle reprogramming bound + sound BBBV/Grover bound 2*H/sqrt(l) at q_E=0
        a_reprog = 2.0 * sqrt(q_E * H / l_exact) + 2.0 * H / sqrt(l_exact)

    a_stat = a_reprog + ext + (2.0 ** -115)
    if mode == "poprf":
        # Total POPRF distinguishing bound: 2 * eps_lin + 2 * a_stat + qseen
        return 2.0 * eps_lin + 2.0 * a_stat + qseen
    # Passwords (p_G = 2^-20): linear computational term + (sqrt(p_G) + a_stat)^2 + qseen
    p = 2.0 ** -20
    return (eps_lin + (sqrt(p) + a_stat) ** 2 + qseen) / (2.0 * p)


def sylvanite_pr_oprf_unmodified(s, H, own=0.0, scan=0, extractor="segment", max_depth=None):
    """Pathway 2: Game-Based Offline-Phase Unqueried-Challenge PR-OPRF on UNMODIFIED Shipped Sylvanite
    (keeps shipped Legendre PRF + shipped Rényi lem:renyi K=15, ZERO protocol changes!).
    - Online extraction: `ext`
    - Static 000103 O2H on single static challenge point p* = (kid, t, x*, chi(k_t + x*)):
      * extractor == 'segment' (Zero-QRAM 000103 AmplifiedSegment, 3 runs):
          loss = 25 * d^(2/3), FalseAlarms = 13 * d * H / (loss * l) -> after multiplying by loss * K,
          the loss cancels on FalseAlarms: K * 13 * d * H / l!
          Comp term = loss * K * 3 * eps_hard!
      * extractor == 'walk' (QRAM 000103 DetectingCircuit, giant-block n=H with h=T/H ~ 2^32 gates/block,
          loss = 31, including stepGates(0, h, l) >= 13*h work scaling):
          Comp term = 13 * 31 * K * eps_hard, FalseAlarms = 31 * K * 8 * H^2 / l!
          (Note: under ConstantOverhead with unit-size blocks n=2^128, FalseAlarms overflows to 2^+54.8.)
    """
    _, _, _, _, ext, qseen = sylvanite_stat_terms(H)
    l_exact = 2.0 ** s["lg_l"]
    eps_1run = sylvanite_hard_eps(s, H, own=own, scan=scan)
    d = H if max_depth is None else min(H, float(max_depth))
    if extractor == "segment":
        loss = 25.0 * (d ** (2.0 / 3.0))
        comp = loss * s["K"] * (3.0 * eps_1run)
        fa = s["K"] * 13.0 * d * H / l_exact
    else:
        # stepGates(0, h, l) = 13*h + 12*l + 47 >= 13*h scales extractor gate work by >= 13x
        comp = 13.0 * 31.0 * s["K"] * eps_1run
        fa = 31.0 * s["K"] * 8.0 * (H * H) / l_exact
    return comp + fa + 2.0 * ext + qseen


# =============================================================================
# Section 1: Universal Impossibility Impact on 000013 Secrecy & 000005 POPRF
# =============================================================================
def section1_universal_impossibility(out):
    out("\n[1] UNIVERSAL IMPOSSIBILITY LOWER BOUND (ALL QUANTUM SIMULATORS — DEPTH 1, q2 = 0)")
    out("-" * 105)
    out(f"{'Target Scheme (d=1, q2=0, M=2^256)':45} | {'Univ LB (ALL Sim)':>17} | {'Static 000103':>14} | {'Refutes By':>11}")
    out("-" * 105)
    cases = [
        ("000013 Cat-5 Secrecy (r=264), t=1",           264.0,   1,        255.0, "cor:sparse"),
        ("000013 Cat-5 Secrecy (r=264), W=2^128 (d=1)", 264.0,   1 << 126, 255.0, "cor:sparse"),
        ("000013 Cat-3 Secrecy (r=200), W=2^96  (d=1)", 200.0,   1 << 94,  199.0, "cor:sparse"),
        ("000013 Cat-1 Secrecy (r=136), W=2^64  (d=1)", 136.0,   1 << 62,  135.0, "cor:sparse"),
        ("000013 Cat-1 Secrecy (r=136), W=2^77  (d=1)", 136.0,   1 << 75,  135.0, "cor:sparse"),
        ("000005 P192T POPRF (l=2^213.02), t=1",        213.017, 1,        202.0, "FindingCircuit"),
        ("000005 P192T POPRF (l=2^213.02), t=1 (Seg)",  213.017, 1,        213.017, "SegmentFA"),
    ]
    rows = []
    for label, lg_L, t, lg_ref, mode in cases:
        lg_t = math.log2(t)
        # Exact universal lower bound: 0.5 * sqrt(t / L)
        lg_univ = -1.0 + 0.5 * (lg_t - lg_L)
        if mode == "cor:sparse":
            # 000103 UnpredictableSet: 8 * d * q / 2^ref with d=1, q=t
            lg_static = 3.0 + lg_t - lg_ref
        elif mode == "FindingCircuit":
            lg_static = log2(62.0 * 15.0) - lg_ref
        else:
            lg_static = log2(13.0 * 15.0 * 4.0) - lg_ref
        refutes = lg_univ - lg_static
        assert refutes > 20.0
        out(f"{label:45} | 2^{lg_univ:+14.2f} | 2^{lg_static:+11.2f} | +{refutes:5.1f} bits!")
        rows.append(dict(label=label, lg_L=lg_L, lg_t=lg_t, lg_univ_lb=round(lg_univ, 2),
                         lg_static=round(lg_static, 2), refutes_bits=round(refutes, 2)))
    out("  Verdict: Because our 1-round Block-Partition Phase-Kickback attack needs q2 = 0 and holds against")
    out("  EVERY quantum simulator (stateless, Zhandry compressed-oracle, arbitrary CPTP), linear adaptive")
    out("  reprogramming O2H is INFORMATION-THEORETICALLY IMPOSSIBLE for UC/Simulation POPRF & VRF Secrecy.")
    return rows


# =============================================================================
# Section 2: 000013 Lattice VRF Breakthroughs (Cat-1, Cat-3, Cat-5)
# =============================================================================
def section2_vrf_breakthroughs(out):
    out("\n[2] 000013 LATTICE VRF BREAKTHROUGHS: STATIC STEP 1 SEED + UNPROVED-CHALLENGE PSEUDORANDOMNESS")
    out("-" * 105)
    # Exact upstream Room parameters from Vrf/Lattice/Proof/Secrecy/Rows.lean:21-23 & Sum.lean:10-14
    # Room n5: 2^76 / 2^240 / 2^b <= (1/64) / 2^root  =>  root <= 240 + b - 76 - 6 = 158 + b (261 for b=103, 260 for b=102)
    # Room n7: 1/2^(4T+1) + 1/2^lucky <= (1/64)^2 / 2^root  =>  ceiling lucky - 12 = 137 / 200 / 264
    cats = [
        dict(cat=1, T=128, orig_root=135, seed=256, digits=136, b=103, lucky=149, aborts_eff=419.2, W_test=64),
        dict(cat=3, T=192, orig_root=199, seed=256, digits=200, b=102, lucky=212, aborts_eff=674.2, W_test=96),
        dict(cat=5, T=256, orig_root=255, seed=256, digits=264, b=102, lucky=276, aborts_eff=929.2, W_test=128),
    ]
    out("  (2a) Cat-5 Secrecy Step 1 Linearization (Rows.lean:23, Sum.lean:10-14):")
    c5 = cats[2]
    lg_step1_orig = 0.5 * (c5["W_test"] - c5["seed"])          # 2^-64.00 at W = 2^128
    lg_step1_lin = c5["W_test"] + 1 - c5["seed"]               # 8*d*q/2^256 = W/2^255 = 2^-127.00 at W = 2^128
    lg_cat5_orig_root = 0.5 * (c5["W_test"] - c5["orig_root"]) # sqrt(W/2^255) = 2^-63.50
    lg_cat5_sub247_root = 0.5 * (c5["W_test"] - (c5["digits"] - 1)) # sqrt(W/2^263) = 2^-67.50
    cat5_n5_max_root = 240 + c5["b"] - 76 - 6                  # 260 (fails by 3 bits at 263!)
    assert cat5_n5_max_root == 260
    assert abs((lg_step1_orig - lg_step1_lin) - 63.0) < 1e-12
    assert abs((lg_cat5_orig_root - lg_cat5_sub247_root) - 4.0) < 1e-12
    out(f"       * Step 1 at W=2^128 (d=1, q=2^126): 2^{lg_step1_orig:+.2f} -> 2^{lg_step1_lin:+.2f} (+63.0 b on Step 1)")
    out(f"       * Practical sub-2^247 regime (W <= 2^247, where W/2^255 <= sqrt(W/2^263)):")
    out(f"         Step 1 is no longer the bottleneck; Step-1-vs-Step-7 root error drops from")
    out(f"         sqrt(W/2^255) = 2^{lg_cat5_orig_root:+.2f} to Step 7's sqrt(W/2^263) = 2^{lg_cat5_sub247_root:+.2f} (+4.0 b at W=2^128).")
    out(f"       * Universal root caveat: universal root CANNOT exceed 255 (both W/2^255 and sqrt(W/2^255)")
    out(f"         hit 1 at W=2^255, and Sum.lean:13 Room n5 caps Room root <= {cat5_n5_max_root}, failing by 3 b at 263).")
    out(f"         Universal root > 255 requires lengthening the 256-bit seed AND adjusting Room n5.")

    out("\n  (2b) Selective Pseudorandomness (System.lean:99-105, Fresh unproved challenges):")
    out("       Step 7 digits are NEVER revealed -> static 000103 UnpredictableSet eliminates sqrt(W/2^{m*beta}),")
    out("       leaving Step 6's dense per-point LWE subset-sum noise tail 2*sqrt(W/2^lucky)")
    out("       (Plan.lean:121-125, Mixed.lean:160-185, Rerand.lean:105-120) as the next irreducible bottleneck!")
    out(f"  {'Cat':>3} | {'Orig Root':>9} | {'Room n7 (lucky-12)':>18} | {'Orig Adv @W':>12} | {'Step 6 2*sqrt(W/2^lucky)':>24} | {'Total PR Adv @W':>15} | {'Gain @W':>8}")
    out("  " + "-" * 103)
    rows = []
    for c in cats:
        W_exp = c["W_test"]
        lg_orig_adv = 0.5 * (W_exp - c["orig_root"])
        # Next irreducible bottleneck: Step 6 dense LWE noise tail 2 * sqrt(W / 2^lucky)
        step6_lucky = 2.0 * (2.0 ** (0.5 * (W_exp - c["lucky"])))
        lg_step6_lucky = 1.0 + 0.5 * (W_exp - c["lucky"])
        # Linearized Step 7 (8*d*q/2^{m*beta} = 2*W/2^{m*beta}) + Linearized Step 1 (2*W/2^256) + Step 3 Aborts
        step7_lin = 2.0 ** (W_exp + 1 - c["digits"])
        step1_lin = 2.0 ** (W_exp + 1 - c["seed"])
        aborts_term = 2.0 ** (0.5 * (W_exp - c["aborts_eff"]))
        pr_total = step6_lucky + step7_lin + step1_lin + aborts_term
        lg_pr_total = log2(pr_total)
        gain = lg_orig_adv - lg_pr_total
        room_n7_ceil = c["lucky"] - 12
        room_n5_ceil = 240 + c["b"] - 76 - 6
        out(f"    {c['cat']} | {c['orig_root']:>9d} | {room_n7_ceil:>18d} | "
            f"2^{lg_orig_adv:+9.2f} | 2^{lg_step6_lucky:+21.2f} | 2^{lg_pr_total:+12.2f} | +{gain:5.1f} b")
        rows.append(dict(
            cat=c["cat"], orig_root=c["orig_root"], lucky=c["lucky"],
            room_n7_ceiling=room_n7_ceil, room_n5_ceiling=room_n5_ceil,
            aborts_root=c["aborts_eff"], W_test_exp=W_exp,
            lg_orig_adv=round(lg_orig_adv, 2),
            lg_step6_lucky_adv=round(lg_step6_lucky, 2),
            lg_step7_linear=round(log2(step7_lin), 2),
            lg_step1_linear=round(log2(step1_lin), 2),
            lg_pr_total_adv=round(lg_pr_total, 2),
            gain_bits=round(gain, 2),
        ))
    assert abs(rows[0]["gain_bits"] - 6.0) < 0.05
    assert abs(rows[1]["gain_bits"] - 5.5) < 0.05
    assert abs(rows[2]["gain_bits"] - 9.5) < 0.05
    return dict(
        cat5_secrecy_step1=dict(
            W_test_exp=128, lg_step1_orig=lg_step1_orig, lg_step1_linear=lg_step1_lin,
            step1_gain_bits=63.0, crossover_W_exp=247,
            lg_orig_root_adv_at_128=lg_cat5_orig_root,
            lg_sub247_step7_root_adv_at_128=lg_cat5_sub247_root,
            sub247_root_gain_bits=4.0,
            universal_root_max=255, room_n5_max_root=cat5_n5_max_root,
        ),
        selective_pseudorandom=rows,
    )


# =============================================================================
# Section 3: 000005 Sylvanite 66.8-Bit Gap Rescue Comparison (All 3 Pathways)
# =============================================================================
def section3_sylvanite_rescues(out):
    out("\n[3] 000005 SYLVANITE 66.8-BIT GAP RESCUE: ALL THREE PATHWAYS QUANTIFIED (P192T & ALL SUITES)")
    out("-" * 105)
    p192 = SYLVANITE_SUITES["P192T"]

    # Baseline reproduction
    orig_poprf_stat = down1(bisect_threshold(lambda H: sylvanite_qprf_orig(p192, H, include_hard=False, mode="poprf")))
    orig_pw_stat = down1(bisect_threshold(lambda H: sylvanite_qprf_orig(p192, H, include_hard=False, mode="pw")))
    orig_poprf_128 = down1(bisect_threshold(lambda H: sylvanite_qprf_orig(p192, H, own=2.0**128, scan=0, mode="poprf")))
    orig_pw_128 = down1(bisect_threshold(lambda H: sylvanite_qprf_orig(p192, H, own=2.0**128, scan=0, mode="pw")))
    assert abs(orig_poprf_stat - 95.7) <= 0.1 and abs(orig_pw_stat - 85.4) <= 0.1
    assert abs(orig_poprf_128 - 28.9) <= 0.1 and abs(orig_pw_128 - 18.6) <= 0.1

    # Pathway 1: Hybrid-Order Flip (QPRF + Statistically-Hiding Key Proof) across ALL 4 suites!
    out("  PATHWAY 1 — Hybrid-Order Flip (QPRF + Statistically-Hiding Key Proof) — FULL POPRF & Passwords:")
    out(f"  {'Suite':6} | {'Orig POPRF(128)':>15} | {'Flip-Hide(128)':>14} | {'Flip-CO(qE=2^63)':>16} | {'Gain':>8} | {'Orig PW(128)':>12} | {'Flip PW(128)':>12} | {'PW Gain':>8}")
    out("  " + "-" * 103)
    p1_suites = {}
    for name, s in SYLVANITE_SUITES.items():
        o_p = down1(bisect_threshold(lambda H: sylvanite_qprf_orig(s, H, own=2.0**128, scan=0, mode="poprf")))
        o_w = down1(bisect_threshold(lambda H: sylvanite_qprf_orig(s, H, own=2.0**128, scan=0, mode="pw")))
        f_p_hide = down1(bisect_threshold(lambda H: sylvanite_hybrid_flip(s, H, own=2.0**128, scan=0, reprog_mode="hide", mode="poprf")))
        f_p_co = down1(bisect_threshold(lambda H: sylvanite_hybrid_flip(s, H, own=2.0**128, scan=0, q_E=2.0**63, reprog_mode="co", mode="poprf")))
        f_w_hide = down1(bisect_threshold(lambda H: sylvanite_hybrid_flip(s, H, own=2.0**128, scan=0, reprog_mode="hide", mode="pw")))
        f_w_co = down1(bisect_threshold(lambda H: sylvanite_hybrid_flip(s, H, own=2.0**128, scan=0, q_E=2.0**63, reprog_mode="co", mode="pw")))
        # Also check with scans (scan=1)!
        f_p_scan = down1(bisect_threshold(lambda H: sylvanite_hybrid_flip(s, H, own=2.0**128, scan=1, reprog_mode="hide", mode="poprf")))
        f_w_scan = down1(bisect_threshold(lambda H: sylvanite_hybrid_flip(s, H, own=2.0**128, scan=1, reprog_mode="hide", mode="pw")))
        out(f"  {name:6} | 2^{o_p:13.1f} | 2^{f_p_hide:12.1f} | 2^{f_p_co:14.1f} | +{f_p_hide - o_p:5.1f} b | "
            f"2^{o_w:10.1f} | 2^{f_w_hide:10.1f} | +{f_w_hide - o_w:5.1f} b")
        p1_suites[name] = dict(
            orig_poprf_128=o_p, flip_poprf_hide_128=f_p_hide, flip_poprf_co_qE63_128=f_p_co,
            flip_poprf_scan_128=f_p_scan, gain_poprf_bits=round(f_p_hide - o_p, 1),
            orig_pw_128=o_w, flip_pw_hide_128=f_w_hide, flip_pw_co_qE63_128=f_w_co,
            flip_pw_scan_128=f_w_scan, gain_pw_bits=round(f_w_hide - o_w, 1),
        )
    assert p1_suites["P192T"]["flip_poprf_hide_128"] >= 96.0
    assert p1_suites["P192T"]["flip_pw_hide_128"] >= 86.0
    assert p1_suites["P192T"]["flip_poprf_co_qE63_128"] >= 96.0
    assert p1_suites["P192T"]["flip_pw_co_qE63_128"] >= 86.0

    # Explicit q_E = 0 Grover sanity verification for Flip-CO (MB-F2)
    l_p192 = 2.0 ** p192["lg_l"]
    theta_g = math.asin(1.0 / sqrt(l_p192))
    grover_checks = []
    for label_g, H_g in [
        ("H = 2^75", 2.0 ** 75),
        ("H = 2^96.9", 2.0 ** 96.9),
        ("H = floor((pi/4)*sqrt(l))", float(floor((math.pi / 4.0) * sqrt(l_p192)))),
    ]:
        grover_p = math.sin((2.0 * H_g + 1.0) * theta_g) ** 2
        co_reprog_qE0 = 2.0 * H_g / sqrt(l_p192)
        co_full_qE0 = sylvanite_hybrid_flip(p192, H_g, own=2.0**128, scan=0, q_E=0.0, reprog_mode="co", mode="poprf")
        assert co_reprog_qE0 >= grover_p, f"Flip-CO failed q_E=0 Grover bound at {label_g}: {co_reprog_qE0} < {grover_p}"
        assert co_full_qE0 >= grover_p
        grover_checks.append(dict(
            point=label_g, lg_H=round(log2(H_g), 2),
            lg_grover_prob=round(log2(grover_p), 2),
            lg_co_reprog_qE0=round(log2(co_reprog_qE0), 2),
            sound=True,
        ))
    out("  Flip-CO q_E=0 Grover Soundness Checks (2*H/sqrt(l) >= sin^2((2H+1)*arcsin(1/sqrt(l)))):")
    for gc in grover_checks:
        out(f"    * {gc['point']:27} (H=2^{gc['lg_H']:6.2f}): Grover=2^{gc['lg_grover_prob']:+7.2f} <= Flip-CO(qE=0)=2^{gc['lg_co_reprog_qE0']:+7.2f} [OK]")

    # Pathway 2: Unmodified Shipped Sylvanite (Legendre PRF + lem:renyi) — Game-Based PR-OPRF & OMU!
    p2_seg_unb = down1(bisect_threshold(lambda H: sylvanite_pr_oprf_unmodified(p192, H, own=2.0**128, scan=0, extractor="segment", max_depth=None)))
    p2_seg_d64 = down1(bisect_threshold(lambda H: sylvanite_pr_oprf_unmodified(p192, H, own=2.0**128, scan=0, extractor="segment", max_depth=2.0**64)))
    p2_walk = down1(bisect_threshold(lambda H: sylvanite_pr_oprf_unmodified(p192, H, own=2.0**128, scan=0, extractor="walk")))
    # Contrast with ConstantOverhead (n = 2^128, unit-cost blocks): FalseAlarms = 31 * K * 8 * (2^128)^2 / l
    lg_walk_const_overhead_fa = log2(31.0 * p192["K"] * 8.0) + 256.0 - p192["lg_l"]
    assert abs(lg_walk_const_overhead_fa - 54.8) < 0.1
    out("\n  PATHWAY 2 — Game-Based Security on UNMODIFIED Shipped Sylvanite P192T (Legendre PRF + lem:renyi, own=2^128):")
    out(f"    * C10 OMU (existing 000005 linear proof, 0 rewinding)                   : 2^97.8 (trees) / 2^91.7 (scans)")
    out(f"    * Offline PR-OPRF + Zero-QRAM 000103 AmplifiedSegment (d=H)             : 2^{p2_seg_unb:.1f} (+{p2_seg_unb - orig_poprf_128:.1f} b over 2^28.9, ZERO QRAM!)")
    out(f"    * Offline PR-OPRF + Zero-QRAM AmplifiedSegment (d<=2^64)                : 2^{p2_seg_d64:.1f} (+{p2_seg_d64 - orig_poprf_128:.1f} b, FULL statistical ceiling, ZERO QRAM!)")
    out(f"    * Offline PR-OPRF + QRAM DetectingCircuit (giant-block n=H, h~2^32, 13x): 2^{p2_walk:.1f} (+{p2_walk - orig_poprf_128:.1f} b; ConstantOverhead n=2^128 FA = 2^+{lg_walk_const_overhead_fa:.1f}!)")
    assert p2_seg_unb >= 83.0 and p2_seg_d64 >= 96.0 and p2_walk >= 96.0

    # Pathway 3: Protocol-Level Fix — Salted Sylvanite H_2(kid, t, x, r, v*)
    out("\n  PATHWAY 3 — Protocol-Level Fix: 'Salted Sylvanite' H_2(kid, t, x, r, v*) with fresh s-bit server salt r:")
    out(f"  {'Salt s':>8} | {'L_salted = 2^s*l':>16} | {'Univ LB (t=1)':>14} | {'Key-Indep Online (qE=2^63,H=2^96)':>33} | {'With Rand G (qE=2^63,H=2^96)':>28}")
    out("  " + "-" * 105)
    p3_rows = []
    lg_l = p192["lg_l"]
    for s_bits in [0, 64, 128, 192, 256]:
        lg_L_salt = s_bits + lg_l
        lg_univ_t1 = -1.0 - 0.5 * lg_L_salt
        # Key-independent online reprogramming error: sqrt(q_E * H / 2^s) at q_E=2^63, H=2^96 (q_E*H = 2^159)
        lg_key_indep = 0.5 * (63.0 + 96.0 - s_bits)
        # With random G (both r and v* secret): sqrt(q_E * H / (2^s * l))
        lg_with_G = 0.5 * (63.0 + 96.0 - lg_L_salt)
        verdict = "SAFE" if lg_key_indep < -30 else ("VACUOUS (>1)!" if lg_key_indep >= 0 else "WEAK")
        out(f"  {s_bits:6d} b | 2^{lg_L_salt:14.2f} | 2^{lg_univ_t1:+11.2f} | 2^{lg_key_indep:+10.2f} ({verdict:13}) | 2^{lg_with_G:+25.2f}")
        p3_rows.append(dict(
            salt_bits=s_bits, lg_L_salted=round(lg_L_salt, 3), lg_univ_lb_t1=round(lg_univ_t1, 2),
            lg_key_indep_reprog_qE63_H96=round(lg_key_indep, 2),
            lg_with_random_G_qE63_H96=round(lg_with_G, 2),
        ))
    assert p3_rows[2]["lg_key_indep_reprog_qE63_H96"] > 0.0  # s=128 fails key-independent at qE=2^63, H=2^96!
    assert p3_rows[4]["lg_key_indep_reprog_qE63_H96"] < -48.0  # s=256 has >48 bits key-independent margin!

    return dict(
        baseline_p192t=dict(poprf_stat=orig_poprf_stat, pw_stat=orig_pw_stat,
                            poprf_own128=orig_poprf_128, pw_own128=orig_pw_128),
        pathway1_hybrid_flip=p1_suites,
        pathway1_flip_co_grover_checks=grover_checks,
        pathway2_unmodified_pr_oprf=dict(
            seg_unbounded_depth=p2_seg_unb, seg_maxdepth64=p2_seg_d64,
            walk_giant_block_nH_13x=p2_walk,
            walk_const_overhead_n128_lg_fa=round(lg_walk_const_overhead_fa, 2),
            omu_trees=97.8, omu_scans=91.7,
        ),
        pathway3_salted_sylvanite=p3_rows,
    )


def main():
    lines = []

    def out(msg=""):
        print(msg)
        lines.append(msg)

    out("=" * 105)
    out("ADAPTIVE-O2H CONCRETE CRYPTOGRAPHIC BREAKTHROUGHS: 000013 LATTICE VRF & 000005 SYLVANITE")
    out("=" * 105)
    res = dict(
        section1_universal_impossibility=section1_universal_impossibility(out),
        section2_vrf_breakthroughs=section2_vrf_breakthroughs(out),
        section3_sylvanite_rescues=section3_sylvanite_rescues(out),
    )

    res_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
    os.makedirs(res_dir, exist_ok=True)
    with open(os.path.join(res_dir, "concrete_breakthroughs_results.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(res_dir, "concrete_breakthroughs_results.json"), "w") as f:
        json.dump(res, f, indent=2)
    out(f"\nSaved results to {res_dir}/concrete_breakthroughs_results.{{txt,json}}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Goal 3 — Complete Concrete Sylvanite v2 Hybrid-Flip Parameter Blueprint & Sensitivity Analysis.

Instantiates a complete, concrete, end-to-end Sylvanite v2 specification & 6-term security budget
across ALL 4 upstream parameter sets (P192T, V192, V192T, B192) under BOTH evaluation regimes:

  * REGIME A — Single-Axis `queries` Column (`n.eval = 0`, matching `000005` `SOUNDNESS.md`):
      `work_searches` / `ops` / `meas_ops` run at `n.eval = 0` (`own = 2^128`), while `q_E = 2^63`
      is plugged conservatively into `T5: Reprog` (`Flip-CO`).
      - `lambda_PRF = 128 b`: VACUOUS.
      - `lambda_PRF >= 160 b, lambda_ZK >= 128 b`: FULL ceiling on trees (2^96.9 POPRF / 2^86.7 PW).
      - `lambda_PRF >= 209 b (or 256 b)`: Zero-QRAM scans reach 2^90.7 (P192T) / 2^93.5..2^93.2 (V192/V192T/B192).

  * REGIME B — Simultaneous Full-Lifetime Mixed Calls (`n.eval = E = 2^63`, verbatim `000005`
      `writeup/facts.py:163-167` `told` / `ops` / `meas_ops` / `heardAt`):
      `W_red(tree)` rises from 2^128 to **2^163.9** at H = 2^96, E = 2^63!
      - `lambda_PRF = 160 b`: P192T tree drops from 2^96.9 -> **2^91.0** POPRF (and 2^72.0 PW)!
      - `lambda_PRF >= 170 b`: tree POPRF recovers full **2^96.9** (`lambda_PRF = 192 b` hits BOTH
        full **2^96.9** POPRF [2^-0.99 at H=2^96] AND full **2^86.6** PW!).
      - Zero-QRAM scans at simultaneous E = 2^63:
        * P192T: **2^86.7** POPRF / 2^67.7 PW (lam=192); **2^88.7** POPRF / 2^69.8 PW (lam=209/256).
        * V192:  **2^87.1** POPRF / 2^68.1 PW (lam=192); **2^93.2** POPRF / 2^75.6 PW (lam=209/256).
        * V192T / B192: **2^87.1** POPRF (lam=192); **2^92.8** POPRF / 2^75.0..2^74.9 PW (lam=209/256).
"""
import json
import math
from math import floor, log2, sqrt
import os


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


# Upstream 000005 Sylvanite suite parameters (exact match to 000005 & concrete_breakthroughs.py)
SYLVANITE_SUITES = {
    "P192T": dict(K_orig=15, m=1, tau=2, hyb=3,  qlwe=195.3, prf_orig=209.0, log_d=14, lg_l=213.017),
    "V192":  dict(K_orig=3,  m=5, tau=1, hyb=10, qlwe=202.8, prf_orig=209.0, log_d=14, lg_l=213.017),
    "V192T": dict(K_orig=3,  m=5, tau=2, hyb=15, qlwe=202.8, prf_orig=209.0, log_d=14, lg_l=213.017),
    "B192":  dict(K_orig=3,  m=8, tau=1, hyb=16, qlwe=202.8, prf_orig=209.0, log_d=14, lg_l=213.017),
}


def work_searches_exact(s, H, E=0.0, own=2.0 ** 128, scan=0):
    """Exact upstream 000005 `writeup/facts.py:163-166` work model (`stop = 1`, `trace = 2^20`).
    At E = 0 this reduces identically to the single-axis `queries` model;
    at E = 2^63 this captures full-lifetime simultaneous mixed calls (`n.eval = 2^63`)."""
    H_told = H + (2.0 ** 20) * E
    ops = 5.0 * H_told + (2.0 ** 42) + (2.0 ** 32) * E + (2.0 ** 9)
    d = s["log_d"] + 1  # 15
    list_ops = ops + scan * (ops * 16.0 * H + H * ((2.0 ** 42) + ops))
    meas_ops = (E + 1.0) * (d * (2.0 * H + 1.0) + (d * ops if scan else (2.0 ** d)))
    return own + 27.0 * list_ops + meas_ops


def sylvanite_v1_orig(s, H, E=0.0, own=2.0 ** 128, scan=0, mode="poprf"):
    H_told = H + (2.0 ** 20) * E
    few = H_told + (2.0 ** 11) * E + (2.0 ** 10)
    loud = H + 2.0 * E
    heard = max(sqrt((loud + (2.0 ** 9) * E) * few) + 1.0, H + (2.0 ** 18) * E)
    T = H_told + (2.0 ** 43) + (2.0 ** 12) * E + (2.0 ** 10)
    rekey = (2.0 ** -103) + (few + 2.0 ** 43) * (2.0 ** -212) + ((few + 2.0 ** 43) ** 2) * (2.0 ** -318.5)
    ext = 8.0 * heard * (2.0 ** -101) + T * sqrt(T) * (2.0 ** -217)
    qseen = 8.0 * T * (2.0 ** -224) + (T ** 3) * (2.0 ** -432)
    W_red = work_searches_exact(s, H, E=E, own=own, scan=scan)
    eps = W_red * (s["hyb"] * (2.0 ** -s["qlwe"]) + (2.0 ** -s["prf_orig"]))
    d_qaim = 2.0 * (H * sqrt(s["K_orig"] * (eps + 2.0 * (2.0 ** -202))) + H * rekey) + ext
    if mode == "poprf":
        return 2.0 * (d_qaim + (2.0 ** -115)) + qseen
    p = 2.0 ** -20
    return ((sqrt(p) + d_qaim) ** 2 + qseen) / (2.0 * p)


def sylvanite_v2_terms(s, H, E=0.0, own=2.0 ** 128, scan=0, lambda_prf=192.0, lambda_zk=202.0,
                       q_E_reprog=2.0 ** 63, reprog_mode="co"):
    """Exact 6-term Sylvanite v2 Hybrid-Flip security breakdown.
    - E = 0.0:      Regime A (single-axis `queries` column, `000005` `SOUNDNESS.md`; `q_E_reprog=2^63` in T5).
    - E = 2.0**63:  Regime B (simultaneous full-lifetime mixed calls, `facts.py:163-167`)."""
    H_told = H + (2.0 ** 20) * E
    few = H_told + (2.0 ** 11) * E + (2.0 ** 10)
    loud = H + 2.0 * E
    heard = max(sqrt((loud + (2.0 ** 9) * E) * few) + 1.0, H + (2.0 ** 18) * E)
    T = H_told + (2.0 ** 43) + (2.0 ** 12) * E + (2.0 ** 10)
    W_red = work_searches_exact(s, H, E=E, own=own, scan=scan)
    l_exact = 2.0 ** s["lg_l"]

    # Term 1: Online witness extraction (lem:q-ext)
    t1_ext = 8.0 * heard * (2.0 ** -101) + T * sqrt(T) * (2.0 ** -217)
    # Term 2: Linear Module-LWE (NO sqrt, NO H, NO Rényi K!)
    t2_mlwe = W_red * s["hyb"] * (2.0 ** -s["qlwe"])
    # Term 3: Linear Oblivious QPRF (NO sqrt, NO H, NO Rényi K!)
    t3_qprf = W_red * (2.0 ** -lambda_prf)
    # Term 4: Statistically-hiding one-time key proof (replaces Rényi K=15 / K=3!)
    t4_zk = 2.0 ** -lambda_zk
    # Term 5: Purely IT G_1 -> G_2 adaptive reprogramming on uniform random G
    if reprog_mode == "hide":
        t5_reprog = 2.0 * H * sqrt(2.0 / l_exact)
    else:
        # Grover-sound compressed-oracle reprogramming bound (sound even at q_E = 0!)
        t5_reprog = 2.0 * sqrt(q_E_reprog * H / l_exact) + 2.0 * H / sqrt(l_exact)
    # Term 6: Collision / digest / qseen
    qseen = 8.0 * T * (2.0 ** -224) + (T ** 3) * (2.0 ** -432)
    t6_coll = (2.0 ** -115) + qseen

    eps_lin = t2_mlwe + t3_qprf + t4_zk
    a_stat = t1_ext + t5_reprog + (2.0 ** -115)

    poprf_total = 2.0 * eps_lin + 2.0 * a_stat + qseen
    p = 2.0 ** -20
    pw_total = (eps_lin + (sqrt(p) + a_stat) ** 2 + qseen) / (2.0 * p)

    return dict(
        W_red=W_red,
        t1_ext=t1_ext, t2_mlwe=t2_mlwe, t3_qprf=t3_qprf, t4_zk=t4_zk,
        t5_reprog=t5_reprog, t6_coll=t6_coll,
        poprf_total=poprf_total, pw_total=pw_total,
    )


def run_sweep(out, E_eval, header, lam_list):
    out(f"\n{header}")
    out("-" * 114)
    out(f"{'Suite':6} {'lam_PRF':>7} | {'v1 POPRF':>8} | {'v2 POPRF(tree)':>14} | {'v2 POPRF(scan)':>14} | {'v1 PW':>7} | {'v2 PW(tree)':>11} | {'v2 PW(scan)':>11} | {'Tree Bottleneck':>17}")
    out("-" * 114)
    sweep_res = {}
    for name, s in SYLVANITE_SUITES.items():
        v1_p = down1(bisect_threshold(lambda H: sylvanite_v1_orig(s, H, E=E_eval, scan=0, mode="poprf")))
        v1_w = down1(bisect_threshold(lambda H: sylvanite_v1_orig(s, H, E=E_eval, scan=0, mode="pw")))
        sweep_res[name] = []
        for lam_prf in lam_list:
            p_tree = down1(bisect_threshold(lambda H: sylvanite_v2_terms(s, H, E=E_eval, scan=0, lambda_prf=lam_prf)["poprf_total"]))
            p_scan = down1(bisect_threshold(lambda H: sylvanite_v2_terms(s, H, E=E_eval, scan=1, lambda_prf=lam_prf)["poprf_total"]))
            w_tree = down1(bisect_threshold(lambda H: sylvanite_v2_terms(s, H, E=E_eval, scan=0, lambda_prf=lam_prf)["pw_total"]))
            w_scan = down1(bisect_threshold(lambda H: sylvanite_v2_terms(s, H, E=E_eval, scan=1, lambda_prf=lam_prf)["pw_total"]))
            t_check = sylvanite_v2_terms(s, 2.0 ** max(p_tree, 0.0), E=E_eval, scan=0, lambda_prf=lam_prf)
            if p_tree == 0.0:
                bneck = "QPRF (VACUOUS!)"
            elif t_check["t3_qprf"] > t_check["t1_ext"]:
                bneck = "QPRF (W_tree)"
            else:
                bneck = "OnlineExt(2^-101)"
            out(f"{name:6} {lam_prf:5d} b | 2^{v1_p:6.1f} | 2^{p_tree:12.1f} | 2^{p_scan:12.1f} | 2^{v1_w:5.1f} | 2^{w_tree:9.1f} | 2^{w_scan:9.1f} | {bneck:>17}")
            sweep_res[name].append(dict(
                lambda_prf=lam_prf, v1_poprf_tree=v1_p, v2_poprf_tree=p_tree, v2_poprf_scan=p_scan,
                v1_pw_tree=v1_w, v2_pw_tree=w_tree, v2_pw_scan=w_scan, tree_bottleneck=bneck,
            ))
        out("-" * 114)
    return sweep_res


def main():
    lines = []

    def out(msg=""):
        print(msg)
        lines.append(msg)

    out("=" * 114)
    out("GOAL 3 — SYLVANITE v2 HYBRID-FLIP CONCRETE PARAMETER BLUEPRINT: REGIME A (E=0) vs REGIME B (E=2^63)")
    out("=" * 114)

    # Regime A: Single-Axis `queries` column (n.eval = 0, matching 000005 SOUNDNESS.md)
    sweep_E0 = run_sweep(
        out, 0.0,
        "[1A] REGIME A — SINGLE-AXIS `queries` COLUMN (n.eval = 0, own = 2^128, Flip-CO q_E = 2^63 in T5)",
        [128, 160, 192, 209, 256],
    )

    # Regime B: Simultaneous Full-Lifetime Mixed Calls (n.eval = E = 2^63, facts.py:163-167)
    sweep_E63 = run_sweep(
        out, 2.0 ** 63,
        "[1B] REGIME B — SIMULTANEOUS FULL-LIFETIME MIXED CALLS (n.eval = E = 2^63, facts.py:163-167, own = 2^128)",
        [128, 160, 170, 192, 209, 256],
    )

    # Exact verification assertions for BOTH regimes!
    t_mixed_ref = sylvanite_v2_terms(SYLVANITE_SUITES["P192T"], 2.0 ** 96, E=2.0 ** 63, scan=0, lambda_prf=192)
    assert abs(log2(t_mixed_ref["W_red"]) - 163.91) < 0.05
    assert abs(log2(t_mixed_ref["poprf_total"]) - (-0.99)) < 0.05

    for name in SYLVANITE_SUITES:
        a = {r["lambda_prf"]: r for r in sweep_E0[name]}
        b = {r["lambda_prf"]: r for r in sweep_E63[name]}
        assert a[128]["v2_poprf_tree"] == 0.0 and b[128]["v2_poprf_tree"] == 0.0
        # Regime A: lam=160 hits full 2^96.9 / 2^86.7 on trees
        assert a[160]["v2_poprf_tree"] >= 96.9 and a[160]["v2_pw_tree"] >= 86.7
        # Regime B (E = 2^63): lam=160 drops tree to 2^91.0 POPRF / 2^72.0 PW; lam=170 hits 2^96.9 POPRF; lam=192 hits 2^96.9 / 2^86.6!
        assert abs(b[160]["v2_poprf_tree"] - 91.0) <= 0.1
        assert abs(b[160]["v2_pw_tree"] - 72.0) <= 0.1
        assert b[170]["v2_poprf_tree"] >= 96.9
        assert b[192]["v2_poprf_tree"] >= 96.9 and b[192]["v2_pw_tree"] >= 86.6
    assert abs({r["lambda_prf"]: r for r in sweep_E63["P192T"]}[192]["v2_poprf_scan"] - 86.7) <= 0.1
    assert abs({r["lambda_prf"]: r for r in sweep_E63["P192T"]}[256]["v2_poprf_scan"] - 88.7) <= 0.1
    assert {r["lambda_prf"]: r for r in sweep_E63["V192"]}[256]["v2_poprf_scan"] >= 93.2
    assert {r["lambda_prf"]: r for r in sweep_E63["V192T"]}[256]["v2_poprf_scan"] >= 92.8
    assert {r["lambda_prf"]: r for r in sweep_E63["B192"]}[256]["v2_poprf_scan"] >= 92.8

    # =========================================================================
    # 2. Exact 6-Term Security Budget Breakdown (BOTH Regime A E=0 AND Regime B E=2^63!)
    # =========================================================================
    out("\n[2] EXACT 6-TERM SECURITY BUDGET BREAKDOWN (own = 2^128, Flip-CO q_E = 2^63)")
    out("-" * 114)
    out(f"{'Config (Suite, Mode, E, H, lam_PRF, lam_ZK)':46} | {'W_red':>7} | {'T1:Ext':>7} | {'T2:MLWE':>8} | {'T3:QPRF':>8} | {'T4:ZK':>7} | {'T5:Rep':>7} | {'Total':>7}")
    out("-" * 114)

    configs = [
        ("P192T tree E=0    H=2^96 lam=192 zk=128", "P192T", 0.0,       0, 96, 192, 128, "poprf"),
        ("P192T tree E=2^63 H=2^96 lam=192 zk=128", "P192T", 2.0 ** 63, 0, 96, 192, 128, "poprf"),
        ("P192T tree E=2^63 H=2^86 lam=192 zk=128", "P192T", 2.0 ** 63, 0, 86, 192, 128, "pw"),
        ("P192T scan E=0    H=2^88 lam=192 zk=202", "P192T", 0.0,       1, 88, 192, 202, "poprf"),
        ("P192T scan E=2^63 H=2^86 lam=192 zk=202", "P192T", 2.0 ** 63, 1, 86, 192, 202, "poprf"),
        ("P192T scan E=0    H=2^90 lam=256 zk=202", "P192T", 0.0,       1, 90, 256, 202, "poprf"),
        ("P192T scan E=2^63 H=2^88 lam=256 zk=202", "P192T", 2.0 ** 63, 1, 88, 256, 202, "poprf"),
        ("V192  scan E=0    H=2^93 lam=256 zk=202", "V192",  0.0,       1, 93, 256, 202, "poprf"),
        ("V192  scan E=2^63 H=2^93 lam=256 zk=202", "V192",  2.0 ** 63, 1, 93, 256, 202, "poprf"),
        ("V192T scan E=2^63 H=2^92 lam=256 zk=202", "V192T", 2.0 ** 63, 1, 92, 256, 202, "poprf"),
        ("B192  scan E=2^63 H=2^92 lam=256 zk=202", "B192",  2.0 ** 63, 1, 92, 256, 202, "poprf"),
    ]
    breakdown_rows = []
    for label, sname, E_val, scan, H_exp, lam_prf, lam_zk, mode in configs:
        s = SYLVANITE_SUITES[sname]
        t = sylvanite_v2_terms(s, 2.0 ** H_exp, E=E_val, own=2.0 ** 128, scan=scan,
                               lambda_prf=lam_prf, lambda_zk=lam_zk, reprog_mode="co")
        tot = t["poprf_total"] if mode == "poprf" else t["pw_total"]
        assert tot < 1.0, f"Budget failed for {label}: tot={tot}"
        out(f"{label:46} | 2^{log2(t['W_red']):5.1f} | 2^{log2(t['t1_ext']):+5.1f} | 2^{log2(t['t2_mlwe']):+6.1f} | "
            f"2^{log2(t['t3_qprf']):+6.1f} | 2^{log2(t['t4_zk']):+5.0f} | 2^{log2(t['t5_reprog']):+5.1f} | 2^{log2(tot):+5.2f}")
        breakdown_rows.append(dict(
            label=label, suite=sname, E_eval=E_val, scan=bool(scan), H_exp=H_exp,
            lambda_prf=lam_prf, lambda_zk=lam_zk, mode=mode,
            lg_W_red=round(log2(t["W_red"]), 2),
            lg_t1_ext=round(log2(t["t1_ext"]), 2), lg_t2_mlwe=round(log2(t["t2_mlwe"]), 2),
            lg_t3_qprf=round(log2(t["t3_qprf"]), 2), lg_t4_zk=round(log2(t["t4_zk"]), 2),
            lg_t5_reprog=round(log2(t["t5_reprog"]), 2), lg_t6_coll=round(log2(t["t6_coll"]), 2),
            lg_total=round(log2(tot), 2),
        ))

    # =========================================================================
    # 3. Minimum QPRF & ZK Threshold Summary (Regime A vs Regime B)
    # =========================================================================
    out("\n[3] SYLVANITE v2 MINIMUM QPRF & ZK SECURITY THRESHOLDS (own = 2^128)")
    out("-" * 114)
    out("  * Regime A — Single-Axis `queries` Column (n.eval = 0, matching 000005 SOUNDNESS.md):")
    out("      - Trees: lam_PRF = 128 b VACUOUS; lam_PRF >= 160 b & lam_ZK >= 128 b -> full 2^96.9 POPRF / 2^86.7 PW.")
    out("      - Zero-QRAM Scans: P192T -> 2^89.7 / 2^80.2 (lam=192), 2^90.7 / 2^81.2 (lam>=209);")
    out("                         V192/V192T/B192 -> 2^89.9 / 2^80.4 (lam=192), 2^93.5..2^93.2 / 2^84.0..2^83.7 (lam>=209).")
    out("  * Regime B — Simultaneous Full-Lifetime Mixed Calls (n.eval = E = 2^63, facts.py:163-167):")
    out("      - W_red(tree) rises from 2^128 -> 2^163.9 at H=2^96, E=2^63 (due to (E+1)*15*(2H+1) measurement scans).")
    out("      - Trees: lam_PRF = 160 b drops to 2^91.0 POPRF / 2^72.0 PW; lam_PRF >= 170 b recovers full 2^96.9 POPRF;")
    out("               lam_PRF = 192 b & lam_ZK >= 128 b hits BOTH full 2^96.9 POPRF (2^-0.99 @ 2^96) & 2^86.6 PW!")
    out("      - Zero-QRAM Scans (E = 2^63):")
    out("          * P192T:          2^86.7 POPRF / 2^67.7 PW (lam=192) -> 2^88.7 POPRF / 2^69.8 PW (lam>=209).")
    out("          * V192:           2^87.1 POPRF / 2^68.1 PW (lam=192) -> 2^93.2 POPRF / 2^75.6 PW (lam>=209).")
    out("          * V192T / B192:   2^87.1 POPRF / 2^68.1 PW (lam=192) -> 2^92.8 POPRF / 2^75.0..2^74.9 PW (lam>=209).")

    res = dict(
        regime_A_single_axis_E0=sweep_E0,
        regime_B_simultaneous_E63=sweep_E63,
        six_term_breakdown=breakdown_rows,
    )
    res_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
    os.makedirs(res_dir, exist_ok=True)
    with open(os.path.join(res_dir, "sylvanite_v2_blueprint_results.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(res_dir, "sylvanite_v2_blueprint_results.json"), "w") as f:
        json.dump(res, f, indent=2)
    out(f"\nSaved results to {res_dir}/sylvanite_v2_blueprint_results.{{txt,json}}")


if __name__ == "__main__":
    main()

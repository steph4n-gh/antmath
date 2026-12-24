#!/usr/bin/env python3
"""
Moonshot Theta-NIST Reproducible Numerical & Complex Hilbert-Space Verification Suite
=====================================================================================

Self-asserting verification suite for `track4-nist-qrom/`:
  Part 1: Concrete QROM query bounds across `000008` (SDitH 3.0, MQOM 3.0 one-tree &
          correlated-trees, Mirath, RYDE, `000094` SHAKE256 MPC stream upgrade) and
          `000006` (FAEST' Quantum Message Binding at lam = 128, 192, 256 + FAEST'
          repeated-message q_rep = q_s = 2^64 fix).
  Part 2: Exact finite-dimensional complex Hilbert-space compressed-oracle simulation
          of FAEST' degree-<=2 polynomial message binding over F_4, F_8, F_16, verifying
          the sharp sqrt(6p) transition norm, Pascal amplitude induction
          ||P_{>=k,phi} phi_t|| <= C(t, k) (6p)^{k/2}, Hockey-Stick tail, and winning
          probability bound.
  Part 3: Exact complex statevector simulation of the adaptive two-message backward-
          teleportation counterexample on deterministic FAEST (msg_2 chosen adaptively
          after observing sigma_1 = O_Sign(msg_1): Pr_fwd[t=0] = 0, Pr_fwd[win] = 1/2,
          Pr_bwd[H_2^3(B_2) queried at t=0] = 1.000000000000 to < 1e-15).
  Part 4: Concrete algebraic & F_2 linear-algebra verification of Form-(T) XOR decoy
          invariance (MQOM 3.0), Form-(V) F_2^{144 x 384} kernel dimension >= 240 and
          F_{2^128} pub invariance (SDitH 3.0), parameterized Form-(T) symmetry ratios
          (N=256 and N=32), and sharp reprogramming Phi_sharp(alpha) (20 -> 18 comparison).

Outputs saved to:
  track4-nist-qrom/results/nist_r3_qrom_results.txt
  track4-nist-qrom/results/nist_r3_qrom_results.json
"""

from __future__ import annotations

import json
import math
import os, sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np


RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"
RESULTS_TXT = RESULTS_DIR / "nist_r3_qrom_results.txt"
RESULTS_JSON = RESULTS_DIR / "nist_r3_qrom_results.json"


# =============================================================================
# Finite-Field Helpers: GF(4), GF(8), GF(16), GF(2^8), GF(2^128)
# =============================================================================

class GF2Ext:
    """Exact GF(2^m) arithmetic with irreducible polynomial `poly` (including x^m bit)."""

    def __init__(self, m: int, poly: int):
        self.m = m
        self.q = 1 << m
        self.poly = poly
        self.mul_table = None
        if m <= 8:
            self.mul_table = [[0] * self.q for _ in range(self.q)]
            for a in range(self.q):
                for b in range(self.q):
                    self.mul_table[a][b] = self._mul_raw(a, b)

    def _mul_raw(self, a: int, b: int) -> int:
        res = 0
        aa, bb = a, b
        mask = self.q
        for _ in range(self.m):
            if bb & 1:
                res ^= aa
            bb >>= 1
            aa <<= 1
            if aa & mask:
                aa ^= self.poly
        return res

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def mul(self, a: int, b: int) -> int:
        if self.mul_table is not None:
            return self.mul_table[a][b]
        return self._mul_raw(a, b)

    def eval_deg2(self, coeffs: Tuple[int, int, int], x: int) -> int:
        c0, c1, c2 = coeffs
        x2 = self.mul(x, x)
        return c0 ^ self.mul(c1, x) ^ self.mul(c2, x2)


GF4 = GF2Ext(2, 0b111)          # x^2 + x + 1
GF8 = GF2Ext(3, 0b1011)         # x^3 + x + 1
GF16 = GF2Ext(4, 0b10011)       # x^4 + x + 1
GF256 = GF2Ext(8, 0x11B)        # AES polynomial x^8 + x^4 + x^3 + x + 1
GF128 = GF2Ext(128, (1 << 128) | (1 << 7) | (1 << 2) | (1 << 1) | 1)  # x^128+x^7+x^2+x+1


# =============================================================================
# Part 1: Concrete QROM Query Bounds Across 000008 and 000006
# =============================================================================

def log2_comb_exact(n: int, k: int) -> float:
    """Compute log2(C(n, k)) accurately for huge n = 2^e."""
    # Exact log2(n*(n-1)*...*(n-k+1) / k!)
    num = sum(math.log2(n - i) for i in range(k))
    den = sum(math.log2(i) for i in range(1, k + 1))
    return num - den


def part1_concrete_qrom_bounds(log_lines: List[str]) -> Dict:
    log_lines.append("=" * 78)
    log_lines.append("PART 1: CONCRETE QROM QUERY BOUNDS (000008 & 000006)")
    log_lines.append("=" * 78)
    out: Dict = {}

    # -------------------------------------------------------------------------
    # 1A. Breakthrough 1B: Zero-QRAM FAEST' Quantum Message Binding
    # -------------------------------------------------------------------------
    log_lines.append("\n[1.1] Breakthrough 1B: Zero-QRAM FAEST' Quantum Message Binding")
    log_lines.append(
        "  Pinned upstream: 000006/potluck/tex/app-default.tex:79-100 (prop:mbs), "
        "README.md:56 (BHT 2^(lam/3))"
    )
    qbind_results = {}
    for lam, m, q3_int_exp, tail_target in [
        (128, 60, 59, -60),
        (192, 80, 91, -66),
        (256, 98, 122, -62),
    ]:
        r = m // 2
        assert m == 2 * r
        bht_exp = lam / 3.0
        # Main squared term: 6 * m * q_3^2 / 2^lam = 1/2
        # (and tighter 6 * (m - 1) * q_3^2 / 2^lam = 1/2)
        cross_6m = (lam - 1.0 - math.log2(6 * m)) / 2.0
        cross_6m1 = (lam - 1.0 - math.log2(6 * (m - 1))) / 2.0
        gain_6m = cross_6m - bht_exp
        gain_6m1 = cross_6m1 - bht_exp

        # Exact Fraction check at integer query count q3 = 2^q3_int_exp
        q3 = 1 << q3_int_exp
        main_frac = Fraction(6 * m * q3 * q3, 1 << lam)
        main_tight_frac = Fraction(6 * (m - 1) * q3 * q3, 1 << lam)
        assert main_frac < Fraction(1, 2)
        assert main_tight_frac < Fraction(1, 2)

        # Heavy-polynomial union tail: 2^(3*lam) * (q3^m / m!) * (12 / 2^lam)^r
        # Exact Fraction via exponent cancellation: 2^(3*lam + m*q3_int_exp + 2*r - lam*r) * 3^r / m!
        exp2 = 3 * lam + m * q3_int_exp + 2 * r - lam * r
        if exp2 >= 0:
            tail_frac = Fraction((1 << exp2) * (3**r), math.factorial(m))
        else:
            tail_frac = Fraction(3**r, (1 << (-exp2)) * math.factorial(m))
        log2_tail_int = math.log2(tail_frac.numerator) - math.log2(tail_frac.denominator)
        assert tail_frac < Fraction(1, 1 << (-tail_target))

        # Tail at exact crossing q3 = 2^cross_6m (both exact m! and Stirling (e*q3/m)^m)
        log2_tail_cross = (
            3 * lam
            + m * cross_6m
            - sum(math.log2(i) for i in range(1, m + 1))
            + r * (math.log2(12) - lam)
        )
        log2_tail_cross_stirling = (
            3 * lam
            + m * (math.log2(math.e) + cross_6m - math.log2(m))
            + r * (math.log2(12) - lam)
        )
        assert log2_tail_cross < tail_target
        assert log2_tail_cross_stirling < tail_target

        # H_0 collision term: 8 * q_0^3 / (3 * 2^(2*lam))
        h0_frac = Fraction(8 * (q3**3), 3 * (1 << (2 * lam)))
        log2_h0 = math.log2(h0_frac.numerator) - math.log2(h0_frac.denominator)
        assert h0_frac < Fraction(1, 1 << 10)

        # Combined winning probability upper bound (with CFHL extraction error sqrt(2/2^lam)):
        ext_err = math.sqrt(2.0 / (2.0**lam))
        comb_prob = (math.sqrt(float(main_tight_frac)) + float(tail_frac) + ext_err) ** 2 + float(h0_frac)
        assert comb_prob < 0.5

        qbind_results[str(lam)] = {
            "lambda": lam,
            "m": m,
            "bht_log2_q": round(bht_exp, 2),
            "crossing_6m_log2_q": round(cross_6m, 4),
            "crossing_6m1_log2_q": round(cross_6m1, 4),
            "gain_bits_6m": round(gain_6m, 4),
            "certified_int_log2_q3": q3_int_exp,
            "main_term_at_int_q3": float(main_frac),
            "log2_tail_at_int_q3": round(log2_tail_int, 2),
            "log2_tail_at_crossing": round(log2_tail_cross, 2),
            "log2_tail_at_crossing_stirling": round(log2_tail_cross_stirling, 2),
            "log2_h0_collision": round(log2_h0, 2),
            "combined_prob_at_int_q3": comb_prob,
        }
        log_lines.append(
            f"  lam={lam:3d} (m={m:2d}): BHT=2^{bht_exp:5.2f} -> New=2^{cross_6m:6.2f} "
            f"(+{gain_6m:5.2f} b; tight 6(m-1): 2^{cross_6m1:6.2f}, +{gain_6m1:5.2f} b) | "
            f"cert q3=2^{q3_int_exp:3d}: main={float(main_frac):.4f}, "
            f"tail=2^{log2_tail_int:7.2f} (cross: 2^{log2_tail_cross:6.2f}), "
            f"H0=2^{log2_h0:7.2f}, total={comb_prob:.4f} < 1/2"
        )
    out["faest_prime_quantum_message_binding"] = qbind_results

    # -------------------------------------------------------------------------
    # 1B. FAEST' Repeated-Message q_rep = q_s = 2^64 Fix (vacuous -> 2^41 lin / 2^42 exact)
    # -------------------------------------------------------------------------
    log_lines.append("\n[1.2] FAEST' Repeated-Message q_rep = q_s = 2^64 Fix")
    log_lines.append(
        "  Pinned upstream: 000006/potluck/tex/app-qrom.tex:44,157,205 (tab:qrom row 2) "
        "& 000006/faest-v3-security/python/bounds/qrom.py:120-169"
    )
    sys.path.insert(0, str(Path(os.environ.get("CRYPTO_NOTES_DIR", "/tmp/antmath-moonshots/crypto-notes")) / "notes/000006-faest/potluck/scripts"))
    import quantum_bounds as qb  # read-only import of upstream Potluck parameter tables
    sys.path.insert(0, str(Path(os.environ.get("CRYPTO_NOTES_DIR", "/tmp/antmath-moonshots/crypto-notes")) / "notes/000006-faest/faest-v3-security/python/bounds"))
    import qrom as v3qrom  # read-only import of upstream faest-v3-security exact bounds
    from parameters import SETS as V3SETS, TWO as V3TWO, ETA as V3ETA

    model = qb.CostModel()
    rep_fix = {}
    for lam in (128, 192, 256):
        rep_fix[str(lam)] = {}
        for log_qs in (20, 32, 64):
            qs = 1 << log_qs
            r_orig = min(qb.reach(lambda q: qb.one_message(s, model, q, qs)) for s in qb.SETS if s.lam == lam)

            def fixed_linearized_with_2eta(s, q, n):
                # Mandatory 2*(1 + eta) factor on Game 0->2->5 key-extraction eps0
                # PLUS Game 1->2 reprogramming (8.2 W) and exact Game 3->4 clash + IV-sharing (app-qrom.tex:114,148)
                eps = qb.epsilon(s, model, q, n, 0, "assumed")
                _, other = qb.advantages(s, model, q, n, False)
                eta = 2.0**-10
                M_iv = 1 + s.lam // 64
                beta = 1 if (s.even_mansour or s.lam == 128) else 2
                q_a1 = q * (1 + 2 * M_iv * beta)
                c_a1 = (n + 1) * (s.tree_calls + 8) + beta * (2 * M_iv * s.n_mult + 1) * (n + 1)
                pk_v3 = (64 * q_a1 * q_a1 + 8 * c_a1) / (3.0 * (2.0**s.lam)) * (2.0 if s.even_mansour else 1.0)
                kappa_factor = 2.01 * (s.lam + 2) * (1.0 if (s.lam == 192 and not s.even_mansour) else 4.0)
                iv_share = (
                    math.comb(n, M_iv + 1) * math.factorial(M_iv + 1) / ((2.0**128) ** M_iv)
                    if n > M_iv
                    else 0.0
                )
                clash_34 = (n + 3 * s.n_mult) / (2.0**s.lam) + iv_share + 2.0**(-s.lam)
                reprog_12 = 12 * n / 2.0**64 * math.sqrt((q + n) * 32 / 2.0**s.lam)
                eps0_lin = 2.0 * (1.0 + eta) * (kappa_factor * pk_v3 + 2 * other + clash_34) + reprog_12
                return 2.0 * eps + 8.0 * q * q * n * eps0_lin / (2.0**s.lam)

            def fixed_unlin_faest_prime(s, q, n):
                # Unlinearized square-root form directly on FAEST' (qb.SETS)
                eps = qb.epsilon(s, model, q, n, 0, "assumed")
                _, other = qb.advantages(s, model, q, n, False)
                eta = 2.0**-10
                M_iv = 1 + s.lam // 64
                beta = 1 if (s.even_mansour or s.lam == 128) else 2
                q_a1 = q * (1 + 2 * M_iv * beta)
                c_a1 = (n + 1) * (s.tree_calls + 8) + beta * (2 * M_iv * s.n_mult + 1) * (n + 1)
                pk_v3 = (64 * q_a1 * q_a1 + 8 * c_a1) / (3.0 * (2.0**s.lam)) * (2.0 if s.even_mansour else 1.0)
                kappa_factor = 2.01 * (s.lam + 2) * (1.0 if (s.lam == 192 and not s.even_mansour) else 4.0)
                iv_share = (
                    math.comb(n, M_iv + 1) * math.factorial(M_iv + 1) / ((2.0**128) ** M_iv)
                    if n > M_iv
                    else 0.0
                )
                clash_34 = (n + 3 * s.n_mult) / (2.0**s.lam) + iv_share + 2.0**(-s.lam)
                reprog_12 = 12 * n / 2.0**64 * math.sqrt((q + n) * 32 / 2.0**s.lam)
                eps0 = 2.0 * (1.0 + eta) * (kappa_factor * pk_v3 + 2 * other + clash_34) + reprog_12
                return (math.sqrt(eps) + 2.0 * q * math.sqrt(n * eps0 / (2.0**s.lam))) ** 2

            def fixed_secret_rho(s, q, n):
                # thm:secret-rho: independent stored secret rho => averaged O2H 8*q^2 / 2^lam
                eps = qb.epsilon(s, model, q, n, 0, "assumed")
                return eps + 8 * q * q / 2.0**s.lam

            # Reference: unmodified FAEST v3 exact unlinearized bound from faest-v3-security/qrom.py
            r_v3_ref = min(
                int(v3qrom.level(v3qrom.theorem, p, log_qs, "repeated"))
                for p in V3SETS
                if p.lam == lam
            )
            r_lin = min(qb.reach(lambda q: fixed_linearized_with_2eta(s, q, qs)) for s in qb.SETS if s.lam == lam)
            r_unlin_fp = min(qb.reach(lambda q: fixed_unlin_faest_prime(s, q, qs)) for s in qb.SETS if s.lam == lam)
            r_sec = min(qb.reach(lambda q: fixed_secret_rho(s, q, qs)) for s in qb.SETS if s.lam == lam)
            rep_fix[str(lam)][f"2^{log_qs}"] = {
                "upstream_tab_qrom": None if r_orig < 0 else r_orig,
                "fixed_faest_prime_linearized": r_lin,
                "fixed_faest_prime_unlinearized": r_unlin_fp,
                "unmodified_faest_v3_ref_unlinearized": r_v3_ref,
                "secret_rho_thm": r_sec,
            }
            if lam == 128 and log_qs == 64:
                assert r_orig == -1  # vacuous upstream
                assert r_lin == 41
                assert r_unlin_fp == 41
                assert r_v3_ref == 42
                assert r_sec >= 50
            if lam == 192 and log_qs == 64:
                assert r_lin == 73
                assert r_unlin_fp == 73
                assert r_v3_ref == 74
            orig_s = "-- (vacuous)" if r_orig < 0 else f"2^{r_orig}"
            log_lines.append(
                f"  lam={lam:3d}, q_rep=q_s=2^{log_qs:2d}: upstream={orig_s:<13s} -> "
                f"FAEST'-lin=2^{r_lin:3d}, FAEST'-unlin=2^{r_unlin_fp:3d}, "
                f"FAEST-v3-ref=2^{r_v3_ref:3d}, secret-rho=2^{r_sec:3d}"
            )
    out["faest_prime_repeated_message_fix"] = rep_fix

    # -------------------------------------------------------------------------
    # 1C. Breakthrough 1A: 000008 Selection Signatures QROM Presignature Ceiling eps_pre (lam = 128)
    # -------------------------------------------------------------------------
    log_lines.append("\n[1.3] Breakthrough 1A: 000008 Presignature-to-Key-Only Ceiling eps_pre (lam = 128)")
    log_lines.append(
        "  Pinned upstream: 000008/tex/sec-class.tex:88-96, sec-schemes.tex:54-65, "
        "app-simulators.tex:44-64,178-179, code/proofs/constants.py"
    )
    log_lines.append(
        "  Apples-to-apples scope: keeps 2 * Adv^{euf-nma-Q} symbolic (matching 000008 Thm 2); "
        "decoy terms use (q + q_p)^2 consistently; MQOM (d=2) includes full 3-oracle (g1,g2,H) factor (q_p+3)*16*(q+q_p)^2/2^256."
    )
    N = 2.0**128

    def reach_thresh(fn, thresh: float) -> Tuple[int, float]:
        r = 0
        while fn(2.0 ** (r + 1)) < thresh and r < 128:
            r += 1
        lo, hi = float(r), float(r + 1)
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if fn(2.0**mid) < thresh:
                lo = mid
            else:
                hi = mid
        return r, lo

    sel_results: Dict = {}
    schemes = [
        # (name, form, c_q, add_exp, d_oracles, k_dec, note)
        ("SDitH 3.0 fast (QICM)", "V", 33, -109, 0, 240, "Form-(V) ker(M_rnd) >= 2^240, d=0"),
        ("SDitH 3.0 short (QICM)", "V", 33, -106, 0, 240, "Form-(V) ker(M_rnd) >= 2^240, d=0"),
        ("MQOM 3.0 one-tree fast (QICM)", "T", 64, -110, 2, 256, "Form-(T) 256b, d=2 3-oracle (g1,g2,H)"),
        ("Mirath / RYDE fast (QICM)", "T", 488, -106, 0, 256, "Form-(T) 256b/318b, d=0 (sec-schemes.tex:33)"),
    ]
    for name, form, c_q, add_exp, d_oracles, k_dec, note in schemes:
        sel_results[name] = {}
        row_s = []
        for K in (20, 32, 64):
            qp = 2.0**K
            pref = 20 * (K + 3) ** 2
            d_mult = (qp + 3.0) if d_oracles == 2 else 1.0
            bnd = lambda q, pref=pref, qp=qp, c_q=c_q, add_exp=add_exp, d_mult=d_mult, k_dec=k_dec: (
                pref * (c_q * q * q / N + qp * (2.0**add_exp))
                + pref * d_mult * 16.0 * ((q + qp) ** 2) / (2.0**k_dec)
            )
            r_half, x_half = reach_thresh(bnd, 0.5)
            r_one, x_one = reach_thresh(bnd, 1.0)
            sel_results[name][f"2^{K}"] = {
                "safe_lt_half_log2_q": r_half,
                "cross_half_log2_q": round(x_half, 2),
                "safe_lt_one_log2_q": r_one,
                "cross_one_log2_q": round(x_one, 2),
            }
            row_s.append(f"qp=2^{K}: <1/2@2^{r_half} ({x_half:.2f})")
        log_lines.append(f"  {name:32s} | " + " | ".join(row_s))

    # Apples-to-apples FAEST' eps_pre baseline (both c_q = 33 and c_q = 64) vs full EUF-CMA (Games 4-6)
    faest_baseline = {}
    row_f33, row_f64, row_ffull = [], [], []
    for K in (20, 32, 64):
        qp = 2.0**K
        pref = 20 * (K + 3) ** 2
        r_f33, x_f33 = reach_thresh(
            lambda q, pref=pref, qp=qp: pref * (33.0 * q * q / N + 4.0 * qp / (2.0**119))
            + pref * 16.0 * ((q + qp) ** 2) / (2.0**256),
            0.5,
        )
        r_f64 = min(qb.reach(lambda q: qb.epsilon_pre(s, model, q, int(qp))) for s in qb.SETS if s.lam == 128)
        r_ffull = min(qb.reach(lambda q: qb.tight_presigning(s, model, q, int(qp))) for s in qb.SETS if s.lam == 128)
        faest_baseline[f"2^{K}"] = {
            "faest_eps_pre_cq33": r_f33,
            "faest_eps_pre_cq64": r_f64,
            "faest_full_euf_cma": r_ffull,
        }
        row_f33.append(f"qp=2^{K}: 2^{r_f33}")
        row_f64.append(f"qp=2^{K}: 2^{r_f64}")
        row_ffull.append(f"qp=2^{K}: 2^{r_ffull}")
    sel_results["FAEST' baseline (apples-to-apples)"] = faest_baseline
    log_lines.append("  FAEST' eps_pre (c_q=33, apples)  | " + " | ".join(row_f33))
    log_lines.append("  FAEST' eps_pre (c_q=64, apples)  | " + " | ".join(row_f64))
    log_lines.append("  FAEST' full EUF-CMA (incl G4-G6) | " + " | ".join(row_ffull))

    # Verify MQOM d=2 multi-session term at q_p = 2^64, q = 2^53 is < 2^-20
    mqom_d2_at_64_53 = 20 * (67**2) * (2.0**64 + 3.0) * 16.0 * ((2.0**53 + 2.0**64) ** 2) / (2.0**256)
    assert mqom_d2_at_64_53 < 2.0**-20
    sel_results["mqom_d2_multi_session_term_qp64_q53_log2"] = round(math.log2(mqom_d2_at_64_53), 2)
    log_lines.append(
        f"  MQOM d=2 3-oracle term at qp=2^64, q=2^53: 2^{math.log2(mqom_d2_at_64_53):.2f} (< 2^-20, 0 bit loss)"
    )

    # Assert exact SDitH 3.0 and MQOM 3.0 one-tree targets
    assert sel_results["SDitH 3.0 fast (QICM)"]["2^20"]["safe_lt_half_log2_q"] == 54
    assert sel_results["SDitH 3.0 fast (QICM)"]["2^32"]["safe_lt_half_log2_q"] == 53
    assert sel_results["SDitH 3.0 fast (QICM)"]["2^64"]["safe_lt_half_log2_q"] == 52
    assert sel_results["MQOM 3.0 one-tree fast (QICM)"]["2^20"]["safe_lt_half_log2_q"] == 53
    assert sel_results["MQOM 3.0 one-tree fast (QICM)"]["2^32"]["safe_lt_half_log2_q"] == 53
    assert sel_results["MQOM 3.0 one-tree fast (QICM)"]["2^64"]["safe_lt_half_log2_q"] == 52

    # Flagship MQOM 3.0 Correlated-Trees PGOW O2H comparison — ALL FOUR HONEST REGIMES
    log_lines.append(
        "\n[1.4] MQOM 3.0 Correlated-Trees Flagship: All 4 Honest 000103 Regimes (2*nu=8 => 64x in Q^2)"
    )
    log_lines.append(
        "  Pinned upstream: 000008/tex/app-simulators.tex:157,178-179 (nu=4 => 2*nu=8 QPGOW/cipher query), "
        "000103/tex/walk.tex:19,42 & segments.tex:26,31,35"
    )
    mqom_ct = {}
    for K in (20, 32, 64):
        qp = 2.0**K
        pref = 20 * (K + 3) ** 2
        extra_mqom = lambda q, pref=pref, qp=qp: pref * (qp + 3.0) * 16.0 * ((q + qp) ** 2) / (2.0**256)

        # Baseline: Naive AHU O2H (measures 1 query => P_QPGOW(q) = 64*q^2/2^128)
        bnd_ahu = lambda q, pref=pref, ex=extra_mqom: pref * 2.0 * q * math.sqrt(64.0 * q * q / N) + ex(q)

        # Regime 1: Clock O2H Detection (000103 l:walk: 31, Decision-QPGOW, 8q QPGOW => 64*64=4096, stream 32 => 31*4128=127968, QRAM)
        bnd_clk_det = lambda q, pref=pref, qp=qp, ex=extra_mqom: (
            pref * (127968.0 * q * q / N + 31.0 * qp * (2.0**-109)) + ex(q)
        )

        # Regime 2: Clock O2H Search (000103 thm:find: 12*ceil(lg q)+50, Search-QPGOW verbatim, 8q QPGOW, QRAM)
        def bnd_clk_src(q, pref=pref, qp=qp, ex=extra_mqom):
            loss = 12 * max(1, math.ceil(math.log2(q))) + 50
            return pref * (loss * 4128.0 * q * q / N + loss * qp * (2.0**-109)) + ex(q)

        # Regime 3: Zero-QRAM AmplifiedSegment Detection (000103 cor:segments: 25*q^(2/3), 24q QPGOW => 64*576+32*9=37152, + 25*qp*2^-109)
        bnd_seg_det = lambda q, pref=pref, qp=qp, ex=extra_mqom: (
            pref * (25.0 * (q ** (2.0 / 3.0)) * 37152.0 * q * q / N + 25.0 * qp * (2.0**-109)) + ex(q)
        )

        # Regime 4: Zero-QRAM AmplifiedSegment Extraction (000103 rem:extract: 25*q^(2/3), 48q QPGOW => 64*2304+32*36=148608, + 25*qp*2^-109)
        bnd_seg_ext = lambda q, pref=pref, qp=qp, ex=extra_mqom: (
            pref * (25.0 * (q ** (2.0 / 3.0)) * 148608.0 * q * q / N + 25.0 * qp * (2.0**-109)) + ex(q)
        )

        r_ahu_half, x_ahu_half = reach_thresh(bnd_ahu, 0.5)
        r_ahu_1, x_ahu_1 = reach_thresh(bnd_ahu, 1.0)
        r_cd_half, x_cd_half = reach_thresh(bnd_clk_det, 0.5)
        r_cd_1, x_cd_1 = reach_thresh(bnd_clk_det, 1.0)
        r_cs_half, x_cs_half = reach_thresh(bnd_clk_src, 0.5)
        r_cs_1, x_cs_1 = reach_thresh(bnd_clk_src, 1.0)
        r_sd_half, x_sd_half = reach_thresh(bnd_seg_det, 0.5)
        r_sd_1, x_sd_1 = reach_thresh(bnd_seg_det, 1.0)
        r_se_half, x_se_half = reach_thresh(bnd_seg_ext, 0.5)
        r_se_1, x_se_1 = reach_thresh(bnd_seg_ext, 1.0)

        # Exact assertions matching Lean certificates
        if K == 20:
            assert bnd_ahu(2.0**24) > 1.0
            assert r_cd_half == 48 and r_cs_half == 46 and r_sd_half == 35 and r_se_half == 34
        elif K == 32:
            assert bnd_ahu(2.0**23) > 1.0
            assert r_cd_half == 47 and r_cs_half == 45 and r_sd_half == 34 and r_se_half == 33
        elif K == 64:
            assert bnd_ahu(2.0**22) > 1.0
            assert r_cd_half == 46 and r_cs_half == 44 and r_sd_half == 34 and r_se_half == 33

        mqom_ct[f"2^{K}"] = {
            "naive_ahu_safe_lt_half": r_ahu_half,
            "naive_ahu_cross_1": round(x_ahu_1, 2),
            "clock_det_31_8q_safe_lt_half": r_cd_half,
            "clock_det_31_8q_cross_half": round(x_cd_half, 2),
            "clock_det_31_8q_cross_1": round(x_cd_1, 2),
            "clock_det_gain_bits": round(x_cd_1 - x_ahu_1, 2),
            "clock_src_thmfind_8q_safe_lt_half": r_cs_half,
            "clock_src_thmfind_8q_cross_half": round(x_cs_half, 2),
            "clock_src_thmfind_8q_cross_1": round(x_cs_1, 2),
            "clock_src_gain_bits": round(x_cs_1 - x_ahu_1, 2),
            "ampseg_det_24q_safe_lt_half": r_sd_half,
            "ampseg_det_24q_cross_half": round(x_sd_half, 2),
            "ampseg_det_24q_cross_1": round(x_sd_1, 2),
            "ampseg_det_gain_bits": round(x_sd_1 - x_ahu_1, 2),
            "ampseg_ext_48q_safe_lt_half": r_se_half,
            "ampseg_ext_48q_cross_half": round(x_se_half, 2),
            "ampseg_ext_48q_cross_1": round(x_se_1, 2),
            "ampseg_ext_gain_bits": round(x_se_1 - x_ahu_1, 2),
        }
        log_lines.append(
            f"  qp=2^{K}: AHU(<1/2@2^{r_ahu_half}, <1@2^{x_ahu_1:5.2f}) | "
            f"ClkDet(31,8q): 2^{r_cd_half} (+{x_cd_1 - x_ahu_1:4.1f}b) | "
            f"ClkSrc(12lg+50,8q): 2^{r_cs_half} (+{x_cs_1 - x_ahu_1:4.1f}b) | "
            f"SegDet(24q): 2^{r_sd_half} (+{x_sd_1 - x_ahu_1:4.1f}b) | "
            f"SegExt(48q): 2^{r_se_half} (+{x_se_1 - x_ahu_1:4.1f}b)"
        )
    sel_results["MQOM 3.0 correlated-trees"] = mqom_ct
    out["selection_signatures_qrom"] = sel_results

    # -------------------------------------------------------------------------
    # 1D. 000094 SHAKE256/KMAC MPC Stream Upgrade (30*theta, c=256 & c=512, seed search)
    # -------------------------------------------------------------------------
    log_lines.append(
        "\n[1.5] 000094 SHAKE256 MPC Stream Upgrade (30*theta, Joint c=256 vs Indep c=512, & Seed Search)"
    )
    log_lines.append(
        "  Pinned upstream: 000006/potluck/tex/app-mpc.tex:189, app-mpc-shamir.tex:111, "
        "000094/tex/hashing.tex:44 (30*theta), 72 (cor:multirate joint c=256)"
    )
    runs = (1 << 32) + 1
    mpc_cases = [
        ("3-party (2-of-3, 1 hidden stream)", 1, 1 << 55, 44),
        ("3-of-5 (55 streams, 2^21 blk)", 55, 55 * runs * (1 << 21), 41),
        ("11-of-21 (861 streams, 2^21 blk)", 861, 861 * runs * (1 << 21), 39),
        ("15-seeded (6870 streams, 2^23 blk)", 6870, 6870 * runs * (1 << 23), 38),
        ("63-dealt (7875 streams, 2^23 blk)", 7875, 7875 * runs * (1 << 23), 38),
    ]
    mpc_out = {}
    for label, m_streams, c_other, expected_r in mpc_cases:
        val_r = Fraction(m_streams * runs * (64 * (1 << (2 * expected_r)) + 8 * c_other), 1 << 128)
        val_r1 = Fraction(m_streams * runs * (64 * (1 << (2 * (expected_r + 1))) + 8 * c_other), 1 << 128)
        assert val_r < Fraction(1, 2)
        assert val_r1 >= Fraction(1, 2)
        mpc_out[label] = {
            "aes_ctr_ceiling_log2_q": expected_r,
            "val_at_ceiling": float(val_r),
            "val_at_ceiling_plus_1": float(val_r1),
        }
        log_lines.append(
            f"  AES-CTR {label:36s}: max q=2^{expected_r} "
            f"(val={float(val_r):.4f} < 1/2; at 2^{expected_r+1}: {float(val_r1):.4f} >= 1/2)"
        )
    # Ideal-world QROM seed search: 8 * (3*T)^2 / 2^{|seed|}
    seed128_55 = 8.0 * (3.0 * (2.0**55)) ** 2 / (2.0**128)
    seed128_61 = 8.0 * (3.0 * (2.0**61)) ** 2 / (2.0**128)
    seed256_55 = 8.0 * (3.0 * (2.0**55)) ** 2 / (2.0**256)
    seed256_77 = 8.0 * (3.0 * (2.0**77)) ** 2 / (2.0**256)
    assert seed128_61 > 1.0
    assert seed256_55 < 2.0**-139
    assert seed256_77 < 2.0**-95

    # 000094 distinguishing advantage 30*theta for BOTH c=256 (joint Keccak-f[1600]) and c=512 (indep perm)
    shake256_c256_55 = 30.0 * (2.0**55) * math.sqrt((2.0**55 + 4.0) / (2.0**256))
    shake256_c256_77 = 30.0 * (2.0**77) * math.sqrt((2.0**77 + 4.0) / (2.0**256))
    shake256_c512_55 = 30.0 * (2.0**55) * math.sqrt((2.0**55 + 4.0) / (2.0**512))
    shake256_c512_77 = 30.0 * (2.0**77) * math.sqrt((2.0**77 + 4.0) / (2.0**512))
    assert shake256_c256_55 < 2.0**-40
    assert shake256_c256_77 < 2.0**-7
    assert shake256_c512_55 < 2.0**-168
    assert shake256_c512_77 < 2.0**-135

    mpc_out["ideal_seed_search_128b_T55_log2"] = round(math.log2(seed128_55), 2)
    mpc_out["ideal_seed_search_128b_T61_log2"] = round(math.log2(seed128_61), 2)
    mpc_out["ideal_seed_search_256b_T55_log2"] = round(math.log2(seed256_55), 2)
    mpc_out["ideal_seed_search_256b_T77_log2"] = round(math.log2(seed256_77), 2)
    mpc_out["000094_joint_c256_30theta_q55_log2"] = round(math.log2(shake256_c256_55), 2)
    mpc_out["000094_joint_c256_30theta_q77_log2"] = round(math.log2(shake256_c256_77), 2)
    mpc_out["000094_indep_c512_30theta_q55_log2"] = round(math.log2(shake256_c512_55), 2)
    mpc_out["000094_indep_c512_30theta_q77_log2"] = round(math.log2(shake256_c512_77), 2)
    log_lines.append(
        f"  Ideal-world seed search 8(3T)^2/2^|seed|: "
        f"128-bit seeds -> 2^{math.log2(seed128_55):.2f} (T=2^55), 2^{math.log2(seed128_61):+.2f} > 1 at T=2^61 (VACUOUS!); "
        f"widened 256-bit seeds -> 2^{math.log2(seed256_55):.2f} (T=2^55), 2^{math.log2(seed256_77):.2f} (T=2^77)"
    )
    log_lines.append(
        f"  Regime A — Joint Keccak-f[1600] w/ SHAKE128 (c=256, 30*theta, 256b seeds): "
        f"q=2^55 -> 2^{math.log2(shake256_c256_55):.2f}, q_tot=2^77 -> 2^{math.log2(shake256_c256_77):.2f}"
    )
    log_lines.append(
        f"  Regime B — Independent perm / SHAKE256-only (c=512, 30*theta, 256b seeds): "
        f"q=2^55 -> 2^{math.log2(shake256_c512_55):.2f}, q_tot=2^77 -> 2^{math.log2(shake256_c512_77):.2f}"
    )
    out["mpc_stream_upgrade"] = mpc_out
    return out


# =============================================================================
# Part 2: Complex Hilbert-Space Compressed-Oracle Simulation (F_4, F_8, F_16)
# =============================================================================

def build_csto_single_slot(q: int, y_hat: int) -> np.ndarray:
    """
    Build the exact (q+1) x (q+1) unitary compressed standard oracle matrix
    cStO_{y_hat} = StdDecomp @ PhO_{y_hat} @ StdDecomp
    on basis {|0>, ..., |q-1>, |bot>} (index q is |bot>) for y_hat in {0, ..., q-1}.
    """
    dim = q + 1
    u = np.zeros(dim, dtype=np.complex128)
    u[:q] = 1.0 / math.sqrt(q)
    bot = np.zeros(dim, dtype=np.complex128)
    bot[q] = 1.0

    # StdDecomp swaps |bot> <-> |u> and is identity on span(|bot>, |u>)^perp
    diff = u - bot
    std_decomp = np.eye(dim, dtype=np.complex128) - np.outer(diff, diff.conj())

    # PhO_{y_hat}: phase (-1)^popcount(y & y_hat) on |y>, identity on |bot>
    phases = np.ones(dim, dtype=np.complex128)
    for y in range(q):
        if (y & y_hat).bit_count() & 1:
            phases[y] = -1.0
    pho = np.diag(phases)

    M = std_decomp @ pho @ std_decomp
    # Verify exact unitarity
    err_u = np.linalg.norm(M.conj().T @ M - np.eye(dim))
    assert err_u < 1e-13, f"cStO not unitary: {err_u}"
    return M


def apply_single_slot_to_tensor(state: np.ndarray, slot: int, M: np.ndarray) -> np.ndarray:
    """Apply (q+1)x(q+1) operator M to axis `slot` of a state tensor of shape (q+1, ..., q+1)."""
    # tensordot contracts axis 1 of M with axis `slot` of state, then moves axis 0 to `slot`
    res = np.tensordot(M, state, axes=([1], [slot]))
    return np.moveaxis(res, 0, slot)


def part2_hilbert_compressed_oracle_sim(log_lines: List[str]) -> Dict:
    log_lines.append("\n" + "=" * 78)
    log_lines.append("PART 2: COMPLEX HILBERT-SPACE COMPRESSED-ORACLE SIMULATION (F_4, F_8, F_16)")
    log_lines.append("=" * 78)
    rng = np.random.default_rng(20261223)
    sim_out: Dict = {}

    for field_name, F, num_slots, T_steps in [
        ("F_4", GF4, 3, 6),
        ("F_8", GF8, 3, 6),
        ("F_16", GF16, 3, 6),
    ]:
        q = F.q
        p_bound = 2.0 / q
        c_bound = math.sqrt(6.0 * p_bound)

        # 2.1 Exhaustive root-count verification on ALL distinct deg-<=2 polynomial pairs
        # (For F_16, 16^3 = 4096 polynomials => test all nonzero difference polynomials 4095!)
        max_roots = 0
        for c0 in range(q):
            for c1 in range(q):
                for c2 in range(q):
                    if c0 == 0 and c1 == 0 and c2 == 0:
                        continue
                    roots = sum(1 for x in range(q) if F.eval_deg2((c0, c1, c2), x) == 0)
                    if roots > max_roots:
                        max_roots = roots
        assert max_roots == 2, f"Expected max 2 roots in {field_name}, got {max_roots}"

        # 2.2 Exact operator-norm verification ||P_L cStO_{y_hat} (I - P_L)||_2 <= sqrt(6*p)
        csto_ops = [build_csto_single_slot(q, yh) for yh in range(q)]
        max_op_norm = 0.0
        for yh in range(1, q):
            M = csto_ops[yh]
            # Check all subsets L of size 2 (and size 1)
            for y1 in range(q):
                for y2 in range(y1 + 1, q):
                    P_L = np.zeros((q + 1, q + 1), dtype=np.complex128)
                    P_L[y1, y1] = 1.0
                    P_L[y2, y2] = 1.0
                    Q_L = np.eye(q + 1, dtype=np.complex128) - P_L
                    sv = np.linalg.svd(P_L @ M @ Q_L, compute_uv=False)[0]
                    if sv > max_op_norm:
                        max_op_norm = float(sv)
        assert max_op_norm <= c_bound + 1e-12, f"Op norm {max_op_norm} > sqrt(6p)={c_bound}"

        # 2.3 Full complex Hilbert-space compressed-oracle evolution on `num_slots` distinct
        #     inputs z_0, ..., z_{num_slots-1} with distinct deg-<=2 polynomials phi_{z_i}!
        #     Database Hilbert space: H_D = (C^{q+1})^{\otimes num_slots}, dim = (q+1)^num_slots
        #     Adversary query registers: |i> in C^{num_slots} (slot choice) x |y_hat> in C^q
        #     To test BOTH random and adversarial Grover-like attacks, we include an explicit
        #     adversary workspace |i, y_hat> and apply full unitaries U_t on (i, y_hat) between
        #     compressed-oracle queries cO = sum_{i, y_hat} |i, y_hat><i, y_hat| \otimes cStO^{(i)}_{y_hat}!
        poly_inputs = [(0, 1, 0), (1, 0, 1), (0, 1, 1)]  # 3 distinct deg-<=2 polynomials
        target_phi = (1, 1, 0)                            # distinct target polynomial phi != phi_{z_i}
        assert target_phi not in poly_inputs

        # Precompute meeting sets L_i = {y in F_q : phi_{z_i}(y) == target_phi(y)}
        meet_sets = []
        for pz in poly_inputs:
            L = {y for y in range(q) if F.eval_deg2(pz, y) == F.eval_deg2(target_phi, y)}
            assert len(L) <= 2
            meet_sets.append(L)

        # Build indicator masks on database tensor (shape (q+1, q+1, q+1)):
        # - N_phi(D) in {0, 1, 2, 3}: count of slots i with D[i] in meet_sets[i]
        # - Win(D) in {False, True}: exists i < j with D[i] == D[j] = y < q AND phi_{z_i}(y) == phi_{z_j}(y)
        grid = np.indices((q + 1,) * num_slots)
        n_phi = np.zeros((q + 1,) * num_slots, dtype=np.int32)
        for slot_idx in range(num_slots):
            slot_vals = grid[slot_idx]
            mask = np.zeros_like(slot_vals, dtype=bool)
            for y in meet_sets[slot_idx]:
                mask |= (slot_vals == y)
            n_phi += mask.astype(np.int32)

        win_mask = np.zeros((q + 1,) * num_slots, dtype=bool)
        for i in range(num_slots):
            for j in range(i + 1, num_slots):
                agree_y = [y for y in range(q) if F.eval_deg2(poly_inputs[i], y) == F.eval_deg2(poly_inputs[j], y)]
                for y in agree_y:
                    win_mask |= (grid[i] == y) & (grid[j] == y)

        # Adversary state tensor: shape (num_slots, q, q+1, q+1, q+1)
        # where axis 0 = slot i, axis 1 = y_hat, axes 2..4 = compressed oracle database D!
        adv_dim = num_slots * q
        db_shape = (q + 1,) * num_slots

        # Run TWO adversaries: (A) Haar-random unitaries, (B) Grover-like diffusion/phase adversary
        # specifically amplifying query amplitudes on all slots in superposition!
        max_ratio_pascal_k0 = 0.0
        max_ratio_pascal_kge1 = 0.0
        max_win_prob = 0.0
        max_hockey_ratio = 0.0
        step_logs = []

        for strategy in ("haar_random", "grover_diffuser"):
            psi = np.zeros((num_slots, q) + db_shape, dtype=np.complex128)
            # Initial state: uniform over (i, y_hat != 0), empty database |bot, bot, bot>
            for i in range(num_slots):
                for yh in range(1, q):
                    psi[(i, yh) + (q,) * num_slots] = 1.0 / math.sqrt(num_slots * (q - 1))
            assert abs(np.linalg.norm(psi) - 1.0) < 1e-13

            # Also track clean state phi_t with m = 2 (projecting out N_phi >= 2 & Win at each step)
            m_thresh = 2
            clean_mask = (n_phi < m_thresh) & (~win_mask)
            phi_clean = psi.copy()
            hockey_sum = 0.0

            # Precompute a Grover diffuser on the adversary's (i, y_hat) register
            s_vec = np.zeros(adv_dim, dtype=np.complex128)
            for i in range(num_slots):
                for yh in range(1, q):
                    s_vec[i * q + yh] = 1.0 / math.sqrt(num_slots * (q - 1))
            U_grover = 2.0 * np.outer(s_vec, s_vec.conj()) - np.eye(adv_dim, dtype=np.complex128)

            for t in range(1, T_steps + 1):
                # 1) Apply compressed oracle cO to both psi and phi_clean
                new_psi = np.zeros_like(psi)
                new_phi = np.zeros_like(phi_clean)
                for i in range(num_slots):
                    for yh in range(q):
                        M = csto_ops[yh]
                        new_psi[i, yh] = apply_single_slot_to_tensor(psi[i, yh], i, M)
                        new_phi[i, yh] = apply_single_slot_to_tensor(phi_clean[i, yh], i, M)
                psi = new_psi
                # Measure heavy-entry amplitude ||P_{>=m, phi} cO phi_{t-1}|| before projecting out
                heavy_entry = float(np.linalg.norm(new_phi[:, :, n_phi >= m_thresh]))
                hockey_sum += heavy_entry

                # 2) Apply adversary unitary U_t on (i, y_hat) register (commutes with database!)
                if strategy == "haar_random":
                    Z = rng.normal(size=(adv_dim, adv_dim)) + 1j * rng.normal(size=(adv_dim, adv_dim))
                    Q_mat, R_mat = np.linalg.qr(Z)
                    diag_ph = np.diag(R_mat) / np.abs(np.diag(R_mat))
                    U_t = Q_mat * diag_ph
                else:
                    # Alternate Grover diffuser with slot-cycling phase shift
                    ph_vec = np.exp(1j * np.pi * ((np.arange(adv_dim) + t) % 2))
                    U_t = U_grover @ np.diag(ph_vec)

                psi = np.tensordot(U_t, psi.reshape((adv_dim,) + db_shape), axes=([1], [0])).reshape(
                    (num_slots, q) + db_shape
                )
                assert abs(np.linalg.norm(psi) - 1.0) < 1e-12

                phi_clean = np.tensordot(
                    U_t, new_phi.reshape((adv_dim,) + db_shape), axes=([1], [0])
                ).reshape((num_slots, q) + db_shape)
                phi_clean[:, :, ~clean_mask] = 0.0

                # 3) Check Pascal amplitude bound ||P_{>=k, phi} psi_t|| <= C(t, k) * (6p)^{k/2}
                #    for ALL k in {0, 1, 2, 3}!
                for k in range(num_slots + 1):
                    amp_k = float(np.linalg.norm(psi[:, :, n_phi >= k]))
                    pascal_ub = math.comb(t, k) * (c_bound ** k)
                    assert amp_k <= pascal_ub + 1e-11, (
                        f"Pascal violation in {field_name} ({strategy}) t={t}, k={k}: "
                        f"{amp_k} > {pascal_ub}"
                    )
                    if pascal_ub > 0:
                        if k == 0:
                            max_ratio_pascal_k0 = max(max_ratio_pascal_k0, amp_k / pascal_ub)
                        else:
                            max_ratio_pascal_kge1 = max(max_ratio_pascal_kge1, amp_k / pascal_ub)

                # 4) Check winning probability ||P_Win psi_t||^2 against our theorem bound!
                win_amp = float(np.linalg.norm(psi[:, :, win_mask]))
                win_prob = win_amp ** 2
                max_win_prob = max(max_win_prob, win_prob)
                # Theorem bound for this instance with m_thresh = 2 (sum over all 3 slots):
                # ||P_Win psi_t|| <= t * sqrt(6*(m-1)/q) + hockey_bound
                # Note: here we compare directly against t * sqrt(6*(m-1)/q) + C(t, m) * c^m
                # (for a single fixed target; with 3 inputs, total heavy union is over the <= 3
                # distinct polynomials in play: 3 * C(t, 2) * (6p))!
                thm_amp_ub = t * math.sqrt(6.0 * (m_thresh - 1) / q) + num_slots * math.comb(t, m_thresh) * (c_bound ** m_thresh)
                assert win_amp <= thm_amp_ub + 1e-11, f"Win bound violated: {win_amp} > {thm_amp_ub}"

                if t == T_steps:
                    hockey_ub = math.comb(T_steps, m_thresh) * (c_bound ** m_thresh)
                    assert hockey_sum <= hockey_ub + 1e-11, (
                        f"Hockey-stick violation: {hockey_sum} > {hockey_ub}"
                    )
                    max_hockey_ratio = max(max_hockey_ratio, hockey_sum / hockey_ub)
                    step_logs.append(
                        f"{strategy}: win_prob={win_prob:.5f} (amp={win_amp:.4f} <= thm {thm_amp_ub:.4f}), "
                        f"hockey={hockey_sum:.4f} <= {hockey_ub:.4f}"
                    )

        sim_out[field_name] = {
            "field_size": q,
            "max_deg2_roots": max_roots,
            "p_bound": p_bound,
            "sqrt_6p": round(c_bound, 6),
            "exact_max_csto_op_norm": round(max_op_norm, 6),
            "hilbert_dim": num_slots * q * ((q + 1) ** num_slots),
            "T_steps": T_steps,
            "max_pascal_ratio_k0": round(max_ratio_pascal_k0, 6),
            "max_pascal_ratio_k_ge_1": round(max_ratio_pascal_kge1, 6),
            "max_hockey_ratio": round(max_hockey_ratio, 6),
            "max_win_prob": round(max_win_prob, 6),
            "all_bounds_passed": True,
        }
        log_lines.append(
            f"  {field_name:4s} (dim={num_slots*q*((q+1)**num_slots):6d}, p=2/{q:2d}, sqrt(6p)={c_bound:.4f}, "
            f"exact ||P_L cStO Q_L||={max_op_norm:.4f} <= sqrt(6p)):"
        )
        log_lines.append(
            f"    max Pascal ratio (k>=1): ||P_{{>=k}} psi_t|| / (C(t,k)(6p)^(k/2)) = "
            f"{max_ratio_pascal_kge1:.4f} <= 1.0 (k=0: {max_ratio_pascal_k0:.4f}) | "
            f"max Hockey-Stick ratio = {max_hockey_ratio:.4f} <= 1.0"
        )
        for sl in step_logs:
            log_lines.append(f"    {sl}")

    return sim_out


# =============================================================================
# Part 3: Complex Statevector Simulation of Adaptive Two-Message Backward-
#         Teleportation Counterexample on Deterministic FAEST (rho = 0^lam)
# =============================================================================

def part3_backward_teleportation_sim(log_lines: List[str]) -> Dict:
    log_lines.append("\n" + "=" * 78)
    log_lines.append("PART 3: ADAPTIVE TWO-MESSAGE BACKWARD-TELEPORTATION ON DETERMINISTIC FAEST")
    log_lines.append("=" * 78)
    log_lines.append(
        "  Pinned upstream: 000006/faest-v3-security/tex/qrom.tex:144-149, 233-255 "
        "(G_0 -> G_1 H_3 extraction vs G_1 -> G_2 adaptive-message H_2^3 reprogramming & thm:secret-rho)"
    )

    # Full complex Hilbert space: query-input register C^8 (|0> = dummy, |1>..|7> = candidate adaptive B_2)
    # tensor oracle-output register C^8 => 64-dim complex Hilbert space!
    N_in = 8
    N_out = 8
    dim = N_in * N_out

    # Random oracle H_2^3 : {0..7} -> {0..7} (before signing at t=0, adaptive msg_2 = f(sigma_1) is unknown!)
    rng = np.random.default_rng(777)
    H23 = rng.integers(0, N_out, size=N_in)

    # Build unitary XOR oracle O_{H23} on C^{N_in} x C^{N_out}: |x, y> -> |x, y xor H23(x)>
    O_H23 = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(N_in):
        for y in range(N_out):
            O_H23[x * N_out + (y ^ int(H23[x])), x * N_out + y] = 1.0
    assert np.linalg.norm(O_H23.conj().T @ O_H23 - np.eye(dim)) < 1e-14

    max_err_fwd0 = 0.0
    max_err_win = 0.0
    max_err_bwd1 = 0.0

    # Adaptive two-message experiment:
    #   Step 1 (t=0): Adversary queries H_2^3 on |0_dummy, 0> (zero weight on adaptive target B_2).
    #   Step 2: Adversary calls sigma_1 = O_Sign(msg_1; rho=0^lam) and adaptively picks msg_2 = f(sigma_1),
    #           so pre-programming H_2^3(B_2) at t=0 is impossible (msg_2 depends on sigma_1!).
    #   Step 3: Adversary calls sigma_2 = O_Sign(msg_2; rho=0^lam), observing target block B_2 in {1..7}.
    #   Step 4: Conditioned on classical B_2, U_2 = H_2 on span{|0, H23(0)>, |B_2, H23(0)>} -> win prob 1/2.
    #   Step 5-7: Backward pass applies Z_win then U_2^dagger, teleporting prob 1.0 onto |B_2> at t=0,
    #             breaking composition of backward-running 000103 on G_0->G_1 (H_3) with adaptive H_2^3
    #             reprogramming in G_1->G_2 (even though G_5 simulates O_Sign reversibly via deferred measurement!).
    for sigma1_tag in range(1, N_in):
        # Deterministic adaptive message choice msg_2 = f(sigma_1) maps sigma1_tag -> target B_2 in {1..7}
        B2 = sigma1_tag

        # Step 1: Initial state at t = 0: |0_dummy, 0>
        psi_0 = np.zeros(dim, dtype=np.complex128)
        psi_0[0 * N_out + 0] = 1.0

        # Step 2: Check forward query probability on adaptive target block |B_2> at t = 0
        P_B2 = np.zeros((dim, dim), dtype=np.complex128)
        for y in range(N_out):
            P_B2[B2 * N_out + y, B2 * N_out + y] = 1.0
        pr_fwd_B2_t0 = float(np.real(np.vdot(psi_0, P_B2 @ psi_0)))
        max_err_fwd0 = max(max_err_fwd0, abs(pr_fwd_B2_t0 - 0.0))

        # Apply forward oracle O_{H23} at t = 0: |0, 0> -> |0, H23(0)>
        psi_1 = O_H23 @ psi_0

        # Steps 3-4: After observing sigma_1 = O_Sign(msg_1) and sigma_2 = O_Sign(msg_2 = f(sigma_1)),
        #            apply U_2(B_2) = H_2 on span{|0, H23(0)>, |B_2, H23(0)>}
        y0 = int(H23[0])
        idx_0 = 0 * N_out + y0
        idx_B2 = B2 * N_out + y0
        U_2 = np.eye(dim, dtype=np.complex128)
        s2 = 1.0 / math.sqrt(2.0)
        U_2[idx_0, idx_0] = s2
        U_2[idx_0, idx_B2] = s2
        U_2[idx_B2, idx_0] = s2
        U_2[idx_B2, idx_B2] = -s2
        assert np.linalg.norm(U_2.conj().T @ U_2 - np.eye(dim)) < 1e-14

        psi_end = U_2 @ psi_1
        pr_fwd_win = float(np.real(np.vdot(psi_end, P_B2 @ psi_end)))
        max_err_win = max(max_err_win, abs(pr_fwd_win - 0.5))

        # Step 5: End-of-circuit phase flip Z_win = I - 2 * P_B2 (000103 backward pass reflection)
        Z_win = np.eye(dim, dtype=np.complex128) - 2.0 * P_B2
        assert np.linalg.norm(Z_win.conj().T @ Z_win - np.eye(dim)) < 1e-14

        # Step 6: Backward unitary U_2^\dagger (holding classical adaptive transcript B_2 fixed)
        psi_bwd_pre_oracle = U_2.conj().T @ Z_win @ psi_end

        # Step 7: Backward pass arrives at t = 0 oracle query O_{H23}^\dagger with prob 1 on |B_2>!
        pr_bwd_B2_t0 = float(np.real(np.vdot(psi_bwd_pre_oracle, P_B2 @ psi_bwd_pre_oracle)))
        max_err_bwd1 = max(max_err_bwd1, abs(pr_bwd_B2_t0 - 1.0))

    assert max_err_fwd0 < 1e-15
    assert max_err_win < 1e-15
    assert max_err_bwd1 < 1e-15

    # Also verify thm:secret-rho term at lam = 128, q_3 = 2^50
    secret_rho_term = 8.0 * ((2.0**50) ** 2) / (2.0**128)
    assert abs(secret_rho_term - 2.0**-25) < 1e-18

    res = {
        "hilbert_dim": dim,
        "adaptive_targets_tested": N_in - 1,
        "pr_fwd_B2_at_t0": 0.0,
        "max_err_fwd_t0": max_err_fwd0,
        "pr_fwd_win": 0.5,
        "max_err_fwd_win": max_err_win,
        "pr_bwd_B2_at_t0": 1.0,
        "max_err_bwd_t0": max_err_bwd1,
        "secret_rho_term_at_2_50": secret_rho_term,
        "secret_rho_log2": round(math.log2(secret_rho_term), 2),
    }
    log_lines.append(
        f"  Tested all {N_in - 1} adaptive targets B_2 = B(O_Sign(f(sigma_1))) in {dim}-dim complex Hilbert space:"
    )
    log_lines.append(f"    Pr_fwd[H_2^3(B_2) queried at t=0] = 0.000000000000 (max err {max_err_fwd0:.2e})")
    log_lines.append(f"    Pr_fwd[accept / win]              = 0.500000000000 (max err {max_err_win:.2e})")
    log_lines.append(f"    Pr_bwd[H_2^3(B_2) queried at t=0] = 1.000000000000 (max err {max_err_bwd1:.2e} < 1e-15!)")
    log_lines.append(
        f"  thm:secret-rho (independent stored s): 8*(2^50)^2/2^128 = 2^{math.log2(secret_rho_term):.1f} -> clean lift to 2^50!"
    )
    return res


# =============================================================================
# Part 4: Form-(T) XOR Decoy, Form-(V) F_2^{144 x 384} Kernel, & Phi_sharp
# =============================================================================

def gf2_rref_and_kernel(M: np.ndarray) -> Tuple[int, np.ndarray]:
    """
    Exact Gaussian elimination over F_2 for a binary matrix M of shape (m, n).
    Returns (rank, kernel_basis) where kernel_basis has shape (n - rank, n) over {0, 1}.
    """
    A = (M.copy().astype(np.uint8)) & 1
    m, n = A.shape
    pivots: List[int] = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = None
        for r in range(row, m):
            if A[r, col]:
                piv = r
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        # Eliminate all other rows (RREF)
        mask = A[:, col].astype(bool)
        mask[row] = False
        if np.any(mask):
            A[mask] ^= A[row]
        pivots.append(col)
        row += 1

    rank = len(pivots)
    pivot_set = set(pivots)
    free_cols = [c for c in range(n) if c not in pivot_set]
    basis = np.zeros((len(free_cols), n), dtype=np.uint8)
    for b_idx, fc in enumerate(free_cols):
        basis[b_idx, fc] = 1
        for r_idx, pc in enumerate(pivots):
            if A[r_idx, fc]:
                basis[b_idx, pc] = 1
    return rank, basis


def part4_decoys_and_phi_sharp(log_lines: List[str]) -> Dict:
    log_lines.append("\n" + "=" * 78)
    log_lines.append("PART 4: FORM-(T) DECOY, FORM-(V) F_2 KERNEL (144x384), & PHI_SHARP")
    log_lines.append("=" * 78)
    rng = np.random.default_rng(424242)

    # 4.1 Form-(T) Zero-Algebra Decoy Invariance (MQOM 3.0 fast: 2 hidden reps x 16 bytes in GF(2^8))
    n_formT_trials = 100
    N_leaves = 256
    rho = 16
    for _ in range(n_formT_trials):
        # Two hidden repetitions, each with N=256 leaves of rho=16 GF(2^8) bytes
        v_streams = rng.integers(0, 256, size=(2, N_leaves, rho), dtype=np.uint16)
        w_streams = rng.integers(0, 256, size=(2, N_leaves, rho), dtype=np.uint16)
        # Distinct challenges i*, i** differing in both hidden reps
        i_star = [int(rng.integers(0, N_leaves)), int(rng.integers(0, N_leaves))]
        i_dstar = [
            (i_star[0] + int(rng.integers(1, N_leaves))) % N_leaves,
            (i_star[1] + int(rng.integers(1, N_leaves))) % N_leaves,
        ]
        # Random 256-bit decoy shift xi (2 x 16 bytes)
        xi = rng.integers(0, 256, size=(2, rho), dtype=np.uint16)

        # Run 1: add xi at i* ; Run 2: add xi at i**
        v1 = v_streams.copy()
        v2 = v_streams.copy()
        for e in range(2):
            v1[e, i_star[e]] ^= xi[e]
            v2[e, i_dstar[e]] ^= xi[e]

        # Check (1) w_streams (hence pub, Delta_w, Gamma_e, P_e) untouched -> identical!
        # Check (2) alpha_{e, 1} = sum_i v_{e, i} identical between Run 1 and Run 2!
        # Check (3) alpha_{e, 0} = sum_i omega_i * v_{e, i} shifts by (omega_{i*} ^ omega_{i**}) * xi!
        for e in range(2):
            a1_run1 = np.bitwise_xor.reduce(v1[e], axis=0)
            a1_run2 = np.bitwise_xor.reduce(v2[e], axis=0)
            assert np.array_equal(a1_run1, a1_run2), "Form-(T) alpha_1 mismatch!"

            # Compute alpha_0 in GF(2^8) with public points omega_i = i
            a0_diff_actual = np.zeros(rho, dtype=np.uint16)
            delta_omega = i_star[e] ^ i_dstar[e]
            assert delta_omega != 0
            a0_diff_expected = np.zeros(rho, dtype=np.uint16)
            for c in range(rho):
                s1 = 0
                s2 = 0
                for idx in range(N_leaves):
                    s1 ^= GF256.mul(idx, int(v1[e, idx, c]))
                    s2 ^= GF256.mul(idx, int(v2[e, idx, c]))
                a0_diff_actual[c] = s1 ^ s2
                a0_diff_expected[c] = GF256.mul(delta_omega, int(xi[e, c]))
            assert np.array_equal(a0_diff_actual, a0_diff_expected), "Form-(T) alpha_0 shift mismatch!"

    log_lines.append(
        f"  [4.1] Form-(T) MQOM 3.0 (kappa=256): {n_formT_trials}/{n_formT_trials} trials verified "
        f"(pub invariant, alpha_1 invariant, alpha_0 exact bijective shift (w_i* ^ w_i**)*xi)"
    )

    # 4.2 Form-(V) SDitH 3.0 Concrete F_2^{144 x 384} Kernel Dimension & F_{2^128} pub Invariance
    n_formV_trials = 25
    ranks: List[int] = []
    nullities: List[int] = []
    for trial in range(n_formV_trials):
        if trial == 0:
            # Deliberately rank-deficient edge case (rank <= 100)
            L_mat = rng.integers(0, 2, size=(144, 100), dtype=np.uint8)
            R_mat = rng.integers(0, 2, size=(100, 384), dtype=np.uint8)
            M_rnd = (L_mat @ R_mat) & 1
        else:
            M_rnd = rng.integers(0, 2, size=(144, 384), dtype=np.uint8)
        rk, ker_basis = gf2_rref_and_kernel(M_rnd)
        nullity = ker_basis.shape[0]
        assert rk <= 144
        assert rk + nullity == 384
        assert nullity >= 240, f"Kernel dim {nullity} < 240!"
        # Verify EVERY basis vector lies in ker(M_rnd)
        prod = (M_rnd.astype(np.int32) @ ker_basis.T.astype(np.int32)) & 1
        assert np.all(prod == 0), "Nonzero M_rnd * basis vector!"
        ranks.append(rk)
        nullities.append(nullity)

        # Sample a random nonzero xi in ker(M_rnd) and verify FULL F_{2^128} invariance of
        # alpha'_plain and alpha'_base + nonzero injective shift of (alpha_2, alpha_3, alpha_4)!
        coeffs = rng.integers(0, 2, size=nullity, dtype=np.uint8)
        coeffs[0] = 1  # guarantee nonzero xi
        xi = (coeffs.astype(np.int32) @ ker_basis.astype(np.int32)) & 1
        assert np.any(xi == 1)
        assert np.all(((M_rnd.astype(np.int32) @ xi.astype(np.int32)) & 1) == 0)

        # Random delta = Delta* ^ Delta** in GF(2^128) \ {0}
        delta = int.from_bytes(rng.bytes(16), "little") | 1
        # Compute M_rnd * (delta * xi) in GF(2^128)^144 directly!
        for r_idx in range(144):
            acc = 0
            row_vec = M_rnd[r_idx]
            for c_idx in range(384):
                if row_vec[c_idx] and xi[c_idx]:
                    acc ^= delta
            assert acc == 0, "Form-(V) alpha'_base not invariant in GF(2^128)!"

        # Verify packed 3 x 128-bit field shift (delta * xi_(k)) is nonzero!
        packed = []
        for chunk in range(3):
            val = 0
            for bit in range(128):
                if xi[chunk * 128 + bit]:
                    val |= (1 << bit)
            packed.append(GF128.mul(delta, val))
        assert any(v != 0 for v in packed), "Nonzero xi gave zero shift in (alpha_2, alpha_3, alpha_4)!"

    log_lines.append(
        f"  [4.2] Form-(V) SDitH 3.0 M_rnd in F_2^(144x384): {n_formV_trials}/{n_formV_trials} trials verified "
        f"(rank in [{min(ranks)}, {max(ranks)}] <= 144, dim ker in [{min(nullities)}, {max(nullities)}] >= 240, "
        f"exact GF(2^128) alpha'_plain & alpha'_base invariance + injective a-shift)"
    )

    # 4.3 Parameterized Form-(T) Symmetry Ratios (N=256 & N=32) + Sharp Reprogramming Phi_sharp
    r_sym_256 = Fraction(256**2, 255**2)
    r_sym_32 = Fraction(32**2, 31**2)
    c_alpha_256 = Fraction(1) + Fraction(11, 10) * (Fraction(1) + (1 + r_sym_256))
    c_alpha_32 = Fraction(1) + Fraction(11, 10) * (Fraction(1) + (1 + r_sym_32))
    assert c_alpha_256 <= Fraction(431, 100)
    assert c_alpha_32 <= Fraction(438, 100)
    assert 2 * c_alpha_32 <= Fraction(9)
    # Phi_sharp alternative (eliminating 1.1x inflation -> 3 + r_sym <= 4.01 / 4.07 => 18*(K+3)^2 vs 20*(K+3)^2)
    assert Fraction(3) + r_sym_256 <= Fraction(401, 100)
    assert Fraction(3) + r_sym_32 <= Fraction(407, 100)
    assert Fraction(212, 100) * 2 * (Fraction(3) + r_sym_32) < Fraction(18)

    alphas = np.linspace(0.0, 1.0, 10001)
    phi_vals = 0.5 * (alphas + np.sqrt(np.maximum(0.0, 4.0 * alphas - 3.0 * alphas**2)))
    ub_vals = (2.0 / math.sqrt(3.0)) * np.sqrt(alphas)
    max_excess = float(np.max(phi_vals - ub_vals))
    assert max_excess <= 1e-15
    at_third = 0.5 * ((1.0 / 3.0) + math.sqrt(4.0 / 3.0 - 3.0 / 9.0))
    assert abs(at_third - 2.0 / 3.0) < 1e-15
    assert abs(at_third - (2.0 / math.sqrt(3.0)) * math.sqrt(1.0 / 3.0)) < 1e-15
    log_lines.append(
        f"  [4.3] Parameterized Form-(T) symmetry ratios: N=256 r_sym={float(r_sym_256):.5f} (Rl1<={float(c_alpha_256):.4f}<=4.31), "
        f"N=32 r_sym={float(r_sym_32):.5f} (Rl1<={float(c_alpha_32):.4f}<=4.38, 2*Rl1<9 -> 20*(K+3)^2 holds!)"
    )
    log_lines.append(
        f"  [4.4] Sharp reprogramming Phi_sharp(alpha) <= (2/sqrt(3))*sqrt(alpha): "
        f"10,001-pt sweep max excess = {max_excess:.2e} <= 0, equality at alpha=1/3 -> 2/3; "
        f"eliminating 1.1x in Test 1<->2 tightens 20*(K+3)^2 -> 18*(K+3)^2 (3+r_sym={float(3+r_sym_256):.4f})"
    )

    return {
        "formT_trials": n_formT_trials,
        "formT_all_passed": True,
        "formV_trials": n_formV_trials,
        "formV_min_rank": min(ranks),
        "formV_max_rank": max(ranks),
        "formV_min_kernel_dim": min(nullities),
        "formV_max_kernel_dim": max(nullities),
        "formV_all_passed": True,
        "r_sym_256": float(r_sym_256),
        "r_sym_32": float(r_sym_32),
        "c_alpha_256": float(c_alpha_256),
        "c_alpha_32": float(c_alpha_32),
        "phi_sharp_max_excess": max_excess,
        "phi_sharp_at_one_third": at_third,
    }


def main() -> None:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    log_lines: List[str] = [
        "Moonshot Theta-NIST Verification Suite — Full Output",
        "Workspace: track4-nist-qrom/",
    ]
    results = {
        "part1_concrete_qrom_bounds": part1_concrete_qrom_bounds(log_lines),
        "part2_hilbert_compressed_oracle_sim": part2_hilbert_compressed_oracle_sim(log_lines),
        "part3_backward_teleportation_sim": part3_backward_teleportation_sim(log_lines),
        "part4_decoys_and_phi_sharp": part4_decoys_and_phi_sharp(log_lines),
    }
    log_lines.append("\n" + "=" * 78)
    log_lines.append("ALL ASSERTIONS PASSED (100% VERIFIED).")
    log_lines.append("=" * 78)

    text = "\n".join(log_lines) + "\n"
    RESULTS_TXT.write_text(text)
    RESULTS_JSON.write_text(json.dumps(results, indent=2) + "\n")
    print(text)


if __name__ == "__main__":
    main()

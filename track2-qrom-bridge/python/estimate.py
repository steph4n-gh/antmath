#!/usr/bin/env python3
"""The core-SVP estimate for our three LWE instances.

The formulas are those of Alkim, Ducas, Poeppelmann and Schwabe, "Post-quantum key
exchange - a new hope" (ePrint 2015/1092), Section 6. Each attack runs lattice reduction
with block size b on m of the equations. Costs are binary logarithms, rounded down.
"""
from math import e, log, log2, pi, sqrt

LG_Q = log2(8191)
INSTANCES = {1: (2896, 3112, 3), 3: (3922, 4150, 2), 5: (4916, 5188, 2)}  # unknowns, equations, eta


def lg_delta(b):
    return (log2(pi * b) / b + log2(b / (2 * pi * e))) / (2 * (b - 1))


def primal_succeeds(n, equations, sigma, b):
    """Their inequality (1), for the best m."""
    ld = lg_delta(b)
    best = max((2 * b - (m + n + 1) - 1) * ld + LG_Q * m / (m + n + 1) for m in range(1, equations + 1))
    return log2(sigma * sqrt(b)) <= best


def dual_repetitions(n, equations, sigma, b):
    """Their number R, for the best m."""
    ld = lg_delta(b)
    length = min((m + n - 1) * ld + LG_Q * n / (m + n) for m in range(1, equations + 1))
    tau = sigma * 2 ** (length - LG_Q)
    advantage = 2 - 2 * pi**2 * tau**2 / log(2)
    return max(0, -0.2075 * b - 2 * advantage)


for level, (n, equations, eta) in INSTANCES.items():
    sigma = sqrt(eta / 2)
    blocks = range(n // 2, n + 1)
    primal = next(b for b in blocks if primal_succeeds(n, equations, sigma, b))
    repetitions = {b: dual_repetitions(n, equations, sigma, b) for b in blocks}
    for name, sieve in (("classical", 0.292), ("quantum", 0.265)):
        cost, dual = min((sieve * b + repetitions[b], b) for b in blocks)
        print(f"level {level} {name:9}  primal {int(sieve * primal):4} (block size {primal})  dual {int(cost):4} (block size {dual})")

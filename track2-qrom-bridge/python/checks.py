#!/usr/bin/env python3
"""Evaluates the sizes, the failure bound and the assumed costs in the main theorem."""
from fractions import Fraction
from math import comb, log, log2, prod, sqrt
from types import SimpleNamespace as Set

H = 2**17.2  # the cost of a hash query
TAU_1, TAU_2 = 2**45, 2**37

# Names that start with "sk" are constants of the ShannonKEM paper. Lambda and W_max come from
# the paper on solving one LWE instance. Pairs of assumed costs are for 1 and 2^20 ciphertexts.
SETS = [
    Set(level=1, lam=143, product=157, beta=83, d=39, kappa=256,
        n=3072, counts=(1916, 2856, 1162, 210), ell_a=16, blocks=47, exp_xi="1.154", delta_2=-202.3,
        pk=749264, ct=703147, lg_Lambda=24.04, W_max=326, Delta_0=66.2,
        decoding=(168, 186), lwe_classical=(188, 206), lwe_quantum=(257, 275), Phi=(34.86, 52.87),
        sk_pk=669352, sk_ct=622587, sk_instance=(127488, 64044, 248), sk_Phi=(3.185e6, 2.761e6),
        sk_m=144, sk_chain=12, sk_delta=-134, sk_c=(10, 18), sk_e=31),
    Set(level=3, lam=207, product=221, beta=116, d=40, kappa=256,
        n=4096, counts=(3069, 4078, 1045), ell_a=20, blocks=62, exp_xi="1.283", delta_2=-356.3,
        pk=1649232, ct=1489652, lg_Lambda=20.30, W_max=459, Delta_0=98.8,
        decoding=(233, 251), lwe_classical=(250, 267), lwe_quantum=(351, 368), Phi=(32.27, 49.94),
        sk_pk=1516072, sk_ct=1382364, sk_instance=(216576, 108677, 332), sk_Phi=(7.260e6, 6.054e6),
        sk_m=208, sk_chain=12, sk_delta=-198, sk_c=(26, 52), sk_e=32),
    Set(level=5, lam=272, product=285, beta=148.5, d=41, kappa=384,
        n=5120, counts=(3836, 5100, 1304), ell_a=25, blocks=77, exp_xi="1.220", delta_2=-282.5,
        pk=3078864, ct=2870276, lg_Lambda=20.65, W_max=558, Delta_0=131.3,
        decoding=(299, 317), lwe_classical=(317, 334), lwe_quantum=(450, 467), Phi=(34.26, 51.55),
        sk_pk=2870824, sk_ct=2736234, sk_instance=(364544, 182739, 428), sk_Phi=(11.56e6, 10.51e6),
        sk_m=264, sk_chain=13, sk_delta=-264, sk_c=(62, 133), sk_e=33),
]


def sizes(s):
    pk_2 = 40 + 13 * s.ell_a * s.n // 8
    ct_2 = 40 + 232 + 13 * 16 * (s.n + s.ell_a) // 8
    assert (s.sk_pk + pk_2, s.sk_ct + ct_2) == (s.pk, s.ct)
    excess = 68 * s.blocks - s.n + 1  # a column overflows if this many of its numbers are 8191
    assert log2(s.n * comb(68 * s.blocks, excess)) - 13 * excess < -700
    print(f"  {s.pk + s.ct} bytes; the LWE component adds {pk_2} + {ct_2}, or {(pk_2 + ct_2) / (s.sk_pk + s.sk_ct):.1%}")


def failure(s):
    """The last display in the proof of the failure bound, as an exact fraction."""
    length, x = 2 * s.n, Fraction(s.exp_xi)
    assert sum(s.counts) == length
    rho = Fraction(prod(2**30 + i for i in range(length)), 2 ** (30 * length))
    top, bottom = 2 * 16 * s.ell_a * rho.numerator * x.denominator**2048, rho.denominator * x.numerator**2048
    for h, t in enumerate(s.counts):
        mean = sum(Fraction(u, length) * (x ** (h * k) + x ** (-h * k)) / 2 for k, u in enumerate(s.counts))
        top, bottom = top * mean.numerator**t, bottom * mean.denominator**t
    assert log2(top) - log2(bottom) < s.delta_2
    deviation = sum(t * h * h for h, t in enumerate(s.counts)) / sqrt(length)
    print(f"  noise has standard deviation {deviation:.0f}; failure at most 2^{log2(top) - log2(bottom):.2f}")
    return float(rho)


def costs(s):
    products = 2**8 * (16 * s.n * (s.n + s.ell_a) + 16 * s.ell_a * s.n)
    assert products < 2**36.7 and products + 2**34 < TAU_2
    sk_encrypt = 2**30 * s.sk_c[0] + 2**20 + 2**16 * s.sk_c[1] * H + 1
    sk_query = sk_encrypt + 2**s.sk_e + 16 * s.sk_ct + 3 * H
    assert sk_query + TAU_2 < 2**s.d
    assert sk_encrypt + 2**s.sk_e < 2**40.5 and 2**40.5 + 2**42 + 2**44 + 2**40 + 2**33 < TAU_1
    assert max(s.product - 24.7, 2 * s.beta - 34.4) <= 2 * s.Delta_0 + 1e-9


def combined(s, advantage, J, Z):
    """The combiner theorem."""
    return 2 * advantage + 2 * J * 2**s.sk_delta + (2 * Z + 3 * J) * J * (2**-s.kappa + 2**-320)


def from_decoding(s, W, J, T):
    """The classical bound at T' = T, from ShannonKEM's theorem."""
    guess = 1.02 * (3 + 2 * sqrt(J)) / (2 ** (s.sk_m + s.sk_chain) * H)
    Gamma = (sqrt(s.sk_Phi[0] / W) + sqrt(J * s.sk_Phi[1] / W) + sqrt(guess)) ** 2
    delta = 2**s.sk_delta
    advantage = 1.01 * T * (Gamma + 1.004 * delta / (H * 2**s.sk_chain) + 2**-316) + J * J / 2**318
    return combined(s, advantage + 2.01 * delta + (1 + 2.02 * T / H) / 2**384, J, 4 * T / H)


def from_lwe(s, rho, W, J, T, g, D):
    """The bound at T' = T, g gates and depth D, from the LWE component."""
    rho_ell, m = rho ** (s.ell_a + 16), 16 * s.ell_a
    Phi = rho_ell * (s.ell_a + 16 * sqrt(J)) ** 2 * 2**s.lg_Lambda
    assert log2(Phi) <= s.Phi[J > 1]
    alpha = sqrt(4 * rho_ell * (J + 1) * 2**-m)
    N, Q = 64 * T / H, g / H
    Delta = min(Q, D / 194 + 1)
    Z = 4 * N + 40 * Delta * Q
    omega = sqrt(Phi * (513 * T + 2**30 * g) / W)
    advantage = (alpha * sqrt(N + Q) + omega) ** 2 + sqrt(8 * Delta) * (alpha * sqrt(Q) + omega)
    advantage += 2**s.delta_2 * Z + (Z + J) * J * 2**-318
    return combined(s, advantage, J, Z)


def theorems(s, rho):
    """The paper bounds these ratios by hand. Here we take their maxima over a grid of attackers."""
    n, r, t = s.sk_instance
    print(f"  Prange's algorithm needs 2^{log2(log(2)) + log2(comb(n, t)) - log2(comb(r, t)):.1f} tries")
    steps = [2 ** (x / 2) for x in range(120, 2 * s.lam + 1)]
    for i, J in enumerate((1, 2**20)):
        assert s.lam + s.Phi[i] + 10.05 <= s.lwe_classical[i]
        assert s.lam + s.Phi[i] + s.Delta_0 + 12.01 <= s.lwe_quantum[i] <= s.W_max
        a = max(from_decoding(s, 2.0 ** s.decoding[i], J, T) * 2**s.lam / T for T in steps)
        b = max(from_lwe(s, rho, 2.0 ** s.lwe_classical[i], J, T, 0, 0) * 2**s.lam / T for T in steps)
        c = 0
        for T in steps[::40] + steps[-8:]:
            for g in (2 ** (x / 2) for x in range(2 * s.product - 79)):
                for D in (2.0**x for x in range(40, 160, 6)):
                    gamma = T / 2**s.lam + min(g * D / 2**s.product, (g / 2**s.beta) ** 2)
                    if gamma <= 1:
                        c = max(c, from_lwe(s, rho, 2.0 ** s.lwe_quantum[i], J, T, g, D) / (2.1 * sqrt(gamma)))
        assert max(a, b, c) < 1
        print(f"  J = {J:7}, proved bound / claimed bound: classical {a:.2f} from decoding and {b:.2f} from LWE, quantum {c:.2f} from LWE")


for s in SETS:
    print(f"EitherKEM-{s.level}")
    sizes(s)
    costs(s)
    theorems(s, failure(s))

#!/usr/bin/env python3
"""
Standalone sponge indifferentiability & Keccak permutation analysis comparing:
  - v1: Anthropic 000013 Category 1 (SHAKE128, rate=168 B, raw 323,328 B pk in H)
  - v2: lattice-sig v2 Category 1   (SHAKE256, rate=136 B, 64 B pk_hash in H)

Uses Theorem 1 of note 000012 (quantum sponge indifferentiability on an ideal
Keccak-f[1600] permutation):
  - A sponge call absorbing `a` bytes and squeezing `r` bytes uses
      k = floor(a / rate) + ceil(r / rate)
    permutations and costs (2k - 1) ideal-permutation queries.
  - Indifferentiability distance after `s` queries:
      delta(s) = 12 * s^1.5 * 2^-(800 - 4*rate) + 9 * s^1.5 * 2^-800
    (capacity c = 1600 - 8*rate bits => c/2 = 800 - 4*rate:
     256/2 = 128 bits for SHAKE128; 512/2 = 256 bits for SHAKE256).
"""

import math
from math import log2


# Category 1 parameters (000013 SPEC.md §1, exact match with params.json / model.py)
T = 128
RANKS = [3, 4, 9, 9, 9, 9, 36]
LAYERS_EXP = [15, 20]
LAYERS_DIGITS = [6, 4]
RADICES = [4, 4, 4, 2]
BIND = 8
Q_PRIME = (1 << 48) - 5 * (1 << 27) + 1
DELTA_BITS = 25
M_SCALARS = 4
VALUE_BITS = 200
DIGIT_BITS = 34
BODY_BYTES = 852
MEAN_CLAIM_BYTES = 33.73769845774381  # exact derive(MAIN).claim from 000013 model.py
ROUND_CLAIM_BYTES = 34                # round(o.claim) used in calc.py
PK_BYTES = 323_328
HEAD_PK_BYTES = 311_040               # t_1 || ... || t_6 (full prefix hashed for A_7)
DRAWS = 38_272                        # 128 + 768 + 2*(7168 + 11520)
COIN_BYTES = 16
MEAN_ATTEMPTS = 2.9739818064943124    # exact derive(MAIN).attempts from 000013 model.py
PROVED_ATTEMPTS = 1.0 / 0.17577243807012266  # exact 1 / derive(MAIN).proved


def byte_size(modulus: int) -> int:
    return ((modulus - 1).bit_length() + 7) // 8


def delta_log2(queries: float, rate: int) -> float:
    c_half = 800 - 4 * rate
    return log2(12.0 * (queries ** 1.5) * (2.0 ** -c_half) + 9.0 * (queries ** 1.5) * (2.0 ** -800))


def void_threshold_log2(rate: int) -> float:
    # Binary search for e where delta(2^e) = 1 (log2 = 0)
    lo, hi = 10.0, 300.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if delta_log2(2.0 ** mid, rate) < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analyze(label: str, rate: int, pk_in_h: int, include_pk_hash_key_call: bool) -> dict:
    blocks = lambda absorbed, read: absorbed // rate + math.ceil(read / rate)
    call = lambda absorbed, read: 2 * blocks(absorbed, read) - 1

    rows = [a * r for a, r in zip(RANKS[1:], LAYERS_DIGITS + RADICES)] + [BIND]
    mods = [1 << e for e in LAYERS_EXP] + [Q_PRIME] * 5

    # Input length = 32 bytes (same convention as calc.py)
    # Prefix: 9B name + 1B category + 1B tag (KEYED=3) = 11 bytes
    # Plus pk (v1: 323,328 B) or pk_hash (v2: 64 B) + 8B len + 32B input + 1B H-tag
    head = 11 + pk_in_h + 8 + 32 + 1
    cells = T * (256 * BIND * byte_size((Q_PRIME >> DELTA_BITS) + 1) + M_SCALARS * VALUE_BITS // 8)

    b_call = (head, 32 * RANKS[6] * VALUE_BITS)
    out_call = (head + M_SCALARS * DIGIT_BITS // 8, 32)
    coins_call = (head + 66, COIN_BYTES * (DRAWS + T))
    chal_call = (head + 2 + ROUND_CLAIM_BYTES + cells, T // 8)

    def proof_metric(tries: float, fn) -> float:
        return fn(*b_call) + fn(*out_call) + tries * (fn(*coins_call) + fn(*chal_call))

    shared = sum(call(12, 256 * rows[i] * RANKS[i] * byte_size(mods[i])) for i in range(6))
    key = (
        call(43, 24 * 256 * RANKS[0] + int(256 * (sum(RANKS[1:]) + sum(rows)) * 256 / 255))
        + call(11 + HEAD_PK_BYTES, 256 * BIND * RANKS[6] * byte_size(Q_PRIME))
    )
    if include_pk_hash_key_call:
        # pk_hash = SHAKE256("lattice-sig-v2/pk-hash" || pk_bytes)[0..64]
        key += call(len(b"lattice-sig-v2/pk-hash") + PK_BYTES, 64)

    q_b = call(*b_call)
    q_out = call(*out_call)
    q_coins = call(*coins_call)
    q_chal = call(*chal_call)
    q_verify = q_b + q_chal + q_out
    q_prove_mean = proof_metric(MEAN_ATTEMPTS, call)
    q_prove_proved = proof_metric(PROVED_ATTEMPTS, call)
    k_prove_fresh = proof_metric(MEAN_ATTEMPTS, blocks)
    k_prove_cached = proof_metric(
        MEAN_ATTEMPTS,
        lambda a, r: blocks(a, r) - (11 + pk_in_h) // rate,
    )

    d_mean_2_64 = delta_log2((2.0 ** 64) * q_prove_mean + key + shared, rate)
    d_proved_2_64 = delta_log2((2.0 ** 64) * q_prove_proved + key + shared, rate)
    d_single_2_64 = delta_log2(2.0 ** 64, rate)
    void_exp = void_threshold_log2(rate)

    return {
        "label": label,
        "rate": rate,
        "capacity_bits": 1600 - 8 * rate,
        "pk_in_h": pk_in_h,
        "q_b": q_b,
        "q_out": q_out,
        "q_coins": q_coins,
        "q_chal": q_chal,
        "q_verify": q_verify,
        "q_prove_mean": q_prove_mean,
        "q_prove_proved": q_prove_proved,
        "k_prove_fresh": k_prove_fresh,
        "k_prove_cached": k_prove_cached,
        "key_calls": key,
        "shared_calls": shared,
        "d_mean_2_64": d_mean_2_64,
        "d_proved_2_64": d_proved_2_64,
        "d_single_2_64": d_single_2_64,
        "void_exp": void_exp,
    }


def main() -> None:
    v1 = analyze("v1 (SHAKE128 + raw 323 kB pk)", rate=168, pk_in_h=PK_BYTES, include_pk_hash_key_call=False)
    v2 = analyze("v2 (SHAKE256 + 64 B pk_hash)", rate=136, pk_in_h=64, include_pk_hash_key_call=True)

    print("Lattice-Sig Sponge Indifferentiability & Keccak Permutation Audit (Category 1)")
    print("=" * 80)
    for r in (v1, v2):
        print(f"\n{r['label']}")
        print(f"  Rate / Capacity               : {r['rate']} B ({8*r['rate']} b) / {r['capacity_bits']} b")
        print(f"  Per-call queries (2k-1)       : b={r['q_b']:,}, out={r['q_out']:,}, coins={r['q_coins']:,}, challenge={r['q_chal']:,}")
        print(f"  Verify queries (2k-1)         : {r['q_verify']:,}")
        print(f"  Prove queries  (mean 2.97x)   : {r['q_prove_mean']:,.1f}  (2^{log2(r['q_prove_mean']):.2f})")
        print(f"  Prove perms k  (fresh / cache): {r['k_prove_fresh']:,.1f} / {r['k_prove_cached']:,.1f}")
        print(f"  Key setup / Shared queries    : {r['key_calls']:,} / {r['shared_calls']:,}")
        print(f"  Q-sponge dist @ 2^64 (mean)   : 2^{r['d_mean_2_64']:.2f}")
        print(f"  Q-sponge dist @ 2^64 (proved) : 2^{r['d_proved_2_64']:.2f}")
        print(f"  Distance @ 2^64 calls / void  : 2^{r['d_single_2_64']:.2f} / void from 2^{r['void_exp']:.2f}")

    gain_bits = v1["d_mean_2_64"] - v2["d_mean_2_64"]
    query_reduction_pct = 100.0 * (1.0 - v2["q_prove_mean"] / v1["q_prove_mean"])
    verify_reduction_pct = 100.0 * (1.0 - v2["q_verify"] / v1["q_verify"])

    print("\n" + "=" * 80)
    print("UPGRADE SUMMARY (v1 -> v2):")
    print(f"  Quantum sponge bound (2^64 proofs): 2^{v1['d_mean_2_64']:.2f} -> 2^{v2['d_mean_2_64']:.2f} (+{gain_bits:.2f} bits)")
    print(f"  Theorem 1 sponge queries / proof  : {round(v1['q_prove_mean']):,} -> {round(v2['q_prove_mean']):,} (-{query_reduction_pct:.1f}%)")
    print(f"  Theorem 1 sponge queries / verify : {v1['q_verify']:,} -> {v2['q_verify']:,} (-{verify_reduction_pct:.1f}%)")
    print(f"  Extra proof bytes                 : 0 B (mean {BODY_BYTES + MEAN_CLAIM_BYTES:.2f} B, max 951 B)")
    print("  Binding matrix A_7                : still hashes full 311,040 B pk_prefix (Theorem 1 preserved)")

    # Hard assertions verifying exact headline numbers
    assert round(v1["q_prove_mean"]) == 83_392, f"unexpected v1 queries: {v1['q_prove_mean']}"
    assert round(v2["q_prove_mean"]) == 65_225, f"unexpected v2 queries: {v2['q_prove_mean']}"
    assert abs(v1["d_mean_2_64"] - (-3.89)) < 0.01, f"unexpected v1 bound: {v1['d_mean_2_64']}"
    assert abs(v2["d_mean_2_64"] - (-132.43)) < 0.01, f"unexpected v2 bound: {v2['d_mean_2_64']}"
    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()

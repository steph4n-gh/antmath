#!/usr/bin/env python3
"""Reproducible static x86-64 Zen 3/4/5 loaded-word audit runner across production crypto libraries.

Links unstripped x86-64 ELF objects from Ubuntu 24.04 shipped static archives (.a) and audits
key cryptographic hot-path symbols with tools/lint_ext.py (which extends upstream/lint.py with
repz ret -> ret, rdrand/rdseed, and scalar float/int conversion support while passing 100% of
upstream self-tests).
"""

import collections
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import lint_ext  # noqa: E402

sys.setrecursionlimit(100000)

LIBRARIES = [
    (
        "openssl",
        "/usr/lib/x86_64-linux-gnu/libcrypto.a",
        [
            "aesni_encrypt",
            "aesni_ctr32_encrypt_blocks",
            "ChaCha20_ctr32",
            "sha256_block_data_order",
            "sha256_block_data_order_avx2",
            "ecp_nistz256_mul_mont",
            "ecp_nistz256_point_add",
            "ecp_nistz256_points_mul",
            "ossl_x25519",
            "ossl_ed25519_sign",
            "ossl_ecdsa_sign_sig",
            "bn_mul_mont",
            "rsaz_1024_mul_avx2",
            "BN_mod_exp_mont_consttime",
        ],
    ),
    (
        "libsodium",
        "/usr/lib/x86_64-linux-gnu/libsodium.a",
        [
            "crypto_scalarmult_curve25519_ref10",
            "crypto_scalarmult_curve25519_ref10_base",
            "crypto_scalarmult_curve25519_sandy2x",
            "crypto_scalarmult_curve25519_sandy2x_base",
            "crypto_sign_ed25519_detached",
            "crypto_aead_chacha20poly1305_ietf_encrypt",
            "crypto_aead_chacha20poly1305_ietf_decrypt",
            "crypto_core_ed25519_scalar_mul",
            "crypto_core_hchacha20",
            "crypto_onetimeauth_poly1305_donna",
        ],
    ),
    (
        "mbedtls",
        "/usr/lib/x86_64-linux-gnu/libmbedcrypto.a",
        [
            "mbedtls_aesni_crypt_ecb",
            "mbedtls_internal_aes_encrypt",
            "mbedtls_internal_sha256_process",
            "mbedtls_chacha20_crypt",
            "mbedtls_poly1305_update",
            "mbedtls_ecp_mul",
            "mbedtls_ecdsa_sign",
            "mbedtls_mpi_exp_mod",
            "mbedtls_rsa_private",
        ],
    ),
    (
        "libgcrypt",
        "/usr/lib/x86_64-linux-gnu/libgcrypt.a",
        [
            "_gcry_aes_aesni_encrypt",
            "_gcry_aes_aesni_ctr_enc",
            "_gcry_chacha20_amd64_avx2_blocks8",
            "_gcry_sha256_transform_amd64_avx2",
            "_gcry_ecc_eddsa_sign",
            "_gcry_mpi_powm",
        ],
    ),
]


def link_archive(archive_path: str, out_elf: pathlib.Path) -> None:
    subprocess.run(
        [
            "cc",
            "-nostdlib",
            "-static",
            "-no-pie",
            "-Wl,-e,0,-z,noexecstack,--unresolved-symbols=ignore-all",
            "-Wl,--whole-archive",
            archive_path,
            "-Wl,--no-whole-archive",
            "-o",
            str(out_elf),
        ],
        check=True,
    )


def format_report(code: lint_ext.Code, entry_addr: int):
    found, edges = lint_ext.lint(code, [entry_addr])
    looped, under = lint_ext.repeated(code, edges)

    def place(a):
        return f"{code.at[a][0]}+{a - code.symbols[code.at[a][0]]:#x}"

    lines = []
    by_where = collections.Counter()
    by_kind = collections.Counter()
    unknown_ops = set()

    for a in sorted(found):
        _, text, _, target = code.at[a]
        full_text = text + f" <{code.name(target)}>" * (target in code.at or isinstance(target, str))
        where = "in a loop" if a in looped else "under a loop" if a in under else "once"
        by_where[where] += 1
        for kind in found[a]:
            by_kind[kind] += 1
            if kind == "unknown instruction":
                unknown_ops.add(text)
        reached = ", ".join(f"{kind} at {place(b)}" for kind, b in sorted(found[a].items()))
        lines.append(f"{place(a)}: {full_text} ({where}; {reached})")

    return {
        "lines": lines,
        "instructions": len(edges),
        "listed": len(lines),
        "in_loop": by_where["in a loop"],
        "under_loop": by_where["under a loop"],
        "once": by_where["once"],
        "sink_address": by_kind["address"],
        "sink_jump": by_kind["jump"],
        "sink_call": by_kind["call"],
        "sink_return": by_kind["return"],
        "unknown": by_kind["unknown instruction"],
        "unknown_ops": sorted(unknown_ops),
    }


def main():
    out_root = ROOT / "audit_results"
    elf_dir = pathlib.Path("/tmp/antmath_audit_elfs")
    elf_dir.mkdir(parents=True, exist_ok=True)

    summary_rows = []

    for lib_name, archive_path, symbols in LIBRARIES:
        elf_path = elf_dir / f"{lib_name}.elf"
        print(f"=== Linking {lib_name} from {archive_path} ===", flush=True)
        link_archive(archive_path, elf_path)
        print(f"=== Parsing {elf_path} ===", flush=True)
        code = lint_ext.Code(str(elf_path))

        lib_dir = out_root / lib_name
        lib_dir.mkdir(parents=True, exist_ok=True)

        for sym in symbols:
            if sym not in code.symbols:
                print(f"  [MISSING] {sym}", flush=True)
                continue
            res = format_report(code, code.symbols[sym])
            raw_file = lib_dir / f"{sym}.txt"
            footer = f"lint_ext.py: 1 entries, {res['instructions']} instructions, {res['listed']} listed"
            raw_file.write_text("\n".join([*res["lines"], footer, ""]))

            row = {
                "library": lib_name,
                "symbol": sym,
                "instructions": res["instructions"],
                "listed": res["listed"],
                "in_loop": res["in_loop"],
                "under_loop": res["under_loop"],
                "once": res["once"],
                "sink_address": res["sink_address"],
                "sink_jump": res["sink_jump"],
                "sink_call": res["sink_call"],
                "sink_return": res["sink_return"],
                "unknown": res["unknown"],
                "unknown_ops": res["unknown_ops"],
                "raw_file": str(raw_file.relative_to(ROOT)),
            }
            summary_rows.append(row)
            print(
                f"  {sym:45s} insns={res['instructions']:6d} listed={res['listed']:5d} "
                f"(loop={res['in_loop']:4d} under={res['under_loop']:4d} once={res['once']:4d}) "
                f"[addr={res['sink_address']:4d} jmp={res['sink_jump']:4d} call={res['sink_call']:4d} ret={res['sink_return']:4d} unk={res['unknown']:2d}]",
                flush=True,
            )
            if res["unknown_ops"]:
                print(f"      UNKNOWN OPS: {res['unknown_ops']}", flush=True)

    (out_root / "summary.json").write_text(json.dumps(summary_rows, indent=2) + "\n")
    tsv_header = [
        "library", "symbol", "instructions", "listed", "in_loop", "under_loop", "once",
        "sink_address", "sink_jump", "sink_call", "sink_return", "unknown", "raw_file",
    ]
    tsv_lines = ["\t".join(tsv_header)]
    for r in summary_rows:
        tsv_lines.append("\t".join(str(r[k]) for k in tsv_header))
    (out_root / "summary.tsv").write_text("\n".join(tsv_lines) + "\n")
    print(f"\nWrote {len(summary_rows)} symbol audits to {out_root}", flush=True)


if __name__ == "__main__":
    main()

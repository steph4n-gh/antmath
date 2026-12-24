# Security Policy

## Research Cryptography Disclaimer

`antmath` is an **independent cryptography research, formal-verification, and proof-of-concept library repository**.

- **Not for standardized production deployment:** `track3-lattice-sig` (`lattice-sig`, `vrf-primitives`, `lattice-sig-wasm`) implements an experimental non-NIST lattice VRF / unique-output signature (`000013` v1 + v2 `SHAKE256 + 64 B pk_hash`). Use standardized schemes (e.g., FIPS 204 ML-DSA) where regulatory or production assurance is required.
- **Exact formal and empirical boundaries:** Read [`SOUNDNESS.md`](SOUNDNESS.md) before relying on any theorem, parameter bound, or empirical constant-time check. Empirical Valgrind `ctgrind`, assembly inspection, and `dudect` runs check exercised code paths on tested builds and do not defend against silicon microarchitectural side channels (e.g., data-memory-dependent prefetchers / GoFetch, Hertzbleed DVFS, DPA, or fault injection).
- **Upstream disclosures:** Draft advisories for Track 1's static loaded-word audit live in [`track1-sidechannel-audit/advisories/UPSTREAM_DISCLOSURES.md`](track1-sidechannel-audit/advisories/UPSTREAM_DISCLOSURES.md). Track 1 findings are conservative static-lint detections, not proven remote exploits.

## Reporting Issues

To report a soundness error in a Lean 4 theorem statement, a constant-time or memory-erasure defect in `track3-lattice-sig` / `padded-secret`, or a broken reproduction step, open a GitHub issue (or private security advisory on GitHub if the report involves an unpatched vulnerability in an upstream library).

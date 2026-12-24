# Changelog

All notable changes to `antmath` are documented in this file.

## [0.1.0] — 2026-12-23

Initial public release targeting [`anthropics/crypto-notes`](https://github.com/anthropics/crypto-notes) pinned at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

### Added
- **315 kernel-verified Lean 4 theorems** across four explicit verification tiers (zero `sorry`, zero `native_decide`, standard axioms only, `12` zero-axiom):
  - **Tier 1 (`198` theorems, Lean `v4.34.1`, `11` modules, `21,936` lines, 0 modified tracked upstream files):** Zero-QRAM `EitherKEM-1` (`1.45 MB`, −53.7%) zero-floor linear security across `IsOneCircuit ⊊ IsMultiMeasureOnePhase ⊊ IsPurifiable`; Cat-1 `SHAKE256 + 64 B pk_hash` `QuantumSponge` instantiation; complete $\mathbb{C}$-Hilbert Sub-Normalized Projection-World Sharp Interleaved Comb Theorem + witness certifying exact universal constants $c^*_{\text{asymp}} = 1$ and $c^*_{\text{global}} = 2/\sqrt{3}$; `000103` linear orthogonal challenge collapse; and end-to-end $\mathbb{C}$-Hilbert FAEST' Zero-QRAM Quantum Message Binding (`√(6p)` monotone upgrade over `Transition.lean:108-109`, fixed-schedule `TwoOracleAlgorithm` & superposition `either`, and 9 real-number `< 1/2` certificates at `λ ∈ {128, 192, 256}`).
  - **Tier 2 (`44` theorems, Lean `v4.37.1`, zero Mathlib):** Universal single/multi-reveal adaptive-O2H lower bounds, modular finite-dimensional interleaved-comb ingredients, Counter-Domain-Separated Salted Sylvanite (`+31.5 b`), and Sylvanite v2 fixed-point certificates.
  - **Tier 3 (`31` theorems, Lean `v4.37.1`, zero Mathlib):** Rational reduction & Walk-mode obstruction certificates, `EitherKEM-1-Compact` (`1.40 MB`, `n = 2048, η = 2`), `000013` Step 7 barrier & sponge bounds, and `000005` obstruction/ceiling certificates.
  - **Track 4 (`42` theorems, Lean `v4.37.1`, zero Mathlib):** Standalone FAEST' QMB algebraic/combinatorial/`NNRat` certificates, first tight QROM presignature-to-key-only bounds ($\varepsilon_{\mathsf{pre}}$) for `000008` Threshold MQOM 3.0 / SDitH 3.0 (Form-(T) XOR decoy, constructive $\mathbb{F}_2$ Form-(V) kernel decoy $\dim\ker(M_{\mathrm{rnd}}) \ge 240$, all 4 honest `000103` regimes for MQOM correlated trees), `000094` SHAKE256 MPC stream upgrade (`30θ`, mandatory 256-bit seeds), FAEST' repeated-message fix, and deterministic-FAEST adaptive two-message backward-teleportation counterexample.
- **Companion Paper (`track2-qrom-bridge/paper/bridging_qrom_silos.pdf`, 27 pages)** + **9 reproducible Python verification suites**.
- **Track 3 (`track3-lattice-sig/`):** Pure-integer constant-time **886-byte** PQ Lattice VRF + unique-output signature workspace (`v2`: `SHAKE256 + 64 B pk_hash`, zero-dep `#![deny(unsafe_code)]` `lattice_sig::jwt` + `PqJwtKeyRing`), portable (`187.6 KiB`) & `wasm-simd128` (`234.4 KiB`) WebAssembly PQ-JWT builds, live `node:http` 4 KB cookie-compatible PQ-JWT auth demo, and saved Valgrind `ctgrind` / ASM / `dudect` audit artifacts.
- **Track 1 (`track1-sidechannel-audit/`):** 39-symbol x86-64 Zen 3/4/5 static loaded-word audit across OpenSSL 3.0.13, libsodium 1.0.18, mbedTLS 2.28.8, and libgcrypt 1.10.3; drop-in Rust (`padded-secret`) and ISO C99–C2x (`padded_secret.h`) glibc `free()` mitigations; and smoke-tested `cloud-poc/` bundle.
- **Governance & CI:** `SOUNDNESS.md`, `LICENSE` (`MIT` / `Apache-2.0` / `CC0-1.0`), `CITATION.cff`, `SECURITY.md`, `RELEASE_NOTES.md`, and `.github/workflows/ci.yml`.

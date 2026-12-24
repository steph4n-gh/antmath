//! `lattice-sig`: a compact (~886-byte), pure-integer, constant-time post-quantum Lattice VRF and
//! unique-output signature crate built from module-LWE (Category 1, no SIS assumption).
//!
//! Signatures/proofs are randomized per call, while every valid `(VerifyingKey, msg)` verification
//! returns the unique, deterministic 32-byte VRF [`Output`].
//!
//! Supports two cleanly domain-separated protocol versions:
//! - **Protocol v2 (default)**: upgrades the hash layer to `SHAKE256` with a cached 64-byte
//!   `pk_hash = SHAKE256("lattice-sig-v2/pk-hash" || pk_bytes)[0..64]` in `H` for `b`, `output`,
//!   `coins`, and `challenge` (providing 256-bit classical / 170.7-bit quantum collision
//!   resistance with zero extra SHAKE256 rate blocks for short inputs), while still hashing the
//!   full 311,040-byte `pk_prefix` when deriving the binding matrix `A₇`. This adds **+128.5
//!   bits** of quantum sponge indifferentiability security (`2^-3.89 -> 2^-132.43`) and cuts
//!   Theorem 1 sponge queries by **21.8%** (`83,392 -> 65,225`) at **0 extra proof bytes**.
//! - **Protocol v1 ([`v1`] / [`ProtocolVersion::V1`])**: 100% byte-for-byte compatible with
//!   Anthropic's original `000013` `SPEC.md` and every upstream test vector in `vectors.json` and
//!   `more_vectors.json`.
//!
//! # Quick Start (Unique-Output PQ Signature — Protocol v2)
//!
//! ```
//! use lattice_sig::{Signature, SigningKey, VerifyingKey};
//!
//! // Both should come from the operating system's CSPRNG in production.
//! let (seed, rng) = ([7u8; 32], [9u8; 32]);
//!
//! let sk = SigningKey::from_seed(&seed);
//! let vk_bytes = sk.verifying_key().as_bytes().to_vec();
//! let sig_bytes = sk.sign(b"round 1", &rng)?.to_bytes();
//!
//! let vk = VerifyingKey::from_bytes(&vk_bytes)?;
//! let sig = Signature::from_bytes(&sig_bytes)?;
//! let output = vk.verify(b"round 1", &sig)?;
//! assert_eq!(output, sk.evaluate(b"round 1"));
//! assert!(vk.verify(b"round 2", &sig).is_err());
//! # Ok::<(), lattice_sig::Error>(())
//! ```
//!
//! # Quick Start (VRF API — Protocol v2 default, or [`v1`] for 000013 compatibility)
//!
//! ```
//! use lattice_sig::{Proof, PublicKey, SecretKey};
//!
//! let (seed, randomness) = ([7u8; 32], [9u8; 32]);
//! let secret = SecretKey::from_seed(&seed);
//! let key_id = *secret.key_id();
//! let proof_bytes = secret.prove(b"round 1", &randomness)?.to_bytes();
//!
//! let public = PublicKey::from_bytes(secret.public_key().as_bytes())?;
//! assert_eq!(*public.key_id(), key_id);
//! let proof = Proof::from_bytes(&proof_bytes)?;
//! assert_eq!(public.verify(b"round 1", &proof)?, secret.evaluate(b"round 1"));
//! # Ok::<(), lattice_sig::Error>(())
//! ```

#![deny(unsafe_code)]
#![warn(missing_docs)]

mod cache;
mod claim;
mod coder;
mod ct;
mod error;
mod expand;
mod function;
mod hash;
pub mod jwt;
mod keys;
mod pack;
mod params;
mod prove;
mod ring;
mod sample;
mod sig;
mod tables;
mod traits;
mod u256;
#[cfg(feature = "ct-valgrind")]
#[doc(hidden)]
pub mod valgrind_ct;
mod verify;

#[cfg(test)]
mod after_drop;
#[cfg(test)]
mod tests;

pub use error::Error;
pub use function::Output;
pub use hash::{PK_HASH_DOMAIN, ProtocolVersion, compute_pk_hash};
pub use keys::{PublicKey, SecretKey};
pub use ring::BACKEND;
pub use sig::{Signature, SigningKey, VerifyingKey};
pub use verify::Proof;

/// Protocol v1 compatibility module: 100% byte-for-byte compatible with Anthropic `000013`
/// `SPEC.md` (`SHAKE128` + raw 323,328-byte `pk` in `H`).
pub mod v1 {
    pub use crate::{Error, Output, Proof};

    /// Generates a Protocol v1 (`000013`) VRF secret key from a 32-byte seed.
    pub fn secret_key_from_seed(seed: &[u8; 32]) -> crate::SecretKey {
        crate::SecretKey::from_seed_v1(seed)
    }

    /// Parses a Protocol v1 (`000013`) VRF public key from its 323,328-byte encoding.
    pub fn public_key_from_bytes(bytes: &[u8]) -> Result<crate::PublicKey, Error> {
        crate::PublicKey::from_bytes_v1(bytes)
    }
}

/// Protocol v2 module (`SHAKE256` + cached 64-byte `pk_hash` in `H`, full `pk_prefix` in `A₇`).
pub mod v2 {
    pub use crate::{
        Error, Output, Proof, PublicKey, SecretKey, Signature, SigningKey, VerifyingKey,
    };
}

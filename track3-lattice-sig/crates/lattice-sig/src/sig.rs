//! High-level Unique-Output Post-Quantum Signature API backed by Protocol v2
//! (`SHAKE256 + 64-byte pk_hash`, ~886-byte compact randomized signatures).
//!
//! Because the underlying primitive is a verifiable random function, signatures are randomized per
//! call while every valid `(VerifyingKey, msg)` pair yields a **unique, deterministic 32-byte
//! [`Output`]** on verification — useful both as a compact PQ signature and as a verifiable token
//! nullifier / `jti` / randomness beacon.

use std::fmt;

use crate::error::Error;
use crate::function::Output;
use crate::hash::ProtocolVersion;
use crate::keys::{PublicKey, SecretKey};
use crate::verify::Proof;

/// A compact (~886-byte average, 951-byte maximum) post-quantum signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature(Proof);

impl Signature {
    /// Maximum possible encoded signature length (951 bytes; average ~886 bytes).
    pub const MAX_BYTES: usize = Proof::MAX_BYTES;

    /// Parses a signature from its wire bytes.
    ///
    /// # Errors
    ///
    /// [`Error::ProofLength`] or [`Error::UnclearClaim`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        Proof::from_bytes(bytes).map(Self)
    }

    /// Serializes the signature to its compact wire encoding (~886 bytes on average).
    pub fn to_bytes(&self) -> Vec<u8> {
        self.0.to_bytes()
    }

    /// Encoded wire length in bytes.
    pub fn len(&self) -> usize {
        self.0.body.len() + self.0.claim.as_bytes().len()
    }

    /// Always `false` (every valid signature is at least 853 bytes).
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Borrows the underlying VRF [`Proof`].
    pub fn as_proof(&self) -> &Proof {
        &self.0
    }
}

/// Post-quantum signing key (Protocol v2: `SHAKE256 + pk_hash`).
///
/// Erased with volatile writes when dropped.
#[derive(Clone)]
pub struct SigningKey(SecretKey);

impl SigningKey {
    /// Derives a Protocol v2 signing keypair from a 32-byte uniformly random seed.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        Self(SecretKey::from_seed_with_version(seed, ProtocolVersion::V2))
    }

    /// Returns a cloned [`VerifyingKey`] matching this signing key.
    pub fn verifying_key(&self) -> VerifyingKey {
        VerifyingKey(self.0.public_key().clone())
    }

    /// Borrows the underlying [`PublicKey`].
    pub fn public_key(&self) -> &PublicKey {
        self.0.public_key()
    }

    /// The full cached 64-byte public-key hash `SHAKE256("lattice-sig-v2/pk-hash" || pk)[0..64]`.
    pub fn pk_hash(&self) -> &[u8; 64] {
        self.0.pk_hash()
    }

    /// The compact 32-byte key identifier (`pk_hash[0..32]`), suitable for JWT `kid` indexing.
    pub fn key_id(&self) -> &[u8; 32] {
        self.0.key_id()
    }

    /// Signs `msg` using 32 bytes of caller-supplied randomness `rng` (fresh OS randomness
    /// recommended; zeros are safe absent physical fault injection).
    ///
    /// The randomness randomizes the proof body without ever changing the unique deterministic
    /// 32-byte [`Output`] returned by [`VerifyingKey::verify`].
    ///
    /// # Errors
    ///
    /// [`Error::ProvingFailed`], with probability below 2⁻¹³².
    pub fn sign(&self, msg: &[u8], rng: &[u8; 32]) -> Result<Signature, Error> {
        self.0.prove(msg, rng).map(Signature)
    }

    /// Evaluates the unique deterministic 32-byte [`Output`] for `msg` in constant time without
    /// producing a signature.
    pub fn evaluate(&self, msg: &[u8]) -> Output {
        self.0.evaluate(msg)
    }
}

impl fmt::Debug for SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey")
            .field("key_id", &format_args!("{:02x?}..", &self.key_id()[..8]))
            .finish_non_exhaustive()
    }
}

/// Post-quantum verifying key (Protocol v2: `SHAKE256 + pk_hash`).
///
/// Ideal for cached-key deployments (tokens, JWTs, service-to-service auth) where the 323 kB
/// public key is distributed once and indexed by its 32-byte [`key_id`](Self::key_id).
#[derive(Clone, PartialEq, Eq)]
pub struct VerifyingKey(PublicKey);

impl VerifyingKey {
    /// Encoded verifying key length (323,328 bytes).
    pub const BYTES: usize = PublicKey::BYTES;

    /// Parses a verifying key from its 323,328-byte encoding under Protocol v2.
    ///
    /// # Errors
    ///
    /// [`Error::KeyLength`] or [`Error::KeyRange`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        PublicKey::from_bytes_with_version(bytes, ProtocolVersion::V2).map(Self)
    }

    /// The verifying key's canonical 323,328-byte encoding.
    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    /// The full cached 64-byte public-key hash `SHAKE256("lattice-sig-v2/pk-hash" || pk)[0..64]`.
    pub fn pk_hash(&self) -> &[u8; 64] {
        self.0.pk_hash()
    }

    /// The compact 32-byte key identifier (`pk_hash[0..32]`), suitable for JWT `kid` indexing.
    pub fn key_id(&self) -> &[u8; 32] {
        self.0.key_id()
    }

    /// Verifies `sig` on `msg` and returns the unique deterministic 32-byte [`Output`] bound to
    /// `(self, msg)`.
    ///
    /// # Errors
    ///
    /// [`Error::BodyEncoding`] or [`Error::ChallengeMismatch`] if the signature is invalid.
    pub fn verify(&self, msg: &[u8], sig: &Signature) -> Result<Output, Error> {
        self.0.verify(msg, &sig.0)
    }
}

impl fmt::Debug for VerifyingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "VerifyingKey({:02x?}..)", &self.key_id()[..8])
    }
}

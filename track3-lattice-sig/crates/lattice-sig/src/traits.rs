//! Printing of keys and errors.

use std::fmt;

use crate::{Error, PublicKey, SecretKey};

impl Eq for PublicKey {}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PublicKey({:02x?}..)", &self.as_bytes()[..8])
    }
}

impl fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretKey")
            .field("public", self.public_key())
            .finish_non_exhaustive()
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::KeyLength => "the public key has the wrong length",
            Self::KeyRange => "the public key has a coefficient out of range",
            Self::ProofLength => "the proof has the wrong length",
            Self::UnclearClaim => "the proof's claim does not settle the output",
            Self::BodyEncoding => "the proof's body does not decode under this key",
            Self::ChallengeMismatch => "the proof does not answer its challenge",
            Self::ProvingFailed => "no proof could be made for this input",
        })
    }
}

impl std::error::Error for Error {}

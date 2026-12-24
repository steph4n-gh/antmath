/// The reason why a key or a proof was refused, or why no proof could be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The public key has the wrong length.
    KeyLength,
    /// A coefficient of the public key is not below its modulus.
    KeyRange,
    /// The proof is too short or too long.
    ProofLength,
    /// The proof's claim is too close to a rounding boundary to settle the output.
    UnclearClaim,
    /// The proof's body is not the encoding of a response under this key.
    BodyEncoding,
    /// The response does not answer the challenge that it expands to.
    ChallengeMismatch,
    /// The input has no clear claim, or every attempt was dropped. This has probability below
    /// 2⁻¹³² (proofs.md, Theorem 3).
    ProvingFailed,
}

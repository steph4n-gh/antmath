//! Zero-dependency Post-Quantum Signed JWT / Multi-Issuer JWKS engine backed by `lattice-sig`
//! Protocol v2 (`SHAKE256 + 64-byte pk_hash`, ~886-byte compact randomized signatures).
//!
//! # Why `lattice-sig` fits cached-key JWT / cookie auth
//!
//! - Verifiers cache each issuer's 323 kB [`VerifyingKey`] once in a [`PqJwtKeyRing`] indexed by
//!   its 43-character canonical base64url `kid` (`base64url(key_id)` where
//!   `key_id = pk_hash[0..32]`).
//! - Every signed token carries only an ~886-byte pure-integer post-quantum signature (~1.48 kB
//!   complete JWT — **2.73× smaller** signature than ML-DSA-44 and well under the 4,096-byte
//!   browser `Set-Cookie` limit with > 2.5 kB headroom).
//! - Verification returns the unique, deterministic 32-byte VRF [`Output`] cryptographically bound
//!   to `(issuer_key, signing_input)`, giving verifiers a free deterministic replay/deduplication
//!   identifier (`vrf_jti`) even though signatures are randomized per issuance.
//!
//! # Security properties enforced by [`verify_jwt`]
//!
//! - Strict canonical base64url (permitted by RFC 4648 §3.5): rejects `len % 4 == 1`, padding
//!   `=`, non-URL-safe alphabet bytes, and non-zero trailing pad bits on all three JWT segments.
//! - Strict zero-dependency RFC 8259 JSON parser: rejects malformed syntax, unescaped control
//!   bytes, invalid UTF-16 surrogates, duplicate keys (checked *after* JSON string unescaping),
//!   excessive nesting depth, and trailing bytes.
//! - Cryptographic signature verification executes **before** claim-semantics validation
//!   (`exp`, `nbf`, `iss`, `aud`).
//!
//! # Example
//!
//! ```
//! use lattice_sig::SigningKey;
//! use lattice_sig::jwt::{PqJwtClaims, PqJwtKeyRing, ValidationOptions, issue_jwt, verify_jwt};
//!
//! let sk = SigningKey::from_seed(&[0x42; 32]);
//! let mut ring = PqJwtKeyRing::new();
//! ring.insert(sk.verifying_key());
//!
//! let claims = PqJwtClaims::new()
//!     .with_sub("svc-inference-01")
//!     .with_iss("auth.internal")
//!     .with_aud("api-gateway")
//!     .with_iat(1_798_000_000)
//!     .with_exp(1_798_003_600)
//!     .with_extra("scope", "models:invoke");
//!
//! let token = issue_jwt(&sk, &claims, &[0x11; 32])?;
//! let opts = ValidationOptions::new()
//!     .at(1_798_000_100)
//!     .with_issuer("auth.internal")
//!     .with_audience("api-gateway")
//!     .require_exp();
//! let verified = verify_jwt(&ring, &token, &opts)?;
//! assert_eq!(verified.claims.sub.as_deref(), Some("svc-inference-01"));
//! assert_eq!(verified.vrf_output.as_bytes().len(), 32);
//! # Ok::<(), lattice_sig::jwt::JwtError>(())
//! ```

use std::collections::BTreeMap;
use std::fmt;
use std::hint::black_box;

use crate::error::Error as CryptoError;
use crate::function::Output;
use crate::sig::{Signature, SigningKey, VerifyingKey};

/// JWT `alg` header value for `lattice-sig` Protocol v2.
pub const JWT_ALG: &str = "LATSIG-V2";

/// JWT `typ` header value.
pub const JWT_TYP: &str = "JWT";

/// Exact canonical base64url length of a 32-byte `key_id` (`ceil(32 * 4 / 3) = 43`).
pub const KID_LEN: usize = 43;

const MAX_JSON_DEPTH: usize = 16;
const B64URL: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

const RESERVED_CLAIM_KEYS: &[&str] = &["sub", "iss", "aud", "iat", "nbf", "exp", "jti"];

/// Errors returned by base64url, JSON, JWT issuance, or JWT verification routines.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum JwtError {
    /// Token does not consist of exactly three non-empty dot-separated base64url segments.
    MalformedToken,
    /// Strict RFC 4648 §3.5 canonical base64url decoding failed.
    InvalidBase64Url(&'static str),
    /// Decoded header or payload bytes are not valid UTF-8.
    InvalidUtf8,
    /// Strict RFC 8259 JSON syntax validation failed.
    MalformedJson(&'static str),
    /// A JSON object contained a duplicate member name (checked after escape decoding).
    DuplicateJsonKey(String),
    /// A required header or claim field was missing.
    MissingField(&'static str),
    /// A header or claim field had an unexpected JSON value type or out-of-range integer.
    InvalidFieldType(&'static str),
    /// Header `alg` did not equal [`JWT_ALG`] (`"LATSIG-V2"`).
    UnsupportedAlgorithm(String),
    /// Header `typ` did not equal [`JWT_TYP`] (`"JWT"`).
    UnsupportedType(String),
    /// Header contained an unsupported critical extension (`crit`).
    UnsupportedCriticalHeader,
    /// Header `kid` was not a 43-character canonical base64url encoding of a 32-byte key ID.
    InvalidKid,
    /// No verifying key matching `kid` is registered in the [`PqJwtKeyRing`].
    UnknownKeyId(String),
    /// Underlying `lattice-sig` signature parsing or verification failed.
    InvalidSignature(CryptoError),
    /// Underlying `lattice-sig` signing or verifying-key parsing failed.
    Crypto(CryptoError),
    /// Token has expired (`now >= exp + leeway`).
    Expired {
        /// Token's `exp` UNIX timestamp (seconds).
        exp: u64,
        /// Verifier's `now` UNIX timestamp (seconds).
        now: u64,
    },
    /// Token is not yet valid (`nbf > now + leeway`).
    NotYetValid {
        /// Token's `nbf` UNIX timestamp (seconds).
        nbf: u64,
        /// Verifier's `now` UNIX timestamp (seconds).
        now: u64,
    },
    /// Token `iss` did not match the expected issuer.
    IssuerMismatch {
        /// Expected issuer string.
        expected: String,
        /// Actual issuer claim in the token, if present.
        actual: Option<String>,
    },
    /// Token `aud` did not match the expected audience.
    AudienceMismatch {
        /// Expected audience string.
        expected: String,
        /// Actual audience claim in the token, if present.
        actual: Option<String>,
    },
}

impl fmt::Display for JwtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MalformedToken => write!(f, "malformed JWT: expected 3 dot-separated segments"),
            Self::InvalidBase64Url(reason) => write!(f, "invalid canonical base64url: {reason}"),
            Self::InvalidUtf8 => write!(f, "decoded JWT segment is not valid UTF-8"),
            Self::MalformedJson(reason) => write!(f, "malformed JWT JSON: {reason}"),
            Self::DuplicateJsonKey(k) => write!(f, "duplicate JSON key: {k:?}"),
            Self::MissingField(field) => write!(f, "missing required JWT field: {field}"),
            Self::InvalidFieldType(field) => write!(f, "invalid type for JWT field: {field}"),
            Self::UnsupportedAlgorithm(alg) => {
                write!(f, "unsupported JWT alg {alg:?} (expected {JWT_ALG:?})")
            }
            Self::UnsupportedType(typ) => {
                write!(f, "unsupported JWT typ {typ:?} (expected {JWT_TYP:?})")
            }
            Self::UnsupportedCriticalHeader => {
                write!(f, "unsupported critical JWT header extension (crit)")
            }
            Self::InvalidKid => write!(f, "invalid JWT kid: expected 43 canonical base64url chars"),
            Self::UnknownKeyId(kid) => write!(f, "unknown JWT key id: {kid}"),
            Self::InvalidSignature(e) => write!(f, "invalid PQ-JWT signature: {e}"),
            Self::Crypto(e) => write!(f, "lattice-sig cryptographic error: {e}"),
            Self::Expired { exp, now } => write!(f, "JWT expired (exp={exp}, now={now})"),
            Self::NotYetValid { nbf, now } => write!(f, "JWT not yet valid (nbf={nbf}, now={now})"),
            Self::IssuerMismatch { expected, actual } => {
                write!(
                    f,
                    "JWT issuer mismatch: expected {expected:?}, got {actual:?}"
                )
            }
            Self::AudienceMismatch { expected, actual } => {
                write!(
                    f,
                    "JWT audience mismatch: expected {expected:?}, got {actual:?}"
                )
            }
        }
    }
}

impl std::error::Error for JwtError {}

/// Encodes `input` as unpadded canonical base64url (RFC 4648 §5).
pub fn b64url_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    let mut i = 0;
    while i + 3 <= input.len() {
        let n = ((input[i] as u32) << 16) | ((input[i + 1] as u32) << 8) | input[i + 2] as u32;
        out.push(B64URL[((n >> 18) & 63) as usize] as char);
        out.push(B64URL[((n >> 12) & 63) as usize] as char);
        out.push(B64URL[((n >> 6) & 63) as usize] as char);
        out.push(B64URL[(n & 63) as usize] as char);
        i += 3;
    }
    match input.len() - i {
        1 => {
            let n = (input[i] as u32) << 16;
            out.push(B64URL[((n >> 18) & 63) as usize] as char);
            out.push(B64URL[((n >> 12) & 63) as usize] as char);
        }
        2 => {
            let n = ((input[i] as u32) << 16) | ((input[i + 1] as u32) << 8);
            out.push(B64URL[((n >> 18) & 63) as usize] as char);
            out.push(B64URL[((n >> 12) & 63) as usize] as char);
            out.push(B64URL[((n >> 6) & 63) as usize] as char);
        }
        _ => {}
    }
    out
}

/// Decodes unpadded base64url under a strict canonical policy (permitted by RFC 4648 §3.5).
///
/// Rejects `len % 4 == 1`, padding `=`, any character outside `[A-Za-z0-9_-]`, and any non-zero
/// trailing pad bits so every decoded byte string has a unique wire encoding.
pub fn b64url_decode(input: &str) -> Result<Vec<u8>, JwtError> {
    if input.len() % 4 == 1 {
        return Err(JwtError::InvalidBase64Url("invalid length (len % 4 == 1)"));
    }
    let mut out = Vec::with_capacity((input.len() / 4) * 3 + 2);
    let mut buf = 0u32;
    let mut bits = 0u32;
    for b in input.bytes() {
        let val = match b {
            b'A'..=b'Z' => (b - b'A') as u32,
            b'a'..=b'z' => (b - b'a' + 26) as u32,
            b'0'..=b'9' => (b - b'0' + 52) as u32,
            b'-' => 62,
            b'_' => 63,
            _ => return Err(JwtError::InvalidBase64Url("invalid alphabet byte")),
        };
        buf = (buf << 6) | val;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((buf >> bits) as u8);
        }
    }
    if bits > 0 && (buf & ((1u32 << bits) - 1)) != 0 {
        return Err(JwtError::InvalidBase64Url("non-zero trailing pad bits"));
    }
    Ok(out)
}

/// Encodes a 32-byte `key_id` (`pk_hash[0..32]`) as its canonical 43-character JWT `kid`.
pub fn key_id_to_kid(key_id: &[u8; 32]) -> String {
    b64url_encode(key_id)
}

/// Decodes a canonical 43-character JWT `kid` back into its 32-byte `key_id`.
pub fn kid_to_key_id(kid: &str) -> Result<[u8; 32], JwtError> {
    if kid.len() != KID_LEN {
        return Err(JwtError::InvalidKid);
    }
    let bytes = b64url_decode(kid).map_err(|_| JwtError::InvalidKid)?;
    bytes.try_into().map_err(|_| JwtError::InvalidKid)
}

/// Parsed and validated PQ-JWT header (`alg`, `typ`, `kid`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqJwtHeader {
    /// Signature algorithm identifier (always [`JWT_ALG`] = `"LATSIG-V2"`).
    pub alg: String,
    /// Token type (always [`JWT_TYP`] = `"JWT"`).
    pub typ: String,
    /// Canonical 43-character base64url encoding of the issuer's 32-byte `key_id`.
    pub kid: String,
}

/// Standard and custom string claims carried in a PQ-JWT payload.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PqJwtClaims {
    /// Subject (`sub`).
    pub sub: Option<String>,
    /// Issuer (`iss`).
    pub iss: Option<String>,
    /// Audience (`aud`).
    pub aud: Option<String>,
    /// Issued-at UNIX timestamp in seconds (`iat`).
    pub iat: Option<u64>,
    /// Not-before UNIX timestamp in seconds (`nbf`).
    pub nbf: Option<u64>,
    /// Expiration UNIX timestamp in seconds (`exp`).
    pub exp: Option<u64>,
    /// Explicit JWT ID (`jti`), if included in the payload.
    pub jti: Option<String>,
    /// Additional application-specific string claims (e.g., `"scope"`, `"role"`).
    pub extra: BTreeMap<String, String>,
}

impl PqJwtClaims {
    /// Creates an empty claim set.
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the `sub` (subject) claim.
    pub fn with_sub(mut self, sub: impl Into<String>) -> Self {
        self.sub = Some(sub.into());
        self
    }

    /// Sets the `iss` (issuer) claim.
    pub fn with_iss(mut self, iss: impl Into<String>) -> Self {
        self.iss = Some(iss.into());
        self
    }

    /// Sets the `aud` (audience) claim.
    pub fn with_aud(mut self, aud: impl Into<String>) -> Self {
        self.aud = Some(aud.into());
        self
    }

    /// Sets the `iat` (issued-at UNIX seconds) claim.
    pub fn with_iat(mut self, iat: u64) -> Self {
        self.iat = Some(iat);
        self
    }

    /// Sets the `nbf` (not-before UNIX seconds) claim.
    pub fn with_nbf(mut self, nbf: u64) -> Self {
        self.nbf = Some(nbf);
        self
    }

    /// Sets the `exp` (expiration UNIX seconds) claim.
    pub fn with_exp(mut self, exp: u64) -> Self {
        self.exp = Some(exp);
        self
    }

    /// Sets the `jti` (explicit JWT ID) claim.
    pub fn with_jti(mut self, jti: impl Into<String>) -> Self {
        self.jti = Some(jti.into());
        self
    }

    /// Inserts an extra custom string claim (e.g., `"scope"`).
    pub fn with_extra(mut self, key: impl Into<String>, value: impl Into<String>) -> Self {
        self.extra.insert(key.into(), value.into());
        self
    }

    /// Serializes the claims into deterministic, RFC 8259-escaped JSON.
    pub fn to_json(&self) -> Result<String, JwtError> {
        for key in self.extra.keys() {
            if RESERVED_CLAIM_KEYS.contains(&key.as_str()) {
                return Err(JwtError::DuplicateJsonKey(key.clone()));
            }
        }
        let mut out = String::from("{");
        let mut first = true;
        if let Some(ref v) = self.sub {
            push_json_str_field(&mut out, &mut first, "sub", v);
        }
        if let Some(ref v) = self.iss {
            push_json_str_field(&mut out, &mut first, "iss", v);
        }
        if let Some(ref v) = self.aud {
            push_json_str_field(&mut out, &mut first, "aud", v);
        }
        if let Some(v) = self.iat {
            push_json_u64_field(&mut out, &mut first, "iat", v);
        }
        if let Some(v) = self.nbf {
            push_json_u64_field(&mut out, &mut first, "nbf", v);
        }
        if let Some(v) = self.exp {
            push_json_u64_field(&mut out, &mut first, "exp", v);
        }
        if let Some(ref v) = self.jti {
            push_json_str_field(&mut out, &mut first, "jti", v);
        }
        for (k, v) in &self.extra {
            push_json_str_field(&mut out, &mut first, k, v);
        }
        out.push('}');
        Ok(out)
    }
}

/// Validation policy checked by [`verify_jwt`] after cryptographic signature verification.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ValidationOptions {
    /// Current UNIX timestamp in seconds used to evaluate `exp` and `nbf`.
    /// When `None`, time-based checks are skipped.
    pub now_secs: Option<u64>,
    /// Clock-skew leeway in seconds applied symmetrically to `exp` and `nbf`.
    pub leeway_secs: u64,
    /// When `Some`, the token's `iss` claim must equal this string.
    pub expected_iss: Option<String>,
    /// When `Some`, the token's `aud` claim must equal this string.
    pub expected_aud: Option<String>,
    /// When `true`, tokens without an `exp` claim are rejected.
    pub require_exp: bool,
}

impl ValidationOptions {
    /// Creates default validation options (no time/issuer/audience constraints).
    pub fn new() -> Self {
        Self::default()
    }

    /// Evaluates `exp` (`now >= exp + leeway`) and `nbf` (`nbf > now + leeway`) at `now_secs`.
    pub fn at(mut self, now_secs: u64) -> Self {
        self.now_secs = Some(now_secs);
        self
    }

    /// Sets clock-skew leeway in seconds.
    pub fn with_leeway(mut self, leeway_secs: u64) -> Self {
        self.leeway_secs = leeway_secs;
        self
    }

    /// Requires the token's `iss` claim to equal `iss`.
    pub fn with_issuer(mut self, iss: impl Into<String>) -> Self {
        self.expected_iss = Some(iss.into());
        self
    }

    /// Requires the token's `aud` claim to equal `aud`.
    pub fn with_audience(mut self, aud: impl Into<String>) -> Self {
        self.expected_aud = Some(aud.into());
        self
    }

    /// Requires the token to include an `exp` claim.
    pub fn require_exp(mut self) -> Self {
        self.require_exp = true;
        self
    }
}

/// Result of a successful [`verify_jwt`] call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedPqJwt {
    /// Validated JWT header.
    pub header: PqJwtHeader,
    /// Validated JWT claims.
    pub claims: PqJwtClaims,
    /// Unique deterministic 32-byte VRF output cryptographically bound to
    /// `(issuer_verifying_key, signing_input)`. Serves as a free unforgeable replay/dedup ID.
    pub vrf_output: Output,
    /// Raw decoded `lattice-sig` signature length in bytes (typically 885–887 B).
    pub raw_sig_len: usize,
    /// Complete compact JWT wire length in bytes (typically ~1,480 B).
    pub token_len: usize,
}

impl VerifiedPqJwt {
    /// Returns the 32-byte deterministic VRF output encoded as 64 lowercase hexadecimal characters.
    pub fn vrf_jti_hex(&self) -> String {
        let mut s = String::with_capacity(64);
        for &b in self.vrf_output.as_bytes() {
            use fmt::Write as _;
            let _ = write!(s, "{b:02x}");
        }
        s
    }

    /// Returns the 32-byte deterministic VRF output encoded as 43 canonical base64url characters.
    pub fn vrf_jti_b64url(&self) -> String {
        b64url_encode(self.vrf_output.as_bytes())
    }
}

/// Multi-issuer cached PQ-JWKS verifying-key store supporting seamless key rotation and revocation.
///
/// Each cached [`VerifyingKey`] is indexed by its canonical 32-byte `key_id = pk_hash[0..32]`
/// (43-character base64url `kid`). Lookups scan all entries using constant-time 32-byte equality.
#[derive(Clone, Default)]
pub struct PqJwtKeyRing {
    entries: Vec<([u8; 32], String, VerifyingKey)>,
}

impl fmt::Debug for PqJwtKeyRing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kids: Vec<&str> = self.kids();
        f.debug_struct("PqJwtKeyRing")
            .field("len", &self.entries.len())
            .field("kids", &kids)
            .finish()
    }
}

impl PqJwtKeyRing {
    /// Creates an empty key ring.
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts (or replaces) a [`VerifyingKey`] and returns its canonical 43-character `kid`.
    pub fn insert(&mut self, vk: VerifyingKey) -> String {
        let key_id = *vk.key_id();
        let kid = key_id_to_kid(&key_id);
        for entry in &mut self.entries {
            if ct_eq_32(&entry.0, &key_id) {
                entry.1.clone_from(&kid);
                entry.2 = vk;
                return kid;
            }
        }
        self.entries.push((key_id, kid.clone(), vk));
        kid
    }

    /// Parses a 323,328-byte Protocol v2 public key, inserts it into the ring, and returns its
    /// canonical 43-character `kid`.
    pub fn insert_bytes(&mut self, pk_bytes: &[u8]) -> Result<String, JwtError> {
        let vk = VerifyingKey::from_bytes(pk_bytes).map_err(JwtError::Crypto)?;
        Ok(self.insert(vk))
    }

    /// Removes a key by its canonical 43-character `kid`, returning `true` if it was present.
    pub fn remove(&mut self, kid: &str) -> bool {
        let Ok(key_id) = kid_to_key_id(kid) else {
            return false;
        };
        self.remove_by_key_id(&key_id)
    }

    /// Removes a key by its raw 32-byte `key_id`, returning `true` if it was present.
    pub fn remove_by_key_id(&mut self, key_id: &[u8; 32]) -> bool {
        if let Some(idx) = self.find_index_ct(key_id) {
            self.entries.remove(idx);
            true
        } else {
            false
        }
    }

    /// Looks up a cached [`VerifyingKey`] by its canonical 43-character `kid`.
    pub fn get(&self, kid: &str) -> Option<&VerifyingKey> {
        let key_id = kid_to_key_id(kid).ok()?;
        self.get_by_key_id(&key_id)
    }

    /// Looks up a cached [`VerifyingKey`] by its raw 32-byte `key_id` using a constant-time scan.
    pub fn get_by_key_id(&self, key_id: &[u8; 32]) -> Option<&VerifyingKey> {
        self.find_index_ct(key_id).map(|i| &self.entries[i].2)
    }

    /// Returns `true` if the ring contains a key with canonical `kid`.
    pub fn contains(&self, kid: &str) -> bool {
        self.get(kid).is_some()
    }

    /// Number of active verifying keys currently cached in the ring.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the ring holds no keys.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Lists all active `kid` strings in insertion order.
    pub fn kids(&self) -> Vec<&str> {
        self.entries
            .iter()
            .map(|(_, kid, _)| kid.as_str())
            .collect()
    }

    fn find_index_ct(&self, key_id: &[u8; 32]) -> Option<usize> {
        let mut found = 0usize;
        let mut matched_idx = 0usize;
        for (i, (entry_id, _, _)) in self.entries.iter().enumerate() {
            let eq = usize::from(ct_eq_32(entry_id, key_id));
            let mask = 0usize.wrapping_sub(eq);
            matched_idx = (matched_idx & !mask) | (i & mask);
            found |= eq;
        }
        (found != 0).then_some(matched_idx)
    }
}

/// Issues a signed compact PQ-JWT using `sk` (Protocol v2) and 32 bytes of caller randomness `rng`.
pub fn issue_jwt(
    sk: &SigningKey,
    claims: &PqJwtClaims,
    rng: &[u8; 32],
) -> Result<String, JwtError> {
    let kid = key_id_to_kid(sk.key_id());
    let header_json = format!(r#"{{"alg":"{JWT_ALG}","typ":"{JWT_TYP}","kid":"{kid}"}}"#);
    let payload_json = claims.to_json()?;

    let header_b64 = b64url_encode(header_json.as_bytes());
    let payload_b64 = b64url_encode(payload_json.as_bytes());
    let signing_input = format!("{header_b64}.{payload_b64}");

    let sig = sk
        .sign(signing_input.as_bytes(), rng)
        .map_err(JwtError::Crypto)?;
    let sig_b64 = b64url_encode(&sig.to_bytes());
    Ok(format!("{signing_input}.{sig_b64}"))
}

/// Verifies a compact PQ-JWT against a multi-issuer [`PqJwtKeyRing`] and [`ValidationOptions`].
///
/// Enforces canonical base64url on all three segments, strict RFC 8259 JSON parsing (no duplicate
/// keys), `alg == "LATSIG-V2"`, `typ == "JWT"`, cryptographic signature verification prior to
/// claim-semantics validation, and returns the unique deterministic 32-byte VRF [`Output`].
pub fn verify_jwt(
    ring: &PqJwtKeyRing,
    token: &str,
    opts: &ValidationOptions,
) -> Result<VerifiedPqJwt, JwtError> {
    let mut parts = token.split('.');
    let header_b64 = parts.next().ok_or(JwtError::MalformedToken)?;
    let payload_b64 = parts.next().ok_or(JwtError::MalformedToken)?;
    let sig_b64 = parts.next().ok_or(JwtError::MalformedToken)?;
    if parts.next().is_some()
        || header_b64.is_empty()
        || payload_b64.is_empty()
        || sig_b64.is_empty()
    {
        return Err(JwtError::MalformedToken);
    }

    let header_bytes = b64url_decode(header_b64)?;
    let payload_bytes = b64url_decode(payload_b64)?;
    let sig_bytes = b64url_decode(sig_b64)?;

    let header_str = std::str::from_utf8(&header_bytes).map_err(|_| JwtError::InvalidUtf8)?;
    let header = parse_header_json(header_str)?;
    let key_id = kid_to_key_id(&header.kid)?;
    let vk = ring
        .get_by_key_id(&key_id)
        .ok_or_else(|| JwtError::UnknownKeyId(header.kid.clone()))?;

    // Verify cryptographic signature BEFORE parsing or evaluating claim semantics.
    let sig = Signature::from_bytes(&sig_bytes).map_err(JwtError::InvalidSignature)?;
    let signing_input_len = header_b64.len() + 1 + payload_b64.len();
    let signing_input = &token.as_bytes()[..signing_input_len];
    let vrf_output = vk
        .verify(signing_input, &sig)
        .map_err(JwtError::InvalidSignature)?;

    let payload_str = std::str::from_utf8(&payload_bytes).map_err(|_| JwtError::InvalidUtf8)?;
    let claims = parse_claims_json(payload_str)?;

    validate_claims(&claims, opts)?;

    Ok(VerifiedPqJwt {
        header,
        claims,
        vrf_output,
        raw_sig_len: sig_bytes.len(),
        token_len: token.len(),
    })
}

fn validate_claims(claims: &PqJwtClaims, opts: &ValidationOptions) -> Result<(), JwtError> {
    if opts.require_exp && claims.exp.is_none() {
        return Err(JwtError::MissingField("exp"));
    }
    if let Some(now) = opts.now_secs {
        let now_u128 = now as u128;
        let leeway_u128 = opts.leeway_secs as u128;
        if let Some(exp) = claims.exp
            && now_u128 >= (exp as u128) + leeway_u128
        {
            return Err(JwtError::Expired { exp, now });
        }
        if let Some(nbf) = claims.nbf
            && (nbf as u128) > now_u128 + leeway_u128
        {
            return Err(JwtError::NotYetValid { nbf, now });
        }
    }
    if let Some(ref expected) = opts.expected_iss
        && claims.iss.as_deref() != Some(expected.as_str())
    {
        return Err(JwtError::IssuerMismatch {
            expected: expected.clone(),
            actual: claims.iss.clone(),
        });
    }
    if let Some(ref expected) = opts.expected_aud
        && claims.aud.as_deref() != Some(expected.as_str())
    {
        return Err(JwtError::AudienceMismatch {
            expected: expected.clone(),
            actual: claims.aud.clone(),
        });
    }
    Ok(())
}

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    black_box(diff) == 0
}

// ---------------------------------------------------------------------------
// Strict zero-dependency RFC 8259 JSON serializer & parser
// ---------------------------------------------------------------------------

fn write_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn push_json_str_field(out: &mut String, first: &mut bool, key: &str, val: &str) {
    if !*first {
        out.push(',');
    }
    *first = false;
    write_json_escaped(out, key);
    out.push(':');
    write_json_escaped(out, val);
}

fn push_json_u64_field(out: &mut String, first: &mut bool, key: &str, val: u64) {
    use fmt::Write as _;
    if !*first {
        out.push(',');
    }
    *first = false;
    write_json_escaped(out, key);
    out.push(':');
    let _ = write!(out, "{val}");
}

#[derive(Debug, PartialEq, Eq)]
enum JsonVal {
    Str(String),
    Uint(u64),
    Other,
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            src: input,
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_top_object(&mut self) -> Result<BTreeMap<String, JsonVal>, JwtError> {
        self.skip_ws();
        if self.peek() != Some(b'{') {
            return Err(JwtError::MalformedJson("expected '{'"));
        }
        self.pos += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.skip_ws();
            if self.pos != self.bytes.len() {
                return Err(JwtError::MalformedJson("trailing bytes after JSON object"));
            }
            return Ok(map);
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(JwtError::MalformedJson("expected ':' after object key"));
            }
            self.pos += 1;
            self.skip_ws();
            let val = self.parse_value(1)?;
            if map.contains_key(&key) {
                return Err(JwtError::DuplicateJsonKey(key));
            }
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err(JwtError::MalformedJson("expected ',' or '}' in object")),
            }
        }
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(JwtError::MalformedJson("trailing bytes after JSON object"));
        }
        Ok(map)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, JwtError> {
        if depth > MAX_JSON_DEPTH {
            return Err(JwtError::MalformedJson("JSON nesting depth exceeded"));
        }
        match self.peek() {
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b'0'..=b'9') => self.parse_number(false),
            Some(b'-') => self.parse_number(true),
            Some(b't') => {
                self.expect_literal(b"true")?;
                Ok(JsonVal::Other)
            }
            Some(b'f') => {
                self.expect_literal(b"false")?;
                Ok(JsonVal::Other)
            }
            Some(b'n') => {
                self.expect_literal(b"null")?;
                Ok(JsonVal::Other)
            }
            Some(b'[') => {
                self.skip_array(depth + 1)?;
                Ok(JsonVal::Other)
            }
            Some(b'{') => {
                self.skip_object(depth + 1)?;
                Ok(JsonVal::Other)
            }
            _ => Err(JwtError::MalformedJson("unexpected token in JSON value")),
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), JwtError> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(JwtError::MalformedJson("invalid JSON literal"))
        }
    }

    fn parse_number(&mut self, negative: bool) -> Result<JsonVal, JwtError> {
        let start = self.pos;
        if negative {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(JwtError::MalformedJson("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(JwtError::MalformedJson("invalid JSON number")),
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(JwtError::MalformedJson("missing fractional digits"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(JwtError::MalformedJson("missing exponent digits"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if negative || is_float {
            return Ok(JsonVal::Other);
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| JwtError::MalformedJson("invalid integer bytes"))?;
        match s.parse::<u64>() {
            Ok(v) => Ok(JsonVal::Uint(v)),
            Err(_) => Ok(JsonVal::Other),
        }
    }

    fn skip_array(&mut self, depth: usize) -> Result<(), JwtError> {
        if depth > MAX_JSON_DEPTH {
            return Err(JwtError::MalformedJson("JSON nesting depth exceeded"));
        }
        self.pos += 1; // '['
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            let _ = self.parse_value(depth)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err(JwtError::MalformedJson("expected ',' or ']' in array")),
            }
        }
    }

    fn skip_object(&mut self, depth: usize) -> Result<(), JwtError> {
        if depth > MAX_JSON_DEPTH {
            return Err(JwtError::MalformedJson("JSON nesting depth exceeded"));
        }
        self.pos += 1; // '{'
        let mut seen = BTreeMap::<String, ()>::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if seen.insert(key.clone(), ()).is_some() {
                return Err(JwtError::DuplicateJsonKey(key));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(JwtError::MalformedJson("expected ':' in nested object"));
            }
            self.pos += 1;
            self.skip_ws();
            let _ = self.parse_value(depth)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => {
                    return Err(JwtError::MalformedJson(
                        "expected ',' or '}' in nested object",
                    ));
                }
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, JwtError> {
        if self.peek() != Some(b'"') {
            return Err(JwtError::MalformedJson("expected '\"'"));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self
                        .peek()
                        .ok_or(JwtError::MalformedJson("unterminated escape sequence"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                // High surrogate must be followed by \uXXXX low surrogate.
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err(JwtError::MalformedJson("lone high surrogate"));
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(JwtError::MalformedJson("invalid low surrogate"));
                                }
                                let cp = 0x10000
                                    + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                let ch = char::from_u32(cp).ok_or(JwtError::MalformedJson(
                                    "invalid surrogate codepoint",
                                ))?;
                                out.push(ch);
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(JwtError::MalformedJson("lone low surrogate"));
                            } else {
                                let ch = char::from_u32(code as u32)
                                    .ok_or(JwtError::MalformedJson("invalid unicode escape"))?;
                                out.push(ch);
                            }
                        }
                        _ => return Err(JwtError::MalformedJson("invalid JSON escape")),
                    }
                }
                0x00..=0x1F => {
                    return Err(JwtError::MalformedJson(
                        "unescaped control character in string",
                    ));
                }
                0x20..=0x7F => {
                    out.push(b as char);
                    self.pos += 1;
                }
                _ => {
                    // `self.src` is already valid UTF-8 and `self.pos` is on a char boundary.
                    let ch = self.src[self.pos..]
                        .chars()
                        .next()
                        .ok_or(JwtError::MalformedJson("unterminated string"))?;
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err(JwtError::MalformedJson("unterminated JSON string"))
    }

    fn parse_hex4(&mut self) -> Result<u16, JwtError> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or(JwtError::MalformedJson("truncated \\uXXXX escape"))?;
        self.pos += 4;
        let mut val = 0u16;
        for &b in slice {
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => return Err(JwtError::MalformedJson("invalid hex digit in \\uXXXX")),
            };
            val = (val << 4) | d;
        }
        Ok(val)
    }
}

fn parse_header_json(s: &str) -> Result<PqJwtHeader, JwtError> {
    let mut map = JsonParser::new(s).parse_top_object()?;
    if map.contains_key("crit") {
        return Err(JwtError::UnsupportedCriticalHeader);
    }
    let alg = match map.remove("alg") {
        Some(JsonVal::Str(v)) => v,
        Some(_) => return Err(JwtError::InvalidFieldType("alg")),
        None => return Err(JwtError::MissingField("alg")),
    };
    if alg != JWT_ALG {
        return Err(JwtError::UnsupportedAlgorithm(alg));
    }
    let typ = match map.remove("typ") {
        Some(JsonVal::Str(v)) => v,
        Some(_) => return Err(JwtError::InvalidFieldType("typ")),
        None => return Err(JwtError::MissingField("typ")),
    };
    if typ != JWT_TYP {
        return Err(JwtError::UnsupportedType(typ));
    }
    let kid = match map.remove("kid") {
        Some(JsonVal::Str(v)) => v,
        Some(_) => return Err(JwtError::InvalidFieldType("kid")),
        None => return Err(JwtError::MissingField("kid")),
    };
    let _ = kid_to_key_id(&kid)?;
    Ok(PqJwtHeader { alg, typ, kid })
}

fn take_opt_str(
    map: &mut BTreeMap<String, JsonVal>,
    key: &'static str,
) -> Result<Option<String>, JwtError> {
    match map.remove(key) {
        None => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s)),
        Some(_) => Err(JwtError::InvalidFieldType(key)),
    }
}

fn take_opt_u64(
    map: &mut BTreeMap<String, JsonVal>,
    key: &'static str,
) -> Result<Option<u64>, JwtError> {
    match map.remove(key) {
        None => Ok(None),
        Some(JsonVal::Uint(n)) => Ok(Some(n)),
        Some(_) => Err(JwtError::InvalidFieldType(key)),
    }
}

fn parse_claims_json(s: &str) -> Result<PqJwtClaims, JwtError> {
    let mut map = JsonParser::new(s).parse_top_object()?;
    let sub = take_opt_str(&mut map, "sub")?;
    let iss = take_opt_str(&mut map, "iss")?;
    let aud = take_opt_str(&mut map, "aud")?;
    let iat = take_opt_u64(&mut map, "iat")?;
    let nbf = take_opt_u64(&mut map, "nbf")?;
    let exp = take_opt_u64(&mut map, "exp")?;
    let jti = take_opt_str(&mut map, "jti")?;

    let mut extra = BTreeMap::new();
    for (k, v) in map {
        if let JsonVal::Str(sv) = v {
            extra.insert(k, sv);
        }
    }
    Ok(PqJwtClaims {
        sub,
        iss,
        aud,
        iat,
        nbf,
        exp,
        jti,
        extra,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn b64url_exhaustive_canonical_and_noncanonical_pad_bits() {
        // Empty + basic lengths
        assert_eq!(b64url_encode(b""), "");
        assert_eq!(b64url_decode("").unwrap(), b"");
        assert!(matches!(
            b64url_decode("A"),
            Err(JwtError::InvalidBase64Url(_))
        ));
        assert!(matches!(
            b64url_decode("AAAAA"),
            Err(JwtError::InvalidBase64Url(_))
        ));
        assert!(matches!(
            b64url_decode("AA=="),
            Err(JwtError::InvalidBase64Url(_))
        ));
        assert!(matches!(
            b64url_decode("AB+C"),
            Err(JwtError::InvalidBase64Url(_))
        ));
        assert!(matches!(
            b64url_decode("AB/C"),
            Err(JwtError::InvalidBase64Url(_))
        ));
        assert!(matches!(
            b64url_decode("AB C"),
            Err(JwtError::InvalidBase64Url(_))
        ));

        // Exhaustive 1-byte (256 canonical + 256*15 = 3,840 non-canonical trailing 4-bit variants)
        let mut canonical_count = 0usize;
        let mut rejected_count = 0usize;
        for b0 in 0u8..=255 {
            let enc = b64url_encode(&[b0]);
            assert_eq!(enc.len(), 2);
            assert_eq!(b64url_decode(&enc).unwrap(), &[b0]);
            canonical_count += 1;

            let mut raw = enc.into_bytes();
            let orig_val = B64URL.iter().position(|&c| c == raw[1]).unwrap();
            for flip in 1u8..16 {
                raw[1] = B64URL[orig_val ^ (flip as usize)];
                assert!(
                    b64url_decode(std::str::from_utf8(&raw).unwrap()).is_err(),
                    "1-byte non-canonical pad bits must fail for b0={b0}, flip={flip}"
                );
                rejected_count += 1;
            }
        }
        assert_eq!(canonical_count, 256);
        assert_eq!(rejected_count, 3_840);

        // Exhaustive 2-byte (65,536 canonical + 65,536*3 = 196,608 non-canonical trailing 2-bit
        // variants) on native runs; fast representative slice under Miri.
        #[cfg(not(miri))]
        let step = 1u16;
        #[cfg(miri)]
        let step = 257u16;
        let mut v = 0u32;
        while v < 65_536 {
            let pair = [(v >> 8) as u8, (v & 0xff) as u8];
            let enc = b64url_encode(&pair);
            assert_eq!(enc.len(), 3);
            assert_eq!(b64url_decode(&enc).unwrap(), &pair);
            canonical_count += 1;

            let mut raw = enc.into_bytes();
            let orig_val = B64URL.iter().position(|&c| c == raw[2]).unwrap();
            for flip in 1u8..4 {
                raw[2] = B64URL[orig_val ^ (flip as usize)];
                assert!(
                    b64url_decode(std::str::from_utf8(&raw).unwrap()).is_err(),
                    "2-byte non-canonical pad bits must fail for pair={pair:?}, flip={flip}"
                );
                rejected_count += 1;
            }
            v += step as u32;
        }
        #[cfg(not(miri))]
        {
            assert_eq!(canonical_count, 65_792);
            assert_eq!(rejected_count, 200_448);
        }
        #[cfg(miri)]
        {
            assert!(canonical_count > 500 && rejected_count > 4_000);
        }

        // Roundtrip lengths 0..=1024 (covering 885..=951 signature lengths).
        let max_len = if cfg!(miri) { 64 } else { 1024 };
        for len in 0..=max_len {
            let data: Vec<u8> = (0..len).map(|i| ((i * 73 + 19) & 0xff) as u8).collect();
            let enc = b64url_encode(&data);
            assert_eq!(b64url_decode(&enc).unwrap(), data);
        }
    }

    #[test]
    fn strict_json_parser_rejects_adversarial_inputs_and_roundtrips_escapes() {
        // Duplicate keys (plain and via \uXXXX escape obfuscation).
        assert!(matches!(
            parse_header_json(r#"{"alg":"LATSIG-V2","alg":"LATSIG-V2","typ":"JWT","kid":"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"}"#),
            Err(JwtError::DuplicateJsonKey(k)) if k == "alg"
        ));
        assert!(matches!(
            parse_header_json(r#"{"alg":"LATSIG-V2","\u0061lg":"none","typ":"JWT","kid":"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"}"#),
            Err(JwtError::DuplicateJsonKey(k)) if k == "alg"
        ));
        assert!(matches!(
            parse_claims_json(r#"{"aud":"good","aud":"evil"}"#),
            Err(JwtError::DuplicateJsonKey(k)) if k == "aud"
        ));
        assert!(matches!(
            parse_claims_json(r#"{"meta":{"x":1,"x":2}}"#),
            Err(JwtError::DuplicateJsonKey(k)) if k == "x"
        ));

        // Malformed syntax, trailing garbage, control chars, bad surrogates, leading zeros, depth.
        assert!(matches!(
            parse_claims_json(r#"{"sub":"ok"} trailing"#),
            Err(JwtError::MalformedJson(_))
        ));
        assert!(matches!(
            parse_claims_json("{\"sub\":\"raw\nnewline\"}"),
            Err(JwtError::MalformedJson(_))
        ));
        assert!(matches!(
            parse_claims_json(r#"{"exp":01}"#),
            Err(JwtError::MalformedJson(_))
        ));
        assert!(matches!(
            parse_claims_json(r#"{"sub":"\uD800"}"#),
            Err(JwtError::MalformedJson(_))
        ));
        assert!(matches!(
            parse_claims_json(r#"{"sub":"\uDC00"}"#),
            Err(JwtError::MalformedJson(_))
        ));
        assert!(matches!(
            parse_claims_json(r#"{"a":[[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]]}"#),
            Err(JwtError::MalformedJson(_))
        ));

        // Wrong claim field types & integer overflow / negative timestamps.
        assert_eq!(
            parse_claims_json(r#"{"exp":"1798003600"}"#),
            Err(JwtError::InvalidFieldType("exp"))
        );
        assert_eq!(
            parse_claims_json(r#"{"exp":-5}"#),
            Err(JwtError::InvalidFieldType("exp"))
        );
        assert_eq!(
            parse_claims_json(r#"{"exp":99999999999999999999999}"#),
            Err(JwtError::InvalidFieldType("exp"))
        );
        assert_eq!(
            parse_claims_json(r#"{"nbf":1.5}"#),
            Err(JwtError::InvalidFieldType("nbf"))
        );
        assert_eq!(
            parse_claims_json(r#"{"aud":123}"#),
            Err(JwtError::InvalidFieldType("aud"))
        );

        // Critical header parameter rejection & wrong alg/typ.
        assert_eq!(
            parse_header_json(
                r#"{"alg":"LATSIG-V2","typ":"JWT","kid":"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA","crit":["exp"]}"#
            ),
            Err(JwtError::UnsupportedCriticalHeader)
        );
        assert!(matches!(
            parse_header_json(r#"{"alg":"none","typ":"JWT","kid":"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"}"#),
            Err(JwtError::UnsupportedAlgorithm(a)) if a == "none"
        ));
        assert!(matches!(
            parse_header_json(r#"{"alg":"LATSIG-V2","typ":"JWE","kid":"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"}"#),
            Err(JwtError::UnsupportedType(t)) if t == "JWE"
        ));

        // Escaped quotes, backslashes, control chars, BMP + supplementary plane emoji roundtrip.
        let claims = PqJwtClaims::new()
            .with_sub("user\"quote\\slash\tline\n\u{0001}🦀")
            .with_iss("auth.internal")
            .with_exp(1_798_003_600)
            .with_extra("scope", "read:all");
        let json = claims.to_json().unwrap();
        let parsed = parse_claims_json(&json).unwrap();
        assert_eq!(parsed, claims);

        // Surrogate-pair decoding (\uD83E\uDD80 == '🦀') + non-string extra fields tolerated cleanly.
        let parsed_surrogate =
            parse_claims_json(r#"{"sub":"\uD83E\uDD80","active":true,"roles":["a","b"],"exp":42}"#)
                .unwrap();
        assert_eq!(parsed_surrogate.sub.as_deref(), Some("🦀"));
        assert_eq!(parsed_surrogate.exp, Some(42));

        // Reserved key collision in `extra` rejected during serialization.
        let bad_claims = PqJwtClaims::new().with_extra("exp", "9999999999");
        assert!(matches!(bad_claims.to_json(), Err(JwtError::DuplicateJsonKey(k)) if k == "exp"));
    }

    #[test]
    fn validation_options_enforce_exp_nbf_leeway_iss_aud() {
        let claims = PqJwtClaims::new()
            .with_iss("auth.internal")
            .with_aud("api-gateway")
            .with_nbf(1_000)
            .with_exp(2_000);

        // Inside valid window.
        assert!(
            validate_claims(
                &claims,
                &ValidationOptions::new()
                    .at(1_500)
                    .with_issuer("auth.internal")
                    .with_audience("api-gateway")
                    .require_exp()
            )
            .is_ok()
        );

        // Exact boundary: exp <= now is expired; nbf == now is valid.
        assert_eq!(
            validate_claims(&claims, &ValidationOptions::new().at(2_000)),
            Err(JwtError::Expired {
                exp: 2_000,
                now: 2_000
            })
        );
        assert!(validate_claims(&claims, &ValidationOptions::new().at(1_000)).is_ok());
        assert_eq!(
            validate_claims(&claims, &ValidationOptions::new().at(999)),
            Err(JwtError::NotYetValid {
                nbf: 1_000,
                now: 999
            })
        );

        // Leeway allows slight skew on both ends.
        assert!(
            validate_claims(&claims, &ValidationOptions::new().at(2_005).with_leeway(10)).is_ok()
        );
        assert!(
            validate_claims(&claims, &ValidationOptions::new().at(995).with_leeway(10)).is_ok()
        );
        assert_eq!(
            validate_claims(&claims, &ValidationOptions::new().at(2_010).with_leeway(10)),
            Err(JwtError::Expired {
                exp: 2_000,
                now: 2_010
            })
        );

        // u64::MAX overflow-safe leeway boundaries (computed in u128).
        let max_claims = PqJwtClaims::new().with_nbf(u64::MAX).with_exp(u64::MAX);
        assert_eq!(
            validate_claims(&max_claims, &ValidationOptions::new().at(u64::MAX)),
            Err(JwtError::Expired {
                exp: u64::MAX,
                now: u64::MAX
            })
        );
        assert!(
            validate_claims(
                &max_claims,
                &ValidationOptions::new().at(u64::MAX).with_leeway(1)
            )
            .is_ok()
        );
        assert!(
            validate_claims(
                &max_claims,
                &ValidationOptions::new().at(u64::MAX - 1).with_leeway(1)
            )
            .is_ok()
        );
        assert_eq!(
            validate_claims(&max_claims, &ValidationOptions::new().at(u64::MAX - 1)),
            Err(JwtError::NotYetValid {
                nbf: u64::MAX,
                now: u64::MAX - 1
            })
        );

        // Missing exp when required, wrong issuer, wrong audience.
        assert_eq!(
            validate_claims(&PqJwtClaims::new(), &ValidationOptions::new().require_exp()),
            Err(JwtError::MissingField("exp"))
        );
        assert!(matches!(
            validate_claims(&claims, &ValidationOptions::new().with_issuer("other")),
            Err(JwtError::IssuerMismatch { .. })
        ));
        assert!(matches!(
            validate_claims(&claims, &ValidationOptions::new().with_audience("other")),
            Err(JwtError::AudienceMismatch { .. })
        ));
    }

    #[cfg(not(miri))]
    #[test]
    fn multi_issuer_keyring_rotation_revocation_and_negative_checks() {
        let sk1 = SigningKey::from_seed(&[0x11; 32]);
        let sk2 = SigningKey::from_seed(&[0x22; 32]);

        let mut ring = PqJwtKeyRing::new();
        assert!(ring.is_empty());
        let kid1 = ring.insert(sk1.verifying_key());
        assert_eq!(kid1.len(), KID_LEN);
        assert_eq!(ring.len(), 1);
        assert!(ring.contains(&kid1));

        // Idempotent re-insert does not duplicate entries.
        let kid1_again = ring.insert_bytes(sk1.verifying_key().as_bytes()).unwrap();
        assert_eq!(kid1_again, kid1);
        assert_eq!(ring.len(), 1);

        let claims = PqJwtClaims::new()
            .with_sub("svc-inference-01")
            .with_iss("auth.internal")
            .with_aud("api-gateway")
            .with_iat(1_798_000_000)
            .with_nbf(1_798_000_000)
            .with_exp(1_798_003_600)
            .with_extra("scope", "models:invoke tokens:verify");

        let opts = ValidationOptions::new()
            .at(1_798_000_120)
            .with_issuer("auth.internal")
            .with_audience("api-gateway")
            .require_exp();

        // Two randomized signatures over the same claims produce distinct JWTs but identical VRF jti.
        let tok1a = issue_jwt(&sk1, &claims, &[0x01; 32]).unwrap();
        let tok1b = issue_jwt(&sk1, &claims, &[0x02; 32]).unwrap();
        assert_ne!(tok1a, tok1b);

        let v1a = verify_jwt(&ring, &tok1a, &opts).unwrap();
        let v1b = verify_jwt(&ring, &tok1b, &opts).unwrap();
        assert_eq!(v1a.vrf_output, v1b.vrf_output);
        assert_eq!(v1a.vrf_jti_hex(), v1b.vrf_jti_hex());
        assert_eq!(v1a.vrf_jti_b64url().len(), 43);
        assert_eq!(v1a.header.kid, kid1);
        assert_eq!(v1a.claims, claims);

        // Key rotation: add sk2 while sk1 remains active — both verify seamlessly.
        let kid2 = ring.insert(sk2.verifying_key());
        assert_eq!(ring.len(), 2);
        let tok2 = issue_jwt(&sk2, &claims, &[0x03; 32]).unwrap();
        assert!(verify_jwt(&ring, &tok1a, &opts).is_ok());
        let v2 = verify_jwt(&ring, &tok2, &opts).unwrap();
        assert_eq!(v2.header.kid, kid2);
        assert_ne!(v2.vrf_output, v1a.vrf_output);

        // Revoke sk1: tok2 still passes, tok1 fails with UnknownKeyId.
        assert!(ring.remove(&kid1));
        assert!(!ring.remove(&kid1));
        assert_eq!(ring.len(), 1);
        assert!(verify_jwt(&ring, &tok2, &opts).is_ok());
        assert_eq!(
            verify_jwt(&ring, &tok1a, &opts),
            Err(JwtError::UnknownKeyId(kid1.clone()))
        );

        // Negative checks against active key sk2:
        // 1. Expired & not-yet-valid
        assert_eq!(
            verify_jwt(&ring, &tok2, &opts.clone().at(1_798_003_600)),
            Err(JwtError::Expired {
                exp: 1_798_003_600,
                now: 1_798_003_600
            })
        );
        assert_eq!(
            verify_jwt(&ring, &tok2, &opts.clone().at(1_797_999_999)),
            Err(JwtError::NotYetValid {
                nbf: 1_798_000_000,
                now: 1_797_999_999
            })
        );
        // 2. Wrong issuer / audience
        assert!(matches!(
            verify_jwt(&ring, &tok2, &opts.clone().with_issuer("evil.issuer")),
            Err(JwtError::IssuerMismatch { .. })
        ));
        assert!(matches!(
            verify_jwt(&ring, &tok2, &opts.clone().with_audience("admin-api")),
            Err(JwtError::AudienceMismatch { .. })
        ));
        // 3. Tampered payload
        let parts: Vec<&str> = tok2.split('.').collect();
        let bad_payload = b64url_encode(
            claims
                .clone()
                .with_sub("admin")
                .to_json()
                .unwrap()
                .as_bytes(),
        );
        let tampered_tok = format!("{}.{bad_payload}.{}", parts[0], parts[2]);
        assert!(matches!(
            verify_jwt(&ring, &tampered_tok, &opts),
            Err(JwtError::InvalidSignature(_))
        ));
        // 4. Flipped signature bit
        let mut sig_raw = b64url_decode(parts[2]).unwrap();
        sig_raw[42] ^= 0x01;
        let bad_sig_tok = format!("{}.{}.{}", parts[0], parts[1], b64url_encode(&sig_raw));
        assert!(matches!(
            verify_jwt(&ring, &bad_sig_tok, &opts),
            Err(JwtError::InvalidSignature(_))
        ));
        // 5. Non-canonical trailing pad bit in header segment MUST be rejected.
        //    Header JSON `{"alg":"LATSIG-V2","typ":"JWT","kid":"<43>"}` is 83 bytes
        //    (83 % 3 == 2, leaving 2 trailing pad bits), so flipping bit 0 of the final
        //    base64url char ALWAYS creates a non-canonical encoding!
        assert_eq!(b64url_decode(parts[0]).unwrap().len() % 3, 2);
        let mut malleable_hdr = parts[0].as_bytes().to_vec();
        let last = malleable_hdr.len() - 1;
        let idx = B64URL
            .iter()
            .position(|&c| c == malleable_hdr[last])
            .unwrap();
        malleable_hdr[last] = B64URL[idx ^ 1];
        let malleable_tok = format!(
            "{}.{}.{}",
            std::str::from_utf8(&malleable_hdr).unwrap(),
            parts[1],
            parts[2]
        );
        assert!(matches!(
            verify_jwt(&ring, &malleable_tok, &opts),
            Err(JwtError::InvalidBase64Url(_))
        ));
        // 6. Malformed segment count
        assert_eq!(
            verify_jwt(&ring, "a.b", &opts),
            Err(JwtError::MalformedToken)
        );
        assert_eq!(
            verify_jwt(&ring, "a.b.c.d", &opts),
            Err(JwtError::MalformedToken)
        );
    }
}

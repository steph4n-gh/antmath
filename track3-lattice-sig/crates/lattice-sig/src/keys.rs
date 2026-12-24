//! Keys (SPEC.md §3), supporting both Protocol v1 (000013 SHAKE128) and Protocol v2
//! (SHAKE256 + cached 64-byte `pk_hash`).
//!
//! The public key is a chain of seven layers. Layer i ≤ 6 is an LWE encryption of the secret sᵢ
//! under sᵢ₋₁, and layer 7 encrypts zero under k = s₆:
//!
//! ```text
//! tᵢ = Mᵢ + eᵢ − Aᵢ·sᵢ₋₁  mod qᵢ
//! ```

use std::sync::OnceLock;

use vrf_primitives::secret::erase;

use crate::cache;
use crate::error::Error;
use crate::hash::{self, KeyHash, ProtocolVersion, compute_pk_hash, xof_versioned};
use crate::pack::{pack, unpack};
use crate::params::{
    FAN_LAYERS, FIRST_SECRET_WEIGHT, HEAD_BYTES, PUBLIC_KEY_BYTES, RANKS, SCALE_BITS, SHAPES,
    STRETCH_LAYERS,
};
use crate::prove::Movement;
use crate::ring::{self, BatchInput, DEGREE, Matrix, Poly, Residues, Rows4Batch8};
use crate::sample;

// Here `index` is the number of a layer less one.

/// The entries of Aᵢ for i ≤ 6, which serve all keys of `version`.
pub(crate) fn shared_entries(version: ProtocolVersion, index: usize) -> Vec<Residues> {
    let mut stream = xof_versioned(version, hash::SHARED_MATRIX, &[index as u8 + 1]);
    sample::uniform(&mut stream, SHAPES[index])
}

/// A₁, …, A₆ for `version`.
pub(crate) fn expand_shared(version: ProtocolVersion) -> Vec<Matrix> {
    let mut matrices = Vec::with_capacity(6);
    for index in 0..6 {
        matrices.push(Matrix::new(
            &shared_entries(version, index),
            SHAPES[index].columns,
        ));
    }
    matrices
}

/// A₇, given the encodings of the layers before it (`t₁ ‖ … ‖ t₆`, 311,040 bytes).
///
/// In both v1 and v2 this hashes the FULL `pk_prefix` so Theorem 1 binding-by-length uniqueness is
/// 100% preserved (proofs.md, Lemma 2).
fn binding_matrix(version: ProtocolVersion, head: &[u8]) -> Matrix {
    let mut stream = xof_versioned(version, hash::BINDING_MATRIX, head);
    Matrix::new(&sample::uniform(&mut stream, SHAPES[6]), SHAPES[6].columns)
}

/// A public key, parsed and ready to verify proofs.
///
/// Parsing takes ~1.3 ms and the result holds ~1.4 MB, so a verifier should cache keys it uses
/// often (e.g. indexed by [`key_id`](Self::key_id)).
#[derive(Clone)]
pub struct PublicKey {
    version: ProtocolVersion,
    bytes: Vec<u8>,
    /// Cached 64-byte `SHAKE256("lattice-sig-v2/pk-hash" || pk_bytes)[0..64]`.
    /// Populated eagerly for `V2` during keygen/parse, and lazily on first `pk_hash()`/`key_id()`
    /// call for `V1`.
    pk_hash: OnceLock<[u8; 64]>,
    /// t₁, …, t₇.
    t: Vec<Matrix>,
    /// A₇.
    binding: Matrix,
    pub(crate) hash: KeyHash,
}

/// Reads tᵢ from the bytes that begin at `offset`, and says whether it is reduced.
fn read_layer(bytes: &[u8], offset: usize, index: usize) -> (Vec<Residues>, bool) {
    let shape = SHAPES[index];
    let mut t = vec![[0; DEGREE]; shape.rows];
    let mut reduced = true;
    for k in 0..shape.rows * DEGREE {
        let x = unpack(bytes, 8 * offset + k * shape.bits, shape.bits);
        reduced &= x < shape.modulus;
        t[k / DEGREE][k % DEGREE] = x;
    }
    (t, reduced)
}

/// Appends the encoding of tᵢ, and returns it ready for products.
fn append_layer(bytes: &mut Vec<u8>, index: usize, t: &[Residues]) -> Matrix {
    for row in 0..t.len() {
        pack(bytes, &t[row], SHAPES[index].bits);
    }
    Matrix::new(t, 1)
}

impl PublicKey {
    /// The length of an encoded key, which is 323,328 bytes.
    pub const BYTES: usize = PUBLIC_KEY_BYTES;

    /// Parses a public key under the default hardened **Protocol v2** (`SHAKE256 + pk_hash`).
    ///
    /// # Errors
    ///
    /// [`Error::KeyLength`] or [`Error::KeyRange`], if the bytes are not a canonical encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_bytes_with_version(bytes, ProtocolVersion::V2)
    }

    /// Parses a public key under **Protocol v1** (original Anthropic `000013` `SPEC.md`).
    ///
    /// # Errors
    ///
    /// [`Error::KeyLength`] or [`Error::KeyRange`], if the bytes are not a canonical encoding.
    pub fn from_bytes_v1(bytes: &[u8]) -> Result<Self, Error> {
        Self::from_bytes_with_version(bytes, ProtocolVersion::V1)
    }

    /// Parses a public key under the requested [`ProtocolVersion`].
    ///
    /// No other validation is needed. Every string that parses fixes a single function, whether or
    /// not it came from key generation (proofs.md, Theorem 1).
    ///
    /// # Errors
    ///
    /// [`Error::KeyLength`] or [`Error::KeyRange`], if the bytes are not a canonical encoding.
    pub fn from_bytes_with_version(bytes: &[u8], version: ProtocolVersion) -> Result<Self, Error> {
        if bytes.len() != PUBLIC_KEY_BYTES {
            return Err(Error::KeyLength);
        }
        let mut t = Vec::with_capacity(7);
        let mut offset = 0;
        for index in 0..7 {
            let (layer, reduced) = read_layer(bytes, offset, index);
            if !reduced {
                return Err(Error::KeyRange);
            }
            t.push(Matrix::new(&layer, 1));
            offset += SHAPES[index].rows * (DEGREE / 8) * SHAPES[index].bits;
        }
        let binding = binding_matrix(version, &bytes[..HEAD_BYTES]);
        let pk_hash = OnceLock::new();
        let hash = match version {
            ProtocolVersion::V1 => KeyHash::new_v1(bytes),
            ProtocolVersion::V2 => {
                let id = compute_pk_hash(bytes);
                let _ = pk_hash.set(id);
                KeyHash::new_v2(&id)
            }
        };
        Ok(Self {
            version,
            bytes: bytes.to_vec(),
            pk_hash,
            t,
            binding,
            hash,
        })
    }

    /// The protocol version (`V1` or `V2`) bound to this public key.
    pub fn version(&self) -> ProtocolVersion {
        self.version
    }

    /// The key's canonical 323,328-byte encoding.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The full cached 64-byte public-key hash absorbed by `H_v2`:
    /// `pk_hash = SHAKE256("lattice-sig-v2/pk-hash" || pk_bytes)[0..64]`.
    pub fn pk_hash(&self) -> &[u8; 64] {
        self.pk_hash.get_or_init(|| compute_pk_hash(&self.bytes))
    }

    /// The compact 32-byte key identifier (`pk_hash[0..32]`), suitable for JWT `kid` indexing.
    pub fn key_id(&self) -> &[u8; 32] {
        self.pk_hash()[..32].try_into().unwrap()
    }

    fn from_secrets(version: ProtocolVersion, secrets: &Secrets) -> Self {
        let mut bytes = Vec::with_capacity(PUBLIC_KEY_BYTES);
        let mut t = Vec::with_capacity(7);
        for index in 0..6 {
            t.push(append_layer(
                &mut bytes,
                index,
                &secrets.encrypt_shared(version, index),
            ));
        }
        // SPEC.md §7: the encoded public key (t_1 || ... || t_6) is public before deriving A_7.
        #[cfg(feature = "ct-valgrind")]
        crate::valgrind_ct::declassify_slice(&mut bytes);
        let binding = binding_matrix(version, &bytes);
        t.push(append_layer(&mut bytes, 6, &secrets.encrypt(6, &binding)));
        #[cfg(feature = "ct-valgrind")]
        crate::valgrind_ct::declassify_slice(&mut bytes);
        let pk_hash = OnceLock::new();
        let hash = match version {
            ProtocolVersion::V1 => KeyHash::new_v1(&bytes),
            ProtocolVersion::V2 => {
                let id = compute_pk_hash(&bytes);
                let _ = pk_hash.set(id);
                KeyHash::new_v2(&id)
            }
        };
        Self {
            version,
            bytes,
            pk_hash,
            t,
            binding,
            hash,
        }
    }

    /// The phase c·tᵢ + Aᵢ·z of layer i, modulo the prime q whatever the layer's own modulus.
    pub(crate) fn phase(&self, index: usize, c: Poly, z: &[Poly]) -> Vec<Residues> {
        if index < 6 {
            self.t[index].sum_of_products(&[c], cache::shared(self.version, index), z)
        } else {
            self.t[index].sum_of_products(&[c], &self.binding, z)
        }
    }

    /// Computes 4 consecutive rows `row_base..row_base+4` of phase `c·tᵢ + Aᵢ·z` across 8 responses
    /// in place (`out[r][lane][n]`), loading each matrix row only once.
    #[inline]
    pub(crate) fn phase_rows4_batch8_inplace(
        &self,
        index: usize,
        row_base: usize,
        input: &BatchInput,
        out: &mut Rows4Batch8,
    ) {
        if index < 6 {
            self.t[index].rows4_sum_of_products_batch8_inplace(
                row_base,
                cache::shared(self.version, index),
                input,
                out,
            );
        } else {
            self.t[index].rows4_sum_of_products_batch8_inplace(row_base, &self.binding, input, out);
        }
    }
}

/// The protocol version and bytes determine the rest.
impl PartialEq for PublicKey {
    fn eq(&self, other: &Self) -> bool {
        self.version == other.version && self.bytes == other.bytes
    }

    #[allow(clippy::partialeq_ne_impl)]
    fn ne(&self, other: &Self) -> bool {
        !self.eq(other)
    }
}

/// Everything that key generation draws from the seed.
pub(crate) struct Secrets {
    /// s₀, …, s₆.
    pub s: Vec<Vec<Poly>>,
    /// e₁, …, e₇.
    pub e: Vec<Vec<Poly>>,
}

/// The number of elements in s₁, …, s₆ and e₁, …, e₇.
const TERNARY_ELEMENTS: usize = 324;

impl Secrets {
    pub fn new(version: ProtocolVersion, seed: &[u8; 32]) -> Self {
        let mut stream = xof_versioned(version, hash::SECRETS, seed);
        let mut s = Vec::new();
        s.push(sample::fixed_weight(
            &mut stream,
            RANKS[0],
            FIRST_SECRET_WEIGHT,
        ));
        let used = RANKS[0] * DEGREE * sample::PLACE_BYTES;
        let mut ternary = sample::ternary(&mut stream, TERNARY_ELEMENTS, used);
        let mut taken = 0;
        for i in 1..7 {
            s.push(ternary[taken..taken + RANKS[i]].to_vec());
            taken += RANKS[i];
        }
        let mut e = Vec::new();
        for index in 0..7 {
            e.push(ternary[taken..taken + SHAPES[index].rows].to_vec());
            taken += SHAPES[index].rows;
        }
        erase(ternary.as_flattened_mut());
        Self { s, e }
    }

    /// One row of Mᵢ.
    fn message(&self, index: usize, row: usize) -> Poly {
        let mut message = [0; DEGREE];
        if index < 6 {
            let rank = RANKS[index + 1];
            let (block, f) = (row / rank, &self.s[index + 1][row % rank]);
            let shift = if index < 2 {
                message = *f;
                let layer = STRETCH_LAYERS[index];
                layer.modulus_bits - (block as u32 + 1) * layer.base_bits
            } else {
                FAN_LAYERS[index - 2].copy_part(f, block, &mut message, 0);
                SCALE_BITS
            };
            let scale = 1 << shift;
            for n in 0..DEGREE {
                message[n] *= scale;
            }
        }
        message
    }

    /// tᵢ.
    fn encrypt(&self, index: usize, a: &Matrix) -> Vec<Residues> {
        let mut t = a.product(&self.s[index]);
        for row in 0..SHAPES[index].rows {
            let message = self.message(index, row);
            for n in 0..DEGREE {
                let unreduced =
                    (message[n] + self.e[index][row][n]) as i64 - ring::centre(t[row][n]);
                t[row][n] = if index < 2 {
                    unreduced & (SHAPES[index].modulus - 1)
                } else {
                    ring::raise(unreduced)
                };
            }
        }
        t
    }

    /// tᵢ for i ≤ 6.
    fn encrypt_shared(&self, version: ProtocolVersion, index: usize) -> Vec<Residues> {
        self.encrypt(index, cache::shared(version, index))
    }
}

impl Drop for Secrets {
    fn drop(&mut self) {
        for layer in &mut self.s {
            erase(layer.as_flattened_mut());
        }
        for layer in &mut self.e {
            erase(layer.as_flattened_mut());
        }
    }
}

/// A secret key, expanded from its 32-byte seed.
///
/// Erased with volatile writes when dropped.
#[derive(Clone)]
pub struct SecretKey {
    pub(crate) seed: [u8; 32],
    /// The key of the function.
    pub(crate) k: Vec<Poly>,
    /// V, the pre-extended move that the walk adds or subtracts.
    pub(crate) movement: Movement,
    public: PublicKey,
}

impl SecretKey {
    /// Generates a key pair under the default hardened **Protocol v2** (`SHAKE256 + pk_hash`).
    ///
    /// The seed must be 32 uniformly random bytes, and is all that needs to be stored.
    #[inline(never)]
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        Self::from_seed_with_version(seed, ProtocolVersion::V2)
    }

    /// Generates a key pair under **Protocol v1** (original Anthropic `000013` `SPEC.md`).
    #[inline(never)]
    pub fn from_seed_v1(seed: &[u8; 32]) -> Self {
        Self::from_seed_with_version(seed, ProtocolVersion::V1)
    }

    /// Generates a key pair under the requested [`ProtocolVersion`].
    #[inline(never)]
    pub fn from_seed_with_version(seed: &[u8; 32], version: ProtocolVersion) -> Self {
        vrf_primitives::set_flags!();
        let secrets = Secrets::new(version, seed);
        let public = PublicKey::from_secrets(version, &secrets);
        let movement = Movement::from_secrets(&secrets);
        Self {
            seed: *seed,
            k: secrets.s[6].to_vec(),
            movement,
            public,
        }
    }

    /// The matching public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// The protocol version (`V1` or `V2`) bound to this secret key.
    pub fn version(&self) -> ProtocolVersion {
        self.public.version()
    }

    /// The full cached 64-byte public-key hash `pk_hash`.
    pub fn pk_hash(&self) -> &[u8; 64] {
        self.public.pk_hash()
    }

    /// The compact 32-byte key identifier (`pk_hash[0..32]`).
    pub fn key_id(&self) -> &[u8; 32] {
        self.public.key_id()
    }

    pub(crate) fn erase(&mut self) {
        erase(&mut self.seed);
        erase(self.k.as_flattened_mut());
        self.movement.erase();
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.erase();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secret_key_is_erased() {
        let mut key = SecretKey::from_seed(&[7; 32]);
        let zero = |key: &SecretKey| {
            [
                key.k.as_flattened().iter().all(|&x| x == 0),
                key.movement.z_ext.as_flattened().iter().all(|&x| x == 0),
                key.movement.m0_ext.as_flattened().iter().all(|&x| x == 0),
                key.movement.m1_ext.as_flattened().iter().all(|&x| x == 0),
            ]
        };
        assert_eq!(zero(&key), [false; 4]);
        key.erase();
        assert_eq!((key.seed, zero(&key)), ([0; 32], [true; 4]));
    }

    #[test]
    fn a_drop_erases() {
        #[cfg(target_os = "linux")]
        assert!(crate::after_drop::zero(
            SecretKey::from_seed(&[7; 32]),
            |key| &key.seed
        ));
        #[cfg(not(target_os = "linux"))]
        assert!(crate::after_drop::zero_secret_key_on_drop(
            SecretKey::from_seed(&[7; 32])
        ));
    }
}

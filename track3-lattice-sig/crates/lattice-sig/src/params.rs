//! The parameters of category 1 (SPEC.md §1).

/// T, the number of tests, which is also the number of challenge bits.
pub const TESTS: usize = 128;

/// n₀, …, n₆, the ranks of the secrets. The last secret is k, the key of the function.
pub const RANKS: [usize; 7] = [3, 4, 9, 9, 9, 9, 36];

/// w, the number of nonzero coefficients of s₀.
pub const FIRST_SECRET_WEIGHT: usize = 512;

/// q = 2⁴⁸ − 5·2²⁷ + 1, the modulus of layers 3 to 7.
pub const PRIME: i64 = 281_474_305_622_017;

/// log₂ Δ, where Δ is the scale at which layers 3 to 6 hold their messages.
pub const SCALE_BITS: u32 = 25;

/// p = (q − 1)/Δ, the largest value of ⌊φ/Δ⌋.
pub const MAX_QUOTIENT: i32 = 8_388_588;

const _: () = assert!(PRIME == (1 << 48) - 5 * (1 << 27) + 1);
const _: () = assert!(MAX_QUOTIENT as i64 == (PRIME - 1) >> SCALE_BITS);

/// log₂ Q, where Q is the modulus of the function's values.
pub const VALUE_BITS: u32 = 200;

/// m, the number of scalars in a value.
pub const SCALARS: usize = 4;

/// β, the number of bits that each scalar gives to the output.
pub const DIGIT_BITS: u32 = 34;

/// log₂ G, where G is the tests' slack, in units of the claim.
pub const SLACK_BITS: u32 = 13;

/// The bound on the coefficients of c. It is part of the proof of uniqueness.
pub const C_BOUND: i32 = 8;

/// J = lcm(1, 3, …, 15), the cofactor that is cleared before the output is rounded.
pub const COFACTOR: u64 = 45_045;

// Uniqueness needs every odd difference of two coefficients of c to divide J (proofs.md §1).
const _: () = {
    let mut difference = 1;
    while difference <= 2 * C_BOUND as u64 {
        assert!(COFACTOR.is_multiple_of(difference));
        difference += 2;
    }
};

/// Z, the bound on the coefficients of z.
pub const Z_BOUND: i32 = 190;

/// σ², the variance of the coefficients of z. It enters through the tables alone.
#[cfg(test)]
pub const VARIANCE: u64 = 1_450;

/// κ. The coefficients of c have the variance σ²/κ.
pub const KAPPA: u64 = 230;

/// −log₂(μ − 1), where 1/μ is the chance that the walk survives a step.
pub const MU_BITS: u32 = 7;

/// The length of a proof's body. It is part of the proof of uniqueness.
pub const BODY_BYTES: usize = 852;

/// The length of the longest claim.
pub const MAX_CLAIM_BYTES: usize = 99;

/// The number of attempts after which the prover gives up.
pub const MAX_ATTEMPTS: u16 = 4_096;

/// The number of rows in layer 7.
pub const BINDING_ROWS: usize = 8;

/// Layer 1 or 2, which encrypts its secret at several scales under a small power of two.
#[derive(Clone, Copy)]
pub struct StretchLayer {
    /// i.
    pub number: usize,
    /// log₂ qᵢ.
    pub modulus_bits: u32,
    /// log₂ B.
    pub base_bits: u32,
    /// ℓ.
    pub digits: u32,
    /// λᵢ.
    pub mask_factor: i32,
    /// δᵢ.
    pub hint_step: i32,
}

pub const STRETCH_LAYERS: [StretchLayer; 2] = [
    StretchLayer {
        number: 1,
        modulus_bits: 15,
        base_bits: 2,
        digits: 6,
        mask_factor: 5,
        hint_step: 24,
    },
    StretchLayer {
        number: 2,
        modulus_bits: 20,
        base_bits: 4,
        digits: 4,
        mask_factor: 10,
        hint_step: 48,
    },
];

/// One of layers 3 to 6, which splits each response into several.
#[derive(Clone, Copy)]
pub struct FanLayer {
    /// i.
    pub number: usize,
    /// r, the number of responses made from each one.
    pub radix: usize,
    /// τ, the number of responses that enter the layer.
    pub stride: usize,
}

pub const FAN_LAYERS: [FanLayer; 4] = [
    FanLayer {
        number: 3,
        radix: 4,
        stride: 1,
    },
    FanLayer {
        number: 4,
        radix: 4,
        stride: 4,
    },
    FanLayer {
        number: 5,
        radix: 4,
        stride: 16,
    },
    FanLayer {
        number: 6,
        radix: 2,
        stride: 64,
    },
];

/// The shape of any layer of the public key.
#[derive(Clone, Copy)]
pub struct Shape {
    /// The number of rows of Aᵢ and tᵢ.
    pub rows: usize,
    /// The number of columns of Aᵢ.
    pub columns: usize,
    /// qᵢ.
    pub modulus: i64,
    /// The bit length of qᵢ − 1.
    pub bits: usize,
}

/// Layers 1 to 7. Layer 7 encrypts zero under k.
pub const SHAPES: [Shape; 7] = [
    Shape {
        rows: 24,
        columns: 3,
        modulus: 32_768,
        bits: 15,
    },
    Shape {
        rows: 36,
        columns: 4,
        modulus: 1_048_576,
        bits: 20,
    },
    Shape {
        rows: 36,
        columns: 9,
        modulus: PRIME,
        bits: 48,
    },
    Shape {
        rows: 36,
        columns: 9,
        modulus: PRIME,
        bits: 48,
    },
    Shape {
        rows: 36,
        columns: 9,
        modulus: PRIME,
        bits: 48,
    },
    Shape {
        rows: 72,
        columns: 9,
        modulus: PRIME,
        bits: 48,
    },
    Shape {
        rows: BINDING_ROWS,
        columns: 36,
        modulus: PRIME,
        bits: 48,
    },
];

/// The length of the encodings of t₁, …, t₆.
pub const HEAD_BYTES: usize = 311_040;

/// The length of an encoded public key.
pub const PUBLIC_KEY_BYTES: usize = 323_328;

/// The number of bytes of a stream, 2²¹, after which Uniform stops and gives 0 (SPEC.md §2). No stream
/// needs half of them, unless most draws are repeated.
pub const STREAM_BYTES: usize = 2_097_152;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring::DEGREE;

    /// No test comes near these two limits in a whole run.
    #[test]
    fn limits_are_those_of_the_specification() {
        assert_eq!((MAX_ATTEMPTS, STREAM_BYTES), (4096, 1 << 21));
    }

    #[test]
    fn shapes_follow_from_the_layers() {
        for layer in STRETCH_LAYERS {
            let shape = SHAPES[layer.number - 1];
            assert_eq!(shape.rows, layer.digits as usize * RANKS[layer.number]);
            assert_eq!(shape.modulus, 1 << layer.modulus_bits);
        }
        for layer in FAN_LAYERS {
            assert_eq!(
                SHAPES[layer.number - 1].rows,
                layer.radix * RANKS[layer.number]
            );
            assert_eq!(layer.stride, 4usize.pow(layer.number as u32 - 3));
        }
        for (i, shape) in SHAPES.iter().enumerate() {
            assert_eq!(shape.columns, RANKS[i]);
            assert_eq!(shape.bits as u32, (shape.modulus - 1).ilog2() + 1);
        }
        let bytes = SHAPES.map(|shape| shape.rows * DEGREE * shape.bits / 8);
        assert_eq!(bytes[..6].iter().sum::<usize>(), HEAD_BYTES);
        assert_eq!(bytes.iter().sum::<usize>(), PUBLIC_KEY_BYTES);
    }
}

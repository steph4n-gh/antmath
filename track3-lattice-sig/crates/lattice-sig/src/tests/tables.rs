//! The tables, computed from their formulas in fixed-point numbers with 64 more bits than the
//! tables keep, and in doubles where SPEC.md §6 allows them.

use std::ops::Mul;

use crate::coder::TOTAL;
use crate::params::{C_BOUND, KAPPA, STRETCH_LAYERS, VARIANCE, Z_BOUND};
use crate::tables::{C_TABLE, C_TAILS, DECAY_FACTORS, Z_TABLE, Z_TAILS};
use crate::u256::U256;

const FRACTION_BITS: u32 = 192;

/// A number from 0 to 1, as a multiple of 2⁻¹⁹².
#[derive(Clone, Copy)]
struct Real(U256);

impl Real {
    const ONE: Self = Self(U256 {
        high: 1 << (FRACTION_BITS - 128),
        low: 0,
    });

    /// exp(−numerator/denominator), for a ratio below 1, by its Taylor series.
    fn exp_minus(numerator: u64, denominator: u64) -> Self {
        let (mut sum, mut term) = (U256::ZERO, Self::ONE.0);
        let mut n = 0u64;
        while term != U256::ZERO {
            sum = if n.is_multiple_of(2) {
                sum + term
            } else {
                sum - term
            };
            n += 1;
            term = (term * numerator.into()).div_vartime(n * denominator);
        }
        Self(sum)
    }

    /// The first 128 binary places of a number below 1.
    fn leading_places(self) -> u128 {
        (self.0 >> (FRACTION_BITS - 128)).low
    }
}

impl Mul for Real {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        let (a, b) = (self.0, other.0);
        let high = U256::product(a.high, b.high) << (256 - FRACTION_BITS);
        let middle = U256::product(a.high, b.low) + U256::product(a.low, b.high);
        let low = U256::product(a.low, b.low) >> FRACTION_BITS;
        Self(high + (middle >> (FRACTION_BITS - 128)) + low)
    }
}

/// The nonzero θᵢ for the variance ν = `numerator`/`denominator`.
fn tails(numerator: u64, denominator: u64) -> Vec<u128> {
    // The weight of y is r^(y²) for r = exp(−1/2ν), so each is r^(2y − 1) times the last.
    let r = Real::exp_minus(denominator, 2 * numerator);
    let (mut weight, mut ratio) = (r, r);
    let mut weights_of_sizes = Vec::new();
    while weight.0 != U256::ZERO {
        weights_of_sizes.push(weight.0 << 1);
        ratio = ratio * r * r;
        weight = weight * ratio;
    }

    let mut tail = weights_of_sizes.iter().fold(U256::ZERO, |sum, &w| sum + w);
    let total = Real::ONE.0 + tail;
    let tails = weights_of_sizes.into_iter().map_while(|weight| {
        let theta = scaled_ratio(tail, total);
        tail = tail - weight;
        (theta != 0).then_some(theta)
    });
    tails.collect()
}

/// ⌊2¹²⁷·part/whole⌋ by long division, for `part < whole`.
fn scaled_ratio(mut part: U256, whole: U256) -> u128 {
    let mut quotient = 0;
    for _ in 0..127 {
        (part, quotient) = (part << 1, quotient << 1);
        if part >= whole {
            (part, quotient) = (part - whole, quotient + 1);
        }
    }
    quotient
}

fn cumulative(variance: f64, bound: i32) -> Vec<u32> {
    let weights = (-bound..=bound).map(|s| (-f64::from(s * s) / (2.0 * variance)).exp());
    let sum: f64 = weights.clone().sum();
    let spare = f64::from(TOTAL) - f64::from(2 * bound + 1);
    let mut frequencies: Vec<_> = weights.map(|g| 1 + (spare * g / sum) as u32).collect();
    frequencies[bound as usize] += TOTAL - frequencies.iter().sum::<u32>();
    let mut cumulative = vec![0];
    for (i, frequency) in frequencies.iter().enumerate() {
        cumulative.push(cumulative[i] + frequency);
    }
    cumulative
}

#[test]
fn coder_tables() {
    assert_eq!(cumulative(VARIANCE as f64 / KAPPA as f64, C_BOUND), C_TABLE);
    assert_eq!(cumulative(VARIANCE as f64, Z_BOUND), Z_TABLE);
}

#[test]
fn sampler_tables() {
    assert_eq!(tails(VARIANCE, 4 * KAPPA), C_TAILS);
    assert_eq!(tails(VARIANCE, 1), Z_TAILS);
}

#[test]
fn decay_factors() {
    let [first, second] = STRETCH_LAYERS.map(|layer| 1 + layer.mask_factor.pow(2) as u64);
    let mut power = Real::exp_minus(1, 2 * VARIANCE * first * second);
    for factor in DECAY_FACTORS {
        assert_eq!(power.leading_places(), factor);
        power = power * power;
    }
}

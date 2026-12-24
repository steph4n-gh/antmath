//! The ring R = Z\[X\]/(X²⁵⁶ + 1), and matrix products over it.
//!
//! Every product is taken modulo the prime q, by a number-theoretic transform. That also serves
//! layers 1 and 2, whose moduli are powers of two: their products stay below 2⁴⁴ in size, so the
//! centred residue modulo q is the exact integer.

pub(crate) mod field;
pub(crate) mod ntt;

pub use field::BACKEND;
pub(crate) use ntt::{BATCH, BatchInput, Rows4Batch8};

use vrf_primitives::secret::erase;

use crate::params::PRIME;
use field::SplitWord;

/// The degree of the ring.
pub const DEGREE: usize = 256;

/// An element of R with small coefficients: a secret, a mask or a response.
pub type Poly = [i32; DEGREE];

/// An element of R reduced by a layer's modulus, with coefficients in `0..modulus`.
pub type Residues = [i64; DEGREE];

/// Multiplies by X.
#[cfg(test)]
pub fn multiply_by_x(f: &mut Poly) {
    let old = *f;
    f[0] = -old[DEGREE - 1];
    for n in 1..DEGREE {
        f[n] = old[n - 1];
    }
}

/// Maps `-q..q` to `0..q`.
#[inline(always)]
pub fn raise(x: i64) -> i64 {
    x + ((x >> 63) & PRIME)
}

/// Maps `0..q` to the representative of least size.
#[inline(always)]
pub const fn centre(x: i64) -> i64 {
    x - (((PRIME / 2 - x) >> 63) & PRIME)
}

/// A public matrix over R, stored transformed in a single flat contiguous array of 27-bit split
/// Montgomery words (`[row][root][col]`) with zero per-row heap indirection.
#[derive(Clone)]
pub struct Matrix {
    rows: usize,
    columns: usize,
    data: Vec<SplitWord>,
}

impl Matrix {
    /// Takes the entries row by row.
    pub fn new(entries: &[Residues], columns: usize) -> Self {
        let rows = entries.len() / columns;
        let row_len = DEGREE * columns;
        let mut data = Vec::with_capacity(rows * row_len);
        for i in 0..rows {
            data.extend_from_slice(&ntt::transform_row(
                &entries[i * columns..(i + 1) * columns],
            ));
        }
        Self {
            rows,
            columns,
            data,
        }
    }

    /// A·v modulo q.
    pub fn product(&self, v: &[Poly]) -> Vec<Residues> {
        let mut v_hat = ntt::transform_vector(v);
        let row_len = DEGREE * self.columns;
        let mut result = Vec::with_capacity(self.rows);
        for i in 0..self.rows {
            let row = &self.data[i * row_len..(i + 1) * row_len];
            result.push(ntt::inner_product_single(row, &v_hat, self.columns));
        }
        erase(&mut v_hat);
        result
    }

    /// A·v + B·w modulo q, for matrices of equal height where `self` has 1 column (`t_i`).
    pub fn sum_of_products(&self, v: &[Poly], other: &Self, w: &[Poly]) -> Vec<Residues> {
        debug_assert_eq!(self.columns, 1);
        let mut v_hat = ntt::transform_vector(v);
        let mut w_hat = ntt::transform_vector(w);
        let a_row_len = DEGREE * other.columns;
        let mut result = Vec::with_capacity(self.rows);
        for i in 0..self.rows {
            let t_row = &self.data[i * DEGREE..(i + 1) * DEGREE];
            let a_row = &other.data[i * a_row_len..(i + 1) * a_row_len];
            result.push(ntt::sum_of_inner_products_single(
                t_row,
                &v_hat,
                a_row,
                &w_hat,
                other.columns,
            ));
        }
        erase(&mut v_hat);
        erase(&mut w_hat);
        result
    }

    /// Computes 4 consecutive rows `row_base..row_base+4` of `self·c + other·z` across 8 responses
    /// in place (`out[r][lane][n]`), reading flat contiguous matrices with zero pointer chasing.
    #[inline]
    pub fn rows4_sum_of_products_batch8_inplace(
        &self,
        row_base: usize,
        other: &Self,
        input: &BatchInput,
        out: &mut Rows4Batch8,
    ) {
        debug_assert_eq!(self.columns, 1);
        ntt::sum_of_inner_products_batch8_rows4_inplace(
            &self.data,
            &other.data,
            row_base,
            input,
            out,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::params::{MAX_QUOTIENT, Shape};
    use crate::sample;

    fn schoolbook(row: &[Residues], vector: &[Poly]) -> Residues {
        let mut sum = [0i128; DEGREE];
        for (a, mut z) in row.iter().zip(vector.iter().copied()) {
            for &a in a {
                for (sum, &z) in sum.iter_mut().zip(&z) {
                    *sum += i128::from(a) * i128::from(z);
                }
                multiply_by_x(&mut z);
            }
        }
        sum.map(|x| x.rem_euclid(PRIME.into()) as i64)
    }

    fn check(row: &[Residues], vector: &[Poly]) {
        let product = Matrix::new(row, row.len()).product(vector);
        assert_eq!(product, [schoolbook(row, vector)]);
        if row.len() > 1 {
            let (first, rest) = (
                Matrix::new(&row[..1], 1),
                Matrix::new(&row[1..], row.len() - 1),
            );
            assert_eq!(
                first.sum_of_products(&vector[..1], &rest, &vector[1..]),
                product
            );

            let first4 = Matrix::new(&[row[0]; 4], 1);
            let mut rest_entries = Vec::with_capacity(4 * (row.len() - 1));
            for _ in 0..4 {
                rest_entries.extend_from_slice(&row[1..]);
            }
            let rest4 = Matrix::new(&rest_entries, row.len() - 1);
            let mut input = BatchInput::with_cols(rest4.columns);
            let c_batch = [vector[0]; BATCH];
            let z_refs: [&[Poly]; BATCH] = [&vector[1..]; BATCH];
            input.load_polys(&c_batch, &z_refs);
            let mut out: Rows4Batch8 = [[[0i64; DEGREE]; BATCH]; 4];
            first4.rows4_sum_of_products_batch8_inplace(0, &rest4, &input, &mut out);
            for r in 0..4 {
                for lane in 0..BATCH {
                    assert_eq!(out[r][lane], product[0]);
                }
            }
        }
    }

    const WIDEST: usize = 37;

    #[test]
    fn centring_turns_just_above_half_the_prime() {
        assert_eq!(
            [0, PRIME / 2, PRIME / 2 + 1, PRIME - 1].map(centre),
            [0, PRIME / 2, -(PRIME / 2), -1]
        );
    }

    #[test]
    fn random_products_match_the_schoolbook() {
        let mut stream = xof(0, &[]);
        for columns in [1, 4, 10, WIDEST] {
            let row = sample::uniform(
                &mut stream,
                Shape {
                    rows: 1,
                    columns,
                    modulus: PRIME,
                    bits: 48,
                },
            );
            let vector = sample::uniform(
                &mut stream,
                Shape {
                    rows: 1,
                    columns,
                    modulus: 1 << 24,
                    bits: 24,
                },
            );
            let signed = |f: &Residues| f.map(|x| x as i32 - (1 << 23));
            check(&row, &vector.iter().map(signed).collect::<Vec<_>>());
        }
    }

    #[test]
    fn extreme_products_match_the_schoolbook() {
        for a in [0, 1, PRIME / 2, PRIME / 2 + 1, PRIME - 1] {
            for z in [-1, 0, 1, MAX_QUOTIENT] {
                check(&[[a; DEGREE]; WIDEST], &[[z; DEGREE]; WIDEST]);

                let (mut constant_a, mut constant_z) = ([0; DEGREE], [0; DEGREE]);
                (constant_a[0], constant_z[0]) = (a, z);
                check(&[constant_a; WIDEST], &[constant_z; WIDEST]);
            }
        }
    }
}

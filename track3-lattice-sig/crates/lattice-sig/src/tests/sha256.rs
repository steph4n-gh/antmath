//! SHA-256, which the test vectors use for their digests. The VRF itself does not use it.

use std::array;

/// The first 32 binary places of the square or cube roots of the first primes.
fn root_fractions<const COUNT: usize>(degree: u32) -> [u32; COUNT] {
    let mut primes = (2u128..).filter(|&n| (2..n).all(|d| n % d != 0));
    array::from_fn(|_| {
        let target = primes.next().unwrap() << (32 * degree);
        let try_bit = |root: u128, bit: u32| {
            let larger = root | (1 << bit);
            if larger.pow(degree) <= target {
                larger
            } else {
                root
            }
        };
        (0..36).rfold(0, try_bit) as u32
    })
}

/// The digest, in hexadecimal.
pub fn sha256(data: &[u8]) -> String {
    let mut padded = [data, &[0x80]].concat();
    padded.resize((padded.len() + 8).next_multiple_of(64) - 8, 0);
    padded.extend((8 * data.len() as u64).to_be_bytes());

    let constants = root_fractions::<64>(3);
    let mut state = root_fractions::<8>(2);
    let sum = |words: &[u32]| words.iter().copied().fold(0, u32::wrapping_add);

    for block in padded.chunks(64) {
        let mut w: Vec<_> = block
            .as_chunks()
            .0
            .iter()
            .copied()
            .map(u32::from_be_bytes)
            .collect();
        for i in 16..64 {
            let (x, y) = (w[i - 15], w[i - 2]);
            let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
            let s1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
            w.push(sum(&[w[i - 16], s0, w[i - 7], s1]));
        }
        let mixed = w
            .into_iter()
            .zip(constants)
            .fold(state, |[a, b, c, d, e, f, g, h], (w, k)| {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let t = sum(&[h, s1, (e & f) ^ (!e & g), k, w]);
                let majority = (a & b) ^ (a & c) ^ (b & c);
                [sum(&[t, s0, majority]), a, b, c, sum(&[d, t]), e, f, g]
            });
        state = array::from_fn(|i| state[i].wrapping_add(mixed[i]));
    }
    super::hex(state.map(u32::to_be_bytes).as_flattened())
}

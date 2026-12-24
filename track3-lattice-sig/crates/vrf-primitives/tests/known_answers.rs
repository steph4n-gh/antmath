//! Known answers, from Python's `hashlib` (SHAKE256), NIST's examples (SHAKE128, AES, Ascon-Hash256) and test case 2
//! of the GCM specification, and comparisons of calls with each other.

use vrf_primitives::aes::{Block, PARALLEL_BLOCKS, aes128, aes256};
use vrf_primitives::ascon::{Lane, ROTATIONS, ROUNDS, State};
use vrf_primitives::field::{Unreduced, clmul, mul};
use vrf_primitives::keccak::{Shake256, Xof};
use vrf_primitives::keccak8::{Portable, STREAMS, Xof8};

fn hex<const N: usize>(digits: &str) -> [u8; N] {
    assert_eq!(digits.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&digits[2 * i..][..2], 16).unwrap())
}

fn block(digits: &str) -> u128 {
    u128::from_le_bytes(hex(digits))
}

#[test]
fn shake256() {
    for (len, expected) in [
        (0, "46b9dd2b0ba88d13233b3feb743eeb24"),
        (135, "c45dae624ad8a2f5aa7bac9d7557737f"),
        (136, "b7ff4073b3f5a8eabd6e17705ca7f676"),
        (137, "01d90952c642a5eb2a8fc9d713f843a4"),
        (500, "3480d44a3cfac940f64d357410bae92c"),
    ] {
        let message: Vec<u8> = (0..=255).cycle().take(len).collect();
        assert_eq!(
            Xof::shake256().with(&message).finish().read(),
            hex::<16>(expected)
        );
        assert_eq!(Shake256::hash::<16>(&message), hex::<16>(expected));
    }
}

/// Official NIST FIPS 202 SHAKE256 test vectors (empty, "abc", 1600-bit 0xA3, 1600-bit zero)
/// plus split-absorb and split-squeeze equivalence across block boundaries.
#[test]
fn shake256_nist_fips202_vectors() {
    assert_eq!(
        Shake256::hash::<32>(b""),
        hex::<32>("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")
    );
    let empty64 = Shake256::hash::<64>(b"");
    assert_eq!(
        empty64[32..],
        hex::<32>("d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be")
    );
    let abc64 = Shake256::hash::<64>(b"abc");
    assert_eq!(
        abc64[..32],
        hex::<32>("483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739")
    );
    assert_eq!(
        abc64[32..],
        hex::<32>("d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4")
    );
    let zero200 = Shake256::hash::<64>(&[0u8; 200]);
    assert_eq!(
        zero200[..32],
        hex::<32>("f5b4aefe08723672c27a362592cde8d257953de0fcfc254f2a35c97e71cd4b35")
    );
    assert_eq!(
        zero200[32..],
        hex::<32>("dfeb6f42052fd989a29669d7834e2924fd0e02c4ca93750337ba8b7764474b69")
    );
    let whole: [u8; 512] = Shake256::hash(&[0xa3; 200]);
    assert_eq!(
        whole[..32],
        hex::<32>("cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d")
    );
    assert_eq!(
        whole[480..],
        hex::<32>("6a1a9d7846436e4dca5728b6f760eef0ca92bf0be5615e96959d767197a0beeb")
    );
    for split in 0..=200 {
        let (head, tail) = [0xa3; 200].split_at(split);
        let mut stream = Shake256::new().with(head).clone().with(tail).finish();
        let mut out = [0; 512];
        stream.squeeze(&mut out[..split]);
        out[split] = stream.byte();
        stream.squeeze(&mut out[split + 1..]);
        assert_eq!(out, whole);
    }
}

#[test]
fn eight_shake256_streams_match_single_ones() {
    let word = |stream: usize, index: usize| {
        ((777 * stream + index) as u64).wrapping_mul(0x0101_0101_0101_0101)
    };
    for words in [0, 1, 16, 17, 18, 34, 35] {
        for tail in 0..8 {
            let mut batch = Xof8::shake256();
            for j in 0..words {
                let row: [u64; 8] = std::array::from_fn(|i| word(i, j));
                batch.absorb::<Portable>(&row);
            }
            let last = std::array::from_fn(|i| word(i, words));
            let mut output = if tail == 0 {
                batch.finish()
            } else {
                batch.finish_with(&last, tail)
            };
            let mut singles: [_; 8] = std::array::from_fn(|i| {
                let message: Vec<u8> = (0..=words).flat_map(|j| word(i, j).to_le_bytes()).collect();
                Shake256::new().with(&message[..8 * words + tail]).finish()
            });
            for _ in 0..20 {
                assert_eq!(
                    output.squeeze::<Portable>(),
                    singles.each_mut().map(|s| u64::from_le_bytes(s.read()))
                );
            }
        }
    }
}

/// The answers are NIST's examples for FIPS 202.
#[test]
fn shake128_in_parts() {
    let empty = "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26";
    assert_eq!(Xof::shake128().finish().read(), hex::<32>(empty));
    let long = "131ab8d2b594946b9c81333f9bb6e0ce75c3b93104fa3469d3917457385da037";
    let whole: [u8; 512] = Xof::shake128().with(&[0xa3; 200]).finish().read();
    assert_eq!(whole[..32], hex::<32>(long));
    assert_eq!(
        whole[480..],
        hex::<32>("44c9fb359fd56ac0a9a75a743cff6862f17d7259ab075216c0699511643b6439")
    );
    for split in 0..=200 {
        let (head, tail) = [0xa3; 200].split_at(split);
        let mut stream = Xof::shake128().with(head).clone().with(tail).finish();
        let mut out = [0; 512];
        stream.squeeze(&mut out[..split]);
        out[split] = stream.byte();
        stream.squeeze(&mut out[split + 1..]);
        assert_eq!(out, whole);
    }
}

#[test]
fn eight_streams_match_single_ones() {
    let word = |stream: usize, index: usize| {
        ((1000 * stream + index) as u64).wrapping_mul(0x0101_0101_0101_0101)
    };
    for words in 0..=43 {
        for tail in 0..8 {
            let mut batch = Xof8::shake128();
            for j in 0..words {
                let row: [u64; 8] = std::array::from_fn(|i| word(i, j));
                match j % 2 {
                    0 => batch.absorb::<Portable>(&row),
                    _ => batch.absorb_stripe::<Portable>(
                        row.map(u64::to_le_bytes).as_flattened().try_into().unwrap(),
                    ),
                }
            }
            let batch = batch.clone();
            let last = std::array::from_fn(|i| word(i, words));
            let mut output = if tail == 0 {
                batch.finish()
            } else {
                batch.finish_with(&last, tail)
            };
            let mut singles: [_; 8] = std::array::from_fn(|i| {
                let message: Vec<u8> = (0..=words).flat_map(|j| word(i, j).to_le_bytes()).collect();
                Xof::shake128().with(&message[..8 * words + tail]).finish()
            });
            for _ in 0..22 {
                assert_eq!(
                    output.squeeze::<Portable>(),
                    singles.each_mut().map(|s| u64::from_le_bytes(s.read()))
                );
                assert_eq!(
                    output.squeeze_stripe::<Portable>(),
                    singles.each_mut().map(|s| s.read::<8>()).as_flattened()
                );
            }
        }
    }
}

#[test]
fn aes_matches_fips_197_appendix_c() {
    let (low, high) = (
        block("000102030405060708090a0b0c0d0e0f"),
        block("101112131415161718191a1b1c1d1e1f"),
    );
    let plaintext = block("00112233445566778899aabbccddeeff");
    assert_eq!(
        aes128(low).encrypt(plaintext),
        block("69c4e0d86a7b0430d8cdb78070b4c55a")
    );
    assert_eq!(
        aes256(low, high).encrypt(plaintext),
        block("8ea2b7ca516745bfeafc49904b496089")
    );
}

#[test]
fn the_sbox_is_an_affine_map_of_the_inverse() {
    let times = |a: u8, b: u8| {
        let wide = clmul(a.into(), b.into());
        (8..15)
            .rev()
            .fold(wide, |x, i| x ^ (((x >> i) & 1) * (0x11b << (i - 8)))) as u8
    };
    for x in 0..=255u8 {
        let inverse = (0..=255).find(|&y| times(x, y) == 1).unwrap_or(0);
        let expected = (0..5).fold(0x63, |sum, i| sum ^ inverse.rotate_left(i));
        let mut blocks = [u128::from_le_bytes([x; 16]); 8];
        u128::last_round(&mut blocks, 0);
        assert_eq!(blocks, [u128::from_le_bytes([expected; 16]); 8]);
    }
}

#[test]
fn filled_blocks_match_single_ones() {
    let cipher = aes256(7, 8);
    for low in 0..32 {
        let nonce = 0x1234 << 60 | low;
        let mut out = [0; 25];
        cipher.fill(nonce, &mut out);
        for (i, block) in (0..).zip(out) {
            assert_eq!(block, cipher.encrypt(nonce ^ i));
        }
        assert_eq!(cipher.encrypt_counters(nonce), out[..8]);
    }
}

#[test]
fn a_long_fill_keeps_counting() {
    let cipher = aes128(7);
    let mut out = vec![0; 70_000];
    cipher.fill(3 << 64, &mut out);
    for i in [255, 256, 264, 65_535, 65_536, 69_999] {
        assert_eq!(out[i], cipher.encrypt(3 << 64 | i as u128));
    }
}

/// GHASH uses the same field, with the bits of each element in the opposite order.
#[test]
fn the_field_matches_test_case_2_of_gcm() {
    let h = 0x66e94bd4ef8a2c3b884cfa59ca342b2e_u128.reverse_bits();
    let ciphertext = 0x0388dace60b6a392f328c2b971b2fe78_u128.reverse_bits();
    assert_eq!(
        mul(ciphertext, h),
        0x5e2ec746917062882c85b0685353deb7_u128.reverse_bits()
    );
    let mut sum = Unreduced::zero();
    sum.add_product(ciphertext, mul(h, h));
    sum.add_product(128_u128.reverse_bits(), h);
    assert_eq!(
        sum.reduce(),
        0xf38cbb1ad69223dcc3457ae5b6b0f885_u128.reverse_bits()
    );
    assert_eq!(
        clmul(u64::MAX, u64::MAX),
        0x5555_5555_5555_5555_5555_5555_5555_5555
    );
}

#[test]
fn a_product_added_twice_cancels() {
    let mut sum = Unreduced::zero();
    sum.add_product(u128::MAX, u128::MAX / 3);
    sum.add_product(u128::MAX, u128::MAX / 3);
    assert_eq!(sum.reduce(), 0);
}

#[test]
fn ascon_gives_the_hash256_digest_of_the_empty_string() {
    let mut state = State([0x0000_0801_00cc_0002_u64, 0, 0, 0, 0]).forwards(0, ROUNDS);
    state.0[0] ^= 1;
    let digest: [_; 4] = std::array::from_fn(|_| {
        state = state.forwards(0, ROUNDS);
        state.0[0].to_le_bytes()
    });
    assert_eq!(
        digest.as_flattened(),
        hex::<32>("0b3be5850f2f6b98caf29f8fdea89b64a1fa70aa249b8f839bd53baa304d92b2")
    );
}

#[test]
fn ascon_backwards_undoes_forwards() {
    let state = State([1_u64, 2, 3, 4, u64::MAX / 7]);
    assert_eq!(state.forwards(0, ROUNDS).backwards(0, ROUNDS).0, state.0);
    assert_eq!(
        state.forwards(0, 11).backwards(6, 11).0,
        state.forwards(0, 6).0
    );
}

#[test]
fn the_public_constants() {
    assert_eq!((ROUNDS, STREAMS, PARALLEL_BLOCKS), (12, 8, 8));
    assert_eq!(ROTATIONS, [[19, 28], [61, 39], [1, 6], [10, 17], [7, 41]]);
}

/// Sixty-four elements of GF(2^128).
#[derive(Clone, Copy, Debug, PartialEq)]
struct Wide([u128; 64]);

impl Lane for Wide {
    fn from_bits(bits: u64) -> Self {
        Self(std::array::from_fn(|j| (bits >> j & 1).into()))
    }

    fn xor(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|j| self.0[j] ^ other.0[j]))
    }

    fn and(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|j| mul(self.0[j], other.0[j])))
    }

    fn not(&self) -> Self {
        Self(self.0.map(|x| x ^ 1))
    }

    fn add_rotations(&self, a: u32, b: u32) -> Self {
        assert!(a < 64 && b < 64);
        Self(std::array::from_fn(|j| {
            self.0[j] ^ self.0[(j + a as usize) % 64] ^ self.0[(j + b as usize) % 64]
        }))
    }
}

/// Over a field larger than F_2, where x x differs from x, the S-box layers are the polynomials in the form with chi.
#[test]
fn ascon_over_a_larger_field() {
    let mut coins = Xof::shake128().with(b"wide").finish();
    let state = State([(); 5].map(|_| Wide([(); 64].map(|_| u128::from_le_bytes(coins.read())))));
    let (mut forwards, mut backwards) = (state, state);
    forwards.sbox();
    backwards.inverse_sbox();
    for j in 0..64 {
        let x = state.0.map(|lane| lane.0[j]);
        let y = [x[0] ^ x[4], x[1], x[2] ^ x[1], x[3], x[4] ^ x[3]];
        let y: [_; 5] = std::array::from_fn(|i| y[i] ^ mul(y[(i + 1) % 5] ^ 1, y[(i + 2) % 5]));
        assert_eq!(
            forwards.0.map(|lane| lane.0[j]),
            [y[0] ^ y[4], y[1] ^ y[0], y[2] ^ 1, y[3] ^ y[2], y[4]]
        );
        let z = [
            x[0] ^ x[4],
            x[1] ^ x[0] ^ x[4],
            x[2] ^ 1,
            x[3] ^ x[2] ^ 1,
            x[4],
        ];
        let z: [_; 5] = std::array::from_fn(|i| {
            let inner = z[(i + 2) % 5] ^ mul(z[(i + 3) % 5] ^ 1, z[(i + 4) % 5]);
            z[i] ^ mul(z[(i + 1) % 5] ^ 1, inner)
        });
        let last = z[4] ^ z[3];
        assert_eq!(
            backwards.0.map(|lane| lane.0[j]),
            [z[0] ^ last, z[1], z[2] ^ z[1], z[3], last]
        );
    }
    let bits = State([1_u64, 2, 3, 4, u64::MAX / 7]);
    let lift = |state: State<u64>| State(state.0.map(Wide::from_bits));
    assert_eq!(
        lift(bits).forwards(0, ROUNDS).0,
        lift(bits.forwards(0, ROUNDS)).0
    );
    assert_eq!(
        lift(bits).backwards(0, ROUNDS).0,
        lift(bits.backwards(0, ROUNDS)).0
    );
    assert_eq!(state.xor(&lift(bits)).xor(&state).0, lift(bits).0);
}

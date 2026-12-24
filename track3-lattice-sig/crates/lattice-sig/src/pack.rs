//! Little-endian bit packing, the Pack of SPEC.md §1. Timing depends only on the lengths.

/// Appends numbers of `width` bits each, which must fill a whole number of bytes. The width is at
/// most 56, so that a number fits in a 64-bit buffer beside a partial byte.
pub fn pack(bytes: &mut Vec<u8>, numbers: &[i64], width: usize) {
    let mut buffer = 0u64;
    let mut held = 0;
    for i in 0..numbers.len() {
        buffer |= (numbers[i] as u64) << held;
        held += width;
        while held >= 8 {
            bytes.push(buffer as u8);
            buffer >>= 8;
            held -= 8;
        }
    }
}

/// The number of `width` bits, from 1 to 56, that begins at bit `start`.
#[inline]
pub fn unpack(bytes: &[u8], start: usize, width: usize) -> i64 {
    let (first, last) = (start / 8, (start + width - 1) / 8);
    let mut buffer = 0u64;
    if bytes.len() - first >= 8 {
        let mut word = [0; 8];
        word.copy_from_slice(&bytes[first..first + 8]);
        buffer = u64::from_le_bytes(word);
    } else {
        for i in first..last + 1 {
            buffer |= (bytes[i] as u64) << (8 * (i - first));
        }
    }
    ((buffer >> (start % 8)) & ((1 << width) - 1)) as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packing_is_little_endian() {
        let mut bytes = Vec::new();
        pack(&mut bytes, &[0x321, 0x654], 12);
        assert_eq!(bytes, [0x21, 0x43, 0x65]);
        assert_eq!(
            [unpack(&bytes, 0, 12), unpack(&bytes, 12, 12)],
            [0x321, 0x654]
        );
    }
}

//! Erasure of secrets.

use std::sync::atomic::{Ordering, compiler_fence};

/// Overwrites every element of `values` with `T::default()` using volatile writes followed by a
/// compiler fence so the optimiser cannot elide the scrub even at the end of a value's lifetime.
///
/// For primitive integer/array types and `#[derive(Default)]` structs composed of them,
/// `T::default()` is all-zeros. Callers needing guaranteed all-zero byte erasure regardless of
/// `Default` should use [`erase_bytes`].
#[allow(unsafe_code)]
pub fn erase<T: Copy + Default>(values: &mut [T]) {
    let scrub = T::default();
    for slot in values.iter_mut() {
        // SAFETY: `slot` is a valid, aligned, uniquely borrowed mutable reference.
        unsafe { std::ptr::write_volatile(slot, scrub) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Fast volatile zeroization for byte buffers using aligned `u64` volatile writes for the bulk
/// body and byte volatile writes for any unaligned prefix/suffix.
#[allow(unsafe_code)]
pub fn erase_bytes(bytes: &mut [u8]) {
    // SAFETY: `u8` -> `u64` alignment split is valid for writes of `0u64` (all-zero bit pattern).
    let (prefix, middle, suffix) = unsafe { bytes.align_to_mut::<u64>() };
    for b in prefix {
        unsafe { std::ptr::write_volatile(b, 0u8) };
    }
    for w in middle {
        unsafe { std::ptr::write_volatile(w, 0u64) };
    }
    for b in suffix {
        unsafe { std::ptr::write_volatile(b, 0u8) };
    }
    compiler_fence(Ordering::SeqCst);
}

#[cfg(test)]
mod tests {
    #[test]
    fn erase_overwrites_every_value() {
        let mut values = [u64::MAX; 5];
        super::erase(&mut values);
        assert_eq!(values, [0; 5]);
    }
}

//! Drop-in mitigation for the glibc 2.39+ `free()` live-heap speculative coalescing side channel.
//!
//! # Threat Model & Mechanism
//!
//! When glibc's `_int_free_merge_chunk` frees a heap chunk that does not go into tcache/fastbins,
//! branch prediction trained on coalescing frees can speculatively execute `unlink_chunk` against
//! an adjacent **live** heap chunk:
//!
//! - **Forward coalescing** (freeing the chunk immediately *before* a live secret): speculatively
//!   loads and dereferences offsets `0..16` (`fd`, `bk`) and, for large chunks, `16..32`
//!   (`fd_nextsize`, `bk_nextsize`) of the live chunk's user payload.
//! - **Backward coalescing** (freeing the chunk immediately *after* a live secret): speculatively
//!   loads `mchunk_prev_size`, which overlaps the **last 8 bytes** of the live chunk's usable
//!   space, subtracts it from the freed chunk's address, and dereferences the resulting pointer.
//!
//! This crate wraps secret heap allocations with:
//! - A leading dead zone of at least [`HEAD_GUARD`] (32) bytes before the secret payload.
//! - A trailing dead zone of at least [`TAIL_GUARD`] (8) bytes after the secret payload, rounded up
//!   to glibc's `16k + 8` heap-request boundary so standard small/large heap chunks cover
//!   `next_chunk->mchunk_prev_size` cleanly. Note: Rust's [`std::alloc::GlobalAlloc`] trait does
//!   not expose glibc's `malloc_usable_size()`, so glibc `>= 128 KiB` `mmap` page-rounding and
//!   rare unsorted-bin split remainders (<= 16 B) can leave tail slack beyond `alloc_len`; for
//!   strict zero-slack across all glibc allocations in C, use `c/padded_secret.h` which claims
//!   `malloc_usable_size()` directly.
//! - Non-canonical poison bytes ([`POISON_BYTE`] = `0x55`, forming `0x5555_5555_5555_5555`) in
//!   both dead zones, which are public constants and non-canonical on x86-64 (4- and 5-level
//!   paging) and unmapped on AArch64.
//! - Volatile zeroization of secret bytes on [`Drop`] (keeping the `0x55` guard zones intact
//!   through `dealloc`), constant-time equality (`ct_eq`), and redacted [`fmt::Debug`].

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::fmt;
use std::hint::black_box;
use std::mem::{self, MaybeUninit};
use std::ptr::{self, NonNull};
use std::sync::atomic::{compiler_fence, Ordering};

/// Minimum leading dead zone in bytes (covers glibc `fd`, `bk`, `fd_nextsize`, `bk_nextsize`).
pub const HEAD_GUARD: usize = 32;

/// Minimum trailing dead zone in bytes (covers glibc `next_chunk->mchunk_prev_size`).
pub const TAIL_GUARD: usize = 8;

/// Non-canonical poison byte written to head and tail guard zones (`0x5555_5555_5555_5555`).
pub const POISON_BYTE: u8 = 0x55;

/// 64-bit non-canonical poison word corresponding to eight [`POISON_BYTE`] bytes.
pub const POISON_WORD: u64 = 0x5555_5555_5555_5555;

const BUF_ALIGN: usize = 16;

/// Error returned by fallible allocation constructors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocError {
    /// Requested length overflowed allocation layout calculations.
    LayoutOverflow,
    /// Underlying heap allocator returned null.
    OutOfMemory,
}

impl fmt::Display for AllocError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AllocError::LayoutOverflow => f.write_str("padded-secret allocation layout overflow"),
            AllocError::OutOfMemory => f.write_str("padded-secret allocation out of memory"),
        }
    }
}

impl std::error::Error for AllocError {}

#[inline]
const fn align_up(value: usize, align: usize) -> Option<usize> {
    let mask = align - 1;
    match value.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

/// Rounds `min_total` up to the smallest `16k + 8 >= min_total` (matching 64-bit glibc's standard
/// heap chunk request boundary: 40, 56, 72, ...) to minimize tail slack before
/// `next_chunk->mchunk_prev_size` within Rust's `GlobalAlloc` contract.
#[inline]
const fn round_glibc_usable(min_total: usize) -> Option<usize> {
    let bumped = match min_total.checked_add(7) {
        Some(v) => v,
        None => return None,
    };
    let rounded = match (bumped & !15usize).checked_add(8) {
        Some(v) => v,
        None => return None,
    };
    if rounded > isize::MAX as usize {
        return None;
    }
    Some(rounded)
}

fn compute_layout(data_size: usize, data_align: usize) -> Result<(Layout, usize), AllocError> {
    debug_assert!(data_align.is_power_of_two());
    let alloc_align = if data_align < 8 { 8 } else { data_align };
    let head_offset = align_up(HEAD_GUARD, data_align).ok_or(AllocError::LayoutOverflow)?;
    let end_of_data = head_offset
        .checked_add(data_size)
        .ok_or(AllocError::LayoutOverflow)?;
    let min_total = end_of_data
        .checked_add(TAIL_GUARD)
        .ok_or(AllocError::LayoutOverflow)?;
    let alloc_len = round_glibc_usable(min_total).ok_or(AllocError::LayoutOverflow)?;
    let layout = Layout::from_size_align(alloc_len, alloc_align)
        .map_err(|_| AllocError::LayoutOverflow)?;
    Ok((layout, head_offset))
}

/// Volatile-zeroizes `len` bytes starting at `ptr`, followed by a `SeqCst` compiler fence so
/// optimizing compilers cannot elide the stores.
///
/// # Safety
/// `ptr` must be valid for writes of `len` contiguous bytes.
#[inline(never)]
unsafe fn volatile_zero_raw(ptr: *mut u8, len: usize) {
    let mut i = 0;
    while i < len {
        // SAFETY: caller guarantees ptr..ptr+len is valid for writes.
        unsafe { ptr::write_volatile(ptr.add(i), 0u8) };
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile-zeroizes every byte in `buf`.
pub fn volatile_zero(buf: &mut [u8]) {
    // SAFETY: slice pointer is valid for writes of `buf.len()` bytes.
    unsafe { volatile_zero_raw(buf.as_mut_ptr(), buf.len()) };
}

/// Constant-time equality comparison for two byte slices.
///
/// Returns `false` immediately if lengths differ (length is public); otherwise inspects every
/// byte via `black_box`-guarded bitwise accumulation to prevent short-circuiting.
#[inline(never)]
pub fn ct_eq_slices(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= black_box(x ^ y);
    }
    black_box(diff) == 0
}

#[inline]
fn all_poison(bytes: &[u8]) -> bool {
    let mut diff: u8 = 0;
    for &b in bytes {
        diff |= black_box(b ^ POISON_BYTE);
    }
    black_box(diff) == 0
}

/// Variable-length heap secret buffer protected with >=32-byte leading and >=8-byte trailing
/// non-canonical (`0x55`) guard zones.
pub struct PaddedSecretBuf {
    alloc_ptr: NonNull<u8>,
    layout: Layout,
    len: usize,
}

// SAFETY: `PaddedSecretBuf` uniquely owns its heap allocation of plain `u8` bytes.
unsafe impl Send for PaddedSecretBuf {}
// SAFETY: Shared references only allow read access to immutable byte slices.
unsafe impl Sync for PaddedSecretBuf {}

impl PaddedSecretBuf {
    /// Allocates a zero-initialized padded secret buffer of `len` bytes.
    pub fn try_new_zeroed(len: usize) -> Result<Self, AllocError> {
        let (layout, head_offset) = compute_layout(len, BUF_ALIGN)?;
        debug_assert_eq!(head_offset, HEAD_GUARD);

        // SAFETY: `layout.size()` is always >= HEAD_GUARD + TAIL_GUARD (40 > 0).
        let raw = unsafe { alloc(layout) };
        let alloc_ptr = NonNull::new(raw).ok_or(AllocError::OutOfMemory)?;

        // SAFETY: `alloc_ptr` owns `layout.size()` writable bytes.
        unsafe {
            ptr::write_bytes(alloc_ptr.as_ptr(), POISON_BYTE, HEAD_GUARD);
            ptr::write_bytes(alloc_ptr.as_ptr().add(HEAD_GUARD), 0u8, len);
            let tail_start = HEAD_GUARD + len;
            ptr::write_bytes(
                alloc_ptr.as_ptr().add(tail_start),
                POISON_BYTE,
                layout.size() - tail_start,
            );
        }

        Ok(Self {
            alloc_ptr,
            layout,
            len,
        })
    }

    /// Allocates a zero-initialized padded secret buffer of `len` bytes, aborting via the
    /// global OOM handler on allocation failure or panicking on layout overflow.
    pub fn new_zeroed(len: usize) -> Self {
        match Self::try_new_zeroed(len) {
            Ok(buf) => buf,
            Err(AllocError::LayoutOverflow) => panic!("padded-secret buffer layout overflow"),
            Err(AllocError::OutOfMemory) => {
                let (layout, _) = compute_layout(len, BUF_ALIGN).expect("checked");
                handle_alloc_error(layout);
            }
        }
    }

    /// Allocates a padded secret buffer initialized with a copy of `data`.
    pub fn try_from_slice(data: &[u8]) -> Result<Self, AllocError> {
        let mut buf = Self::try_new_zeroed(data.len())?;
        buf.as_mut_slice().copy_from_slice(data);
        Ok(buf)
    }

    /// Allocates a padded secret buffer initialized with a copy of `data`.
    pub fn from_slice(data: &[u8]) -> Self {
        let mut buf = Self::new_zeroed(data.len());
        buf.as_mut_slice().copy_from_slice(data);
        buf
    }

    /// Copies `v` into a padded secret buffer and volatile-zeroizes `v`'s entire owned buffer
    /// (including spare capacity `v.len()..v.capacity()`) before dropping it.
    pub fn from_vec(mut v: Vec<u8>) -> Self {
        let buf = Self::from_slice(&v);
        let cap = v.capacity();
        if cap > 0 {
            // SAFETY: `v.as_mut_ptr()` owns `cap` writable bytes for the lifetime of `v`;
            // `volatile_zero_raw` writes zero bytes without reading uninitialized spare capacity.
            unsafe {
                volatile_zero_raw(v.as_mut_ptr(), cap);
            }
        }
        buf
    }

    /// Secret payload length in bytes (excluding guard zones).
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the secret payload length is zero.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Base pointer of the underlying heap allocation (start of head guard zone).
    #[inline]
    pub fn alloc_ptr(&self) -> *const u8 {
        self.alloc_ptr.as_ptr()
    }

    /// Total underlying heap allocation size in bytes (head guard + payload + tail guard).
    #[inline]
    pub fn alloc_len(&self) -> usize {
        self.layout.size()
    }

    /// Pointer to the start of the secret payload (`alloc_ptr + HEAD_GUARD`).
    #[inline]
    pub fn data_ptr(&self) -> *const u8 {
        // SAFETY: `HEAD_GUARD <= self.layout.size()`.
        unsafe { self.alloc_ptr.as_ptr().add(HEAD_GUARD) }
    }

    #[inline]
    fn data_ptr_mut(&mut self) -> *mut u8 {
        // SAFETY: `HEAD_GUARD <= self.layout.size()`.
        unsafe { self.alloc_ptr.as_ptr().add(HEAD_GUARD) }
    }

    /// Exposes the secret payload as an immutable byte slice.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `data_ptr..data_ptr+len` is initialized and valid for reads.
        unsafe { std::slice::from_raw_parts(self.data_ptr(), self.len) }
    }

    /// Exposes the secret payload as a mutable byte slice.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        let len = self.len;
        // SAFETY: `data_ptr_mut..data_ptr_mut+len` is initialized and exclusively owned.
        unsafe { std::slice::from_raw_parts_mut(self.data_ptr_mut(), len) }
    }

    /// Alias for [`Self::as_slice`].
    #[inline]
    pub fn expose(&self) -> &[u8] {
        self.as_slice()
    }

    /// Alias for [`Self::as_mut_slice`].
    #[inline]
    pub fn expose_mut(&mut self) -> &mut [u8] {
        self.as_mut_slice()
    }

    /// Leading guard bytes (`[alloc_ptr .. data_ptr)`).
    #[inline]
    pub fn head_guard(&self) -> &[u8] {
        // SAFETY: `HEAD_GUARD` bytes at `alloc_ptr` are initialized with `POISON_BYTE`.
        unsafe { std::slice::from_raw_parts(self.alloc_ptr.as_ptr(), HEAD_GUARD) }
    }

    /// Trailing guard bytes (`[data_end .. alloc_end)`).
    #[inline]
    pub fn tail_guard(&self) -> &[u8] {
        let tail_start = HEAD_GUARD + self.len;
        let tail_len = self.layout.size() - tail_start;
        // SAFETY: `tail_start..layout.size()` is initialized with `POISON_BYTE`.
        unsafe { std::slice::from_raw_parts(self.alloc_ptr.as_ptr().add(tail_start), tail_len) }
    }

    /// Returns `true` if every byte of both head and tail guard zones still equals [`POISON_BYTE`].
    pub fn verify_guards(&self) -> bool {
        all_poison(self.head_guard()) && all_poison(self.tail_guard())
    }

    /// Constant-time equality check against another byte slice.
    #[inline]
    pub fn ct_eq(&self, other: &[u8]) -> bool {
        ct_eq_slices(self.as_slice(), other)
    }

    /// Volatile-zeroizes the secret payload while preserving the `0x55` guard zones.
    pub fn zeroize(&mut self) {
        let len = self.len;
        // SAFETY: `data_ptr_mut..data_ptr_mut+len` is valid for writes.
        unsafe { volatile_zero_raw(self.data_ptr_mut(), len) };
    }
}

impl Clone for PaddedSecretBuf {
    fn clone(&self) -> Self {
        Self::from_slice(self.as_slice())
    }
}

impl PartialEq for PaddedSecretBuf {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other.as_slice())
    }
}

impl Eq for PaddedSecretBuf {}

impl fmt::Debug for PaddedSecretBuf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PaddedSecretBuf([REDACTED; {} bytes])", self.len)
    }
}

impl Drop for PaddedSecretBuf {
    fn drop(&mut self) {
        self.zeroize();
        // SAFETY: `alloc_ptr` was allocated with `self.layout` by the global allocator.
        unsafe { dealloc(self.alloc_ptr.as_ptr(), self.layout) };
    }
}

struct BoxDeallocGuard {
    alloc_ptr: NonNull<u8>,
    layout: Layout,
    data_offset: usize,
    data_size: usize,
}

impl Drop for BoxDeallocGuard {
    fn drop(&mut self) {
        // SAFETY: `alloc_ptr` owns `layout.size()` bytes; `data_offset + data_size <= layout.size()`.
        unsafe {
            volatile_zero_raw(self.alloc_ptr.as_ptr().add(self.data_offset), self.data_size);
            dealloc(self.alloc_ptr.as_ptr(), self.layout);
        }
    }
}

/// Typed heap box protected with >=32-byte leading and >=8-byte trailing non-canonical (`0x55`)
/// guard zones, volatile zeroization on [`Drop`], and redacted [`fmt::Debug`].
pub struct PaddedSecretBox<T> {
    alloc_ptr: NonNull<u8>,
    layout: Layout,
    data_offset: usize,
    _marker: std::marker::PhantomData<T>,
}

// SAFETY: `PaddedSecretBox<T>` uniquely owns its heap-allocated `T`.
unsafe impl<T: Send> Send for PaddedSecretBox<T> {}
// SAFETY: Shared references provide `&T`, which is `Sync` iff `T: Sync`.
unsafe impl<T: Sync> Sync for PaddedSecretBox<T> {}

impl<T> PaddedSecretBox<T> {
    fn alloc_uninit() -> Result<(NonNull<u8>, Layout, usize), AllocError> {
        let data_size = mem::size_of::<T>();
        let data_align = mem::align_of::<T>();
        let (layout, data_offset) = compute_layout(data_size, data_align)?;

        // SAFETY: `layout.size() >= HEAD_GUARD + TAIL_GUARD > 0`.
        let raw = unsafe { alloc(layout) };
        let alloc_ptr = NonNull::new(raw).ok_or(AllocError::OutOfMemory)?;

        // SAFETY: `alloc_ptr` owns `layout.size()` writable bytes.
        unsafe {
            ptr::write_bytes(alloc_ptr.as_ptr(), POISON_BYTE, data_offset);
            let tail_start = data_offset + data_size;
            ptr::write_bytes(
                alloc_ptr.as_ptr().add(tail_start),
                POISON_BYTE,
                layout.size() - tail_start,
            );
        }

        Ok((alloc_ptr, layout, data_offset))
    }

    /// Allocates a padded heap slot and moves `value` into it.
    pub fn try_new(value: T) -> Result<Self, AllocError> {
        let (alloc_ptr, layout, data_offset) = Self::alloc_uninit()?;
        // SAFETY: `alloc_ptr + data_offset` is aligned to `align_of::<T>()` and writable for `size_of::<T>()`.
        unsafe {
            let slot = alloc_ptr.as_ptr().add(data_offset) as *mut T;
            ptr::write(slot, value);
        }
        Ok(Self {
            alloc_ptr,
            layout,
            data_offset,
            _marker: std::marker::PhantomData,
        })
    }

    /// Allocates a padded heap slot and moves `value` into it.
    pub fn new(value: T) -> Self {
        match Self::try_new(value) {
            Ok(b) => b,
            Err(AllocError::LayoutOverflow) => panic!("padded-secret box layout overflow"),
            Err(AllocError::OutOfMemory) => {
                let (layout, _) =
                    compute_layout(mem::size_of::<T>(), mem::align_of::<T>()).expect("checked");
                handle_alloc_error(layout);
            }
        }
    }

    /// Allocates a padded heap slot and initializes `T` directly in-place via `init`, avoiding
    /// intermediate copies of the secret on the stack.
    ///
    /// # Safety
    ///
    /// `init` must leave `*slot` fully initialized with a valid `T` whenever it returns normally
    /// (without panicking). If `init` panics, the pre-zeroed slot is volatile-zeroized and the
    /// underlying allocation is freed without running `T::drop`.
    pub unsafe fn new_in_place<F>(init: F) -> Self
    where
        F: FnOnce(&mut MaybeUninit<T>),
    {
        let (alloc_ptr, layout, data_offset) = match Self::alloc_uninit() {
            Ok(parts) => parts,
            Err(AllocError::LayoutOverflow) => panic!("padded-secret box layout overflow"),
            Err(AllocError::OutOfMemory) => {
                let (layout, _) =
                    compute_layout(mem::size_of::<T>(), mem::align_of::<T>()).expect("checked");
                handle_alloc_error(layout);
            }
        };

        // Ensure cleanup if `init` panics before ownership transfers into `Self`.
        let cleanup = BoxDeallocGuard {
            alloc_ptr,
            layout,
            data_offset,
            data_size: mem::size_of::<T>(),
        };

        // SAFETY: `slot` is properly aligned and points to `size_of::<T>()` allocated bytes.
        unsafe {
            let slot = alloc_ptr.as_ptr().add(data_offset) as *mut MaybeUninit<T>;
            ptr::write_bytes(slot as *mut u8, 0u8, mem::size_of::<T>());
            init(&mut *slot);
        }

        mem::forget(cleanup);
        Self {
            alloc_ptr,
            layout,
            data_offset,
            _marker: std::marker::PhantomData,
        }
    }

    /// Base pointer of the underlying heap allocation (start of head guard zone).
    #[inline]
    pub fn alloc_ptr(&self) -> *const u8 {
        self.alloc_ptr.as_ptr()
    }

    /// Total underlying heap allocation size in bytes.
    #[inline]
    pub fn alloc_len(&self) -> usize {
        self.layout.size()
    }

    /// Pointer to the stored `T` (`alloc_ptr + head_guard_len`).
    #[inline]
    pub fn data_ptr(&self) -> *const T {
        // SAFETY: `data_offset` is aligned to `align_of::<T>()` and within allocation bounds.
        unsafe { self.alloc_ptr.as_ptr().add(self.data_offset) as *const T }
    }

    #[inline]
    fn data_ptr_mut(&mut self) -> *mut T {
        // SAFETY: `data_offset` is aligned to `align_of::<T>()` and within allocation bounds.
        unsafe { self.alloc_ptr.as_ptr().add(self.data_offset) as *mut T }
    }

    /// Exposes a shared reference to the secret value.
    #[inline]
    pub fn expose(&self) -> &T {
        // SAFETY: `T` is initialized for the lifetime of `self`.
        unsafe { &*self.data_ptr() }
    }

    /// Exposes a mutable reference to the secret value.
    #[inline]
    pub fn expose_mut(&mut self) -> &mut T {
        // SAFETY: `T` is initialized and exclusively owned by `self`.
        unsafe { &mut *self.data_ptr_mut() }
    }

    /// Leading guard bytes (`[alloc_ptr .. data_ptr)`).
    #[inline]
    pub fn head_guard(&self) -> &[u8] {
        // SAFETY: `data_offset` bytes at `alloc_ptr` are initialized with `POISON_BYTE`.
        unsafe { std::slice::from_raw_parts(self.alloc_ptr.as_ptr(), self.data_offset) }
    }

    /// Trailing guard bytes (`[data_end .. alloc_end)`).
    #[inline]
    pub fn tail_guard(&self) -> &[u8] {
        let tail_start = self.data_offset + mem::size_of::<T>();
        let tail_len = self.layout.size() - tail_start;
        // SAFETY: `tail_start..layout.size()` is initialized with `POISON_BYTE`.
        unsafe { std::slice::from_raw_parts(self.alloc_ptr.as_ptr().add(tail_start), tail_len) }
    }

    /// Returns `true` if every byte of both head and tail guard zones still equals [`POISON_BYTE`].
    pub fn verify_guards(&self) -> bool {
        all_poison(self.head_guard()) && all_poison(self.tail_guard())
    }
}

impl<T: AsRef<[u8]>> PaddedSecretBox<T> {
    /// Constant-time byte comparison for types convertible to `&[u8]`.
    #[inline]
    pub fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_slices(self.expose().as_ref(), other.expose().as_ref())
    }
}

impl<T: Clone> Clone for PaddedSecretBox<T> {
    fn clone(&self) -> Self {
        Self::new(self.expose().clone())
    }
}

impl<T> fmt::Debug for PaddedSecretBox<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "PaddedSecretBox([REDACTED; {}])",
            std::any::type_name::<T>()
        )
    }
}

impl<T> Drop for PaddedSecretBox<T> {
    fn drop(&mut self) {
        let _guard = BoxDeallocGuard {
            alloc_ptr: self.alloc_ptr,
            layout: self.layout,
            data_offset: self.data_offset,
            data_size: mem::size_of::<T>(),
        };
        // SAFETY: `T` is valid and dropped exactly once here; `_guard` then zeroizes and frees.
        unsafe { ptr::drop_in_place(self.data_ptr_mut()) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering as AtomOrd};
    use std::sync::Arc;

    #[test]
    fn buf_layout_offsets_and_poison_across_sizes() {
        for &len in &[0usize, 1, 7, 8, 15, 16, 24, 31, 32, 33, 40, 64, 127, 4096] {
            let mut buf = PaddedSecretBuf::new_zeroed(len);
            for (i, b) in buf.as_mut_slice().iter_mut().enumerate() {
                *b = (i as u8).wrapping_mul(37).wrapping_add(1);
            }

            let alloc_start = buf.alloc_ptr() as usize;
            let data_start = buf.data_ptr() as usize;
            let data_end = data_start + buf.len();
            let alloc_end = alloc_start + buf.alloc_len();

            assert!(
                data_start - alloc_start >= HEAD_GUARD,
                "len={len}: head gap {} < {HEAD_GUARD}",
                data_start - alloc_start
            );
            assert!(
                alloc_end - data_end >= TAIL_GUARD,
                "len={len}: tail gap {} < {TAIL_GUARD}",
                alloc_end - data_end
            );
            assert_eq!(
                buf.alloc_len() % 16,
                8,
                "len={len}: alloc_len={} must match glibc 16k+8 usable boundary",
                buf.alloc_len()
            );
            assert_eq!(buf.head_guard().len(), HEAD_GUARD);
            assert!(buf.tail_guard().len() >= TAIL_GUARD);
            assert!(buf.verify_guards());
            assert!(buf.head_guard().iter().all(|&b| b == POISON_BYTE));
            assert!(buf.tail_guard().iter().all(|&b| b == POISON_BYTE));

            // Verify first 4 qwords in head guard are strictly non-canonical (0x5555...5555).
            #[allow(clippy::chunks_exact_to_as_chunks)]
            for chunk in buf.head_guard().chunks_exact(8) {
                let word = u64::from_ne_bytes(chunk.try_into().unwrap());
                assert_eq!(word, POISON_WORD);
                let top17 = word >> 47;
                assert!(
                    top17 != 0 && top17 != 0x1_ffff,
                    "guard word {word:#x} must be non-canonical on x86-64"
                );
            }
            // Verify final qword (overlapping glibc next_chunk->prev_size) is non-canonical.
            let tail = buf.tail_guard();
            let last_qword = u64::from_ne_bytes(tail[tail.len() - 8..].try_into().unwrap());
            assert_eq!(last_qword, POISON_WORD);
        }
    }

    #[test]
    fn box_layout_offsets_and_overaligned_types() {
        #[repr(align(64))]
        struct AlignedKey([u8; 32]);

        let b32 = PaddedSecretBox::new([0xABu8; 32]);
        let start = b32.alloc_ptr() as usize;
        let data = b32.data_ptr() as usize;
        let end = start + b32.alloc_len();
        assert!(data - start >= HEAD_GUARD);
        assert!(end - (data + 32) >= TAIL_GUARD);
        assert!(b32.verify_guards());
        assert_eq!(b32.expose(), &[0xABu8; 32]);

        let b64 = PaddedSecretBox::new(AlignedKey([0xCDu8; 32]));
        let start64 = b64.alloc_ptr() as usize;
        let data64 = b64.data_ptr() as usize;
        let end64 = start64 + b64.alloc_len();
        assert_eq!(data64 % 64, 0, "over-aligned T must preserve alignment");
        assert!(data64 - start64 >= HEAD_GUARD);
        assert!(end64 - (data64 + mem::size_of::<AlignedKey>()) >= TAIL_GUARD);
        assert!(b64.verify_guards());
        assert_eq!(b64.expose().0, [0xCDu8; 32]);

        // Zero-sized type also preserves guard invariants cleanly.
        let bzst = PaddedSecretBox::new(());
        assert!(bzst.data_ptr() as usize - bzst.alloc_ptr() as usize >= HEAD_GUARD);
        assert!(bzst.tail_guard().len() >= TAIL_GUARD);
        assert!(bzst.verify_guards());
    }

    #[test]
    fn ct_eq_and_partial_eq() {
        let a = PaddedSecretBuf::from_slice(b"super-secret-key-material-32byte");
        let b = PaddedSecretBuf::from_slice(b"super-secret-key-material-32byte");
        let mut c = a.clone();
        c.as_mut_slice()[31] ^= 0x01;
        let short = PaddedSecretBuf::from_slice(b"short");

        assert!(a.ct_eq(b.as_slice()));
        assert_eq!(a, b);
        assert!(!a.ct_eq(c.as_slice()));
        assert_ne!(a, c);
        assert!(!a.ct_eq(short.as_slice()));
        assert_ne!(a, short);

        let bx1 = PaddedSecretBox::new([0x42u8; 32]);
        let bx2 = PaddedSecretBox::new([0x42u8; 32]);
        let mut bx3 = PaddedSecretBox::new([0x42u8; 32]);
        bx3.expose_mut()[0] ^= 1;
        assert!(bx1.ct_eq(&bx2));
        assert!(!bx1.ct_eq(&bx3));
    }

    #[test]
    fn debug_is_redacted() {
        let secret = b"TOP_SECRET_PRIVATE_KEY_9999";
        let buf = PaddedSecretBuf::from_slice(secret);
        let dbg_buf = format!("{buf:?}");
        assert!(dbg_buf.contains("REDACTED"));
        assert!(!dbg_buf.contains("TOP_SECRET"));
        assert!(!dbg_buf.contains("84")); // ASCII 'T'

        let boxed = PaddedSecretBox::new(*secret);
        let dbg_box = format!("{boxed:?}");
        assert!(dbg_box.contains("REDACTED"));
        assert!(!dbg_box.contains("TOP_SECRET"));
    }

    #[test]
    fn explicit_zeroize_preserves_guards() {
        let mut buf = PaddedSecretBuf::from_slice(&[0xEEu8; 64]);
        buf.zeroize();
        assert!(buf.as_slice().iter().all(|&b| b == 0));
        assert!(buf.verify_guards());
    }

    #[test]
    fn box_runs_inner_drop_and_new_in_place() {
        let drops = Arc::new(AtomicUsize::new(0));
        struct DropSpy {
            _key: [u8; 32],
            drops: Arc<AtomicUsize>,
        }
        impl Drop for DropSpy {
            fn drop(&mut self) {
                self.drops.fetch_add(1, AtomOrd::SeqCst);
            }
        }

        // SAFETY: Closure writes a fully initialized `DropSpy` into `slot`.
        let b = unsafe {
            PaddedSecretBox::new_in_place(|slot| {
                slot.write(DropSpy {
                    _key: [0x99u8; 32],
                    drops: Arc::clone(&drops),
                });
            })
        };
        assert!(b.verify_guards());
        drop(b);
        assert_eq!(drops.load(AtomOrd::SeqCst), 1);
    }

    #[test]
    fn from_vec_moves_secret_into_padded_buf() {
        let v = vec![0x77u8; 48];
        let buf = PaddedSecretBuf::from_vec(v);
        assert_eq!(buf.as_slice(), &[0x77u8; 48]);
        assert!(buf.verify_guards());
    }
}

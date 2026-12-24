//! Minimal zero-dependency WebAssembly (`wasm32-unknown-unknown`) C ABI for `lattice-sig`
//! Protocol v2 (`SHAKE256 + 64-byte pk_hash`).
//!
//! Exposes monotonic, non-aliasing handle-based key management (`keygen`, `free_sk`,
//! `vk_from_bytes`, `free_vk`), key export (`pk_bytes`, `key_id`, `vk_key_id`),
//! signing/evaluation (`sign`, `last_sig_len`, `evaluate`), verification (`verify`), and
//! linear-memory helpers (`alloc`, `dealloc` with volatile zeroization before free).
//!
//! Security hardening:
//! - Every raw pointer/length pair is validated (`null`, `> isize::MAX`, exact `pk_len`, bounded
//!   `sig_len`) *before* constructing any Rust slice via `slice::from_raw_parts`.
//! - Handles are strictly monotonic (`1, 2, 3, ...`, failing cleanly on `i32::MAX` exhaustion) so
//!   freed handles never alias replacement keys.
//! - On single-threaded `wasm32` (without `atomics`), key tables use a lock-free `UnsafeCell`
//!   container rather than `Mutex`, so a WASM trap (e.g., OOM during `sign` or `verify`) can never
//!   permanently deadlock `free_sk` / `free_vk`.
//! - Every secret-handling entry point (`keygen`, `sign`, `evaluate`, `free_sk`) executes its
//!   body inside an `#[inline(never)]` inner frame and calls `scrub_stack` after that frame pops,
//!   volatile-zeroing 16 KiB of WASM shadow stack so `sret` temporaries (`seed`, `Movement.norm`,
//!   `Movement.decay_norm`) leave zero residue in linear memory.

use std::alloc::{Layout, alloc_zeroed, dealloc as std_dealloc};
use std::ptr;
use std::slice;
use std::sync::atomic::{AtomicUsize, Ordering, compiler_fence};

use lattice_sig::{Error, Signature, SigningKey, VerifyingKey};
use vrf_primitives::secret::erase_bytes;

const MEM_ALIGN: usize = 8;
const MAX_SLICE_LEN: usize = isize::MAX as usize;
const STACK_SCRUB_BYTES: usize = 16_384;

/// Error code: null pointer passed for a required buffer.
pub const ERR_NULL_PTR: i32 = -1;
/// Error code: invalid, stale, or already-freed handle.
pub const ERR_INVALID_HANDLE: i32 = -2;
/// Error code: caller-provided output buffer is too small.
pub const ERR_BUFFER_TOO_SMALL: i32 = -3;
/// Error code: proving failed (probability < 2^-132).
pub const ERR_PROVING_FAILED: i32 = -4;
/// Error code: signature length, wire encoding, or claim clarity error.
pub const ERR_INVALID_SIGNATURE: i32 = -5;
/// Error code: cryptographic verification failed (body encoding or challenge mismatch).
pub const ERR_VERIFY_FAILED: i32 = -6;
/// Error code: invalid length/argument (e.g., length exceeds `isize::MAX`).
pub const ERR_INVALID_INPUT: i32 = -7;

struct HandleTable<T> {
    next_id: Option<i32>,
    entries: Vec<(i32, Box<T>)>,
}

impl<T> HandleTable<T> {
    const fn new() -> Self {
        Self {
            next_id: Some(1),
            entries: Vec::new(),
        }
    }

    fn insert(&mut self, value: Box<T>) -> u32 {
        let Some(id) = self.next_id else {
            return 0;
        };
        self.next_id = id.checked_add(1);
        self.entries.push((id, value));
        id as u32
    }

    fn get(&self, handle: u32) -> Option<&T> {
        if handle == 0 || handle > i32::MAX as u32 {
            return None;
        }
        let id = handle as i32;
        self.entries
            .iter()
            .find(|(k, _)| *k == id)
            .map(|(_, v)| v.as_ref())
    }

    fn remove(&mut self, handle: u32) -> Option<Box<T>> {
        if handle == 0 || handle > i32::MAX as u32 {
            return None;
        }
        let id = handle as i32;
        let pos = self.entries.iter().position(|(k, _)| *k == id)?;
        Some(self.entries.swap_remove(pos).1)
    }
}

#[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))]
mod store {
    use std::cell::UnsafeCell;

    use super::HandleTable;

    /// Trap-safe single-threaded storage for `wasm32` without atomics: holds no lock flag, so a
    /// WASM trap inside `sign`/`verify` never deadlocks subsequent `free_sk`/`free_vk` calls.
    pub(super) struct TableStore<T>(UnsafeCell<HandleTable<T>>);

    // SAFETY: `wasm32` without `atomics` is strictly single-threaded and exported ABI calls never
    // re-enter one another.
    unsafe impl<T> Sync for TableStore<T> {}

    impl<T> TableStore<T> {
        pub(super) const fn new() -> Self {
            Self(UnsafeCell::new(HandleTable::new()))
        }

        pub(super) fn with_ref<R>(&self, f: impl FnOnce(&HandleTable<T>) -> R) -> R {
            // SAFETY: single-threaded wasm32, non-reentrant ABI boundary, shared reference only.
            let table = unsafe { &*self.0.get() };
            f(table)
        }

        pub(super) fn with_mut<R>(&self, f: impl FnOnce(&mut HandleTable<T>) -> R) -> R {
            // SAFETY: single-threaded wasm32, non-reentrant ABI boundary, exclusive access.
            let table = unsafe { &mut *self.0.get() };
            f(table)
        }
    }
}

#[cfg(not(all(target_arch = "wasm32", not(target_feature = "atomics"))))]
mod store {
    use std::sync::Mutex;

    use super::HandleTable;

    pub(super) struct TableStore<T>(Mutex<HandleTable<T>>);

    impl<T> TableStore<T> {
        pub(super) const fn new() -> Self {
            Self(Mutex::new(HandleTable::new()))
        }

        pub(super) fn with_ref<R>(&self, f: impl FnOnce(&HandleTable<T>) -> R) -> R {
            let guard = self.0.lock().unwrap_or_else(|e| e.into_inner());
            f(&guard)
        }

        pub(super) fn with_mut<R>(&self, f: impl FnOnce(&mut HandleTable<T>) -> R) -> R {
            let mut guard = self.0.lock().unwrap_or_else(|e| e.into_inner());
            f(&mut guard)
        }
    }
}

use store::TableStore;

static SIGNING_KEYS: TableStore<SigningKey> = TableStore::new();
static VERIFYING_KEYS: TableStore<VerifyingKey> = TableStore::new();
static LAST_SIG_LEN: AtomicUsize = AtomicUsize::new(0);

/// Volatile-zeroes 16 KiB of the current shadow stack region immediately after an `#[inline(never)]`
/// secret-handling inner frame pops, eliminating `sret` and spilled-register residue (`seed`,
/// `Movement.norm`, `Movement.decay_norm`, temporaries) in WASM linear memory.
#[inline(never)]
fn scrub_stack() {
    let mut buf = [0u8; STACK_SCRUB_BYTES];
    erase_bytes(&mut buf);
    std::hint::black_box(&buf);
}

fn map_verify_err(err: Error) -> i32 {
    match err {
        Error::ProofLength | Error::UnclearClaim => ERR_INVALID_SIGNATURE,
        Error::BodyEncoding | Error::ChallengeMismatch => ERR_VERIFY_FAILED,
        _ => ERR_VERIFY_FAILED,
    }
}

/// Allocates `len` zero-initialized bytes in WASM linear memory (8-byte aligned).
/// Returns null on `len == 0`, `len > isize::MAX`, or allocation failure.
#[unsafe(no_mangle)]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    if len == 0 || len > MAX_SLICE_LEN {
        return std::ptr::null_mut();
    }
    let Ok(layout) = Layout::from_size_align(len, MEM_ALIGN) else {
        return std::ptr::null_mut();
    };
    // SAFETY: `0 < layout.size() <= isize::MAX` and `MEM_ALIGN` is a valid power of two.
    unsafe { alloc_zeroed(layout) }
}

/// Volatile-zeroizes and frees a buffer previously allocated by [`alloc`].
///
/// # Safety
/// `ptr` must either be null or have been returned by [`alloc`] with the exact same `len`, and
/// must not be freed more than once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dealloc(ptr: *mut u8, len: usize) {
    if ptr.is_null() || len == 0 || len > MAX_SLICE_LEN {
        return;
    }
    let Ok(layout) = Layout::from_size_align(len, MEM_ALIGN) else {
        return;
    };
    // SAFETY: Caller guarantees `ptr..ptr+len` is a live writable allocation from `alloc(len)`
    // and `len <= isize::MAX`. Writing volatile zeros via raw pointers avoids requiring the bytes
    // to be initialized before erasure.
    unsafe {
        for i in 0..len {
            ptr.add(i).write_volatile(0);
        }
        compiler_fence(Ordering::SeqCst);
        std_dealloc(ptr, layout);
    }
}

/// Returns the canonical serialized public/verifying key size in bytes (`323_328`).
#[unsafe(no_mangle)]
pub extern "C" fn pk_byte_len() -> usize {
    VerifyingKey::BYTES
}

/// Returns the maximum possible encoded signature size in bytes (`951`).
#[unsafe(no_mangle)]
pub extern "C" fn max_sig_len() -> usize {
    Signature::MAX_BYTES
}

/// Returns the byte length of the signature produced by the most recent successful [`sign`] call.
#[unsafe(no_mangle)]
pub extern "C" fn last_sig_len() -> usize {
    LAST_SIG_LEN.load(Ordering::Relaxed)
}

/// Copies the compiled arithmetic backend name (`"portable"`, `"wasm-simd128"`, `"integer"`, or
/// `"integer+neon"`) as UTF-8 bytes into `out_ptr[..out_cap]`.
/// Returns the byte length written, or a negative error code.
///
/// # Safety
/// `out_ptr` must be valid for writes of at least `out_cap` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn backend_name(out_ptr: *mut u8, out_cap: usize) -> i32 {
    if out_ptr.is_null() {
        return ERR_NULL_PTR;
    }
    let bytes = lattice_sig::BACKEND.as_bytes();
    if out_cap < bytes.len() {
        return ERR_BUFFER_TOO_SMALL;
    }
    // SAFETY: `out_ptr` is non-null and caller guarantees at least `bytes.len() <= out_cap`
    // non-overlapping writable bytes (may be uninitialized).
    unsafe {
        ptr::copy_nonoverlapping(bytes.as_ptr(), out_ptr, bytes.len());
    }
    bytes.len() as i32
}

#[inline(never)]
unsafe fn keygen_inner(seed_ptr: *const u8) -> u32 {
    let mut seed = [0u8; 32];
    // SAFETY: Caller verified `seed_ptr` is non-null and valid for 32 readable bytes.
    unsafe {
        seed.copy_from_slice(slice::from_raw_parts(seed_ptr, 32));
    }
    let sk = Box::new(SigningKey::from_seed(&seed));
    erase_bytes(&mut seed);
    SIGNING_KEYS.with_mut(|table| table.insert(sk))
}

/// Generates a Protocol v2 [`SigningKey`] from a 32-byte CSPRNG seed at `seed_ptr`.
/// Returns a strictly monotonic non-zero `sk_handle` (`>= 1`) on success, or `0` on null pointer
/// or handle exhaustion. Scrubs shadow-stack residue before returning.
///
/// # Safety
/// `seed_ptr` must point to 32 readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn keygen(seed_ptr: *const u8) -> u32 {
    if seed_ptr.is_null() {
        return 0;
    }
    // SAFETY: `seed_ptr` is non-null and caller guarantees 32 readable bytes.
    let handle = unsafe { keygen_inner(seed_ptr) };
    scrub_stack();
    handle
}

#[inline(never)]
fn free_sk_inner(sk_handle: u32) -> i32 {
    let removed = SIGNING_KEYS.with_mut(|table| table.remove(sk_handle));
    match removed {
        Some(sk) => {
            drop(sk);
            0
        }
        None => ERR_INVALID_HANDLE,
    }
}

/// Drops and volatile-zeroizes the [`SigningKey`] referenced by `sk_handle`, scrubbing any
/// shadow-stack residue before returning. Returns `0` on success, or [`ERR_INVALID_HANDLE`] if
/// the handle is invalid, stale, or already freed.
#[unsafe(no_mangle)]
pub extern "C" fn free_sk(sk_handle: u32) -> i32 {
    let rc = free_sk_inner(sk_handle);
    scrub_stack();
    rc
}

/// Copies the canonical 323,328-byte public key of `sk_handle` into `out_ptr[..out_cap]`.
/// Returns `323_328` on success, or a negative error code on failure.
///
/// # Safety
/// `out_ptr` must be valid for writes of at least `VerifyingKey::BYTES` bytes when
/// `out_cap >= VerifyingKey::BYTES`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pk_bytes(sk_handle: u32, out_ptr: *mut u8, out_cap: usize) -> i32 {
    if out_ptr.is_null() {
        return ERR_NULL_PTR;
    }
    if out_cap < VerifyingKey::BYTES {
        return ERR_BUFFER_TOO_SMALL;
    }
    SIGNING_KEYS.with_ref(|table| {
        let Some(sk) = table.get(sk_handle) else {
            return ERR_INVALID_HANDLE;
        };
        let bytes = sk.public_key().as_bytes();
        // SAFETY: `out_ptr` is non-null and caller guarantees at least
        // `bytes.len() == VerifyingKey::BYTES <= out_cap` non-overlapping writable bytes (may be
        // uninitialized).
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), out_ptr, bytes.len());
        }
        bytes.len() as i32
    })
}

/// Copies the 32-byte `key_id` (`pk_hash[0..32]`) of `sk_handle` into `out_ptr[..32]`.
/// Returns `32` on success, or a negative error code on failure.
///
/// # Safety
/// `out_ptr` must be valid for writes of 32 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn key_id(sk_handle: u32, out_ptr: *mut u8) -> i32 {
    if out_ptr.is_null() {
        return ERR_NULL_PTR;
    }
    SIGNING_KEYS.with_ref(|table| {
        let Some(sk) = table.get(sk_handle) else {
            return ERR_INVALID_HANDLE;
        };
        // SAFETY: Caller guarantees `out_ptr` is valid for 32 non-overlapping writable bytes
        // (may be uninitialized).
        unsafe {
            ptr::copy_nonoverlapping(sk.key_id().as_ptr(), out_ptr, 32);
        }
        32
    })
}

/// Parses a canonical 323,328-byte Protocol v2 [`VerifyingKey`] from `pk_ptr[..pk_len]` and caches
/// it for repeated verification. Returns a strictly monotonic non-zero `vk_handle` (`>= 1`), or
/// `0` on null pointer, wrong `pk_len`, parse error, or handle exhaustion.
///
/// # Safety
/// When `pk_len == VerifyingKey::BYTES`, `pk_ptr` must be valid for reads of `pk_len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vk_from_bytes(pk_ptr: *const u8, pk_len: usize) -> u32 {
    if pk_ptr.is_null() || pk_len != VerifyingKey::BYTES {
        return 0;
    }
    // SAFETY: `pk_ptr` is non-null and `pk_len == VerifyingKey::BYTES` (323,328 <= isize::MAX).
    let bytes = unsafe { slice::from_raw_parts(pk_ptr, pk_len) };
    let Ok(vk) = VerifyingKey::from_bytes(bytes) else {
        return 0;
    };
    VERIFYING_KEYS.with_mut(|table| table.insert(Box::new(vk)))
}

/// Copies the 32-byte `key_id` (`pk_hash[0..32]`) of cached `vk_handle` into `out_ptr[..32]`.
/// Returns `32` on success, or a negative error code.
///
/// # Safety
/// `out_ptr` must be valid for writes of 32 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vk_key_id(vk_handle: u32, out_ptr: *mut u8) -> i32 {
    if out_ptr.is_null() {
        return ERR_NULL_PTR;
    }
    VERIFYING_KEYS.with_ref(|table| {
        let Some(vk) = table.get(vk_handle) else {
            return ERR_INVALID_HANDLE;
        };
        // SAFETY: Caller guarantees `out_ptr` is valid for 32 non-overlapping writable bytes
        // (may be uninitialized).
        unsafe {
            ptr::copy_nonoverlapping(vk.key_id().as_ptr(), out_ptr, 32);
        }
        32
    })
}

/// Releases the cached [`VerifyingKey`] referenced by `vk_handle`.
/// Returns `0` on success, or [`ERR_INVALID_HANDLE`].
#[unsafe(no_mangle)]
pub extern "C" fn free_vk(vk_handle: u32) -> i32 {
    let removed = VERIFYING_KEYS.with_mut(|table| table.remove(vk_handle));
    match removed {
        Some(vk) => {
            drop(vk);
            0
        }
        None => ERR_INVALID_HANDLE,
    }
}

#[inline(never)]
unsafe fn sign_inner(
    sk_handle: u32,
    msg_ptr: *const u8,
    msg_len: usize,
    rng_ptr: *const u8,
    sig_out_ptr: *mut u8,
    sig_out_cap: usize,
) -> i32 {
    let msg = if msg_len == 0 {
        &[]
    } else {
        // SAFETY: Caller validated `msg_ptr` is non-null and `msg_len <= isize::MAX`.
        unsafe { slice::from_raw_parts(msg_ptr, msg_len) }
    };
    // SAFETY: Caller validated `rng_ptr` is non-null for 32 readable bytes. Pass by reference
    // without copying onto the WASM shadow stack so an OOM trap inside `sk.sign` cannot strand
    // a shadow-stack copy of caller randomness; `dealloc(rng_ptr, 32)` zeroes it in place.
    let rng: &[u8; 32] = unsafe { slice::from_raw_parts(rng_ptr, 32) }
        .try_into()
        .expect("32-byte slice");

    let res = SIGNING_KEYS.with_ref(|table| {
        let Some(sk) = table.get(sk_handle) else {
            return Err(ERR_INVALID_HANDLE);
        };
        sk.sign(msg, rng).map_err(|_| ERR_PROVING_FAILED)
    });

    let sig = match res {
        Ok(s) => s,
        Err(code) => return code,
    };
    let sig_bytes = sig.to_bytes();
    if sig_bytes.len() > sig_out_cap {
        return ERR_BUFFER_TOO_SMALL;
    }
    // SAFETY: `sig_out_ptr` is non-null and caller guarantees at least
    // `sig_bytes.len() <= Signature::MAX_BYTES <= sig_out_cap` non-overlapping writable bytes
    // (may be uninitialized).
    unsafe {
        ptr::copy_nonoverlapping(sig_bytes.as_ptr(), sig_out_ptr, sig_bytes.len());
    }
    LAST_SIG_LEN.store(sig_bytes.len(), Ordering::Relaxed);
    sig_bytes.len() as i32
}

/// Signs `msg_ptr[..msg_len]` using `sk_handle` and 32 bytes of caller CSPRNG randomness at
/// `rng_ptr`, writing the serialized compact signature (~886 B average, <= 951 B max) into
/// `sig_out_ptr[..sig_out_cap]`.
///
/// Updates [`last_sig_len`], scrubs shadow-stack residue, and returns the signature length in
/// bytes (`> 0`) or a negative error code on failure.
///
/// # Safety
/// - `msg_ptr` must be valid for `msg_len` readable bytes (may be null iff `msg_len == 0`).
/// - `rng_ptr` must be valid for 32 readable bytes.
/// - `sig_out_ptr` must be valid for `Signature::MAX_BYTES` writable bytes when
///   `sig_out_cap >= Signature::MAX_BYTES`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sign(
    sk_handle: u32,
    msg_ptr: *const u8,
    msg_len: usize,
    rng_ptr: *const u8,
    sig_out_ptr: *mut u8,
    sig_out_cap: usize,
) -> i32 {
    if rng_ptr.is_null() || sig_out_ptr.is_null() || (msg_len > 0 && msg_ptr.is_null()) {
        return ERR_NULL_PTR;
    }
    if msg_len > MAX_SLICE_LEN {
        return ERR_INVALID_INPUT;
    }
    if sig_out_cap < Signature::MAX_BYTES {
        return ERR_BUFFER_TOO_SMALL;
    }
    // SAFETY: All pointer/length invariants were checked above.
    let rc = unsafe {
        sign_inner(
            sk_handle,
            msg_ptr,
            msg_len,
            rng_ptr,
            sig_out_ptr,
            sig_out_cap,
        )
    };
    scrub_stack();
    rc
}

#[inline(never)]
unsafe fn evaluate_inner(
    sk_handle: u32,
    msg_ptr: *const u8,
    msg_len: usize,
    out_ptr: *mut u8,
) -> i32 {
    let msg = if msg_len == 0 {
        &[]
    } else {
        // SAFETY: Caller validated `msg_ptr` is non-null and `msg_len <= isize::MAX`.
        unsafe { slice::from_raw_parts(msg_ptr, msg_len) }
    };
    SIGNING_KEYS.with_ref(|table| {
        let Some(sk) = table.get(sk_handle) else {
            return ERR_INVALID_HANDLE;
        };
        let output = sk.evaluate(msg);
        // SAFETY: Caller validated `out_ptr` is non-null for 32 non-overlapping writable bytes
        // (may be uninitialized).
        unsafe {
            ptr::copy_nonoverlapping(output.as_bytes().as_ptr(), out_ptr, 32);
        }
        32
    })
}

/// Evaluates the unique deterministic 32-byte VRF output for `msg_ptr[..msg_len]` under
/// `sk_handle` in constant time, writing 32 bytes to `out_ptr` and scrubbing shadow-stack
/// residue. Returns `32` on success, or a negative error code.
///
/// # Safety
/// - `msg_ptr` must be valid for `msg_len` readable bytes (may be null iff `msg_len == 0`).
/// - `out_ptr` must be valid for 32 writable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn evaluate(
    sk_handle: u32,
    msg_ptr: *const u8,
    msg_len: usize,
    out_ptr: *mut u8,
) -> i32 {
    if out_ptr.is_null() || (msg_len > 0 && msg_ptr.is_null()) {
        return ERR_NULL_PTR;
    }
    if msg_len > MAX_SLICE_LEN {
        return ERR_INVALID_INPUT;
    }
    // SAFETY: All pointer/length invariants were checked above.
    let rc = unsafe { evaluate_inner(sk_handle, msg_ptr, msg_len, out_ptr) };
    scrub_stack();
    rc
}

/// Verifies `sig_ptr[..sig_len]` on `msg_ptr[..msg_len]` under cached `vk_handle`.
///
/// If valid, writes the unique deterministic 32-byte VRF output to `out_ptr` (if non-null) and
/// returns `0`. Returns a negative error code on any invalid pointer, length, signature, key, or
/// mismatch.
///
/// # Safety
/// - `msg_ptr` must be valid for `msg_len` readable bytes (may be null iff `msg_len == 0`).
/// - `sig_ptr` must be valid for `sig_len` readable bytes when `0 < sig_len <= Signature::MAX_BYTES`.
/// - If non-null, `out_ptr` must be valid for 32 writable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verify(
    vk_handle: u32,
    msg_ptr: *const u8,
    msg_len: usize,
    sig_ptr: *const u8,
    sig_len: usize,
    out_ptr: *mut u8,
) -> i32 {
    if sig_ptr.is_null() || (msg_len > 0 && msg_ptr.is_null()) {
        return ERR_NULL_PTR;
    }
    if msg_len > MAX_SLICE_LEN {
        return ERR_INVALID_INPUT;
    }
    if sig_len == 0 || sig_len > Signature::MAX_BYTES {
        return ERR_INVALID_SIGNATURE;
    }
    let msg = if msg_len == 0 {
        &[]
    } else {
        // SAFETY: `msg_ptr` is non-null and `0 < msg_len <= isize::MAX`.
        unsafe { slice::from_raw_parts(msg_ptr, msg_len) }
    };
    // SAFETY: `sig_ptr` is non-null and `0 < sig_len <= Signature::MAX_BYTES <= isize::MAX`.
    let sig_bytes = unsafe { slice::from_raw_parts(sig_ptr, sig_len) };
    let sig = match Signature::from_bytes(sig_bytes) {
        Ok(s) => s,
        Err(e) => return map_verify_err(e),
    };

    VERIFYING_KEYS.with_ref(|table| {
        let Some(vk) = table.get(vk_handle) else {
            return ERR_INVALID_HANDLE;
        };
        match vk.verify(msg, &sig) {
            Ok(output) => {
                if !out_ptr.is_null() {
                    // SAFETY: Caller guarantees non-null `out_ptr` is valid for 32 non-overlapping
                    // writable bytes (may be uninitialized).
                    unsafe {
                        ptr::copy_nonoverlapping(output.as_bytes().as_ptr(), out_ptr, 32);
                    }
                }
                0
            }
            Err(e) => map_verify_err(e),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ffi_boundary_guards_reject_null_oversized_and_bad_lengths_without_ub() {
        let dummy = [0u8; 32];
        let mut out = [0u8; 1024];

        // alloc / dealloc boundary checks (including usize::MAX and isize::MAX + 1).
        assert!(alloc(0).is_null());
        assert!(alloc(usize::MAX).is_null());
        assert!(alloc((isize::MAX as usize) + 1).is_null());
        unsafe {
            dealloc(std::ptr::null_mut(), 0);
            dealloc(std::ptr::null_mut(), 64);
            dealloc(out.as_mut_ptr(), 0);
            dealloc(out.as_mut_ptr(), usize::MAX);
        }
        let p = alloc(64);
        assert!(!p.is_null());
        unsafe { dealloc(p, 64) };

        // backend_name null, zero, small, valid, and oversized-cap guards with MaybeUninit output.
        let mut uninit_backend = std::mem::MaybeUninit::<[u8; 32]>::uninit();
        let uninit_ptr = uninit_backend.as_mut_ptr().cast::<u8>();
        assert_eq!(
            unsafe { backend_name(std::ptr::null_mut(), 32) },
            ERR_NULL_PTR
        );
        assert_eq!(unsafe { backend_name(uninit_ptr, 0) }, ERR_BUFFER_TOO_SMALL);
        assert_eq!(unsafe { backend_name(uninit_ptr, 1) }, ERR_BUFFER_TOO_SMALL);
        let blen = unsafe { backend_name(uninit_ptr, 32) };
        assert_eq!(blen as usize, lattice_sig::BACKEND.len());
        let written = unsafe { slice::from_raw_parts(uninit_ptr, blen as usize) };
        assert_eq!(written, lattice_sig::BACKEND.as_bytes());
        // Larger declared capacities (0xFFFF_FFFF, usize::MAX) only write BACKEND.len() bytes.
        assert_eq!(unsafe { backend_name(uninit_ptr, 0xFFFF_FFFF) }, blen);
        assert_eq!(unsafe { backend_name(uninit_ptr, usize::MAX) }, blen);

        // keygen / vk_from_bytes null & wrong/oversized lengths.
        assert_eq!(unsafe { keygen(std::ptr::null()) }, 0);
        assert_eq!(
            unsafe { vk_from_bytes(std::ptr::null(), VerifyingKey::BYTES) },
            0
        );
        assert_eq!(unsafe { vk_from_bytes(dummy.as_ptr(), 0) }, 0);
        assert_eq!(unsafe { vk_from_bytes(dummy.as_ptr(), 32) }, 0);
        assert_eq!(unsafe { vk_from_bytes(dummy.as_ptr(), 0xFFFF_FFFF) }, 0);
        assert_eq!(unsafe { vk_from_bytes(dummy.as_ptr(), usize::MAX) }, 0);

        // sign / evaluate / verify null, oversized msg_len, and out-of-range sig_len.
        assert_eq!(
            unsafe {
                sign(
                    1,
                    std::ptr::null(),
                    1,
                    dummy.as_ptr(),
                    out.as_mut_ptr(),
                    out.len(),
                )
            },
            ERR_NULL_PTR
        );
        assert_eq!(
            unsafe {
                sign(
                    1,
                    dummy.as_ptr(),
                    usize::MAX,
                    dummy.as_ptr(),
                    out.as_mut_ptr(),
                    out.len(),
                )
            },
            ERR_INVALID_INPUT
        );
        assert_eq!(
            unsafe {
                sign(
                    1,
                    dummy.as_ptr(),
                    (isize::MAX as usize) + 1,
                    dummy.as_ptr(),
                    out.as_mut_ptr(),
                    out.len(),
                )
            },
            ERR_INVALID_INPUT
        );
        assert_eq!(
            unsafe { sign(1, dummy.as_ptr(), 4, dummy.as_ptr(), out.as_mut_ptr(), 100) },
            ERR_BUFFER_TOO_SMALL
        );
        assert_eq!(
            unsafe { evaluate(1, std::ptr::null(), 1, out.as_mut_ptr()) },
            ERR_NULL_PTR
        );
        assert_eq!(
            unsafe { evaluate(1, dummy.as_ptr(), usize::MAX, out.as_mut_ptr()) },
            ERR_INVALID_INPUT
        );
        assert_eq!(
            unsafe {
                verify(
                    1,
                    dummy.as_ptr(),
                    4,
                    std::ptr::null(),
                    886,
                    out.as_mut_ptr(),
                )
            },
            ERR_NULL_PTR
        );
        assert_eq!(
            unsafe {
                verify(
                    1,
                    dummy.as_ptr(),
                    usize::MAX,
                    dummy.as_ptr(),
                    886,
                    out.as_mut_ptr(),
                )
            },
            ERR_INVALID_INPUT
        );
        assert_eq!(
            unsafe { verify(1, dummy.as_ptr(), 4, dummy.as_ptr(), 0, out.as_mut_ptr()) },
            ERR_INVALID_SIGNATURE
        );
        assert_eq!(
            unsafe {
                verify(
                    1,
                    dummy.as_ptr(),
                    4,
                    dummy.as_ptr(),
                    Signature::MAX_BYTES + 1,
                    out.as_mut_ptr(),
                )
            },
            ERR_INVALID_SIGNATURE
        );
        assert_eq!(
            unsafe {
                verify(
                    1,
                    dummy.as_ptr(),
                    4,
                    dummy.as_ptr(),
                    0xFFFF_FFFF,
                    out.as_mut_ptr(),
                )
            },
            ERR_INVALID_SIGNATURE
        );
        assert_eq!(
            unsafe {
                verify(
                    1,
                    dummy.as_ptr(),
                    4,
                    dummy.as_ptr(),
                    usize::MAX,
                    out.as_mut_ptr(),
                )
            },
            ERR_INVALID_SIGNATURE
        );

        // Invalid / zero / > i32::MAX handles.
        assert_eq!(free_sk(0), ERR_INVALID_HANDLE);
        assert_eq!(free_sk(u32::MAX), ERR_INVALID_HANDLE);
        assert_eq!(free_vk(0), ERR_INVALID_HANDLE);
        assert_eq!(free_vk(u32::MAX), ERR_INVALID_HANDLE);
        assert_eq!(unsafe { key_id(0, out.as_mut_ptr()) }, ERR_INVALID_HANDLE);
        assert_eq!(
            unsafe { vk_key_id(0, out.as_mut_ptr()) },
            ERR_INVALID_HANDLE
        );
        assert_eq!(
            unsafe { pk_bytes(0, out.as_mut_ptr(), VerifyingKey::BYTES) },
            ERR_INVALID_HANDLE
        );
        assert_eq!(
            unsafe { pk_bytes(1, out.as_mut_ptr(), 16) },
            ERR_BUFFER_TOO_SMALL
        );
    }

    #[test]
    fn handle_table_is_monotonic_non_aliasing_and_overflow_safe() {
        let mut table: HandleTable<u64> = HandleTable::new();
        let h1 = table.insert(Box::new(100));
        let h2 = table.insert(Box::new(200));
        assert_eq!(h1, 1);
        assert_eq!(h2, 2);
        assert_eq!(table.get(h1), Some(&100));

        // Free h1 and allocate replacement -> must get monotonic id 3, NEVER reuse 1.
        assert_eq!(table.remove(h1).as_deref(), Some(&100));
        assert_eq!(table.remove(h1), None);
        let h3 = table.insert(Box::new(300));
        assert_eq!(h3, 3);
        assert_eq!(table.get(h1), None);
        assert_eq!(table.get(h2), Some(&200));
        assert_eq!(table.get(h3), Some(&300));

        // Verify i32::MAX boundary fails cleanly without wrapping negative.
        table.next_id = Some(i32::MAX);
        let h_max = table.insert(Box::new(999));
        assert_eq!(h_max, i32::MAX as u32);
        assert_eq!(table.get(h_max), Some(&999));
        assert_eq!(table.insert(Box::new(1000)), 0);
        assert_eq!(table.get(0), None);
        assert_eq!(table.get(u32::MAX), None);
    }

    #[test]
    #[cfg(not(miri))]
    fn abi_roundtrip_sign_verify_monotonic_handles_and_free() {
        let seed = [0x42u8; 32];
        let rng = [0x11u8; 32];
        let msg = b"wasm-abi-native-roundtrip";

        let sk_h1 = unsafe { keygen(seed.as_ptr()) };
        assert!(sk_h1 >= 1);

        // Verify all FFI output buffers accept uninitialized writable storage (`MaybeUninit`).
        let mut pk_uninit = Vec::<std::mem::MaybeUninit<u8>>::with_capacity(pk_byte_len());
        let pk_rc = unsafe { pk_bytes(sk_h1, pk_uninit.as_mut_ptr().cast::<u8>(), pk_byte_len()) };
        assert_eq!(pk_rc as usize, VerifyingKey::BYTES);
        let pk: Vec<u8> = unsafe {
            pk_uninit.set_len(VerifyingKey::BYTES);
            pk_uninit.into_iter().map(|b| b.assume_init()).collect()
        };

        let mut kid_sk_uninit = std::mem::MaybeUninit::<[u8; 32]>::uninit();
        assert_eq!(
            unsafe { key_id(sk_h1, kid_sk_uninit.as_mut_ptr().cast::<u8>()) },
            32
        );
        let mut kid_sk = unsafe { kid_sk_uninit.assume_init() };

        let vk_h = unsafe { vk_from_bytes(pk.as_ptr(), pk.len()) };
        assert!(vk_h >= 1);
        let mut kid_vk_uninit = std::mem::MaybeUninit::<[u8; 32]>::uninit();
        assert_eq!(
            unsafe { vk_key_id(vk_h, kid_vk_uninit.as_mut_ptr().cast::<u8>()) },
            32
        );
        let kid_vk = unsafe { kid_vk_uninit.assume_init() };
        assert_eq!(kid_sk, kid_vk);

        let mut sig_uninit = [std::mem::MaybeUninit::<u8>::uninit(); Signature::MAX_BYTES];
        let sig_len = unsafe {
            sign(
                sk_h1,
                msg.as_ptr(),
                msg.len(),
                rng.as_ptr(),
                sig_uninit.as_mut_ptr().cast::<u8>(),
                sig_uninit.len(),
            )
        };
        assert!(sig_len >= 853 && sig_len <= Signature::MAX_BYTES as i32);
        assert_eq!(last_sig_len(), sig_len as usize);
        let mut sig: Vec<u8> = sig_uninit[..sig_len as usize]
            .iter()
            .map(|b| unsafe { b.assume_init() })
            .collect();

        let mut eval_uninit = std::mem::MaybeUninit::<[u8; 32]>::uninit();
        assert_eq!(
            unsafe {
                evaluate(
                    sk_h1,
                    msg.as_ptr(),
                    msg.len(),
                    eval_uninit.as_mut_ptr().cast::<u8>(),
                )
            },
            32
        );
        let eval_out = unsafe { eval_uninit.assume_init() };

        let mut verify_uninit = std::mem::MaybeUninit::<[u8; 32]>::uninit();
        assert_eq!(
            unsafe {
                verify(
                    vk_h,
                    msg.as_ptr(),
                    msg.len(),
                    sig.as_ptr(),
                    sig_len as usize,
                    verify_uninit.as_mut_ptr().cast::<u8>(),
                )
            },
            0
        );
        let mut verify_out = unsafe { verify_uninit.assume_init() };
        assert_eq!(verify_out, eval_out);

        // Tampered signature must be rejected.
        sig[10] ^= 0x01;
        assert!(
            unsafe {
                verify(
                    vk_h,
                    msg.as_ptr(),
                    msg.len(),
                    sig.as_ptr(),
                    sig_len as usize,
                    verify_out.as_mut_ptr(),
                )
            } < 0
        );

        // Free sk_h1, allocate sk_h2 -> monotonic non-aliasing handle!
        assert_eq!(free_sk(sk_h1), 0);
        assert_eq!(free_sk(sk_h1), ERR_INVALID_HANDLE);
        let sk_h2 = unsafe { keygen([0x99u8; 32].as_ptr()) };
        assert!(sk_h2 > sk_h1, "freed handle must never be reused");
        assert_eq!(
            unsafe { key_id(sk_h1, kid_sk.as_mut_ptr()) },
            ERR_INVALID_HANDLE
        );
        assert_eq!(free_sk(sk_h1), ERR_INVALID_HANDLE);
        assert_eq!(free_sk(sk_h2), 0);

        assert_eq!(free_vk(vk_h), 0);
        assert_eq!(free_vk(vk_h), ERR_INVALID_HANDLE);
    }
}

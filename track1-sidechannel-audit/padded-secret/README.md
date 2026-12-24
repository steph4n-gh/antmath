# `padded-secret`

Zero-dependency Rust mitigation for the **glibc 2.39+ `free()` live-heap speculative coalescing side channel** (documented in Anthropic's `crypto-notes` `000004/writeup/5-constant-time.md`, § *"The allocator"*).

## Mechanism

When glibc's `_int_free_merge_chunk` frees a block bypassing tcache/fastbins, branch prediction trained on coalescing frees can speculatively execute `unlink_chunk` against an adjacent **live** heap allocation:

- **Forward coalescing** (freeing the chunk *before* a live secret): speculatively loads and dereferences bytes `0..16` (`fd`, `bk`) and, for large chunks, `16..32` (`fd_nextsize`, `bk_nextsize`) of the live secret chunk.
- **Backward coalescing** (freeing the chunk *after* a live secret): speculatively loads `mchunk_prev_size`, which overlaps the **final 8 bytes** of the live chunk's usable space, subtracts it from the freed chunk's address, and dereferences the resulting address.

## Mitigation Layout

Both `PaddedSecretBuf` (variable-length) and `PaddedSecretBox<T>` (typed) allocate:

```text
+---------------------------+------------------------+-------------------------------+
|  Head guard (>= 32 B)     |  Secret payload (N B)  |  Tail guard (>= 8 B, 16k+8)   |
|  0x55 0x55 ... 0x55       |  caller secret bytes   |  0x55 0x55 ... 0x55           |
+---------------------------+------------------------+-------------------------------+
^                           ^                        ^                               ^
alloc_ptr                   data_ptr (>= +32)        data_end                        alloc_end
```

- **Non-canonical poison (`0x55` / `0x5555_5555_5555_5555`)**: public constant independent of secret data, non-canonical on x86-64 (4- and 5-level paging) and unmapped on AArch64.
- **Tail guard (`>= 8 B` owned & verified):** total requested allocation size is rounded up to `16k + 8` (`40, 56, 72, ...`), matching 64-bit glibc's nominal chunk boundary. *(Note on Rust `GlobalAlloc`: because Rust programs may use a custom `#[global_allocator]` and glibc's unsorted/smallbin splitting or ≥128 KiB `mmap` rounding can return slightly larger usable chunks than requested, `PaddedSecretBuf`/`PaddedSecretBox` guarantee poisoning over the full owned `alloc_len` region; on Linux glibc in C, [`../c/padded_secret.h`](../c/padded_secret.h) additionally queries `malloc_usable_size()` to poison any allocator-returned tail slack.)*
- **Volatile zeroization on `Drop` and `from_vec`:** secret payload bytes (and a source `Vec<u8>`'s full capacity including spare bytes in `from_vec`) are wiped with `ptr::write_volatile` + `compiler_fence(Ordering::SeqCst)` prior to `dealloc`, while the `0x55` guard zones remain intact through deallocation. Unwind-safe for `PaddedSecretBox<T>` even if `T::drop` panics.
- **Constant-time equality (`ct_eq`)** and **redacted `Debug`**.

## Usage

```rust
use padded_secret::{PaddedSecretBox, PaddedSecretBuf};

let key = PaddedSecretBuf::from_slice(&[0x42u8; 32]);
assert!(key.verify_guards());
assert!(key.ct_eq(&[0x42u8; 32]));
assert!(format!("{key:?}").contains("REDACTED"));

let boxed = PaddedSecretBox::new([0x11u8; 32]);
assert!(boxed.verify_guards());
```

## Verification

```bash
cargo test --release
```

Includes both unit tests (`src/lib.rs`) verifying exact offsets, non-canonical guard words, over-aligned types (`#[repr(align(64))]`), ZSTs, `ct_eq`, redacted `Debug`, and drop ordering, plus an integration test (`tests/drop_zeroize.rs`) using a custom `#[global_allocator]` to inspect heap bytes immediately before `System.dealloc` with zero undefined behavior.

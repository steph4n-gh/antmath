//! Tests against known answers. They are inside the crate because the vectors include intermediate
//! values. tests/api.rs covers what can be seen from outside.

mod json;
mod primitives;
mod sha256;
mod tables;
mod vectors;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

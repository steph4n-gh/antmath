//! The shared matrices A₁, …, A₆ that serve all keys, expanded once per protocol version.

use std::sync::LazyLock;

use crate::hash::ProtocolVersion;
use crate::keys::expand_shared;
use crate::ring::Matrix;

/// Aᵢ for i = `index` + 1 ≤ 6, domain-separated by [`ProtocolVersion`].
pub fn shared(version: ProtocolVersion, index: usize) -> &'static Matrix {
    static SHARED_V1: LazyLock<Vec<Matrix>> = LazyLock::new(|| expand_shared(ProtocolVersion::V1));
    static SHARED_V2: LazyLock<Vec<Matrix>> = LazyLock::new(|| expand_shared(ProtocolVersion::V2));
    match version {
        ProtocolVersion::V1 => &SHARED_V1[index],
        ProtocolVersion::V2 => &SHARED_V2[index],
    }
}

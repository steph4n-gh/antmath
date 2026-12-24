//! The standard building blocks shared across the workspace.
//!
//! All source code is branch-free on secrets and indexes memory only by public values.
//! Isolated `unsafe` blocks are restricted to:
//! - [`mxcsr`] on x86-64 (setting MXCSR exception flags around secret operations),
//! - [`secret`] (volatile writes + compiler fence so secret erasure cannot be elided),
//! - [`keccak`] on AArch64 when `FEAT_SHA3` is detected at runtime.

pub mod aes;
pub mod ascon;
pub mod field;
pub mod keccak;
pub mod keccak8;
pub mod mxcsr;
pub mod secret;

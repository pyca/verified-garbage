//! The curve brainpoolP224r1, its multiplications and public keys, which
//! ECDSA and ECDH share.

#![cfg(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc64",
    target_arch = "riscv64"
))]

use crate::align::CacheAligned;
use crate::arch::dispatch::ec_brainpoolp224r1::vg_ec_brainpoolp224r1_public_key_auto;
use crate::zeroize::zeroize;

/// The curve brainpoolP224r1 (RFC 5639 §3.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BrainpoolP224r1 {}

impl super::sealed::Sealed for BrainpoolP224r1 {
    fn public_key(dit: crate::dit::Dit<'_>, d: &[u8; 28]) -> Option<[u8; 57]> {
        public_key(dit, d)
    }
}

impl super::Curve for BrainpoolP224r1 {
    type PrivateKey = [u8; 28];
    type PublicKey = [u8; 57];
    type SharedSecret = [u8; 28];
    type Signature = [u8; 56];
}

/// The public key `Q = dG` of the key `d`, in the uncompressed form of
/// SEC 1 §2.3.3, or `None` if `d` is not in `[1, n − 1]`.
fn public_key(dit: crate::dit::Dit<'_>, d: &[u8; 28]) -> Option<[u8; 57]> {
    let mut out = [0; 57];
    let mut scratch = CacheAligned([0u64; 1024]);
    // SAFETY: `out` is valid for reads and writes of 57 bytes, `d` for reads of
    // 28 and `scratch` for reads and writes of 8192; `out` and `scratch` are
    // distinct objects from each other and `d`, so none overlaps another or the
    // call's stack frame, and, as Rust objects, none wraps around the address
    // space. The dispatcher calls only an implementation the CPU has the
    // features of.
    let ok = unsafe { vg_ec_brainpoolp224r1_public_key_auto(dit, &mut out, d, &mut scratch.0) };
    zeroize(&mut scratch.0);
    (ok == 1).then_some(out)
}

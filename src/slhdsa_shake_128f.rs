//! SLH-DSA-SHAKE-128f (FIPS 205), the stateless hash-based digital signature
//! algorithm over SHAKE256, at security category 1 (fast signing, larger signatures).
//!
//! Keys are `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root` and `PK.seed ‖ PK.root`
//! (FIPS 205 §9.1); [`SigningKey128f::generate`] draws the seeds from the
//! operating system, and [`SigningKey128f::from_seeds`] takes them from the
//! caller. Signing is the pure `slh_sign` with a context string, hedged
//! ([`SigningKey128f::sign`]) or deterministic; HashSLH-DSA is not provided.
//! Signing's timing may depend on the signature and the message digest it
//! signs, both public once the signature is.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "arm",
    target_arch = "riscv64"
))]

crate::slhdsa_common::slh_dsa! {
    name: "SLH-DSA-SHAKE-128f",
    signing_key: SigningKey128f,
    verifying_key: VerifyingKey128f,
    keygen: crate::arch::dispatch::slhdsa_shake_128f::vg_slhdsa_shake_128f_keygen_auto,
    sign: crate::arch::dispatch::slhdsa_shake_128f::vg_slhdsa_shake_128f_sign_auto,
    sign_deterministic: crate::arch::dispatch::slhdsa_shake_128f::vg_slhdsa_shake_128f_sign_deterministic_auto,
    verify: crate::arch::dispatch::slhdsa_shake_128f::vg_slhdsa_shake_128f_verify_auto,
    public_key: crate::arch::dispatch::slhdsa_shake_128f::vg_slhdsa_shake_128f_public_key_auto,
    n: 16,
    sig: 17088,
}

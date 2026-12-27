//! ML-DSA-87 (FIPS 204), the module-lattice-based digital signature algorithm,
//! at security category 5.
//!
//! A private key is the 32-byte seed `ξ` it is generated from
//! ([`SigningKey87::from_seed`]), which the caller generates with an approved
//! RBG; the expanded private key is never exposed. HashML-DSA (§5.4) is not
//! provided. [`SigningKey87::sign_mu`] and [`VerifyingKey87::verify_mu`] take a
//! message representative `μ` that the caller computes (formatting the message
//! and hashing the public key), and the caller supplies the signing randomness.
//! A key that signs or verifies many messages can be prepared for them
//! ([`SigningKey87::prepare`], [`VerifyingKey87::prepare`]), which may make
//! each signature or verification faster.
//! Key generation's and signing's timing may depend on values that SHAKE
//! derives from secrets (see the README's "What the constant-time guarantee
//! assumes"). An operation fails with [`MlDsaError::LoopBound`] if it reaches
//! one of the loop bounds of Appendix C, with probability about 2⁻²⁵⁶ or less.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "riscv64",
    all(target_arch = "powerpc64", target_endian = "little")
))]

crate::mldsa_common::ml_dsa! {
    name: "ML-DSA-87",
    signing_key: SigningKey87,
    verifying_key: VerifyingKey87,
    prepared_signing_key: PreparedSigningKey87,
    prepared_verifying_key: PreparedVerifyingKey87,
    keygen: crate::arch::dispatch::mldsa87::vg_mldsa87_keygen_auto,
    sign: crate::arch::dispatch::mldsa87::vg_mldsa87_sign_auto,
    verify: crate::arch::dispatch::mldsa87::vg_mldsa87_verify_auto,
    sign_message: crate::arch::dispatch::mldsa87::vg_mldsa87_sign_message_auto,
    sign_message_deterministic: crate::arch::dispatch::mldsa87::vg_mldsa87_sign_message_deterministic_auto,
    verify_message_cached: crate::arch::dispatch::mldsa87::vg_mldsa87_verify_message_cached_auto,
    pk_tr: crate::arch::dispatch::mldsa87::vg_mldsa87_pk_tr_auto,
    prepare_sign: crate::arch::dispatch::mldsa87::vg_mldsa87_prepare_signing_key_matrix_auto,
    prepare_verify: crate::arch::dispatch::mldsa87::vg_mldsa87_prepare_verifying_key_matrix_auto,
    sign_prepared: crate::arch::dispatch::mldsa87::vg_mldsa87_sign_prepared_matrix_auto,
    verify_prepared: crate::arch::dispatch::mldsa87::vg_mldsa87_verify_prepared_matrix_auto,
    sign_message_prepared: crate::arch::dispatch::mldsa87::vg_mldsa87_sign_message_prepared_matrix_auto,
    sign_message_prepared_deterministic: crate::arch::dispatch::mldsa87::vg_mldsa87_sign_message_prepared_deterministic_matrix_auto,
    verify_message_prepared: crate::arch::dispatch::mldsa87::vg_mldsa87_verify_message_prepared_matrix_auto,
    pk: 2592,
    sk: 4896,
    sig: 4627,
    prepared_sk: 70464,
    prepared_pk: 68160,
    keygen_scratch: 11392,
    scratch: 15232,
    message_scratch: 15360,
    matrix_scratch: 8064,
    matrix_message_scratch: 8192,
    verify_scratch: 6656,
    verify_message_scratch: 6784,
}

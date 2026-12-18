//! SLH-DSA-SHAKE-256s (FIPS 205): the tests of `slhdsa.rs`.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "arm",
    target_arch = "riscv64"
))]

super::slhdsa::slhdsa_tests!(
    "SLH-DSA-SHAKE-256s",
    slhdsa_shake_256s,
    SigningKey256s,
    VerifyingKey256s,
    32,
    false
);

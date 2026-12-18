//! SLH-DSA-SHA2-128s (FIPS 205): the tests of `slhdsa.rs`.

#![cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "arm",
    target_arch = "riscv64"
))]

super::slhdsa::slhdsa_tests!(
    "SLH-DSA-SHA2-128s",
    slhdsa_sha2_128s,
    SigningKey128s,
    VerifyingKey128s,
    16,
    false
);

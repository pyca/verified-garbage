//! SEC 1 conversions over brainpoolP224r1: the public keys of `ecdsa_brainpoolP224r1_sha224_p1363_test.json`.

#![cfg(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "powerpc64",
    target_arch = "riscv64"
))]

use verified_garbage::ec::BrainpoolP224r1;

public_keys!(
    brainpoolp224r1,
    BrainpoolP224r1,
    28,
    "ecdsa_brainpoolP224r1_sha224_p1363_test.json"
);

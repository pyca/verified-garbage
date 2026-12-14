//! SLH-DSA-SHA2-128s: key generation, signing and verification, beside
//! OpenSSL (see `slhdsa.rs`).

pub const USES: &[&str] = &["slhdsa_sha2_128s", "slhdsa_common", "sha256"];

super::slhdsa::slhdsa_bench!(
    cfg(target_arch = "x86_64");
    "slhdsa_sha2_128s",
    slhdsa_sha2_128s,
    SigningKey128s,
    VerifyingKey128s,
    c"SLH-DSA-SHA2-128s",
    7856
);

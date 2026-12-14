//! NIST ACVP (<https://github.com/usnistgov/ACVP-Server>) known-answer tests.
//!
//! The `internalProjection.json` files of the test vector sets are vendored
//! under `vectors/nist-acvp/` (see `vectors/sources/` for where each one comes
//! from) and read at run time (`tests/vectors.rs`), so these tests always run.
//! SLH-DSA's, too large to vendor whole, are filtered copies: the test groups
//! of the parameter sets the library provides, whole and unchanged
//! (`ci/filter_acvp_vectors.py`).

mod mldsa;
mod mldsa44;
mod mldsa65;
mod mldsa87;
mod mlkem;
mod mlkem1024;
mod mlkem768;
mod slhdsa;
mod slhdsa_sha2_128s;
mod slhdsa_shake_128f;
mod slhdsa_shake_128s;
mod slhdsa_shake_256s;

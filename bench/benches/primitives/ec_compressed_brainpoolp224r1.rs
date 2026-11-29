//! SEC 1 conversion over brainpoolP224r1: the benchmarks of `ec_compressed.rs`.

use criterion::Criterion;

pub const USES: &[&str] = &["ec_brainpoolp224r1_compressed"];

#[cfg(target_arch = "aarch64")]
pub fn bench(c: &mut Criterion) {
    crate::ec_compressed::ec_compressed_bench!(
        c,
        verified_garbage::ec::BrainpoolP224r1,
        "brainpoolp224r1",
        28,
        BRAINPOOL_P224R1
    );
}

#[cfg(not(target_arch = "aarch64"))]
pub fn bench(_: &mut Criterion) {}

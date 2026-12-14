//! Complete DSA parameter generation beside OpenSSL.
use criterion::Criterion;

pub const USES: &[&str] = &["dsa", "rsa_mont", "miller_rabin", "sha1", "sha256"];

#[cfg(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use crate::{BenchDyn, OPENSSL, VG, fixed_tape};
    use criterion::BenchmarkId;
    use openssl::dsa::Dsa;
    use std::hint::black_box;
    use verified_garbage::dsa::Parameters;

    // verified-garbage searches from a fixed tape (`generate` but for
    // `getrandom`), so it tests the same candidates and witnesses in every
    // iteration. How long a search takes depends on how many seeds and
    // candidates its tape rejects, so that the draw is a typical one, each
    // size's tape is `fixed_tape` of the seed whose search is the median of
    // those of seeds `bits` to `bits + 8`. They were ranked by the time of
    // the search on x86-64 with `VG_CPU_FEATURES=none`; the search reads the
    // same candidates from a tape on every target. OpenSSL cannot be given
    // its tape, and draws from its own generator.
    // Bench-only (bench/x86-dsa-7733): one group per size, so that the
    // workflow's `groups` input can run each size in its own job, from fresh
    // copies (ci/bench_compare.py's FRESH_COPIES); without OpenSSL's check of
    // its sizes, which ran in the setup of every copy.
    for (bits, seed) in [(1024, 1027), (2048, 2050), (3072, 3075)] {
        let mut group = c.benchmark_group(format!("dsa_generate_parameters_{bits}"));
        group.sample_size(10);
        group.bench(BenchmarkId::new(VG, bits), |b| {
            b.iter(|| {
                let mut tape = fixed_tape(seed);
                Parameters::generate_with_rng(black_box(bits), |buf| {
                    tape(buf);
                    Ok(())
                })
                .unwrap()
            })
        });
        group.bench(BenchmarkId::new(OPENSSL, bits), |b| {
            b.iter(|| Dsa::generate_params(black_box(bits as u32)).unwrap())
        });
        group.finish();
    }
}

#[cfg(not(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
)))]
pub fn bench(_: &mut Criterion) {}

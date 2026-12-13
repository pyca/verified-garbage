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
    use crate::{BenchDyn, VG, fixed_tape};
    use criterion::BenchmarkId;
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
    let mut group = c.benchmark_group("dsa_generate_parameters");
    group.sample_size(10);
    // BENCH BRANCH ONLY: one job's worth of sizes, without OpenSSL's setup.
    for (bits, seed) in [(1024, 1027), (2048, 2050)] {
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
    }
    group.finish();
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

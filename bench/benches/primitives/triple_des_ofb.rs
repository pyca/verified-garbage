//! Triple DES-OFB, including key expansion and in-place encryption, beside
//! OpenSSL.
//!
//! aws-lc-rs has Triple DES only behind its `legacy-des` feature (see
//! `triple_des_ecb.rs`), so there is nothing of its to compare with.

use criterion::Criterion;

/// The library modules whose code these benchmarks run.
pub const USES: &[&str] = &["triple_des_ofb", "triple_des"];

#[cfg(any(
    target_arch = "x86",
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use std::hint::black_box;

    use criterion::{BenchmarkId, Throughput};
    use openssl::symm::{Cipher, Crypter, Mode};
    use verified_garbage::cipher::triple_des::TripleDesOfb;

    use crate::{BenchDyn, OPENSSL, SIZES, VG};

    let key: Vec<_> = (0..24).map(|i| (17 * i + 3) as u8).collect();
    let iv = [0x3c; 8];
    let tail: [usize; 2] = [5, 69];
    for (name, sizes) in [
        ("triple-des-ofb", &SIZES[..]),
        ("triple-des-ofb-tail", &tail[..]),
    ] {
        let mut group = c.benchmark_group(name);
        for size in sizes.iter().copied() {
            group.throughput(Throughput::Bytes(size as u64));
            let data = vec![0x5a; size];
            let mut buffer = crate::InPlace::new(size, &data);
            group.bench(BenchmarkId::new(VG, size), |b| {
                b.iter(|| {
                    let ctx = TripleDesOfb::new(black_box(&key), &black_box(iv)).unwrap();
                    buffer.copy_from_slice(black_box(&data));
                    ctx.apply_keystream_final(black_box(&mut buffer));
                    black_box(&buffer);
                })
            });
            let mut output = vec![0; size + 8];
            group.bench(BenchmarkId::new(OPENSSL, size), |b| {
                b.iter(|| {
                    let mut ctx = Crypter::new(
                        Cipher::des_ede3_ofb(),
                        Mode::Encrypt,
                        black_box(&key),
                        Some(black_box(&iv)),
                    )
                    .unwrap();
                    let n = ctx.update(black_box(&data), &mut output).unwrap();
                    let n = n + ctx.finalize(&mut output[n..]).unwrap();
                    black_box(&output[..n]);
                })
            });
        }
        group.finish();
    }

    // Bench only: short calls on one reused context (no key expansion), and empty ones.
    let key24: [u8; 24] = std::array::from_fn(|i| (17 * i + 3) as u8);
    for (suffix, size) in [("update", 8usize), ("empty", 0)] {
        let mut group = c.benchmark_group(format!("triple-des-ofb-{suffix}"));
        let mut ctx = TripleDesOfb::new(&key24, &[0x3c; 8]).unwrap();
        let mut buffer = vec![0x5a_u8; size];
        group.bench(BenchmarkId::new(VG, size), |b| {
            b.iter(|| ctx.apply_keystream(black_box(&mut buffer)).unwrap())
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

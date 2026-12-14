//! IDEA-ECB, including key expansion (and, for decryption, the decryption
//! subkeys) and in-place encryption/decryption.
//!
//! aws-lc-rs has no IDEA, so there is nothing of its to compare with. OpenSSL
//! 3 has it only in its legacy provider, and only when built with it (not,
//! for example, Ubuntu's): where it is missing, only verified-garbage runs.

use criterion::Criterion;

/// The library modules whose code these benchmarks run.
pub const USES: &[&str] = &["idea_ecb", "idea"];

#[cfg(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use std::hint::black_box;

    use criterion::{BenchmarkId, Throughput};
    use openssl::nid::Nid;
    use openssl::provider::Provider;
    use openssl::symm::{Cipher, Crypter, Mode};
    use verified_garbage::cipher::idea::IdeaEcb;

    use crate::{BenchDyn, OPENSSL, SIZES, VG};

    // IDEA is in OpenSSL 3's legacy provider, if OpenSSL was built with it;
    // retain the default provider for the other algorithms benchmarked by
    // this process.
    let _legacy = Provider::try_load(None, "legacy", true).ok();
    let cipher = Cipher::from_nid(Nid::IDEA_ECB);
    let key: [u8; 16] = core::array::from_fn(|i| (17 * i + 3) as u8);
    for (operation, encrypt, mode) in [
        ("encrypt", true, Mode::Encrypt),
        ("decrypt", false, Mode::Decrypt),
    ] {
        let mut group = c.benchmark_group(format!("idea-ecb-{operation}"));
        for size in SIZES {
            group.throughput(Throughput::Bytes(size as u64));
            let data = vec![0x5a; size];
            let mut buffer = crate::InPlace::new(size, &data);
            group.bench(BenchmarkId::new(VG, size), |b| {
                b.iter(|| {
                    let ctx = IdeaEcb::new(black_box(&key));
                    buffer.copy_from_slice(black_box(&data));
                    if encrypt {
                        ctx.encrypt(black_box(&mut buffer)).unwrap();
                    } else {
                        ctx.decrypt(black_box(&mut buffer)).unwrap();
                    }
                    black_box(&buffer);
                })
            });
            let Some(cipher) = cipher else { continue };
            let mut output = vec![0; size + 8];
            group.bench(BenchmarkId::new(OPENSSL, size), |b| {
                b.iter(|| {
                    let mut ctx = Crypter::new(cipher, mode, black_box(&key), None).unwrap();
                    ctx.pad(false);
                    let n = ctx.update(black_box(&data), &mut output).unwrap();
                    let n = n + ctx.finalize(&mut output[n..]).unwrap();
                    black_box(&output[..n]);
                })
            });
        }
        group.finish();
        // BENCH ONLY: short calls on one context, without the key setup.
        let ctx = IdeaEcb::new(&key);
        let mut g = c.benchmark_group(format!("idea-ecb-{operation}-reused"));
        for size in [8, 64] {
            let mut buffer = vec![0x5a; size];
            g.bench(BenchmarkId::new(VG, size), |b| {
                b.iter(|| {
                    if encrypt {
                        ctx.encrypt(black_box(&mut buffer[..])).unwrap();
                    } else {
                        ctx.decrypt(black_box(&mut buffer[..])).unwrap();
                    }
                })
            });
        }
        g.finish();
    }
}

#[cfg(not(any(
    target_arch = "x86_64",
    target_arch = "x86",
    target_arch = "aarch64",
    target_arch = "arm",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
)))]
pub fn bench(_: &mut Criterion) {}

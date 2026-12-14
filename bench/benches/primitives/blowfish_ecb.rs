//! Blowfish-ECB, including key expansion and in-place encryption/decryption.

use criterion::Criterion;

pub const USES: &[&str] = &["blowfish_ecb", "blowfish"];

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
    use openssl::provider::Provider;
    use openssl::symm::{Cipher, Crypter, Mode};
    use verified_garbage::cipher::blowfish::BlowfishEcb;

    use crate::{BenchDyn, OPENSSL, SIZES, VG};

    // Blowfish is in OpenSSL 3's legacy provider; retain the default
    // provider for the other algorithms benchmarked by this process.
    let _legacy = Provider::try_load(None, "legacy", true).unwrap();
    let key = [0x42; 16];
    for (name, mode) in [
        ("blowfish-ecb-encrypt", Mode::Encrypt),
        ("blowfish-ecb-decrypt", Mode::Decrypt),
    ] {
        let mut g = c.benchmark_group(name);
        for size in SIZES {
            g.throughput(Throughput::Bytes(size as u64));
            let data = vec![0x5a; size];
            let mut buffer = crate::InPlace::new(size, &data);
            g.bench(BenchmarkId::new(VG, size), |b| {
                b.iter(|| {
                    let ctx = BlowfishEcb::new(black_box(&key)).unwrap();
                    buffer.copy_from_slice(black_box(&data));
                    match mode {
                        Mode::Encrypt => ctx.encrypt(black_box(&mut buffer)).unwrap(),
                        Mode::Decrypt => ctx.decrypt(black_box(&mut buffer)).unwrap(),
                    }
                    black_box(&buffer);
                })
            });
            let mut output = vec![0; size + 8];
            g.bench(BenchmarkId::new(OPENSSL, size), |b| {
                b.iter(|| {
                    let mut ctx =
                        Crypter::new(Cipher::bf_ecb(), mode, black_box(&key), None).unwrap();
                    ctx.pad(false);
                    let n = ctx.update(black_box(&data), &mut output).unwrap();
                    let n = n + ctx.finalize(&mut output[n..]).unwrap();
                    black_box(&output[..n]);
                })
            });
        }
        g.finish();
        // BENCH ONLY: short calls on one context, without the key setup.
        let ctx = BlowfishEcb::new(&key).unwrap();
        let mut g = c.benchmark_group(format!("{name}-reused"));
        for size in [8, 64] {
            let mut buffer = vec![0x5a; size];
            g.bench(BenchmarkId::new(VG, size), |b| {
                b.iter(|| match mode {
                    Mode::Encrypt => ctx.encrypt(black_box(&mut buffer[..])).unwrap(),
                    Mode::Decrypt => ctx.decrypt(black_box(&mut buffer[..])).unwrap(),
                })
            });
        }
        g.finish();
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

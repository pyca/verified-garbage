//! scrypt.

use criterion::Criterion;

pub const USES: &[&str] = &["scrypt", "pbkdf2_sha256", "hmac_sha256", "sha256"];

/// scrypt with `r = 8` and `p = 1` (the RFC 7914 vectors' block size) at a
/// few costs `N`, deriving a 64-byte key, and checking a password against it
/// (`verify`; OpenSSL derives the key and compares it with
/// `CRYPTO_memcmp`). The ids' sizes are `N`. aws-lc-rs has no scrypt.
#[cfg(any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "x86",
    target_arch = "riscv64",
    target_arch = "powerpc64"
))]
pub fn bench(c: &mut Criterion) {
    use std::hint::black_box;

    use criterion::BenchmarkId;
    use verified_garbage::kdf::scrypt::{derive, verify};

    use crate::{BenchDyn, OPENSSL, VG};
    let mut g = c.benchmark_group("scrypt");
    g.sample_size(10);
    for n in [1024u64, 16384] {
        let mut out = [0u8; 64];
        g.bench(BenchmarkId::new(VG, n), |b| {
            b.iter(|| {
                derive(
                    black_box(b"password"),
                    black_box(b"NaCl"),
                    n,
                    8,
                    1,
                    usize::MAX,
                    &mut out,
                )
                .unwrap()
            })
        });
        g.bench(BenchmarkId::new(OPENSSL, n), |b| {
            b.iter(|| {
                openssl::pkcs5::scrypt(
                    black_box(b"password"),
                    black_box(b"NaCl"),
                    n,
                    8,
                    1,
                    u64::MAX,
                    &mut out,
                )
                .unwrap()
            })
        });
    }
    g.finish();

    let mut g = c.benchmark_group("scrypt-verify");
    g.sample_size(10);
    for n in [1024u64, 16384] {
        let mut expected = [0u8; 64];
        derive(b"password", b"NaCl", n, 8, 1, usize::MAX, &mut expected).unwrap();
        g.bench(BenchmarkId::new(VG, n), |b| {
            b.iter(|| {
                verify(
                    black_box(b"password"),
                    black_box(b"NaCl"),
                    n,
                    8,
                    1,
                    usize::MAX,
                    black_box(&expected),
                )
                .unwrap()
            })
        });
        let mut out = [0u8; 64];
        g.bench(BenchmarkId::new(OPENSSL, n), |b| {
            b.iter(|| {
                openssl::pkcs5::scrypt(
                    black_box(b"password"),
                    black_box(b"NaCl"),
                    n,
                    8,
                    1,
                    u64::MAX,
                    &mut out,
                )
                .unwrap();
                assert!(openssl::memcmp::eq(&out, black_box(&expected)))
            })
        });
    }
    g.finish();
    #[cfg(target_arch = "x86_64")]
    proto(c);
}

#[cfg(target_arch = "x86_64")]
core::arch::global_asm!(include_str!("scrypt_proto.s"));

#[cfg(target_arch = "x86_64")]
type F = unsafe extern "C" fn(*const u8, u64, *mut u8, u64, *mut u8);

#[cfg(target_arch = "x86_64")]
unsafe extern "C" {
    fn vgps_sse2_old(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_sse2_new(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_sse2_two(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_sse2_early(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_sse2_align(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_scalar_old(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_scalar_new(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
    fn vgps_scalar_two(b: *const u8, r: u64, y: *mut u8, ry: u64, s: *mut u8);
}

#[cfg(target_arch = "x86_64")]
fn proto(c: &mut Criterion) {
    use criterion::BenchmarkId;
    let fs: [(&str, F); 8] = [
        ("sse2_old", vgps_sse2_old),
        ("sse2_new", vgps_sse2_new),
        ("sse2_two", vgps_sse2_two),
        ("sse2_early", vgps_sse2_early),
        ("sse2_align", vgps_sse2_align),
        ("scalar_old", vgps_scalar_old),
        ("scalar_new", vgps_scalar_new),
        ("scalar_two", vgps_scalar_two),
    ];
    let mut a = [0x5a_u8; 1024];
    let mut y = [0u8; 1024];
    let mut s = [0u64; 32];
    for (name, f) in fs {
        let mut g = c.benchmark_group(format!("proto-{name}"));
        g.bench_function(BenchmarkId::new("verified-garbage", 1024), |b| {
            b.iter(|| unsafe {
                f(a.as_ptr(), 8, y.as_mut_ptr(), 8, s.as_mut_ptr().cast());
                f(y.as_ptr(), 8, a.as_mut_ptr(), 8, s.as_mut_ptr().cast());
            })
        });
        g.finish();
    }
}

#[cfg(not(any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "x86",
    target_arch = "riscv64",
    target_arch = "powerpc64"
)))]
pub fn bench(_: &mut Criterion) {}

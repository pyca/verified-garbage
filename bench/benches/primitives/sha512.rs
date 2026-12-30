//! SHA-512.

use criterion::Criterion;

pub const USES: &[&str] = &["sha512"];

#[cfg(not(any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "x86",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
)))]
pub fn bench(_: &mut Criterion) {}

#[cfg(any(
    target_arch = "x86_64",
    target_arch = "aarch64",
    target_arch = "arm",
    target_arch = "x86",
    all(target_arch = "powerpc64", target_endian = "little"),
    target_arch = "riscv64"
))]
pub fn bench(c: &mut Criterion) {
    use openssl::hash::MessageDigest;
    use verified_garbage::hashes::sha512::Sha512;

    use crate::hash_group;

    hash_group(
        c,
        "sha512",
        Sha512::digest,
        MessageDigest::sha512(),
        Some(&aws_lc_rs::digest::SHA512),
    );
    #[cfg(target_arch = "aarch64")]
    proto(c);
}

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(include_str!("sha512_proto.s"));

#[cfg(target_arch = "aarch64")]
type F = unsafe extern "C" fn(*mut u64, *const u8, u64, *mut u8);

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn vgp512_old_00(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_old_10(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_old_20(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_old_01(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_old_11(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_old_21(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_new_00(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_new_11(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_new_21(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old_00(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old_10(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old_20(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old_01(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old_11(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old_21(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_new_00(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_new_11(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_new_21(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
}

#[cfg(target_arch = "aarch64")]
fn proto(c: &mut Criterion) {
    use criterion::BenchmarkId;
    let fs: [(&str, F); 18] = [
        ("512_old_00", vgp512_old_00),
        ("512_old_10", vgp512_old_10),
        ("512_old_20", vgp512_old_20),
        ("512_old_01", vgp512_old_01),
        ("512_old_11", vgp512_old_11),
        ("512_old_21", vgp512_old_21),
        ("512_new_00", vgp512_new_00),
        ("512_new_11", vgp512_new_11),
        ("512_new_21", vgp512_new_21),
        ("256_old_00", vgp256_old_00),
        ("256_old_10", vgp256_old_10),
        ("256_old_20", vgp256_old_20),
        ("256_old_01", vgp256_old_01),
        ("256_old_11", vgp256_old_11),
        ("256_old_21", vgp256_old_21),
        ("256_new_00", vgp256_new_00),
        ("256_new_11", vgp256_new_11),
        ("256_new_21", vgp256_new_21),
    ];
    let data = vec![0x5a_u8; 128 * 64];
    let mut w = [0u64; 100];
    for (name, f) in fs {
        let mut g = c.benchmark_group(format!("proto-{name}"));
        for n in [1u64, 16] {
            g.bench_function(BenchmarkId::new("verified-garbage", n), |b| {
                let mut s = [1u64; 8];
                b.iter(|| unsafe { f(s.as_mut_ptr(), data.as_ptr(), n, w.as_mut_ptr().cast()) })
            });
        }
        g.finish();
    }
}

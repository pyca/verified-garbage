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
    fn vgp512_old(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp512_new(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_old(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
    fn vgp256_new(s: *mut u64, b: *const u8, n: u64, w: *mut u8);
}

#[cfg(target_arch = "aarch64")]
fn proto(c: &mut Criterion) {
    use criterion::BenchmarkId;
    let fs: [(&str, F, F); 2] = [("p512", vgp512_old, vgp512_new), ("p256", vgp256_old, vgp256_new)];
    let data = vec![0x5a_u8; 128 * 64];
    let mut w = [0u64; 100];
    for (name, old, new) in fs {
        for (v, f) in [("old", old), ("new", new), ("old2", old), ("new2", new)] {
            let mut g = c.benchmark_group(format!("proto-{name}-{v}"));
            for n in [1u64, 2, 4, 64] {
                g.bench_function(BenchmarkId::new("verified-garbage", n), |b| {
                    let mut s = [1u64; 8];
                    b.iter(|| unsafe {
                        f(s.as_mut_ptr(), data.as_ptr(), n, w.as_mut_ptr().cast())
                    })
                });
            }
            g.finish();
        }
    }
}

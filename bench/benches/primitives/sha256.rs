//! SHA-256.

use criterion::Criterion;

pub const USES: &[&str] = &["sha256"];

/// `SIZES` and the short messages a TLS 1.3 handshake hashes (the
/// transcript's messages, `HKDF-Expand-Label`'s inputs): one block or two,
/// around the 55/56-byte boundary at which the padding takes a second block,
/// up to four blocks.
const SHA256_SIZES: [usize; 10] = [32, 55, 56, 64, 100, 128, 192, 256, 1024, 16384];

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
    use verified_garbage::hashes::sha256::Sha256;

    use crate::{hash_group_sizes, transcript_group};

    hash_group_sizes(
        c,
        "sha256",
        &SHA256_SIZES,
        Sha256::digest,
        MessageDigest::sha256(),
        Some(&aws_lc_rs::digest::SHA256),
    );
    transcript_group::<Sha256>(
        c,
        "sha256-transcript",
        MessageDigest::sha256(),
        &aws_lc_rs::digest::SHA256,
    );
    #[cfg(target_arch = "x86_64")]
    proto(c);
}

#[cfg(target_arch = "x86_64")]
std::arch::global_asm!(".text\n", include_str!("sha256_proto.s"), options(raw));

#[cfg(target_arch = "x86_64")]
unsafe extern "sysv64" {
    fn vgp_old(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
    fn vgp_new(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
    #[allow(dead_code)]
    fn vgp_b(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
    #[allow(dead_code)]
    fn vgp_c(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
    fn vgp_e(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
    fn vgp_f(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
    #[allow(dead_code)]
    fn vgp_d(s: *mut u32, b: *const u8, n: u64, w: *mut u8);
}

#[cfg(target_arch = "x86_64")]
fn proto(c: &mut Criterion) {
    use criterion::BenchmarkId;
    #[repr(align(64))]
    struct W([u8; 2048]);
    type F = unsafe extern "sysv64" fn(*mut u32, *const u8, u64, *mut u8);
    let fs: [(&str, F); 5] =
        [("old", vgp_old), ("new", vgp_new), ("e", vgp_e), ("f", vgp_f), ("old2", vgp_old)];
    let data = vec![0x5a_u8; 64 * 64];
    let mut w = W([0; 2048]);
    for off in [8usize, 16] {
        for (name, f) in fs {
            let mut g = c.benchmark_group(format!("sha256-proto-{name}-{off}"));
            for n in [1u64, 2, 64] {
                g.bench_function(BenchmarkId::new("verified-garbage", n), |b| {
                    let mut s = [1u32; 8];
                    b.iter(|| unsafe {
                        f(s.as_mut_ptr(), data.as_ptr(), n, w.0.as_mut_ptr().add(off))
                    })
                });
            }
            g.finish();
        }
    }
}

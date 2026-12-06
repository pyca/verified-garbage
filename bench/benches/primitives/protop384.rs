//! A prototype that only measures speed (the `benchmarking` skill). Unproven
//! code, copied from the generated P-384 field functions; never merged.

use criterion::Criterion;

pub const USES: &[&str] = &["ecdh_p384"];

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(include_str!("protop384.s"));

#[cfg(target_arch = "aarch64")]
unsafe extern "C" {
    fn pp_mul_lat(buf: *mut u64, iters: u64);
    fn pp_mul_tp(buf: *mut u64, iters: u64);
    fn pp_sqr_lat(buf: *mut u64, iters: u64);
    fn pp_sqr_tp(buf: *mut u64, iters: u64);
    fn pp_dbl(buf: *mut u64, iters: u64);
    fn pp_clk(buf: *mut u64, iters: u64);
    fn pp_kmul_lat(buf: *mut u64, iters: u64);
    fn pp_kmul_tp(buf: *mut u64, iters: u64);
    fn pp_nfmul_lat(buf: *mut u64, iters: u64);
    fn pp_nfmul_tp(buf: *mut u64, iters: u64);
    fn pp_u_add(buf: *mut u64, iters: u64);
    fn pp_u_adds(buf: *mut u64, iters: u64);
    fn pp_u_adcs4(buf: *mut u64, iters: u64);
    fn pp_u_adcs8(buf: *mut u64, iters: u64);
    fn pp_u_mul(buf: *mut u64, iters: u64);
    fn pp_u_umulh(buf: *mut u64, iters: u64);
    fn pp_u_muladcs(buf: *mut u64, iters: u64);
    fn pp_u_csel(buf: *mut u64, iters: u64);
}

#[cfg(target_arch = "aarch64")]
pub fn bench(c: &mut Criterion) {
    let mut buf = vec![0u64; 2048];
    let mut s = 0x1234_5678_9abc_def0u64;
    for w in buf.iter_mut() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        *w = s >> 2;
    }
    let base = buf.clone();
    let ks: &[(&str, unsafe extern "C" fn(*mut u64, u64))] = &[
        ("mul_lat", pp_mul_lat),
        ("mul_tp", pp_mul_tp),
        ("sqr_lat", pp_sqr_lat),
        ("sqr_tp", pp_sqr_tp),
        ("dbl", pp_dbl),
        ("clk", pp_clk),
        ("kmul_lat", pp_kmul_lat),
        ("kmul_tp", pp_kmul_tp),
        ("nfmul_lat", pp_nfmul_lat),
        ("nfmul_tp", pp_nfmul_tp),
        ("u_add", pp_u_add),
        ("u_adds", pp_u_adds),
        ("u_adcs4", pp_u_adcs4),
        ("u_adcs8", pp_u_adcs8),
        ("u_mul", pp_u_mul),
        ("u_umulh", pp_u_umulh),
        ("u_muladcs", pp_u_muladcs),
        ("u_csel", pp_u_csel),
    ];
    for (n, f) in ks {
        let mut g = c.benchmark_group(format!("protop384_{n}"));
        // 1000 calls (the clock: 100,000 dependent additions; `u_*`: 96,000
        // instructions).
        g.bench_function(criterion::BenchmarkId::new(crate::VG, 1000), |b| {
            b.iter(|| {
                buf.copy_from_slice(&base);
                unsafe { f(buf.as_mut_ptr(), 1000) }
            })
        });
        g.finish();
    }
}

#[cfg(not(target_arch = "aarch64"))]
pub fn bench(_: &mut Criterion) {}

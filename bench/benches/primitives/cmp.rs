//! Prototype, not for merging: AVX2 products and inverse transform of a row, ours and crypto-notes'.
use std::arch::x86_64::__rdtscp;
core::arch::global_asm!(include_str!("row.s"));
unsafe extern "sysv64" {
    fn vg_mldsa_dot5_avx2(o: *mut i32, a: *const i32, b: *const i32);
    fn vg_mldsa_montgomery_inv_ntt_avx2(o: *mut i32);
    fn row_a(o: *mut i32, a: *const i32, b: *const i32);
    fn row_b(o: *mut i32, a: *const i32, b: *const i32);
    fn dot_sh(o: *mut i32, a: *const i32, b: *const i32);
    fn both_sh(o: *mut i32, a: *const i32, b: *const i32);
    fn fastpq_dsa_row_avx2(f: *const i32, g: *const i32, o: *mut i32, terms: u64, p: *const i32, h: *const i32);
}
#[repr(align(64))]
struct P([[i32; 256]; 8]);
fn t(name: &str, mut f: impl FnMut()) {
    let mut best = u64::MAX;
    let mut x = 0;
    for _ in 0..20000 {
        let s = unsafe { __rdtscp(&mut x) };
        for _ in 0..16 {
            f();
        }
        best = best.min(unsafe { __rdtscp(&mut x) } - s);
    }
    eprintln!("CMP MB {name} {}", best / 16);
}
pub fn run() {
    for l in std::fs::read_to_string("/proc/cpuinfo").unwrap().lines().filter(|l| l.starts_with("model name") || l.starts_with("cpu MHz")).take(2) {
        eprintln!("CMP {l}");
    }
    let f = |k: u64| P(std::array::from_fn(|i| std::array::from_fn(|j| ((i as u64 * 7919 + j as u64 * k) % 8380417) as i32)));
    let (a, b, mut o) = (f(104729), f(32452843), f(1));
    let (a, b, o) = (a.0.as_ptr().cast::<i32>(), b.0.as_ptr().cast::<i32>(), o.0.as_mut_ptr().cast::<i32>());
    for _ in 0..3 {
        unsafe {
            t("ours dot5", || vg_mldsa_dot5_avx2(o, a, b));
            t("ours inverse", || vg_mldsa_montgomery_inv_ntt_avx2(o));
            t("ours dot5+inverse", || {
                vg_mldsa_dot5_avx2(o, a, b);
                vg_mldsa_montgomery_inv_ntt_avx2(o)
            });
            t("row_a", || row_a(o, a, b));
            t("row_b", || row_b(o, a, b));
            t("dot_sh", || dot_sh(o, a, b));
            t("both_sh", || both_sh(o, a, b));
            t("theirs row5", || fastpq_dsa_row_avx2(a.add(256), b.add(256), o, 4, a, b));
        }
    }
}

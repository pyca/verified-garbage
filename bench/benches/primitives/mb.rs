//! Prototype, not for merging: ML-DSA's sums of windows, one and two polynomials at a time, timed alone.
use std::arch::x86_64::{_mm_lfence, _rdtsc};
std::arch::global_asm!(include_str!("mb.s"), options(raw));
type F = unsafe extern "C" fn(*mut u32, *const u32, *const u8, u64, u64, u64);
unsafe extern "C" {
    fn vg_mldsa_add_windows(f: *mut u32, w: *const u32, e: *const u8, a: u64, b: u64, c: u64);
    fn vg_mldsa_add_windows_avx2(f: *mut u32, w: *const u32, e: *const u8, a: u64, b: u64, c: u64);
    fn vg_mldsa_add_windows_avx512(f: *mut u32, w: *const u32, e: *const u8, a: u64, b: u64, c: u64);
    fn new_sse(f: *mut u32, w: *const u32, e: *const u8, a: u64, b: u64, c: u64);
    fn new_avx2(f: *mut u32, w: *const u32, e: *const u8, a: u64, b: u64, c: u64);
    fn new_avx512(f: *mut u32, w: *const u32, e: *const u8, a: u64, b: u64, c: u64);
}
#[repr(align(64))]
struct A([u32; 2048]);
fn time(mut f: impl FnMut()) -> f64 {
    let mut m = u64::MAX;
    for _ in 0..30000 {
        unsafe {
            _mm_lfence();
            let t = _rdtsc();
            for _ in 0..4 {
                f();
            }
            _mm_lfence();
            m = m.min(_rdtsc() - t);
        }
    }
    m as f64 / 4.0
}
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("model name")).unwrap_or(""));
    let c = time(|| unsafe {
        std::arch::asm!(".rept 1000", "xor {0}, 5", ".endr", inout(reg) 0u64 => _);
    });
    eprintln!("MB 1000 cycles are {c} ticks");
    let (mut f, mut w, e) = (Box::new(A([1; 2048])), Box::new(A([0; 2048])), Box::new(A([0; 2048])));
    let mut x = 12345u32;
    for (tau, bias) in [(39u64, 5u64), (49, 11), (60, 5)] {
        for i in 0..tau as usize {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            w.0[i] = 1 + (x >> 23);
        }
        w.0[tau as usize] = 768;
        let (two, steps) = if bias == 5 { (1, tau.div_ceil(2)) } else { (0, tau) };
        let olds: [(&str, F, F); 3] =
            [("sse2", vg_mldsa_add_windows, new_sse), ("avx2", vg_mldsa_add_windows_avx2, new_avx2), ("avx512", vg_mldsa_add_windows_avx512, new_avx512)];
        for _ in 0..2 {
            for (n, old, new) in olds {
                if n == "avx512" && !std::is_x86_feature_detected!("avx512bw") {
                    continue;
                }
                let (pf, pw, pe) = (f.0.as_mut_ptr(), w.0.as_ptr(), e.0.as_ptr().cast::<u8>());
                let a = time(|| unsafe {
                    old(pf, pw, pe, tau, 255 / (2 * bias), bias * tau);
                    old(pf.add(256), pw, pe.add(1024), tau, 255 / (2 * bias), bias * tau);
                });
                let b = time(|| unsafe { new(pf, pw, pe, steps, two, 0) });
                eprintln!("MB tau {tau} {n:7} {:5.0} -> {:5.0} cycles", a * 1000.0 / c, b * 1000.0 / c);
            }
        }
    }
}

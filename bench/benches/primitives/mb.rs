//! Prototype, not for merging: ML-DSA's AVX2 transforms and mask samplers, timed alone.
use std::arch::x86_64::{_mm_lfence, _rdtsc};
std::arch::global_asm!(include_str!("mb.s"), options(raw));
std::arch::global_asm!(include_str!("mb2.s"), options(raw));
type F = unsafe extern "C" fn(*mut u8, *const u8, *mut u8, *mut u8, *mut u8);
macro_rules! fns { ($($n:ident)*) => {
    unsafe extern "C" { $(fn $n(o: *mut u8, a: *const u8, b: *mut u8, c: *mut u8, s: *mut u8);)* }
    const FNS: &[(&str, F)] = &[$((stringify!($n), $n)),*];
} }
fns!(cp16 cp32 cp16_ntt cp32_ntt k_cur k_bmi fwd_cur f26iu f26zu f26z inv_cur i26 i26z r5 r5l r7l dot5_cur dot7_cur);
#[repr(align(64))]
struct A([u8; 32768]);
pub fn run() {
    super::mb4::run();
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("model name")).unwrap_or(""));
    let mut best = u64::MAX;
    for _ in 0..1000 {
        unsafe {
            _mm_lfence();
            let t = _rdtsc();
            std::arch::asm!(".rept 1000", "add {0}, 1", ".endr", inout(reg) 0u64 => _);
            _mm_lfence();
            best = best.min(_rdtsc() - t);
        }
    }
    eprintln!("MB 1000 cycles are {best} ticks");
    let (mut a, mut b, mut c, mut d, mut s) = (Box::new(A([1; 32768])), Box::new(A([0; 32768])), Box::new(A([0; 32768])), Box::new(A([0; 32768])), Box::new(A([0; 32768])));
    for _ in 0..2 {
        for off in [0, 16] {
            for (n, f) in FNS {
                let mut m = u64::MAX;
                for _ in 0..20000 {
                    unsafe {
                        _mm_lfence();
                        let t = _rdtsc();
                        if n.starts_with("mb_a4") {
                            f(a.0.as_mut_ptr().add(off), b.0.as_ptr().add(off), c.0.as_mut_ptr().add(off), d.0.as_mut_ptr().add(off), s.0.as_mut_ptr().add(off));
                        } else {
                            for _ in 0..16 {
                                f(c.0.as_mut_ptr().add(off), a.0.as_ptr().add(off), b.0.as_mut_ptr().add(off), s.0.as_mut_ptr(), s.0.as_mut_ptr());
                            }
                        }
                        _mm_lfence();
                        m = m.min(_rdtsc() - t);
                    }
                }
                eprintln!("MB {n:20} +{off:2} {m:6} ticks");
            }
        }
    }
}

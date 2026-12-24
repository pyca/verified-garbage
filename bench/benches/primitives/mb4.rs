//! Prototype, not for merging: the four-state Keccak permutation with AVX2, timed alone.
use std::arch::x86_64::{_mm_lfence, _rdtsc};
std::arch::global_asm!(include_str!("mb4.s"), options(raw, att_syntax));
type F = unsafe extern "C" fn(*mut u8, *mut u8, *const u8, *const u8);
macro_rules! fns { ($($n:ident)*) => {
    unsafe extern "C" { $(fn $n(s: *mut u8, t: *mut u8, r: *const u8, e: *const u8);)* }
    const FNS: &[(&str, F)] = &[$((stringify!($n), $n)),*];
} }
fns!(kA kB kBs kC kCs kD kB_30_1 kC_30_1 kC_30_7 kD_30_1 kD_30_7);
#[repr(align(64))]
struct A([u8; 32768]);
pub fn run() {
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
    let (mut a, mut t, rc) = (Box::new(A([1; 32768])), Box::new(A([0; 32768])), Box::new(A([3; 32768])));
    for _ in 0..2 {
        for (n, f) in FNS {
          for d in [16384usize, 800, 832, 4096 + 32, 4096 + 128] {
            let _ = &mut t;
            let mut m = u64::MAX;
            for _ in 0..4000 {
                unsafe {
                    _mm_lfence();
                    let c = _rdtsc();
                    for _ in 0..8 {
                        f(a.0.as_mut_ptr(), a.0.as_mut_ptr().add(d), rc.0.as_ptr(), rc.0.as_ptr().add(768));
                    }
                    _mm_lfence();
                    m = m.min(_rdtsc() - c);
                }
            }
            eprintln!("MB {n:14}{d:6} + 0 {m:6} ticks, {} cycles", m * 125 / best);
        }}
    }
}

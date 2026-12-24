//! Prototype, not for merging: the four- and eight-state Keccak permutations with AVX-512, timed alone.
use std::arch::x86_64::{_mm_lfence, _rdtsc};
std::arch::global_asm!(include_str!("mb.s"), options(raw, att_syntax));
type F = unsafe extern "C" fn(*mut u8, *mut u8, *const u8, *const u8);
macro_rules! fns { ($($n:ident)*) => {
    unsafe extern "C" { $(fn $n(s: *mut u8, t: *mut u8, r: *const u8, e: *const u8);)* }
    const FNS: &[(&str, F)] = &[$((stringify!($n), $n)),*];
} }
fns!(i4_y i4_z i8_y i8_z zen_y zen_z d4_y d4_z d8_y d8_z ma2_y ma2_z mb2_y mb2_z ma4_y ma4_z mb4_y mb4_z ma6_y ma6_z mb6_y mb6_z ma8_y ma8_z mb8_y mb8_z i4_2_20_0_y i4_2_20_0_z i4_2_20_1_y i4_2_20_1_z i4_2_60_0_y i4_2_60_0_z i4_2_60_1_y i4_2_60_1_z i4_3_20_0_y i4_3_20_0_z i4_3_20_1_y i4_3_20_1_z i4_3_60_0_y i4_3_60_0_z i4_3_60_1_y i4_3_60_1_z i4_zen_20_0_y i4_zen_20_0_z i4_zen_20_1_y i4_zen_20_1_z i4_zen_60_0_y i4_zen_60_0_z i4_zen_60_1_y i4_zen_60_1_z i8_2_20_0_y i8_2_20_0_z i8_2_20_1_y i8_2_20_1_z i8_2_60_0_y i8_2_60_0_z i8_2_60_1_y i8_2_60_1_z i8_3_20_0_y i8_3_20_0_z i8_3_20_1_y i8_3_20_1_z i8_3_60_0_y i8_3_60_0_z i8_3_60_1_y i8_3_60_1_z i8_zen_20_0_y i8_zen_20_0_z i8_zen_20_1_y i8_zen_20_1_z i8_zen_60_0_y i8_zen_60_0_z i8_zen_60_1_y i8_zen_60_1_z d4_2_20_0_y d4_2_20_0_z d4_2_20_1_y d4_2_20_1_z d4_2_60_0_y d4_2_60_0_z d4_2_60_1_y d4_2_60_1_z d4_3_20_0_y d4_3_20_0_z d4_3_20_1_y d4_3_20_1_z d4_3_60_0_y d4_3_60_0_z d4_3_60_1_y d4_3_60_1_z d4_zen_20_0_y d4_zen_20_0_z d4_zen_20_1_y d4_zen_20_1_z d4_zen_60_0_y d4_zen_60_0_z d4_zen_60_1_y d4_zen_60_1_z d8_2_20_0_y d8_2_20_0_z d8_2_20_1_y d8_2_20_1_z d8_2_60_0_y d8_2_60_0_z d8_2_60_1_y d8_2_60_1_z d8_3_20_0_y d8_3_20_0_z d8_3_20_1_y d8_3_20_1_z d8_3_60_0_y d8_3_60_0_z d8_3_60_1_y d8_3_60_1_z d8_zen_20_0_y d8_zen_20_0_z d8_zen_20_1_y d8_zen_20_1_z d8_zen_60_0_y d8_zen_60_0_z d8_zen_60_1_y d8_zen_60_1_z zen_2_20_0_y zen_2_20_0_z zen_2_20_1_y zen_2_20_1_z zen_2_60_0_y zen_2_60_0_z zen_2_60_1_y zen_2_60_1_z zen_3_20_0_y zen_3_20_0_z zen_3_20_1_y zen_3_20_1_z zen_3_60_0_y zen_3_60_0_z zen_3_60_1_y zen_3_60_1_z zen_zen_20_0_y zen_zen_20_0_z zen_zen_20_1_y zen_zen_20_1_z zen_zen_60_0_y zen_zen_60_0_z zen_zen_60_1_y zen_zen_60_1_z ma2_2_20_0_y ma2_2_20_0_z ma2_2_20_1_y ma2_2_20_1_z ma2_2_60_0_y ma2_2_60_0_z ma2_2_60_1_y ma2_2_60_1_z ma2_3_20_0_y ma2_3_20_0_z ma2_3_20_1_y ma2_3_20_1_z ma2_3_60_0_y ma2_3_60_0_z ma2_3_60_1_y ma2_3_60_1_z ma2_zen_20_0_y ma2_zen_20_0_z ma2_zen_20_1_y ma2_zen_20_1_z ma2_zen_60_0_y ma2_zen_60_0_z ma2_zen_60_1_y ma2_zen_60_1_z mb2_2_20_0_y mb2_2_20_0_z mb2_2_20_1_y mb2_2_20_1_z mb2_2_60_0_y mb2_2_60_0_z mb2_2_60_1_y mb2_2_60_1_z mb2_3_20_0_y mb2_3_20_0_z mb2_3_20_1_y mb2_3_20_1_z mb2_3_60_0_y mb2_3_60_0_z mb2_3_60_1_y mb2_3_60_1_z mb2_zen_20_0_y mb2_zen_20_0_z mb2_zen_20_1_y mb2_zen_20_1_z mb2_zen_60_0_y mb2_zen_60_0_z mb2_zen_60_1_y mb2_zen_60_1_z ma4_2_20_0_y ma4_2_20_0_z ma4_2_20_1_y ma4_2_20_1_z ma4_2_60_0_y ma4_2_60_0_z ma4_2_60_1_y ma4_2_60_1_z ma4_3_20_0_y ma4_3_20_0_z ma4_3_20_1_y ma4_3_20_1_z ma4_3_60_0_y ma4_3_60_0_z ma4_3_60_1_y ma4_3_60_1_z ma4_zen_20_0_y ma4_zen_20_0_z ma4_zen_20_1_y ma4_zen_20_1_z ma4_zen_60_0_y ma4_zen_60_0_z ma4_zen_60_1_y ma4_zen_60_1_z mb4_2_20_0_y mb4_2_20_0_z mb4_2_20_1_y mb4_2_20_1_z mb4_2_60_0_y mb4_2_60_0_z mb4_2_60_1_y mb4_2_60_1_z mb4_3_20_0_y mb4_3_20_0_z mb4_3_20_1_y mb4_3_20_1_z mb4_3_60_0_y mb4_3_60_0_z mb4_3_60_1_y mb4_3_60_1_z mb4_zen_20_0_y mb4_zen_20_0_z mb4_zen_20_1_y mb4_zen_20_1_z mb4_zen_60_0_y mb4_zen_60_0_z mb4_zen_60_1_y mb4_zen_60_1_z ma6_2_20_0_y ma6_2_20_0_z ma6_2_20_1_y ma6_2_20_1_z ma6_2_60_0_y ma6_2_60_0_z ma6_2_60_1_y ma6_2_60_1_z ma6_3_20_0_y ma6_3_20_0_z ma6_3_20_1_y ma6_3_20_1_z ma6_3_60_0_y ma6_3_60_0_z ma6_3_60_1_y ma6_3_60_1_z ma6_zen_20_0_y ma6_zen_20_0_z ma6_zen_20_1_y ma6_zen_20_1_z ma6_zen_60_0_y ma6_zen_60_0_z ma6_zen_60_1_y ma6_zen_60_1_z mb6_2_20_0_y mb6_2_20_0_z mb6_2_20_1_y mb6_2_20_1_z mb6_2_60_0_y mb6_2_60_0_z mb6_2_60_1_y mb6_2_60_1_z mb6_3_20_0_y mb6_3_20_0_z mb6_3_20_1_y mb6_3_20_1_z mb6_3_60_0_y mb6_3_60_0_z mb6_3_60_1_y mb6_3_60_1_z mb6_zen_20_0_y mb6_zen_20_0_z mb6_zen_20_1_y mb6_zen_20_1_z mb6_zen_60_0_y mb6_zen_60_0_z mb6_zen_60_1_y mb6_zen_60_1_z ma8_2_20_0_y ma8_2_20_0_z ma8_2_20_1_y ma8_2_20_1_z ma8_2_60_0_y ma8_2_60_0_z ma8_2_60_1_y ma8_2_60_1_z ma8_3_20_0_y ma8_3_20_0_z ma8_3_20_1_y ma8_3_20_1_z ma8_3_60_0_y ma8_3_60_0_z ma8_3_60_1_y ma8_3_60_1_z ma8_zen_20_0_y ma8_zen_20_0_z ma8_zen_20_1_y ma8_zen_20_1_z ma8_zen_60_0_y ma8_zen_60_0_z ma8_zen_60_1_y ma8_zen_60_1_z mb8_2_20_0_y mb8_2_20_0_z mb8_2_20_1_y mb8_2_20_1_z mb8_2_60_0_y mb8_2_60_0_z mb8_2_60_1_y mb8_2_60_1_z mb8_3_20_0_y mb8_3_20_0_z mb8_3_20_1_y mb8_3_20_1_z mb8_3_60_0_y mb8_3_60_0_z mb8_3_60_1_y mb8_3_60_1_z mb8_zen_20_0_y mb8_zen_20_0_z mb8_zen_20_1_y mb8_zen_20_1_z mb8_zen_60_0_y mb8_zen_60_0_z mb8_zen_60_1_y mb8_zen_60_1_z);
#[repr(align(64))]
struct A([u8; 32768]);
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("model name")).unwrap_or(""));
    if !(std::is_x86_feature_detected!("avx512f") && std::is_x86_feature_detected!("avx512vl")) {
        eprintln!("MB no AVX-512");
        return;
    }
    let mut best = u64::MAX;
    for _ in 0..1000 {
        unsafe {
            _mm_lfence();
            let t = _rdtsc();
            std::arch::asm!(".rept 1000", "xor {0}, 1", ".endr", inout(reg) 0u64 => _);
            _mm_lfence();
            best = best.min(_rdtsc() - t);
        }
    }
    eprintln!("MB 1000 cycles are {best} ticks");
    let (mut a, mut t, rc) = (Box::new(A([1; 32768])), Box::new(A([0; 32768])), Box::new(A([3; 32768])));
    for _ in 0..12 {
        for (n, f) in FNS {
            let mut m = u64::MAX;
            for _ in 0..1500 {
                unsafe {
                    _mm_lfence();
                    let c = _rdtsc();
                    for _ in 0..8 {
                        f(a.0.as_mut_ptr(), t.0.as_mut_ptr(), rc.0.as_ptr(), rc.0.as_ptr().add(768));
                    }
                    _mm_lfence();
                    m = m.min(_rdtsc() - c);
                }
            }
            eprintln!("MB {n:20} + 0 {m:6} ticks, {} cycles", m * 125 / best);
        }
    }
}

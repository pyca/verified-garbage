//! Prototype, not for merging: the four- and eight-state Keccak permutations with AVX-512, timed alone.
use std::arch::x86_64::{_mm_lfence, _rdtsc};
std::arch::global_asm!(include_str!("mb.s"), options(raw, att_syntax));
type F = unsafe extern "C" fn(*mut u8, *mut u8, *const u8, *const u8);
macro_rules! fns { ($($n:ident)*) => {
    unsafe extern "C" { $(fn $n(s: *mut u8, t: *mut u8, r: *const u8, e: *const u8);)* }
    const FNS: &[(&str, F)] = &[$((stringify!($n), $n)),*];
} }
fns!(i4_y i4_z i8_y i8_z zen_y zen_z ma03_y ma03_z ma05_y ma05_z ma09_y ma09_z ma50_y ma50_z ma53_y ma53_z ma55_y ma55_z ma59_y ma59_z ma90_y ma90_z ma93_y ma93_z ma95_y ma95_z ma99_y ma99_z mb03_y mb03_z mb05_y mb05_z mb09_y mb09_z mb50_y mb50_z mb53_y mb53_z mb55_y mb55_z mb59_y mb59_z mb90_y mb90_z mb93_y mb93_z mb95_y mb95_z mb99_y mb99_z ma03_3_20_0_y ma03_3_20_0_z ma03_3_20_1_y ma03_3_20_1_z ma03_zen_20_0_y ma03_zen_20_0_z ma03_zen_20_1_y ma03_zen_20_1_z ma05_3_20_0_y ma05_3_20_0_z ma05_3_20_1_y ma05_3_20_1_z ma05_zen_20_0_y ma05_zen_20_0_z ma05_zen_20_1_y ma05_zen_20_1_z ma09_3_20_0_y ma09_3_20_0_z ma09_3_20_1_y ma09_3_20_1_z ma09_zen_20_0_y ma09_zen_20_0_z ma09_zen_20_1_y ma09_zen_20_1_z ma50_3_20_0_y ma50_3_20_0_z ma50_3_20_1_y ma50_3_20_1_z ma50_zen_20_0_y ma50_zen_20_0_z ma50_zen_20_1_y ma50_zen_20_1_z ma53_3_20_0_y ma53_3_20_0_z ma53_3_20_1_y ma53_3_20_1_z ma53_zen_20_0_y ma53_zen_20_0_z ma53_zen_20_1_y ma53_zen_20_1_z ma55_3_20_0_y ma55_3_20_0_z ma55_3_20_1_y ma55_3_20_1_z ma55_zen_20_0_y ma55_zen_20_0_z ma55_zen_20_1_y ma55_zen_20_1_z ma59_3_20_0_y ma59_3_20_0_z ma59_3_20_1_y ma59_3_20_1_z ma59_zen_20_0_y ma59_zen_20_0_z ma59_zen_20_1_y ma59_zen_20_1_z ma90_3_20_0_y ma90_3_20_0_z ma90_3_20_1_y ma90_3_20_1_z ma90_zen_20_0_y ma90_zen_20_0_z ma90_zen_20_1_y ma90_zen_20_1_z ma93_3_20_0_y ma93_3_20_0_z ma93_3_20_1_y ma93_3_20_1_z ma93_zen_20_0_y ma93_zen_20_0_z ma93_zen_20_1_y ma93_zen_20_1_z ma95_3_20_0_y ma95_3_20_0_z ma95_3_20_1_y ma95_3_20_1_z ma95_zen_20_0_y ma95_zen_20_0_z ma95_zen_20_1_y ma95_zen_20_1_z ma99_3_20_0_y ma99_3_20_0_z ma99_3_20_1_y ma99_3_20_1_z ma99_zen_20_0_y ma99_zen_20_0_z ma99_zen_20_1_y ma99_zen_20_1_z mb03_3_20_0_y mb03_3_20_0_z mb03_3_20_1_y mb03_3_20_1_z mb03_zen_20_0_y mb03_zen_20_0_z mb03_zen_20_1_y mb03_zen_20_1_z mb05_3_20_0_y mb05_3_20_0_z mb05_3_20_1_y mb05_3_20_1_z mb05_zen_20_0_y mb05_zen_20_0_z mb05_zen_20_1_y mb05_zen_20_1_z mb09_3_20_0_y mb09_3_20_0_z mb09_3_20_1_y mb09_3_20_1_z mb09_zen_20_0_y mb09_zen_20_0_z mb09_zen_20_1_y mb09_zen_20_1_z mb50_3_20_0_y mb50_3_20_0_z mb50_3_20_1_y mb50_3_20_1_z mb50_zen_20_0_y mb50_zen_20_0_z mb50_zen_20_1_y mb50_zen_20_1_z mb53_3_20_0_y mb53_3_20_0_z mb53_3_20_1_y mb53_3_20_1_z mb53_zen_20_0_y mb53_zen_20_0_z mb53_zen_20_1_y mb53_zen_20_1_z mb55_3_20_0_y mb55_3_20_0_z mb55_3_20_1_y mb55_3_20_1_z mb55_zen_20_0_y mb55_zen_20_0_z mb55_zen_20_1_y mb55_zen_20_1_z mb59_3_20_0_y mb59_3_20_0_z mb59_3_20_1_y mb59_3_20_1_z mb59_zen_20_0_y mb59_zen_20_0_z mb59_zen_20_1_y mb59_zen_20_1_z mb90_3_20_0_y mb90_3_20_0_z mb90_3_20_1_y mb90_3_20_1_z mb90_zen_20_0_y mb90_zen_20_0_z mb90_zen_20_1_y mb90_zen_20_1_z mb93_3_20_0_y mb93_3_20_0_z mb93_3_20_1_y mb93_3_20_1_z mb93_zen_20_0_y mb93_zen_20_0_z mb93_zen_20_1_y mb93_zen_20_1_z mb95_3_20_0_y mb95_3_20_0_z mb95_3_20_1_y mb95_3_20_1_z mb95_zen_20_0_y mb95_zen_20_0_z mb95_zen_20_1_y mb95_zen_20_1_z mb99_3_20_0_y mb99_3_20_0_z mb99_3_20_1_y mb99_3_20_1_z mb99_zen_20_0_y mb99_zen_20_0_z mb99_zen_20_1_y mb99_zen_20_1_z);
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

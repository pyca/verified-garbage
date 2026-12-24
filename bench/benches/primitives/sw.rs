//! Prototype, not for merging: ways to add up the windows of ML-DSA's challenge, timed alone.
use std::time::Instant;
std::arch::global_asm!(include_str!("sw.s"), options(raw));
type F = unsafe extern "C" fn(*mut i32, *const u32, *const u8, usize, usize, u32);
unsafe extern "C" {
    fn sw_cur(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_wide(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_pairs(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_nib(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n32(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n32u(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n64(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n64u(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_p32(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_cur_ldr(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_cur_ld1(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n32_ldr(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n64_ldr(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n64_ld1(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_p32_ldr(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_n32g(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_loads_ldr(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_loads(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
    fn sw_adds(f: *mut i32, w: *const u32, e: *const u8, tau: usize, group: usize, bias: u32);
}
fn best(n: u32, mut f: impl FnMut()) -> f64 {
    let mut b = f64::MAX;
    for _ in 0..200 {
        let t = Instant::now();
        for _ in 0..n {
            f();
        }
        b = b.min(t.elapsed().as_secs_f64() * 1e9 / n as f64);
    }
    b
}
#[repr(align(64))]
struct T([u8; 1024]);
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("CPU part")).unwrap_or(""));
    let cyc = best(1000, || unsafe { std::arch::asm!(".rept 1000", "add {0}, {0}, #1", ".endr", inout(reg) 0u64 => _) }) / 1000.0;
    eprintln!("MB cycle {cyc:.4} ns");
    let mut x = 88172645463325252u64;
    let mut rnd = |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 11) % n
    };
    for (tau, b, group) in [(39usize, 5u32, 25usize), (49, 11, 11), (60, 5, 25)] {
        let mut e = Box::new(T([0; 1024]));
        e.0.iter_mut().for_each(|v| *v = rnd(2 * b as u64 + 1) as u8);
        let mut n = Box::new(T([0; 1024]));
        n.0.iter_mut().for_each(|v| *v = rnd(256) as u8);
        let mut n7 = Box::new(T([0; 1024]));
        n7.0.iter_mut().for_each(|v| *v = (rnd(8) + 16 * rnd(8)) as u8);
        let w: Vec<u32> = (0..tau).map(|_| (1 + rnd(512)) as u32).collect();
        let bias = b * tau as u32;
        let mut want = vec![-(bias as i32); 256];
        w.iter().for_each(|&w| (0..256).for_each(|i| want[i] += e.0[w as usize + i] as i32));
        let mut d = vec![0i32; 1024];
        let v: &[(&str, F)] = &[("cur", sw_cur), ("wide", sw_wide), ("pairs", sw_pairs), ("nib", sw_nib), ("n32", sw_n32), ("n32u", sw_n32u), ("n64", sw_n64), ("n64u", sw_n64u), ("p32", sw_p32), ("cur_ldr", sw_cur_ldr), ("cur_ld1", sw_cur_ld1), ("n32_ldr", sw_n32_ldr), ("n64_ldr", sw_n64_ldr), ("n64_ld1", sw_n64_ld1), ("p32_ldr", sw_p32_ldr), ("n32g", sw_n32g), ("loads_ldr", sw_loads_ldr), ("loads", sw_loads), ("adds", sw_adds)];
        for (name, f) in v {
            let nib = *name == "nib" || name.starts_with(['n', 'p']) && *name != "pairs";
            let t = if matches!(*name, "p32" | "p32_ldr" | "n32g") { n7.0.as_ptr() } else if nib { n.0.as_ptr() } else { e.0.as_ptr() };
            let ns = best(500, || unsafe { f(d.as_mut_ptr(), w.as_ptr(), t, tau, group, bias) });
            if matches!(*name, "cur" | "wide" | "pairs") {
                assert!(d[..256] == want[..], "{name}");
            }
            if nib {
                let n = if matches!(*name, "p32" | "p32_ldr" | "n32g") { &n7 } else { &n };
                let second = if *name == "nib" { 512 } else { 256 };
                for i in 0..256 {
                    let (l, h) = w.iter().fold((0, 0), |a, &w| {
                        let g = n.0[w as usize + i] as u32;
                        (a.0 + (g & 15), a.1 + (g >> 4))
                    });
                    let at = |k: usize| (d[k / 2] as u32 >> (16 * (k % 2))) & 0xffff;
                    assert_eq!((at(i), at(second + i)), (l, h), "nib {i}");
                }
            }
            eprintln!("MB tau {tau} {name:8} {ns:8.1} ns {:8.0} cycles", ns / cyc);
        }
    }
}

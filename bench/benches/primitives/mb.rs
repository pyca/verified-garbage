//! Prototype, not for merging: variants of ML-DSA's transforms, timed alone.
use std::time::Instant;
std::arch::global_asm!(include_str!("mb.s"), options(raw));
type F = unsafe extern "C" fn(*mut i32, *const i32, usize, *const i32);
unsafe extern "C" {
    static mb_fwd: i32;
    static mb_inv: i32;
    fn mb_outer_cur(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_outer_hoist(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_outer_hoist_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_outer_load(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_outer_load_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_outer_w2(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_outer_w2_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_cur(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_both(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_both_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_1reg(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_w2(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_w2_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_inner_w2_v15_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invA_cur(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invA_1reg(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invA_1reg_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invA_w2(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invA_w2_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invB_cur(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invB_1reg(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invB_1reg_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invB_w2(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_invB_w2_sched(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_parse_cur(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_parse_new(d: *mut i32, s: *const i32, z: usize, t: *const i32);
    fn mb_sumwin_cur(d: *mut i32, s: *const i32, z: usize, t: *const i32);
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
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("CPU part")).unwrap_or(""));
    let cyc = best(1000, || unsafe { std::arch::asm!(".rept 1000", "add {0}, {0}, #1", ".endr", inout(reg) 0u64 => _) }) / 1000.0;
    eprintln!("MB cycle {cyc:.4} ns");
    #[repr(align(64))]
    struct A([i32; 8192]);
    let mut d = Box::new(A([0x123456; 8192]));
    let s = Box::new(A([0x1234567; 8192]));
    let v: &[(&str, F, *const i32)] = unsafe { &[
        ("outer_cur", mb_outer_cur, (&raw const mb_fwd).byte_add(0)),
        ("outer_hoist", mb_outer_hoist, (&raw const mb_fwd).byte_add(0)),
        ("outer_hoist_sched", mb_outer_hoist_sched, (&raw const mb_fwd).byte_add(0)),
        ("outer_load", mb_outer_load, (&raw const mb_fwd).byte_add(0)),
        ("outer_load_sched", mb_outer_load_sched, (&raw const mb_fwd).byte_add(0)),
        ("outer_w2", mb_outer_w2, (&raw const mb_fwd).byte_add(0)),
        ("outer_w2_sched", mb_outer_w2_sched, (&raw const mb_fwd).byte_add(0)),
        ("inner_cur", mb_inner_cur, (&raw const mb_fwd).byte_add(0)),
        ("inner_both", mb_inner_both, (&raw const mb_fwd).byte_add(0)),
        ("inner_both_sched", mb_inner_both_sched, (&raw const mb_fwd).byte_add(0)),
        ("inner_1reg", mb_inner_1reg, (&raw const mb_fwd).byte_add(0)),
        ("inner_w2", mb_inner_w2, (&raw const mb_fwd).byte_add(0)),
        ("inner_w2_sched", mb_inner_w2_sched, (&raw const mb_fwd).byte_add(0)),
        ("inner_w2_v15_sched", mb_inner_w2_v15_sched, (&raw const mb_fwd).byte_add(0)),
        ("invA_cur", mb_invA_cur, (&raw const mb_inv).byte_add(0)),
        ("invA_1reg", mb_invA_1reg, (&raw const mb_inv).byte_add(0)),
        ("invA_1reg_sched", mb_invA_1reg_sched, (&raw const mb_inv).byte_add(0)),
        ("invA_w2", mb_invA_w2, (&raw const mb_inv).byte_add(0)),
        ("invA_w2_sched", mb_invA_w2_sched, (&raw const mb_inv).byte_add(0)),
        ("invB_cur", mb_invB_cur, (&raw const mb_inv).byte_add(3840)),
        ("invB_1reg", mb_invB_1reg, (&raw const mb_inv).byte_add(3920)),
        ("invB_1reg_sched", mb_invB_1reg_sched, (&raw const mb_inv).byte_add(3920)),
        ("invB_w2", mb_invB_w2, (&raw const mb_inv).byte_add(3920)),
        ("invB_w2_sched", mb_invB_w2_sched, (&raw const mb_inv).byte_add(3920)),
        ("parse_cur", mb_parse_cur, (&raw const mb_fwd).byte_add(0)),
        ("parse_new", mb_parse_new, (&raw const mb_fwd).byte_add(0)),
        ("sumwin_cur", mb_sumwin_cur, (&raw const mb_fwd).byte_add(0)),
    ] };
    for _ in 0..2 {
        for (n, f, t) in v {
            let src = if n.starts_with("sumwin") { [0i32; 1].as_ptr() } else { s.0.as_ptr() };
            let w = [64i32; 64];
            let src = if n.starts_with("sumwin") { w.as_ptr() } else { src };
            let t = if n.starts_with("sumwin") { s.0.as_ptr() } else { *t };
            let ns = best(500, || unsafe { f(d.0.as_mut_ptr(), src, 0, t) });
            eprintln!("MB {n:24} {ns:8.1} ns {:8.0} cycles", ns / cyc);
        }
    }
}

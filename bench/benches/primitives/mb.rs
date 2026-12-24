//! Prototype, not for merging: searches for the fastest order of the instructions
//! of the four- and eight-state Keccak rounds with AVX-512 on the CPU it runs on.
use std::arch::x86_64::{_mm_lfence, _rdtsc};
type Op = (u8, u8, u8, u8);
include!("start.rs");
unsafe extern "C" {
    fn mmap(a: *mut u8, l: usize, p: i32, f: i32, d: i32, o: i64) -> *mut u8;
}
const LN: [u8; 25] = [0, 1, 16, 17, 18, 19, 20, 2, 3, 21, 5, 22, 23, 24, 4, 25, 6, 7, 26, 27, 28, 29, 30, 8, 9];
fn ev(o: &mut Vec<u8>, w: bool, map: u8, pp: u8, op: u8, reg: u8, v: u8, rm: u8) {
    let n = |x: u8, b: u8| ((x >> b) & 1) ^ 1;
    o.push(0x62);
    o.push(n(reg, 3) << 7 | n(rm, 4) << 6 | n(rm, 3) << 5 | n(reg, 4) << 4 | map);
    o.push(0x80 | ((!v & 15) << 3) | 4 | pp);
    o.push((if w { 0x40 } else { 0x20 }) | n(v, 4) << 3);
    o.push(op);
    o.push(0xc0 | (reg & 7) << 3 | (rm & 7));
}
fn mem(o: &mut Vec<u8>, w: bool, op: u8, reg: u8, rm: &[u8], disp: i32) {
    let n = |x: u8, b: u8| ((x >> b) & 1) ^ 1;
    o.push(0x62);
    o.push(n(reg, 3) << 7 | 0x60 | n(reg, 4) << 4 | 1);
    o.push(0x80 | 0x78 | 4 | 2);
    o.push((if w { 0x40 } else { 0x20 }) | 8);
    o.push(op);
    o.push(0x80 | (reg & 7) << 3 | rm[0]);
    o.extend(&rm[1..]);
    o.extend(disp.to_le_bytes());
}
fn code(l: &[Op], w: bool) -> Vec<u8> {
    let mut o = vec![];
    let s = if w { 64 } else { 32 };
    for (i, r) in LN.iter().enumerate() {
        mem(&mut o, w, 0x6f, *r, &[7], s * i as i32);
    }
    o.extend([0x48, 0xc7, 0xc0]);
    o.extend((-1536i32).to_le_bytes());
    while o.len() % 32 != 0 {
        o.push(0x90);
    }
    let top = o.len();
    for &(k, d, a, b) in l {
        match k {
            0 => ev(&mut o, w, 1, 1, 0x6f, d, 0, a),
            1 | 6 => ev(&mut o, w, 1, 1, 0xef, d, a, b),
            2 | 3 => {
                ev(&mut o, w, 3, 1, 0x25, d, a, b);
                o.push(if k == 2 { 0x96 } else { 0xd2 });
            }
            4 => {
                ev(&mut o, w, 1, 1, 0x72, 0, d, a);
                o.push(b);
            }
            _ => mem(&mut o, w, 0x6f, 15, &[4, 0x02], 1536 + 64 * b as i32),
        }
    }
    o.extend([0x48, 0x05, 128, 0, 0, 0, 0x0f, 0x85]);
    let e = o.len() as i32 + 4;
    o.extend((top as i32 - e).to_le_bytes());
    for (i, r) in LN.iter().enumerate() {
        mem(&mut o, w, 0x7f, *r, &[7], s * i as i32);
    }
    o.push(0xc3);
    o
}
// The registers an operation reads (a mask) and the one it writes.
fn rw(o: Op) -> (u32, u32) {
    let (k, d, a, b) = o;
    let m = |x: u8| 1u32 << x;
    (match k { 0 | 4 => m(a), 1 | 6 => m(a) | m(b), 2 | 3 => m(d) | m(a) | m(b), _ => 0 }, m(d))
}
fn clash(x: Op, y: Op) -> bool {
    let ((r, w), (s, v)) = (rw(x), rw(y));
    w & (s | v) != 0 || v & r != 0
}
struct A([u8; 4096]);
pub struct J { p: *mut u8, a: *mut u8, rc: *mut u8 }
impl J {
    fn new() -> J {
        let g = |n, x| unsafe { mmap(std::ptr::null_mut(), n, x, 0x22, -1, 0) };
        let j = J { p: g(1 << 16, 7), a: g(1 << 16, 3), rc: g(1 << 16, 3) };
        unsafe {
            let mut x = 88172645463325252u64;
            for i in 0..8192 {
                x ^= x << 13; x ^= x >> 7; x ^= x << 17;
                *j.a.cast::<u64>().add(i) = x;
                *j.rc.cast::<u64>().add(i) = x.rotate_left(9);
            }
        }
        j
    }
    fn load(&self, l: &[Op], w: bool, slot: usize) -> extern "sysv64" fn(*mut u8, *mut u8, *mut u8) {
        let c = code(l, w);
        assert!(c.len() < 8192);
        unsafe {
            let p = self.p.add(slot * 8192);
            std::ptr::copy_nonoverlapping(c.as_ptr(), p, c.len());
            std::mem::transmute(p)
        }
    }
    fn run(&self, l: &[Op], w: bool) -> Vec<u8> {
        let f = self.load(l, w, 7);
        unsafe {
            let b = self.a.add(8192);
            std::ptr::copy_nonoverlapping(self.a.add(4096), b, 1600);
            f(b, b, self.rc);
            std::slice::from_raw_parts(b, 1600).to_vec()
        }
    }
    fn time(&self, f: extern "sysv64" fn(*mut u8, *mut u8, *mut u8), n: usize) -> u64 {
        let mut m = u64::MAX;
        for _ in 0..n {
            unsafe {
                _mm_lfence();
                let c = _rdtsc();
                for _ in 0..8 { f(self.a, self.a, self.rc); }
                _mm_lfence();
                m = m.min(_rdtsc() - c);
            }
        }
        m
    }
}
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("model name")).unwrap_or(""));
    if !(std::is_x86_feature_detected!("avx512f") && std::is_x86_feature_detected!("avx512vl")) {
        eprintln!("MB no AVX-512");
        return;
    }
    let j = J::new();
    let _ = A;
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
    let secs: u64 = std::env::var("MB_SECS").ok().and_then(|s| s.parse().ok()).unwrap_or(40);
    let mut x = 0x9e3779b97f4a7c15u64 ^ unsafe { _rdtsc() };
    let mut rnd = |n: usize| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x % n as u64) as usize };
    for w in [false, true] {
        let r = j.run(START[0].1, w);
        for (n, l) in START {
            assert!(j.run(l, w) == r, "{n}");
            let first = j.time(j.load(l, w, 0), 2000);
            let mut cur = l.to_vec();
            let t0 = std::time::Instant::now();
            let (mut tries, mut kept) = (0, 0);
            while t0.elapsed().as_secs() < secs {
                let mut c = cur.clone();
                for _ in 0..1 + rnd(3) {
                    let i = rnd(c.len());
                    let o = c.remove(i);
                    let (mut lo, mut hi) = (i, i);
                    while lo > 0 && i - lo < 24 && !clash(c[lo - 1], o) { lo -= 1; }
                    while hi < c.len() && hi - i < 24 && !clash(c[hi], o) { hi += 1; }
                    c.insert(lo + rnd(hi - lo + 1), o);
                }
                if c == cur { continue; }
                tries += 1;
                let (f, g) = (j.load(&cur, w, 0), j.load(&c, w, 1));
                let (a, b) = (j.time(f, 12), j.time(g, 12));
                if b <= a {
                    // Confirm, the other way round.
                    let (b, a) = (j.time(g, 60), j.time(f, 60));
                    if b < a || (b == a && rnd(2) == 0) { cur = c; kept += 1; }
                }
            }
            assert!(j.run(&cur, w) == r, "{n}");
            let last = j.time(j.load(&cur, w, 0), 2000);
            let s = |t: u64| t * 125 / best;
            eprintln!("MB {} {n} first {} last {} tries {tries} kept {kept} {}", if w { "z" } else { "y" }, s(first), s(last),
                cur.iter().map(|o| format!("{}.{}.{}.{}", o.0, o.1, o.2, o.3)).collect::<Vec<_>>().join(","));
        }
    }
}

// PROTOTYPE, speed only: never merged
use core::{arch::aarch64::*, ptr::{addr_of, addr_of_mut}};
const Q: u32 = 8380417;
static mut PL: [[u64; 16]; 15] = [[0; 16]; 15];
fn g4(x: u64) -> u64 { let t = x & 0x1111111111111111; let t = (t | t >> 3) & 0x0303030303030303; let t = (t | t >> 6) & 0x000f000f000f000f; let t = (t | t >> 12) & 0x000000ff000000ff; (t | t >> 24) & 0xffff }
fn g3(x: u64) -> u64 { let t = x & 0x249249249249; let t = (t | t >> 2) & 0xc30c30c30c3; let t = (t | t >> 4) & 0xf00f00f00f; let t = (t | t >> 8) & 0xff0000ff; (t | t >> 16) & 0xffff }
#[inline(never)]
unsafe fn planes(sk: *const u8, eta: usize, n: usize) { unsafe {
    let w = if eta == 2 { 3usize } else { 4 };
    for r in 0..n { let p = &mut (*addr_of_mut!(PL))[r]; let b = sk.add(128 + 32 * w * r);
        let mut v = [[0u64; 4]; 4];
        for q in 0..4 { for h in 0..4 { let x = (b.add(2 * w * (4 * q + h)) as *const u64).read_unaligned(); for k in 0..w { v[k][q] |= (if w == 4 { g4(x >> k) } else { g3(x >> k) }) << (16 * h); } } }
        for q in 0..4 { let (a0, a1, a2, a3) = (!v[0][q], !v[1][q], !v[2][q], !v[3][q]);
            if w == 4 { let c = a0; let s1 = a1 ^ c; let c = a1 & c; let s2 = !(a2 ^ c); let c = a2 | c; p[q] = !a0; p[4 + q] = s1; p[8 + q] = s2; p[12 + q] = a3 ^ c; }
            else { let c = a0; let s1 = !(a1 ^ c); let c = a1 | c; p[q] = !a0; p[4 + q] = s1; p[8 + q] = a2 ^ c; } } }
} }
// D_t = [c_(255-t) = 1], D_(t+256) = [c_(255-t) = -1]
#[inline(never)]
unsafe fn cstr(c: *const u32, d: &mut [u64; 8]) { unsafe {
    let w = vld1q_u8([128u8, 64, 32, 16, 8, 4, 2, 1, 128, 64, 32, 16, 8, 4, 2, 1].as_ptr());
    let o = d as *mut _ as *mut u8;
    for t in 0..8 { let p = c.add(32 * t); let mut m = [vdupq_n_u8(0); 2];
        for h in 0..2 { let l = vld1q_u32_x4(p.add(16 * h)); m[h] = vcombine_u8(vmovn_u16(vcombine_u16(vmovn_u32(l.0), vmovn_u32(l.1))), vmovn_u16(vcombine_u16(vmovn_u32(l.2), vmovn_u32(l.3)))); }
        // low bytes: 0, 1, or 0 with bit 13.. of q - 1 (0x7fe000): use the third byte for -1
        let mut n = [vdupq_n_u8(0); 2];
        for h in 0..2 { let l = vld1q_u32_x4(p.add(16 * h)); n[h] = vcombine_u8(vshrn_n_u16::<8>(vcombine_u16(vmovn_u32(l.0), vmovn_u32(l.1))), vshrn_n_u16::<8>(vcombine_u16(vmovn_u32(l.2), vmovn_u32(l.3)))); }
        let f = |a: uint8x16_t, b: uint8x16_t| { let x = vandq_u8(vtstq_u8(a, a), w); let y = vandq_u8(vtstq_u8(b, b), w); let z = vpaddq_u8(x, y); let z = vpaddq_u8(z, z); let z = vpaddq_u8(z, z); vgetq_lane_u32::<0>(vreinterpretq_u32_u8(z)) };
        let (a, b) = (f(m[0], m[1]), f(n[0], n[1]));
        (o.add(28 - 4 * t) as *mut u32).write_unaligned(a.swap_bytes()); (o.add(60 - 4 * t) as *mut u32).write_unaligned(b.swap_bytes()); }
} }
#[inline(never)]
fn dot(p: &[u64; 16], w: usize, i: u32, d: &[u64; 8]) -> i32 { unsafe {
    let r = 255 - i; let mut b = *d;
    for (s, sh) in [(8, 4usize), (7, 2), (6, 1)] { let m = ((r >> s & 1) as u64).wrapping_neg(); let t = b; for k in 0..8 { b[k] ^= (t[k] ^ t[(k + sh) & 7]) & m; } }
    let q = r & 63; let t = b; for k in 0..8 { b[k] = (t[k] >> q) | ((t[(k + 1) & 7] << 1) << (63 - q)); }
    let v = vld1q_u8_x4(b.as_ptr() as *const u8); let mut sum = 0i32;
    let (mut a, mut n) = (vdupq_n_u8(0), vdupq_n_u8(0)); let (mut ta, mut tn) = (a, n);
    for k in (0..w).rev() { let s = vld1q_u8_x2(p.as_ptr().add(4 * k) as *const u8);
        let x = vaddq_u8(vcntq_u8(vandq_u8(s.0, v.0)), vcntq_u8(vandq_u8(s.1, v.1))); let y = vaddq_u8(vcntq_u8(vandq_u8(s.0, v.2)), vcntq_u8(vandq_u8(s.1, v.3)));
        if k == w - 1 { ta = x; tn = y; } else { a = vaddq_u8(vaddq_u8(a, a), x); n = vaddq_u8(vaddq_u8(n, n), y); } }
    sum += vaddlvq_u8(a) as i32 - vaddlvq_u8(n) as i32 - ((vaddlvq_u8(ta) as i32 - vaddlvq_u8(tn) as i32) << (w - 1));
    sum
} }
#[inline]
fn find(f: *const u32, mul: u32, off: u32, lim: u32) -> u32 { let f = unsafe { &*(f as *const [u32; 256]) };
    let mut acc = 0x7fffffffu32; for i in 0..256u32 { let x = f[i as usize]; let d = x.wrapping_mul(mul).wrapping_sub(off); let m = if d < lim { 0 } else { 0x7fffffff }; acc = acc.min(i << 23 | x | m); } acc }

fn go(c: *const u32, y: *const u32, w: *const u32, sk: *const u8, kappa: u64, k: usize) -> usize { unsafe {
    let (l, eta, beta, g1, g2) = match k { 4 => (4, 2, 78i32, 1i32 << 17, 95232i32), 6 => (5, 4, 196, 1 << 19, 261888), _ => (7, 2, 120, 1 << 19, 261888) };
    let pw = if eta == 2 { 3 } else { 4 };
    if kappa == 0 { planes(sk, eta, l + k); }
    let pl = &*addr_of!(PL);
    let mut d = [0; 8]; cstr(c, &mut d);
    let m = ((1u64 << 32) / (2 * g2) as u64) as u32; let a2 = 2 * g2;
    for r in 0..l { let a = find(y.add(256 * r), 1, (g1 - 2 * beta) as u32, Q - 2 * (g1 - 2 * beta) as u32 + 1);
        let no = a == 0x7fffffff; let a = if no { 0 } else { a };
        let v = dot(&pl[r], pw, a >> 23, &d);
        let x = (a & 0x7fffff) as i32 + v; let x = x + ((x >> 31) & Q as i32); let x = x - if x >= Q as i32 { Q as i32 } else { 0 };
        if (x as u32).wrapping_sub((g1 - beta) as u32) < Q - 2 * (g1 - beta) as u32 + 1 { return 0; } }
    for i in 0..k { let a = find(w.add(256 * i), m, ((g2 - 2 * beta) as u32).wrapping_mul(m), (4 * beta + 1) as u32 * m);
        let no = a == 0x7fffffff; let a = if no { 0 } else { a };
        let v = dot(&pl[l + i], pw, a >> 23, &d);
        let x = (a & 0x7fffff) as i32 - v; let x = x + ((x >> 31) & Q as i32); let x = x - if x >= Q as i32 { Q as i32 } else { 0 };
        let r = x as u64;
        let r = r.wrapping_mul(u64::MAX / a2 as u64 + 1).wrapping_sub(((g2 - beta) as u64).wrapping_mul(u64::MAX / a2 as u64 + 1));
        if r < (2 * beta + 1) as u64 * (u64::MAX / a2 as u64 + 1) { return 0; } }
    1
} }
pub(crate) unsafe extern "C" fn proto_filter(c: *const u32, y: *const u32, w: *const u32, sk: *const u8, kappa: *const u64, k: usize) -> usize { unsafe { go(c, y, w, sk, *kappa, k) } }

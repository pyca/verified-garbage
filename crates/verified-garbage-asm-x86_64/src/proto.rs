// PROTOTYPE, speed only
use core::ptr::{addr_of_mut, addr_of};
const Q: u32 = 8380417;
static mut PL: [[u64; 16]; 15] = [[0; 16]; 15]; // planes of s1 then s2 (4 words each)
#[inline(always)]
fn pc(x: u64) -> u64 { let x = x - ((x >> 1) & 0x5555555555555555); let x = (x & 0x3333333333333333) + ((x >> 2) & 0x3333333333333333); (x + (x >> 4)) & 0x0f0f0f0f0f0f0f0f }

use core::arch::x86_64::*;
#[inline(never)] #[target_feature(enable="avx2,popcnt,bmi2")]
fn planes(sk: *const u8, eta: usize, n: usize) { unsafe {
    let w = if eta == 2 { 3usize } else { 4 };
    for r in 0..n { let p = &mut (*addr_of_mut!(PL))[r]; let b = sk.add(128 + 32 * w * r) as *const u64;
        let mut v = [[0u64; 4]; 4];
        if w == 4 { for q in 0..4 { for h in 0..4 { let x = b.add(4 * q + h).read_unaligned(); for k in 0..4 { v[k][q] |= _pext_u64(x, 0x1111111111111111 << k) << (16 * h); } } } }
        else { // 64 coefficients = 24 bytes: 4 pieces of 48 bits
          for q in 0..4 { for h in 0..4 { let x = ((b as *const u8).add(24 * q + 6 * h - 0) as *const u64).read_unaligned(); for k in 0..3 { v[k][q] |= _pext_u64(x, 0o1111111111111111 << k) << (16 * h); } } } }
        for q in 0..4 { let (a0, a1, a2, a3) = (!v[0][q], !v[1][q], !v[2][q], !v[3][q]);
            if w == 4 { // ~v + 5 (101)
                let s0 = !a0; let c = a0; let s1 = a1 ^ c; let c = a1 & c; let s2 = !(a2 ^ c); let c = a2 | c; p[q] = s0; p[4 + q] = s1; p[8 + q] = s2; p[12 + q] = a3 ^ c; }
            else { // ~v + 3 (011)
                let s0 = !a0; let c = a0; let s1 = !(a1 ^ c); let c = a1 | c; p[q] = s0; p[4 + q] = s1; p[8 + q] = a2 ^ c; } } }
} }
#[inline(never)] #[target_feature(enable="avx2,popcnt,bmi2")]
fn cstr(c: *const u32, d: &mut [u64; 8]) { unsafe {
    *d = [0; 8]; let rev = _mm256_setr_epi32(7, 6, 5, 4, 3, 2, 1, 0); let one = _mm256_set1_epi32(1); let m1 = _mm256_set1_epi32(Q as i32 - 1);
    for t in 0..32 { let x = _mm256_permutevar8x32_epi32(_mm256_loadu_si256(c.add(248 - 8 * t) as *const __m256i), rev);
        let p = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(x, one))); let n = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(x, m1)));
        *((d as *mut _ as *mut u8).add(t)) = p as u8; *((d as *mut _ as *mut u8).add(32 + t)) = n as u8; }
} }
#[inline] #[target_feature(enable="avx2,popcnt,bmi2")]
fn dot(p: &[u64; 16], w: usize, i: u32, d: &[u64; 8]) -> i32 {
    // b_m = c_{i-m} = D_{m + 255 - i}
    let r = 255 - i; let mut b = *d;
    for (s, sh) in [(8, 4usize), (7, 2), (6, 1)] { let m = ((r >> s & 1) as u64).wrapping_neg(); let t = b; for k in 0..8 { b[k] ^= (t[k] ^ t[(k + sh) & 7]) & m; } }
    let q = r & 63; let t = b; for k in 0..8 { b[k] = (t[k] >> q) | ((t[(k + 1) & 7] << 1) << (63 - q)); }
    let mut sum = 0i64;
    for k in 0..w { let (mut a, mut n) = (0u64, 0u64); for j in 0..4 { a += (p[4 * k + j] & b[j]).count_ones() as u64; n += (p[4 * k + j] & b[4 + j]).count_ones() as u64; }
        let v = (a as i64 - n as i64) << k;
        if k == w - 1 { sum -= v } else { sum += v } }
    sum as i32
}

#[inline] #[target_feature(enable="avx2,popcnt,bmi2")]
fn find(f: *const u32, mul: u32, off: u32, lim: u32) -> u32 { let f = unsafe { &*(f as *const [u32; 256]) };
    let mut acc = 0x7fffffffu32; for i in 0..256u32 { let x = f[i as usize]; let d = x.wrapping_mul(mul).wrapping_sub(off); let m = if d < lim { 0 } else { 0x7fffffff }; acc = acc.min(i << 23 | x | m); } acc }
#[target_feature(enable="avx2,popcnt,bmi2")]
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

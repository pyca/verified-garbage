/* bench/ only: a prototype P-384 inversion for POWER (ppc64le), after proto/inv52.c: half-delta divsteps on packed
 * words, 18 passes of 26 + 25 steps, then a scalar update of (f, g, d, e) in 8 limbs of 51 bits by each pass's matrix
 * (f, g divided exactly by 2^51, d, e by a Montgomery-style division mod m). The result is start x^-1 mod m with
 * start = R^2 mod m, R = 2^384, which is what vg_p384_inv_mod_p / _n return (the Montgomery inverse).
 * ABI as the generated functions: r3 = ws; x at ws+832 (mod p) or ws+1840 (mod n), the result at ws+1456; r3 is
 * returned unchanged. */
#include <stdint.h>
#include "consts.h"
typedef uint64_t u64; typedef int64_t i64; typedef __int128 i128;
#define INLINE static inline __attribute__((always_inline))
#define MASK ((u64)0x7ffffffffffff)
#define PASSES 18

/* one half-delta divstep on the packed words: only sradi beyond the ISA model's instructions */
#define STEP(A, B, c) do { u64 go_, z_, H_, T_, s_, x_, i_; \
    __asm__("sldi %[go],%[B],56\n\t" "sradi %[go],%[go],63\n\t" "sradi %[z],%[c],63\n\t" "sradi %[H],%[B],1\n\t" \
            "and %[T],%[A],%[go]\n\t" "andc %[s],%[go],%[z]\n\t" "xor %[x],%[A],%[H]\n\t" "and %[x],%[x],%[s]\n\t" \
            "xor %[A],%[A],%[x]\n\t" "addi %[i],%[c],1\n\t" "add %[x],%[c],%[i]\n\t" "and %[x],%[x],%[s]\n\t" \
            "subf %[c],%[x],%[i]\n\t" "xor %[T],%[T],%[z]\n\t" "subf %[B],%[T],%[H]" \
            : [A] "+&r"(A), [B] "+&r"(B), [c] "+&r"(c), [go] "=&r"(go_), [z] "=&r"(z_), [H] "=&r"(H_), [T] "=&r"(T_), \
              [s] "=&r"(s_), [x] "=&r"(x_), [i] "=&r"(i_)); } while (0)

/* a 64-bit constant built in a register, so that no constant is read through the TOC */
#define K(c) ({ u64 r_; __asm__("li %0,0\n\toris %0,%0,%1\n\tori %0,%0,%2\n\tsldi %0,%0,32\n\toris %0,%0,%3\n\tori %0,%0,%4" \
    : "=r"(r_) : "i"(((c) >> 48) & 0xffff), "i"(((c) >> 32) & 0xffff), "i"(((c) >> 16) & 0xffff), "i"((c) & 0xffff)); r_; })
INLINE u64 inv32(u64 f) { u64 x = (3 * f) ^ 2; x *= 2 - f * x; x *= 2 - f * x; x *= 2 - f * x; return x; }

/* a product split at bit 51: lo = the low 51 bits, hi = the rest (signed) */
#define MULS(u, a, lo, hi) do { i128 p_ = (i128)(i64)(u) * (i64)(a); (lo) = (u64)p_ & MASK; (hi) = (i64)(p_ >> 51); } while (0)

/* x' = (u a + v b) / 2^51, y' = (q a + r b) / 2^51, exactly */
INLINE void upd_fg(i64 *a, i64 *b, i64 u, i64 v, i64 q, i64 r) {
  i64 na[8], nb[8], ca = 0, cb = 0, ha = 0, hb = 0;
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) {
    u64 l1, l2, l3, l4; i64 h1, h2, h3, h4;
    MULS(u, a[j], l1, h1); MULS(v, b[j], l2, h2); MULS(q, a[j], l3, h3); MULS(r, b[j], l4, h4);
    i64 sa = (i64)(l1 + l2) + ha + ca, sb = (i64)(l3 + l4) + hb + cb;
    if (j) { na[j - 1] = sa & MASK; nb[j - 1] = sb & MASK; }
    ca = sa >> 51; cb = sb >> 51; ha = h1 + h2; hb = h3 + h4;
  }
  na[7] = ha + ca; nb[7] = hb + cb;
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) { a[j] = na[j]; b[j] = nb[j]; }
}
/* the same mod m: x' = (u a + v b + t m) / 2^51 with t making it exact */
INLINE void upd_de(i64 *a, i64 *b, i64 u, i64 v, i64 q, i64 r, const u64 *m, u64 minv) {
  i64 na[8], nb[8], ca = 0, cb = 0, ha = 0, hb = 0;
  u64 ta = ((u64)u * a[0] + (u64)v * b[0]) * minv & MASK, tb = ((u64)q * a[0] + (u64)r * b[0]) * minv & MASK;
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) {
    u64 l1, l2, l3, l4, l5, l6; i64 h1, h2, h3, h4, h5, h6;
    MULS(u, a[j], l1, h1); MULS(v, b[j], l2, h2); MULS(ta, m[j], l5, h5);
    MULS(q, a[j], l3, h3); MULS(r, b[j], l4, h4); MULS(tb, m[j], l6, h6);
    i64 sa = (i64)(l1 + l2 + l5) + ha + ca, sb = (i64)(l3 + l4 + l6) + hb + cb;
    if (j) { na[j - 1] = sa & MASK; nb[j - 1] = sb & MASK; }
    ca = sa >> 51; cb = sb >> 51; ha = h1 + h2 + h5; hb = h3 + h4 + h6;
  }
  na[7] = ha + ca; nb[7] = hb + cb;
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) { a[j] = na[j]; b[j] = nb[j]; }
}
/* x = x + (k & y) in limbs (k a mask), normalized */
INLINE void addmask(i64 *x, const u64 *y, i64 k, int neg) {
  i64 c = 0;
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) {
    i64 s = x[j] + (neg ? -(i64)(y[j] & k) : (i64)(y[j] & k)) + c;
    if (j < 7) { x[j] = s & MASK; c = s >> 51; } else x[j] = s;
  }
}

INLINE void inv_body(u64 *ws, const u64 *x6, const u64 *mm, const u64 *st, u64 minv) {
  i64 f[8], g[8], d[8], e[8];
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) {
    int at = 51 * j, i = at >> 6, s = at & 63;
    u64 lo = x6[i] >> s;
    if (s > 13 && i + 1 < 6) lo |= x6[i + 1] << (64 - s);
    f[j] = mm[j]; g[j] = lo & MASK; d[j] = 0; e[j] = st[j];
  }
  i64 c = 0;
  u64 fl = f[0] | (u64)f[1] << 51, gl = g[0] | (u64)g[1] << 51;
  i64 pu = (i64)1 << 51, pv = 0, pq = 0, pr = (i64)1 << 51;   /* the previous pass's matrix, for d and e: first 2^51 I */
  for (int turn = 0; turn < PASSES; turn++) {
    u64 f0 = fl & ((1 << 26) - 1), g0 = gl & ((1 << 26) - 1);
    u64 fi = inv32(f0);
    u64 fh = fl >> 26, gh = gl >> 26;
    u64 gamma = (gh - g0 * fi * fh) & ((1 << 25) - 1);
    u64 A = 64 * f0, B = 128 * g0 + ((u64)1 << 60);
    _Pragma("GCC unroll 64") for (int s = 0; s < 26; s++) STEP(A, B, c);
    upd_de(d, e, pu, pv, pq, pr, mm, minv);
    i64 F = (i64)A >> 6, G = (i64)B >> 7;
    i64 v1 = (F + ((i64)1 << 26)) >> 27, r1 = (G + ((i64)1 << 26)) >> 27;
    i64 f1 = F - (v1 << 27), g1 = G - (r1 << 27);
    i64 u1 = (int32_t)(uint32_t)((((u64)f1 << 26) - (u64)v1 * g0) * fi);
    i64 q1 = (int32_t)(uint32_t)((((u64)g1 << 26) - (u64)r1 * g0) * fi);
    u64 f0b = ((u64)f1 + (u64)v1 * gamma) & ((1 << 25) - 1), g0b = ((u64)g1 + (u64)r1 * gamma) & ((1 << 25) - 1);
    u64 fib = inv32(f0b);
    A = 64 * f0b; B = 128 * g0b + ((u64)1 << 60);
    _Pragma("GCC unroll 64") for (int s = 0; s < 25; s++) STEP(A, B, c);
    F = (i64)A >> 6; G = (i64)B >> 7;
    i64 v2 = (F + ((i64)1 << 27)) >> 28, r2 = (G + ((i64)1 << 27)) >> 28;
    i64 f2 = F - (v2 << 28), g2 = G - (r2 << 28);
    i64 u2 = (int32_t)(uint32_t)((((u64)f2 << 25) - (u64)v2 * g0b) * fib);
    i64 q2 = (int32_t)(uint32_t)((((u64)g2 << 25) - (u64)r2 * g0b) * fib);
    pu = u2 * u1 + v2 * q1; pv = u2 * v1 + v2 * r1;
    pq = q2 * u1 + r2 * q1; pr = q2 * v1 + r2 * r1;
    upd_fg(f, g, pu, pv, pq, pr);
    fl = f[0] | (u64)f[1] << 51; gl = g[0] | (u64)g[1] << 51;
  }
  upd_de(d, e, pu, pv, pq, pr, mm, minv);
  /* f = ±1: the result is f d mod m, |d| < 19 m */
  i64 sgn = f[7] >> 63;
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) d[j] = (d[j] ^ sgn) - sgn;   /* limbwise negation, then normalize */
  addmask(d, mm, 0, 0);
  { u64 mk[8]; u64 cc = 0;           /* + 64 m, so that it is positive */
    _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) { u64 s = (mm[j] << 6) + cc; mk[j] = s & MASK; cc = s >> 51; }
    addmask(d, mk, -1, 0); }
  _Pragma("GCC unroll 64") for (int k = 6; k >= 0; k--) {     /* - 2^k m while it stays >= 0 */
    u64 mk[8]; u64 cc = 0;
    _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) { u64 s = (mm[j] << k) + cc; mk[j] = s & MASK; cc = s >> 51; }
    i64 t[8]; _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) t[j] = d[j];
    addmask(t, mk, -1, 1);
    i64 keep = t[7] >> 63;   /* all ones if it went below zero */
    _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) d[j] = (d[j] & keep) | (t[j] & ~keep);
  }
  u64 w[6] = {0};
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) {
    int at = 51 * j, i = at >> 6, s = at & 63;
    if (i < 6) w[i] |= (u64)d[j] << s;
    if (s > 13 && i + 1 < 6) w[i + 1] |= (u64)d[j] >> (64 - s);
  }
  _Pragma("GCC unroll 64") for (int i = 0; i < 6; i++) ws[182 + i] = w[i];
}

u64 *inv51_p(u64 *ws) {
  static const u64 cm[8] = P_M, cs[8] = P_S;
  u64 mm[8], st[8];
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) { mm[j] = K(cm[j]); st[j] = K(cs[j]); }
  inv_body(ws, ws + 104, mm, st, K(P_MINV));
  return ws;
}
u64 *inv51_n(u64 *ws) {
  static const u64 cm[8] = N_M, cs[8] = N_S;
  u64 mm[8], st[8];
  _Pragma("GCC unroll 64") for (int j = 0; j < 8; j++) { mm[j] = K(cm[j]); st[j] = K(cs[j]); }
  inv_body(ws, ws + 230, mm, st, K(N_MINV));
  return ws;
}

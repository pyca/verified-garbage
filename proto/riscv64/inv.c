/* bench/ only: a prototype of P-384's inversions mod p and mod n for riscv64, after proto/inv52.c (the x86-64 IFMA
 * version): half-delta divsteps on packed words, 18 passes of 26 + 25 steps (918 >= 885), each pass's 2x2 matrix
 * applied to f, g (divided exactly by 2^51) and to d, e (divided by 2^51 Montgomery-style, adding t m).
 *
 * Long numbers are 8 limbs of 51 bits, each kept shifted left by 13 (limb << 13), the top limb signed: then
 * mulhsu(a, limb << 13) is floor(a limb / 2^51) and mul(a, limb << 13) >> 13 is a limb mod 2^51, so a product splits
 * at the limb boundary with no shifts of the high part.
 *
 * The function replaces the body of vg_p384_inv_mod_p / _n (the ABI of `chainCall`): the working space at s0, the
 * input x (Montgomery form, x R) at s0 + 832 (mod p) or s0 + 1024 (mod n), the result R^2 / x mod m at s0 + 1456
 * (0 for 0). Start: f = m, g = x, d = 0, e = R^2 mod m, so that at the end f = +-1 and d = +-R^2 / x. */
#include <stdint.h>
#include "consts.h"
typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
typedef __int128 i128;

#ifdef MODN
#define M64 M64_N
#define M13 M13_N
#define S13 S13_N
#define NMINV NMINV_N
#define FN vgproto_inv_n
#define IN_OFF 1024
#else
#define M64 M64_P
#define M13 M13_P
#define S13 S13_P
#define NMINV NMINV_P
#define FN vgproto_inv_p
#define IN_OFF 832
#endif
#define OUT_OFF 1456
#define PASSES 18
#define MASK51 (((u64)1 << 51) - 1)

/* hides a mask's value from the compiler, which would otherwise select with a branch */
#define OPAQUE(x) __asm__("" : "+r"(x))
#define INLINE static inline __attribute__((always_inline))
INLINE u64 mulhsu(i64 a, u64 b) { return (u64)(((i128)a * (i128)(u128)b) >> 64); }
INLINE u64 mulh(i64 a, u64 b) { return (u64)(((i128)a * (i128)(i64)b) >> 64); }
INLINE u64 mulhu(u64 a, u64 b) { return (u64)(((u128)a * b) >> 64); }

/* One divstep on the packed words: A = 64 f, B = 128 g + marker, c the half-delta. 14 instructions, no branch:
 * slli, srai (g's parity as a mask), srai (c's sign), and, srai, sltu, neg (swap mask), xor, sub (B),
 * xor, addi (c), xor, and, xor (A). */
#define STEP(A, B, c) do { \
    u64 gm_ = (u64)((i64)((B) << 56) >> 63), z_ = (u64)((c) >> 63), T_ = (A) & gm_, H_ = (u64)((i64)(B) >> 1); \
    u64 s_ = -(u64)(z_ < T_); OPAQUE(s_); \
    (B) = H_ - (T_ ^ z_); (c) = (i64)(((u64)(c) ^ s_) + 1); (A) ^= ((A) ^ H_) & s_; } while (0)

INLINE u64 inv32(u64 f) { /* 1/f mod 2^32 for odd f */
  u64 x = (3 * f) ^ 2;
  x *= 2 - f * x; x *= 2 - f * x; x *= 2 - f * x;
  return x;
}

/* (F, G) = (u F + v G, q F + r G) / 2^51, exactly */
INLINE void upd_fg(u64 *F, u64 *G, i64 u, i64 v, i64 q, i64 r) {
  u64 lf, lg; i64 hf = 0, hg = 0, cf, cg;
  _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) {
    u64 a = F[j], b = G[j];
    lf = (((u64)u * a) >> 13) + (((u64)v * b) >> 13);
    lg = (((u64)q * a) >> 13) + (((u64)r * b) >> 13);
    if (j == 0) { cf = (i64)(lf >> 51); cg = (i64)(lg >> 51); }
    else {
      i64 xf = hf + (i64)lf + cf, xg = hg + (i64)lg + cg;
      F[j - 1] = (u64)xf << 13; G[j - 1] = (u64)xg << 13;
      cf = xf >> 51; cg = xg >> 51;
    }
    if (j < 7) { hf = (i64)(mulhsu(u, a) + mulhsu(v, b)); hg = (i64)(mulhsu(q, a) + mulhsu(r, b)); }
    else { hf = (i64)(mulh(u, a) + mulh(v, b)); hg = (i64)(mulh(q, a) + mulh(r, b)); }
  }
  F[7] = (u64)(hf + cf) << 13; G[7] = (u64)(hg + cg) << 13;
}

/* (D, E) = (u D + v E + t m, q D + r E + t' m) / 2^51, t and t' making the sums multiples of 2^51 */
INLINE void upd_de(u64 *D, u64 *E, const u64 *Mt, i64 u, i64 v, i64 q, i64 r) {
  u64 a = D[0], b = E[0];
  u64 td = ((((u64)u * a) + ((u64)v * b)) * NMINV) >> 13;
  u64 te = ((((u64)q * a) + ((u64)r * b)) * NMINV) >> 13;
  u64 ld, le; i64 hd = 0, he = 0, cd, ce;
  _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) {
    u64 mj = Mt[j];
    a = D[j]; b = E[j];
    ld = (((u64)u * a) >> 13) + (((u64)v * b) >> 13) + ((td * mj) >> 13);
    le = (((u64)q * a) >> 13) + (((u64)r * b) >> 13) + ((te * mj) >> 13);
    if (j == 0) { cd = (i64)(ld >> 51); ce = (i64)(le >> 51); }
    else {
      i64 xd = hd + (i64)ld + cd, xe = he + (i64)le + ce;
      D[j - 1] = (u64)xd << 13; E[j - 1] = (u64)xe << 13;
      cd = xd >> 51; ce = xe >> 51;
    }
    if (j < 7) {
      hd = (i64)(mulhsu(u, a) + mulhsu(v, b) + mulhu(td, mj));
      he = (i64)(mulhsu(q, a) + mulhsu(r, b) + mulhu(te, mj));
    } else {
      hd = (i64)(mulh(u, a) + mulh(v, b) + mulhu(td, mj));
      he = (i64)(mulh(q, a) + mulh(r, b) + mulhu(te, mj));
    }
  }
  D[7] = (u64)(hd + cd) << 13; E[7] = (u64)(he + ce) << 13;
}

/* x (limbs of 51 bits, unshifted, top signed) normalized: limbs 0..6 in [0, 2^51) */
INLINE void norm(i64 *x) {
  _Pragma("GCC unroll 8") for (int j = 0; j < 7; j++) { x[j + 1] += x[j] >> 51; x[j] &= MASK51; }
}

static const u64 Mtab[8] = M13, Stab[8] = S13, M64tab[6] = M64;

void FN(u64 *ws) {
  u64 F[8], G[8], D[8], E[8];
  const u64 *x = (const u64 *)((char *)ws + IN_OFF);
  _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) {
    int at = 51 * j, i = at >> 6, s = at & 63;
    u64 lo = x[i] >> s;
    if (s > 13 && i + 1 < 6) lo |= x[i + 1] << (64 - s);
    G[j] = j < 7 ? (lo & MASK51) << 13 : lo << 13;
    F[j] = Mtab[j]; D[j] = 0; E[j] = Stab[j];
  }
  i64 c = 0, u = 0, v = 0, q = 0, r = 0;
  for (int pass = 0; pass <= PASSES; pass++) {
    if (pass > 0) upd_fg(F, G, u, v, q, r);
    if (pass == PASSES) { upd_de(D, E, Mtab, u, v, q, r); break; }
    u64 fl = (F[0] >> 13) | (F[1] << 38), gl = (G[0] >> 13) | (G[1] << 38);
    /* group 1: 26 steps */
    u64 f0 = fl & ((1 << 26) - 1), g0 = gl & ((1 << 26) - 1);
    u64 fi = inv32(f0);
    u64 fh = fl >> 26, gh = gl >> 26;
    u64 gamma = (gh - g0 * fi * fh) & ((1 << 25) - 1);
    u64 A = 64 * f0, B = 128 * g0 + ((u64)1 << 60);
    _Pragma("GCC unroll 32") for (int s = 0; s < 26; s++) STEP(A, B, c);
    i64 Fp = (i64)A >> 6, Gp = (i64)B >> 7;
    i64 v1 = (Fp + ((i64)1 << 26)) >> 27, r1 = (Gp + ((i64)1 << 26)) >> 27;
    i64 f1 = Fp - (v1 << 27), g1 = Gp - (r1 << 27);
    i64 u1 = (int32_t)(uint32_t)((((u64)f1 << 26) - (u64)v1 * g0) * fi);
    i64 q1 = (int32_t)(uint32_t)((((u64)g1 << 26) - (u64)r1 * g0) * fi);
    /* hand-over: the next low bits */
    u64 f0b = ((u64)f1 + (u64)v1 * gamma) & ((1 << 25) - 1), g0b = ((u64)g1 + (u64)r1 * gamma) & ((1 << 25) - 1);
    u64 fib = inv32(f0b);
    A = 64 * f0b; B = 128 * g0b + ((u64)1 << 60);
    /* the previous pass's update of d and e, which the steps do not wait for */
    if (pass > 0) upd_de(D, E, Mtab, u, v, q, r);
    _Pragma("GCC unroll 32") for (int s = 0; s < 25; s++) STEP(A, B, c);
    Fp = (i64)A >> 6; Gp = (i64)B >> 7;
    i64 v2 = (Fp + ((i64)1 << 27)) >> 28, r2 = (Gp + ((i64)1 << 27)) >> 28;
    i64 f2 = Fp - (v2 << 28), g2 = Gp - (r2 << 28);
    i64 u2 = (int32_t)(uint32_t)((((u64)f2 << 25) - (u64)v2 * g0b) * fib);
    i64 q2 = (int32_t)(uint32_t)((((u64)g2 << 25) - (u64)r2 * g0b) * fib);
    u = u2 * u1 + v2 * q1; v = u2 * v1 + v2 * r1;
    q = q2 * u1 + r2 * q1; r = q2 * v1 + r2 * r1;
  }
  /* f = +-1: f's limb 0 is 1 or 2^51 - 1 */
  u64 sgn = -((F[0] >> 14) & 1);
  OPAQUE(sgn);
  i64 y[8];
  _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) {
    i64 dj = j < 7 ? (i64)(D[j] >> 13) : (i64)D[j] >> 13;
    y[j] = (i64)(((u64)dj ^ sgn) - sgn) + (i64)(Mtab[j] >> 13) * 32;  /* +-d + 32 m, in (0, 64 m) */
  }
  norm(y);
  /* subtract 32 m, ..., m where the result is not negative */
  _Pragma("GCC unroll 8") for (int k = 5; k >= 0; k--) {
    i64 w[8];
    _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) w[j] = y[j] - (i64)((Mtab[j] >> 13) << k);
    norm(w);
    u64 keep = (u64)(w[7] >> 63);  /* all ones if negative */
    OPAQUE(keep);
    _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) y[j] = (i64)(((u64)y[j] & keep) | ((u64)w[j] & ~keep));
  }
  u64 *out = (u64 *)((char *)ws + OUT_OFF);
  _Pragma("GCC unroll 6") for (int i = 0; i < 6; i++) {
    /* word i: bits 64 i .. 64 i + 63 */
    int at = 64 * i, j = at / 51, s = at % 51;
    u64 w = (u64)y[j] >> s;
    if (j + 1 < 8) w |= (u64)y[j + 1] << (51 - s);
    if (51 * (j + 2) - at < 64 && j + 2 < 8) w |= (u64)y[j + 2] << (102 - s);
    out[i] = w;
  }
  (void)M64tab;
}

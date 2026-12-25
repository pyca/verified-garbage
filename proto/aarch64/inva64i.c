/* bench/ only (interleaved version of inva64.c: the update runs word by word between the steps, as proto/gen.py
 * does on x86-64, so that the reorder buffer holds both). An AArch64 port of proto/inv52.c, x^-1 * start * 2^-75 mod m (as main's AArch64 vg_inv6).
 * Half-delta divsteps on packed words (A = 64 f, B = 128 g + marker), 18 passes of 26 + 25 steps, then the update of the
 * four long numbers (f, g, d, e) by the pass's 2x2 matrix M (|entries| <= 2^51): f, g exactly divided by 2^51, d, e by a
 * Montgomery division by 2^51 mod m. The update of pass k runs between the steps of pass k + 1 (the compiler interleaves).
 * The long numbers are signed 448-bit integers in 7 words of 64 bits; the scalar update is mul/umulh/adds/adcs.
 * Memory as AArch64 vg_inv6: m at ws+3816, x at ws+3864, start at ws+3912, -1/m mod 2^64 at ws+3960; result at ws+1456. */
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64;
typedef unsigned __int128 u128; typedef __int128 i128;
#define INLINE static inline __attribute__((always_inline))
#define PASSES 18
#define M51 (((u64)1 << 51) - 1)

INLINE u64 inv32(u64 f) { /* 1/f mod 2^32 for odd f */
  u64 x = (3 * f) ^ 2;
  x *= 2 - f * x; x *= 2 - f * x; x *= 2 - f * x;
  return x;
}

/* One half-delta divstep, constant time, DIT instructions only (TST, ASR = SBFM, EOR (shifted register), CSEL, CCMP,
 * SUB, ADD, CSNEG). The x86 step's swap test, (c >= 0) && T != 0 with T = (g odd ? A : 0), is (c >= 0) && g odd here,
 * since A = 64 f + ... with f odd is never 0. Critical path B -> B: tst, csel, sub (3). */
#define STEP(A, B, c) do { u64 Bh_, P_, z_, S_, c1_; \
    __asm__("tst %[B], #128\n\t" "asr %[Bh], %[B], #1\n\t" "eor %[P], %[A], %[c], asr #63\n\t" "asr %[z], %[c], #63\n\t" \
            "csel %[S], %[P], %[z], ne\n\t" "ccmp %[c], #0, #8, ne\n\t" "sub %[B], %[Bh], %[S]\n\t" \
            "csel %[A], %[Bh], %[A], ge\n\t" "add %[c1], %[c], #1\n\t" "csneg %[c], %[c1], %[c], lt" \
            : [A] "+r"(A), [B] "+r"(B), [c] "+r"(c), [Bh] "=&r"(Bh_), [P] "=&r"(P_), [z] "=&r"(z_), [S] "=&r"(S_), \
              [c1] "=&r"(c1_) : : "cc"); } while (0)

/* The update, with biased entries so that every product is unsigned: u+ = u + 2^51 in [0, 2^52], and
 * u x + v y = u+ x + v+ y - 2^51 (x + y), so (u x + v y) >> 51 = ((u+ x + v+ y) >> 51) - x - y when exact.
 * x, y are signed 7-word numbers; f, g have a top word of 0 or -1 (|f|, |g| < 2^384), so it needs no multiply. */
#define BIAS51 ((u64)1 << 51)
/* o = (s >> 51) - x - y, with sbcs chains */
INLINE void sub_shifted(u64 *o, const u64 *s, const u64 *x, const u64 *y) {
  u64 sh[7]; unsigned long long b = 0, b2 = 0;
  for (int i = 0; i < 6; i++) sh[i] = (s[i] >> 51) | (s[i + 1] << 13);
  sh[6] = (u64)((i64)s[6] >> 51);
  for (int i = 0; i < 7; i++) sh[i] = __builtin_subcll(sh[i], x[i], b, &b);
  for (int i = 0; i < 7; i++) o[i] = __builtin_subcll(sh[i], y[i], b2, &b2);
}
/* (u x + v y) >> 51, exactly (f, g) */
INLINE void lin_exact(u64 *o, const u64 *x, const u64 *y, i64 u, i64 v) {
  u64 up = (u64)u + BIAS51, vp = (u64)v + BIAS51, s[7];
  u128 acc = 0;
  for (int i = 0; i < 6; i++) {
    acc += (u128)up * x[i]; acc += (u128)vp * y[i];
    s[i] = (u64)acc; acc >>= 64;
  }
  s[6] = (u64)acc - (up & x[6]) - (vp & y[6]);
  /* o = (s >> 51) - x - y */
  sub_shifted(o, s, x, y);
}
/* (u x + v y + t m) >> 51, t making it exact (d, e); their top words are small signed numbers */
INLINE void lin_mont(u64 *o, const u64 *x, const u64 *y, i64 u, i64 v, const u64 *m, u64 minv) {
  u64 up = (u64)u + BIAS51, vp = (u64)v + BIAS51, s[7];
  u128 acc = (u128)up * x[0] + (u128)vp * y[0];
  u64 t = ((u64)acc * minv) & M51;
  acc += (u128)t * m[0];
  s[0] = (u64)acc; acc >>= 64;
  for (int i = 1; i < 6; i++) {
    acc += (u128)up * x[i]; acc += (u128)vp * y[i]; acc += (u128)t * m[i];
    s[i] = (u64)acc; acc >>= 64;
  }
  s[6] = (u64)acc + up * x[6] + vp * y[6];
  sub_shifted(o, s, x, y);
}

/* The update as pieces: piece j (0..6) does word j of the products of all four numbers, sub(k) the shift and the
 * subtraction of number k. Accumulators: acc[0..3] for f', g', d', e'. */
typedef struct { u64 up[4], vp[4], t[2], s[4][7]; u128 acc[4]; } upd;
INLINE void upd_start(upd *U, i64 u, i64 v, i64 q, i64 r) {
  U->up[0] = U->up[2] = (u64)u + BIAS51; U->vp[0] = U->vp[2] = (u64)v + BIAS51;
  U->up[1] = U->up[3] = (u64)q + BIAS51; U->vp[1] = U->vp[3] = (u64)r + BIAS51;
}
INLINE void upd_piece(upd *U, int j, const u64 *f, const u64 *g, const u64 *d, const u64 *e, const u64 *m, u64 minv) {
  for (int k = 0; k < 4; k++) {
    const u64 *x = k < 2 ? f : d, *y = k < 2 ? g : e;
    u64 up = U->up[k], vp = U->vp[k];
    if (j == 0) {
      u128 a = (u128)up * x[0] + (u128)vp * y[0];
      if (k >= 2) { u64 t = ((u64)a * minv) & M51; U->t[k - 2] = t; a += (u128)t * m[0]; }
      U->s[k][0] = (u64)a; U->acc[k] = a >> 64;
    } else if (j < 6) {
      u128 a = U->acc[k]; a += (u128)up * x[j]; a += (u128)vp * y[j];
      if (k >= 2) a += (u128)U->t[k - 2] * m[j];
      U->s[k][j] = (u64)a; U->acc[k] = a >> 64;
    } else {
      u64 a = (u64)U->acc[k];
      U->s[k][6] = k < 2 ? a - (up & x[6]) - (vp & y[6]) : a + up * x[6] + vp * y[6];
    }
  }
}

void inva64(u64 *ws) {
  const u64 *m = ws + 477, *x = ws + 483, *start = ws + 489;
  const u64 minv = ws[495];
  u64 f[7], g[7], d[7], e[7], nf[7], ng[7], nd[7], ne[7];
  for (int i = 0; i < 6; i++) { f[i] = m[i]; g[i] = x[i]; d[i] = 0; e[i] = start[i]; }
  f[6] = g[6] = d[6] = e[6] = 0;
  /* the first pass's update is by 2^51 I, which changes nothing */
  i64 c = 0, u = (i64)1 << 51, v = 0, q = 0, r = (i64)1 << 51;
  upd U;
  for (int pass = 0; pass < PASSES; pass++) {
    u64 fl, gl;
    { /* the low 64 bits of the next f and g, from the low 128 bits of these and the matrix */
      u128 F = (u128)f[0] | (u128)f[1] << 64, G = (u128)g[0] | (u128)g[1] << 64;
      fl = (u64)(((u128)u * F + (u128)v * G) >> 51);
      gl = (u64)(((u128)q * F + (u128)r * G) >> 51);
    }
    upd_start(&U, u, v, q, r);
    /* group 1: 26 steps, with the update between them */
    u64 f0 = fl & ((1 << 26) - 1), g0 = gl & ((1 << 26) - 1);
    u64 fi = inv32(f0);
    u64 fh = fl >> 26, gh = gl >> 26;
    u64 gamma = (gh - g0 * fi * fh) & ((1 << 25) - 1);
    u64 A = 64 * f0, B = 128 * g0 + ((u64)1 << 60);
    _Pragma("GCC unroll 32") for (int s = 0; s < 26; s++) {
      STEP(A, B, c);
      if (s % 3 == 1 && s / 3 < 7) upd_piece(&U, s / 3, f, g, d, e, m, minv);
      if (s == 21) sub_shifted(nf, U.s[0], f, g);
      if (s == 23) sub_shifted(ng, U.s[1], f, g);
    }
    i64 F = (i64)A >> 6, G = (i64)B >> 7;
    i64 v1 = (F + ((i64)1 << 26)) >> 27, r1 = (G + ((i64)1 << 26)) >> 27;
    i64 f1 = F - (v1 << 27), g1 = G - (r1 << 27);
    i64 u1 = (int32_t)(uint32_t)((((u64)f1 << 26) - (u64)v1 * g0) * fi);
    i64 q1 = (int32_t)(uint32_t)((((u64)g1 << 26) - (u64)r1 * g0) * fi);
    u64 f0b = ((u64)f1 + (u64)v1 * gamma) & ((1 << 25) - 1), g0b = ((u64)g1 + (u64)r1 * gamma) & ((1 << 25) - 1);
    u64 fib = inv32(f0b);
    A = 64 * f0b; B = 128 * g0b + ((u64)1 << 60);
    _Pragma("GCC unroll 32") for (int s = 0; s < 25; s++) {
      STEP(A, B, c);
      if (s == 2) sub_shifted(nd, U.s[2], d, e);
      if (s == 5) sub_shifted(ne, U.s[3], d, e);
      if (s == 7) for (int i = 0; i < 7; i++) { f[i] = nf[i]; g[i] = ng[i]; d[i] = nd[i]; e[i] = ne[i]; }
    }
    F = (i64)A >> 6; G = (i64)B >> 7;
    i64 v2 = (F + ((i64)1 << 27)) >> 28, r2 = (G + ((i64)1 << 27)) >> 28;
    i64 f2 = F - (v2 << 28), g2 = G - (r2 << 28);
    i64 u2 = (int32_t)(uint32_t)((((u64)f2 << 25) - (u64)v2 * g0b) * fib);
    i64 q2 = (int32_t)(uint32_t)((((u64)g2 << 25) - (u64)r2 * g0b) * fib);
    /* M = M2 M1, M (f, g) = 2^51 (f', g') */
    u = u2 * u1 + v2 * q1; v = u2 * v1 + v2 * r1;
    q = q2 * u1 + r2 * q1; r = q2 * v1 + r2 * r1;
  }
  /* the last update: f = +-1 and d (only these are needed) */
  lin_exact(nf, f, g, u, v);
  lin_mont(nd, d, e, u, v, m, minv);
  /* f = +-1: the result is f d mod m */
  u64 sgn = (nf[0] & 2) ? ~(u64)0 : 0;
  u64 w[7];
  { u64 cy = sgn & 1; for (int i = 0; i < 7; i++) { u128 t = (u128)(nd[i] ^ sgn) + cy; w[i] = (u64)t; cy = (u64)(t >> 64); } }
  u64 m64[7] = {m[0], m[1], m[2], m[3], m[4], m[5], 0};
  { u128 acc = 0; u64 cyw = 0;  /* + 64 m: positive */
    for (int i = 0; i < 7; i++) { u64 sh = (m64[i] << 6) | (i ? m64[i - 1] >> 58 : 0);
      acc = (u128)w[i] + sh + cyw; w[i] = (u64)acc; cyw = (u64)(acc >> 64); } }
  for (int k = 6; k >= 0; k--) { /* subtract 2^k m when it fits, constant time */
    u64 mk[7], s[7]; u64 b = 0;
    for (int i = 0; i < 7; i++) mk[i] = (m64[i] << k) | (k && i ? m64[i - 1] >> (64 - k) : 0);
    for (int i = 0; i < 7; i++) { u128 t = (u128)w[i] - mk[i] - b; s[i] = (u64)t; b = (u64)(t >> 64) & 1; }
    u64 keep = (u64)0 - b;
    for (int i = 0; i < 7; i++) w[i] = (w[i] & keep) | (s[i] & ~keep);
  }
  { u64 s[7]; u64 b = 0;
    for (int i = 0; i < 7; i++) { u128 t = (u128)w[i] - m64[i] - b; s[i] = (u64)t; b = (u64)(t >> 64) & 1; }
    u64 keep = (u64)0 - b; for (int i = 0; i < 7; i++) w[i] = (w[i] & keep) | (s[i] & ~keep); }
  /* times 2^-75: one Montgomery word, then 11 halvings */
  { u64 qq = w[0] * minv; u128 acc; u64 cyw = 0;
    for (int i = 0; i < 6; i++) { acc = (u128)qq * m[i] + w[i] + cyw; w[i] = (u64)acc; cyw = (u64)(acc >> 64); }
    w[6] = cyw;
    u64 s[6]; u64 b = 0;
    for (int i = 0; i < 6; i++) { u128 t = (u128)w[i + 1] - m[i] - b; s[i] = (u64)t; b = (u64)(t >> 64) & 1; }
    u64 keep = (u64)0 - b;
    for (int i = 0; i < 6; i++) w[i] = (w[i + 1] & keep) | (s[i] & ~keep); }
  for (int k = 0; k < 11; k++) {
    u64 odd = (u64)0 - (w[0] & 1), t[6], cy = 0;
    for (int i = 0; i < 6; i++) { u128 a = (u128)w[i] + (m[i] & odd) + cy; t[i] = (u64)a; cy = (u64)(a >> 64); }
    for (int i = 0; i < 5; i++) w[i] = t[i] >> 1 | t[i + 1] << 63;
    w[5] = t[5] >> 1 | cy << 63;
  }
  for (int i = 0; i < 6; i++) ws[182 + i] = w[i];
}

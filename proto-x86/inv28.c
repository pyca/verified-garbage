/* bench/ only: a prototype P-384 inversion for 32-bit x86 (i686), after the x86-64 inv52 scheme: half-delta divsteps
 * on packed 32-bit words, 32 passes of 14 + 14 steps (896 >= 885), then a per-pass update of f, g (exact division by
 * 2^28) and d, e (division by 2^28 mod m) in signed 28-bit limbs (the layout of libsecp256k1's modinv32, 14 limbs).
 * Computes start * x^-1 mod m with start = R^2 mod m, R = 2^384: the Montgomery-form inverse that the Fermat ladder of
 * the generated code computes (0 for x = 0). Words of x and the result: 12 little-endian 32-bit words. */
#include <stdint.h>
typedef int32_t i32; typedef uint32_t u32; typedef int64_t i64; typedef uint64_t u64;
#define N 14
#define M28 ((i32)0x0fffffff)
#define K 14                      /* steps per packed group */
#define PASSES 32
typedef struct { i32 v[N]; } s28;
typedef struct { i32 m[N]; i32 start[N]; u32 inv; } mi28;
#include "consts.h"

#define STEP \
  "movl %[A], %[W]\n\t" "movl %[c], %[z]\n\t" "sarl $31, %[z]\n\t" "xorl %[z], %[W]\n\t" \
  "leal 1(%[c]), %[i]\n\t" "negl %[c]\n\t" "testl $2, %[B]\n\t" "cmovzl %[z], %[W]\n\t" \
  "sarl $1, %[B]\n\t" "cmpl %[W], %[z]\n\t" "cmovcl %[B], %[A]\n\t" "cmovncl %[i], %[c]\n\t" "subl %[W], %[B]\n\t"
#define STEP2 STEP STEP
#define STEP14 STEP2 STEP2 STEP2 STEP2 STEP2 STEP2 STEP2

static inline __attribute__((always_inline)) u32 inv32(u32 f) {
  u32 x = (3 * f) ^ 2;
  x *= 2 - f * x; x *= 2 - f * x; x *= 2 - f * x;
  return x;
}

/* K steps on the low K bits of fl, gl: the matrix (u, v, q, r), with 2^K f' = u f + v g, 2^K g' = q f + r g. */
static inline __attribute__((always_inline)) void group(u32 fl, u32 gl, i32 *c, i32 *t) {
  u32 f0 = fl & ((1u << K) - 1), g0 = gl & ((1u << K) - 1);
  i32 A = (i32)f0, B = (i32)(2 * g0 + (1u << 30)), cc = *c, W, z, i;
  __asm__(STEP14 : [A] "+r"(A), [B] "+r"(B), [c] "+r"(cc), [W] "=&r"(W), [z] "=&r"(z), [i] "=&r"(i) : : "cc");
  *c = cc;
  /* A = f' + v 2^15, B >> 1 = g' + r 2^15, |f'|, |g'| < 2^14 */
  i32 v = (A + (1 << 14)) >> 15, fk = A - (i32)((u32)v << 15);
  i32 Bh = B >> 1, r = (Bh + (1 << 14)) >> 15, gk = Bh - (i32)((u32)r << 15);
  u32 fi = inv32(f0);
  t[0] = (i32)((((u32)fk << K) - (u32)v * g0) * fi);
  t[1] = v;
  t[2] = (i32)((((u32)gk << K) - (u32)r * g0) * fi);
  t[3] = r;
}

static void update_fg(s28 *f, s28 *g, i32 u, i32 v, i32 q, i32 r) {
  i32 fi = f->v[0], gi = g->v[0];
  i64 cf = (i64)u * fi + (i64)v * gi, cg = (i64)q * fi + (i64)r * gi;
  cf >>= 28; cg >>= 28;
  for (int k = 1; k < N; k++) {
    fi = f->v[k]; gi = g->v[k];
    cf += (i64)u * fi + (i64)v * gi; cg += (i64)q * fi + (i64)r * gi;
    f->v[k - 1] = (i32)cf & M28; cf >>= 28;
    g->v[k - 1] = (i32)cg & M28; cg >>= 28;
  }
  f->v[N - 1] = (i32)cf; g->v[N - 1] = (i32)cg;
}

static void update_de(s28 *d, s28 *e, i32 u, i32 v, i32 q, i32 r, const mi28 *mi) {
  i32 sd = d->v[N - 1] >> 31, se = e->v[N - 1] >> 31;
  i32 md = (u & sd) + (v & se), me = (q & sd) + (r & se);
  i32 di = d->v[0], ei = e->v[0];
  i64 cd = (i64)u * di + (i64)v * ei, ce = (i64)q * di + (i64)r * ei;
  md -= (i32)((mi->inv * (u32)cd + (u32)md) & M28);
  me -= (i32)((mi->inv * (u32)ce + (u32)me) & M28);
  cd += (i64)mi->m[0] * md; ce += (i64)mi->m[0] * me;
  cd >>= 28; ce >>= 28;
  for (int k = 1; k < N; k++) {
    di = d->v[k]; ei = e->v[k];
    cd += (i64)u * di + (i64)v * ei + (i64)mi->m[k] * md;
    ce += (i64)q * di + (i64)r * ei + (i64)mi->m[k] * me;
    d->v[k - 1] = (i32)cd & M28; cd >>= 28;
    e->v[k - 1] = (i32)ce & M28; ce >>= 28;
  }
  d->v[N - 1] = (i32)cd; e->v[N - 1] = (i32)ce;
}

/* r in (-2m, m) to [0, m), negated first if sign < 0 */
static void normalize(s28 *r, i32 sign, const mi28 *mi) {
  i32 ca = r->v[N - 1] >> 31, cn = sign >> 31;
  for (int k = 0; k < N; k++) r->v[k] = ((r->v[k] + (mi->m[k] & ca)) ^ cn) - cn;
  for (int k = 0; k < N - 1; k++) { r->v[k + 1] += r->v[k] >> 28; r->v[k] &= M28; }
  ca = r->v[N - 1] >> 31;
  for (int k = 0; k < N; k++) r->v[k] += mi->m[k] & ca;
  for (int k = 0; k < N - 1; k++) { r->v[k + 1] += r->v[k] >> 28; r->v[k] &= M28; }
}

static void inv28(u32 *out, const u32 *x, const mi28 *mi) {
  s28 f, g, d, e;
  for (int k = 0; k < N; k++) {
    int at = 28 * k, w = at >> 5, s = at & 31;
    u32 lo = x[w] >> s;
    if (s > 4 && w + 1 < 12) lo |= x[w + 1] << (32 - s);
    g.v[k] = w < 12 ? (i32)(lo & M28) : 0;
    f.v[k] = mi->m[k]; d.v[k] = 0; e.v[k] = mi->start[k];
  }
  i32 c = 0;
  for (int pass = 0; pass < PASSES; pass++) {
    i32 t1[4], t2[4];
    u32 fl = (u32)f.v[0], gl = (u32)g.v[0];
    group(fl, gl, &c, t1);
    u32 f14 = ((u32)t1[0] * fl + (u32)t1[1] * gl) >> K, g14 = ((u32)t1[2] * fl + (u32)t1[3] * gl) >> K;
    group(f14, g14, &c, t2);
    i32 u = t2[0] * t1[0] + t2[1] * t1[2], v = t2[0] * t1[1] + t2[1] * t1[3];
    i32 q = t2[2] * t1[0] + t2[3] * t1[2], r = t2[2] * t1[1] + t2[3] * t1[3];
    update_de(&d, &e, u, v, q, r, mi);
    update_fg(&f, &g, u, v, q, r);
  }
  normalize(&d, f.v[N - 1], mi);
  for (int w = 0; w < 12; w++) {
    int at = 32 * w, k = at / 28, s = at % 28;
    u32 lo = (u32)d.v[k] >> s;
    if (k + 1 < N) lo |= (u32)d.v[k + 1] << (28 - s);
    if (s > 24 && k + 2 < N) lo |= (u32)d.v[k + 2] << (56 - s);
    out[w] = lo;
  }
}

/* the ladders' places in the generated code's workspace: x at 832 (mod p) or 1840 (mod n), the result at 1456 */
void vg_proto_inv_p384_p(u32 *ws) { inv28((u32 *)((char *)ws + 1456), (const u32 *)((char *)ws + 832), &MI_p); }
void vg_proto_inv_p384_n(u32 *ws) { inv28((u32 *)((char *)ws + 1456), (const u32 *)((char *)ws + 1840), &MI_n); }
void proto_inv(u32 *out, const u32 *x, int which) { inv28(out, x, which ? &MI_n : &MI_p); }

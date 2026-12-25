/* bench/ only: the hand-interleaved version: inva64s_core (inva64s.s, from gen_a64.py) runs the 18 passes and the last
 * update; the rest (f d mod m, times 2^-75) is inva64.c's. Memory as AArch64 vg_inv6. */
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;
u64 *inva64s_core(u64 *ws, u64 *buf);
void inva64s(u64 *ws) {
  const u64 *m = ws + 477, *x = ws + 483, *start = ws + 489;
  const u64 minv = ws[495];
  u64 buf[64] __attribute__((aligned(64)));
  for (int i = 0; i < 6; i++) { buf[i] = m[i]; buf[8 + i] = x[i]; buf[16 + i] = 0; buf[24 + i] = start[i]; }
  buf[6] = buf[14] = buf[22] = buf[30] = 0;
  u64 *res = inva64s_core(ws, buf);
  const u64 *nf = res, *nd = res + 16;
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

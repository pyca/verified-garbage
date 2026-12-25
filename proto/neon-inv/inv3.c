/* proto_inv: out = start·(something)/x mod m by divide_neon, finished as the note's Go code does (inverseByUnits):
 * f = −m, g = x, d = 0, e = 2·start; after the groups, (sign·d + 64m)/128 mod m.  start absorbs every constant. */
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef __int128 i128;
void divide3_15(uint64_t (*l)[2], const uint32_t *m, uint64_t inverse, long count);
void divide3_9(uint64_t (*l)[2], const uint32_t *m, uint64_t inverse, long count);
void divide3_12(uint64_t (*l)[2], const uint32_t *m, uint64_t inverse, long count);
void divide3_18(uint64_t (*l)[2], const uint32_t *m, uint64_t inverse, long count);
void divide3_20(uint64_t (*l)[2], const uint32_t *m, uint64_t inverse, long count);
#define VEIL 0x5555555555555555ull
#define W 10 /* words of the two's-complement buffers */
static int64_t limb30(const uint64_t *v, int k, int nl) { /* bits [30k, 30k+30), or for k = 17 the signed rest */
  int b = 30 * k, w = b / 64, o = b % 64;
  u128 t = (u128)v[w] | (w + 1 < W ? (u128)v[w + 1] << 64 : 0);
  if (k < nl - 1) return (int64_t)((t >> o) & 0x3fffffff);
  return (int64_t)(int32_t)(uint32_t)(t >> o);
}
static void neg(uint64_t *z, const uint64_t *x) { u128 c = 1; for (int i = 0; i < W; i++) { c += (uint64_t)~x[i]; z[i] = (uint64_t)c; c >>= 64; } }
static int proto_bits3(const uint64_t *m, int nw) { int b = 64 * nw; while (b && !(m[(b - 1) / 64] >> ((b - 1) % 64) & 1)) b--; return b; }
void proto_inv3(uint64_t *out, const uint64_t *x, const uint64_t *m, int nw, const uint64_t *start, uint64_t minv) {
  uint64_t M[W] = {0}, F[W], G[W] = {0}, E[W] = {0}, D[W] = {0}, T[W];
  memcpy(M, m, 8 * nw), memcpy(G, x, 8 * nw), memcpy(E, start, 8 * nw);
  { /* g = x mod m for x <= m (an input equal to m must become 0) */
    uint64_t br = 0; for (int i = 0; i < W; i++) { u128 d = (u128)G[i] - M[i] - br; T[i] = (uint64_t)d; br = (uint64_t)(d >> 64) & 1; }
    uint64_t keep = br - 1; for (int i = 0; i < W; i++) G[i] ^= (G[i] ^ T[i]) & keep; }
  { uint64_t c = 0; for (int i = 0; i < W; i++) { uint64_t n = E[i] >> 63; E[i] = E[i] << 1 | c; c = n; } }
  memcpy(F, M, sizeof F); /* f = +m */
  int b = proto_bits3(m, nw), nl = b <= 256 ? 9 : b <= 320 ? 12 : b <= 384 ? 15 : b <= 512 ? 18 : 20, groups = b <= 256 ? 23 : b <= 320 ? 29 : b <= 384 ? 34 : 46;
  uint64_t l[21][2]; uint32_t ml[24] = {0};
  l[0][0] = l[0][1] = VEIL;
  for (int k = 0; k < nl; k++) {
    l[k + 1][0] = ((uint64_t)(uint32_t)limb30(F, k, nl) | (uint64_t)(uint32_t)limb30(G, k, nl) << 32) ^ VEIL;
    l[k + 1][1] = ((uint64_t)(uint32_t)limb30(E, k, nl) << 32) ^ VEIL;
    ml[k] = (uint32_t)limb30(M, k, nl);
  }
  (nl == 9 ? divide3_9 : nl == 12 ? divide3_12 : nl == 15 ? divide3_15 : nl == 18 ? divide3_18 : divide3_20)(l, ml, minv, groups + 1);
  /* D = Σ d_k 2^(30k), top limb signed */
  for (int k = 0; k < nl; k++) {
    int64_t dk = k < nl - 1 ? (int64_t)((l[k + 1][1] ^ VEIL) & 0xffffffff) : (int64_t)(int32_t)(uint32_t)(l[k + 1][1] ^ VEIL);
    int bpos = 30 * k, w = bpos / 64, o = bpos % 64;
    i128 add = (i128)dk << o; /* signed */
    u128 c = 0; uint64_t ext = add < 0 ? ~0ull : 0;
    uint64_t parts[3] = {(uint64_t)add, (uint64_t)((u128)add >> 64), ext};
    for (int i = w, j = 0; i < W; i++, j++) { c += (u128)D[i] + (j < 3 ? parts[j] : ext); D[i] = (uint64_t)c; c >>= 64; }
  }
  if (((l[1][0] ^ VEIL) & 2)) neg(D, D); /* f = −1 */
  { u128 c = 0; for (int i = 0; i < W; i++) { c += (u128)D[i] + (i < W - 1 ? (M[i] << 6 | (i ? M[i - 1] >> 58 : 0)) : 0); D[i] = (uint64_t)c; c >>= 64; } }
  uint64_t j = (D[0] * minv) & 127; /* (t + j·m)/128 */
  { u128 c = 0; for (int i = 0; i < W; i++) { c += (u128)D[i] + (u128)M[i] * j; D[i] = (uint64_t)c; c >>= 64; } }
  for (int i = 0; i < W - 1; i++) D[i] = D[i] >> 7 | D[i + 1] << 57;
  D[W - 1] >>= 7;
  uint64_t br = 0; for (int i = 0; i < W; i++) { u128 d = (u128)D[i] - M[i] - br; T[i] = (uint64_t)d; br = (uint64_t)(d >> 64) & 1; }
  uint64_t keep = br - 1; for (int i = 0; i < nw; i++) out[i] = D[i] ^ ((D[i] ^ T[i]) & keep);
}

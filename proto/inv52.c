/* bench/ only: a prototype inversion, x^-1 * start mod m, after crypto-notes note 2, chapter 7: half-delta divsteps on
 * packed words (A = 64 f, B = 128 g + marker, bzhi selects A or 0), 18 passes of 26 + 25 steps, and the update of
 * (f, g, d, e) in 4 IFMA lanes of 8 limbs of 52 bits by -2 times each pass's matrix, interleaved with the next pass's steps.
 * Memory as vg_inv6: m at ws+880, x at ws+928, start at ws+1504, -1/m mod 2^64 at ws+4048; the result at ws+1456. */
#include <immintrin.h>
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64; typedef __m256i v4;
#define INLINE static inline __attribute__((always_inline))
#define MASK52 ((u64)0xfffffffffffff)
#define BIAS ((u64)1 << 51)
#define PASSES 18

INLINE u64 limb52(const u64 *w, int j) { /* bits 52 j .. 52 j + 51 of the 6 words w */
  int at = 52 * j, i = at >> 6, s = at & 63;
  u64 lo = i < 6 ? w[i] >> s : 0;
  if (s > 12 && i + 1 < 6) lo |= w[i + 1] << (64 - s);
  return lo & MASK52;
}
INLINE u64 limb52w(const u64 *w, int j) { /* of 7 words */
  int at = 52 * j, i = at >> 6, s = at & 63;
  u64 lo = w[i] >> s;
  if (s > 12 && i + 1 < 7) lo |= w[i + 1] << (64 - s);
  return lo & MASK52;
}
INLINE u64 top52(const u64 *w) { return (u64)((i64)(w[5] >> 44 | w[6] << 20)); } /* bits 364.., signed */
INLINE u64 inv32(u64 f) { /* 1/f mod 2^32 (as u64 low bits) for odd f */
  u64 x = (3 * f) ^ 2;       /* mod 2^5 */
  x *= 2 - f * x; x *= 2 - f * x; x *= 2 - f * x; /* 2^10, 2^20, 2^40 */
  return x;
}
#define STEP(A, B, c) do { u64 T_, H_, z_, i_, m_; \
    __asm__("bzhi %[T], %[A], %[B]\n\t" "mov %[H], %[B]\n\t" "sar %[H], 1\n\t" "mov %[z], %[c]\n\t" "sar %[z], 63\n\t" \
            "lea %[i], [%[c]+1]\n\t" "mov %[m], %[c]\n\t" "neg %[m]\n\t" "cmp %[z], %[T]\n\t" "cmovc %[A], %[H]\n\t" \
            "cmovc %[i], %[m]\n\t" "xor %[T], %[z]\n\t" "sub %[H], %[T]" \
            : [A] "+r"(A), [T] "=&r"(T_), [H] "=&r"(H_), [z] "=&r"(z_), [i] "=&r"(i_), [m] "=&r"(m_) \
            : [B] "r"(B), [c] "r"(c) : "cc"); \
    B = H_; c = (i64)i_; } while (0)

typedef struct { v4 x[8]; } lanes;
typedef unsigned __int128 u128;
INLINE u128 low128(const lanes *L, int lane) {
  u64 a = _mm256_extract_epi64(L->x[0], lane), b = _mm256_extract_epi64(L->x[1], lane), c = _mm256_extract_epi64(L->x[2], lane);
  return (u128)a + ((u128)b << 52) + ((u128)c << 104);
}

/* x = (diag x + across other + t m) / 2^52, limbs; diag, across: the low 52 bits of entries in [-2^52, 2^52), their signs
 * in md, ma; unbias = (diag + across)/2 - bias. Written as pieces so that the steps can run between them. */
typedef struct { v4 diag, across, unbias, t, carry, mvec[8], minv; __mmask8 md, ma; v4 nx[8]; } upd;

INLINE v4 sw(v4 x) { return _mm256_shuffle_epi32(x, 0x4e); }
INLINE v4 lo52(v4 acc, v4 a, v4 b) { return _mm256_madd52lo_epu64(acc, a, b); }
INLINE v4 hi52(v4 acc, v4 a, v4 b) { return _mm256_madd52hi_epu64(acc, a, b); }

/* limb j of the result: the high halves of limbs j, the low halves of limbs j + 1, a carry */
INLINE void upd_limb(upd *u, const lanes *L, int j) {
  v4 x = L->x[j], o = sw(x), zero = _mm256_setzero_si256();
  v4 sum = _mm256_mask_sub_epi64(zero, u->md, zero, x);
  sum = _mm256_mask_sub_epi64(sum, u->ma, sum, o);
  sum = hi52(sum, u->diag, x); sum = hi52(sum, u->across, o); sum = hi52(sum, u->t, u->mvec[j]);
  if (j < 7) {
    v4 xn = L->x[j + 1], on = sw(xn);
    sum = lo52(sum, u->diag, xn); sum = lo52(sum, u->across, on); sum = lo52(sum, u->t, u->mvec[j + 1]);
    sum = _mm256_add_epi64(sum, u->carry);
    u->carry = _mm256_srai_epi64(sum, 52);
    u->nx[j] = _mm256_and_si256(sum, _mm256_set1_epi64x(MASK52));
  } else {
    sum = _mm256_sub_epi64(sum, u->unbias);
    u->nx[7] = _mm256_add_epi64(sum, u->carry);
  }
}
/* the low limb: t for the lanes of d and e, and the carry out */
INLINE void upd_start(upd *u, const lanes *L, i64 n11, i64 n12, i64 n21, i64 n22) {
  v4 diag = _mm256_setr_epi64x(n11, n22, n11, n22), across = _mm256_setr_epi64x(n12, n21, n12, n21);
  u->md = _mm256_movepi64_mask(diag); u->ma = _mm256_movepi64_mask(across);
  u->unbias = _mm256_sub_epi64(_mm256_srai_epi64(_mm256_add_epi64(diag, across), 1), _mm256_set1_epi64x(BIAS));
  u->diag = _mm256_and_si256(diag, _mm256_set1_epi64x(MASK52));
  u->across = _mm256_and_si256(across, _mm256_set1_epi64x(MASK52));
  v4 x = L->x[0], o = sw(x), zero = _mm256_setzero_si256();
  v4 low = lo52(lo52(zero, u->diag, x), u->across, o);
  v4 t = lo52(zero, _mm256_and_si256(low, _mm256_set1_epi64x(MASK52)), u->minv);
  u->t = _mm256_maskz_mov_epi64(12, t);  /* d and e only */
  low = lo52(low, u->t, u->mvec[0]);
  u->carry = _mm256_srli_epi64(low, 52);
}

void inv52(u64 *ws) {
  const u64 *m = ws + 110, *x = ws + 116, *start = ws + 188;
  upd U; lanes L;
  /* the lanes begin as -(m, x, 0, start), and the first update, by -2^52 I, makes them (m, x, 0, start) */
  u64 nm[7], nx_[7], ns[7];
  { unsigned char b1 = 0, b2 = 0, b3 = 0;
    for (int i = 0; i < 6; i++) { b1 = _subborrow_u64(b1, 0, m[i], (unsigned long long *)&nm[i]);
      b2 = _subborrow_u64(b2, 0, x[i], (unsigned long long *)&nx_[i]); b3 = _subborrow_u64(b3, 0, start[i], (unsigned long long *)&ns[i]); }
    nm[6] = -(u64)b1; nx_[6] = -(u64)b2; ns[6] = -(u64)b3; }
  for (int j = 0; j < 8; j++) {
    U.mvec[j] = _mm256_set1_epi64x(limb52(m, j));
    u64 a = limb52w(nm, j), b = limb52w(nx_, j), d = limb52w(ns, j);
    if (j == 7) { a = top52(nm); b = top52(nx_); d = top52(ns); }
    L.x[j] = _mm256_setr_epi64x(a, b, 0, d);
  }
  L.x[7] = _mm256_add_epi64(L.x[7], _mm256_setr_epi64x(BIAS, BIAS, BIAS, BIAS));
  U.minv = _mm256_set1_epi64x(ws[506] & MASK52);
  i64 c = 0;
  u64 fl, gl;
  i64 n11 = -((i64)1 << 52), n12 = 0, n21 = 0, n22 = -((i64)1 << 52);
  for (int turn = 0; turn <= PASSES; turn++) {
    if (turn == PASSES) {
      upd_start(&U, &L, n11, n12, n21, n22);
      _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) upd_limb(&U, &L, j);
      _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) L.x[j] = U.nx[j];
      break;
    }
    {
      /* the low 64 bits of the next f and g, in scalar, from the low 128 bits of these and the matrix */
      u128 F = low128(&L, 0), G = low128(&L, 1);
      fl = (u64)(((u128)n11 * F + (u128)n12 * G) >> 52);
      gl = (u64)(((u128)n21 * F + (u128)n22 * G) >> 52);
    }
    /* group 1: 26 steps */
    u64 f0 = fl & ((1 << 26) - 1), g0 = gl & ((1 << 26) - 1);
    u64 fi = inv32(f0);
    u64 fh = fl >> 26, gh = gl >> 26;
    u64 gamma = (gh - g0 * fi * fh) & ((1 << 25) - 1);
    u64 A = 64 * f0, B = 128 * g0 + ((u64)1 << 60);
#define PIECE(k) do { { if ((k) == 0) upd_start(&U, &L, n11, n12, n21, n22); upd_limb(&U, &L, (k)); } } while (0)
    _Pragma("GCC unroll 32") for (int s = 0; s < 26; s++) {
      STEP(A, B, c);
      if (s % 3 == 1 && s < 24) PIECE(s / 3);
    }
    i64 F = (i64)A >> 6, G = (i64)B >> 7;
    i64 v1 = (F + ((i64)1 << 26)) >> 27, r1 = (G + ((i64)1 << 26)) >> 27;
    i64 f1 = F - (v1 << 27), g1 = G - (r1 << 27);
    i64 u1 = (int32_t)(uint32_t)((((u64)f1 << 26) - (u64)v1 * g0) * fi);
    i64 q1 = (int32_t)(uint32_t)((((u64)g1 << 26) - (u64)r1 * g0) * fi);
    /* hand-over: the next low bits */
    u64 f0b = ((u64)f1 + (u64)v1 * gamma) & ((1 << 25) - 1), g0b = ((u64)g1 + (u64)r1 * gamma) & ((1 << 25) - 1);
    u64 fib = inv32(f0b);
    A = 64 * f0b; B = 128 * g0b + ((u64)1 << 60);
    _Pragma("GCC unroll 32") for (int s = 0; s < 25; s++) {
      STEP(A, B, c);
    }
    for (int j = 0; j < 8; j++) L.x[j] = U.nx[j];
    F = (i64)A >> 6; G = (i64)B >> 7;
    i64 v2 = (F + ((i64)1 << 27)) >> 28, r2 = (G + ((i64)1 << 27)) >> 28;
    i64 f2 = F - (v2 << 28), g2 = G - (r2 << 28);
    i64 u2 = (int32_t)(uint32_t)((((u64)f2 << 25) - (u64)v2 * g0b) * fib);
    i64 q2 = (int32_t)(uint32_t)((((u64)g2 << 25) - (u64)r2 * g0b) * fib);
    /* M = M2 M1, N = -2 M */
    n11 = -2 * (u2 * u1 + v2 * q1); n12 = -2 * (u2 * v1 + v2 * r1);
    n21 = -2 * (q2 * u1 + r2 * q1); n22 = -2 * (q2 * v1 + r2 * r1);
  }
  /* f = ±1: the result is f d mod m, d in limbs with its top biased */
  u64 dl[8]; i64 sgn;
  _Pragma("GCC unroll 16") for (int j = 0; j < 8; j++) dl[j] = _mm256_extract_epi64(L.x[j], 2);
  { u64 f0 = _mm256_extract_epi64(L.x[0], 0); sgn = (f0 & 2) ? -1 : 0; /* f = 1: limb 0 is 1; f = -1: limbs all ones */ }
  /* d as a signed 448-bit integer in 7 words */
  i64 top = (i64)(dl[7] - BIAS);
  u64 w[7] = {0};
  _Pragma("GCC unroll 16") for (int j = 0; j < 7; j++) {
    int at = 52 * j, i = at >> 6, s = at & 63;
    w[i] |= dl[j] << s;
    if (s > 12) w[i + 1] |= dl[j] >> (64 - s);
  }
  { int at = 364, i = at >> 6, s = at & 63;  /* 5, 44 */
    w[i] |= (u64)top << s; w[i + 1] = (u64)(top >> (64 - s)); }
  /* negate if f = -1 */
  unsigned char cy = 0;
  _Pragma("GCC unroll 16") for (int i = 0; i < 7; i++) { u64 t = (w[i] ^ (u64)sgn); cy = _addcarry_u64(cy | (i == 0 ? (sgn & 1) : 0), t, 0, (unsigned long long *)&w[i]); }
  /* add 64 m so it is positive, then reduce: v < 2^391 */
  u64 m64[7] = {0};
  _Pragma("GCC unroll 16") for (int i = 0; i < 6; i++) m64[i] = m[i];
  {
    unsigned __int128 acc = 0; u64 cyw = 0;
    _Pragma("GCC unroll 16") for (int i = 0; i < 7; i++) { acc = (unsigned __int128)w[i] + ((unsigned __int128)m64[i] << 6) + cyw; w[i] = (u64)acc; cyw = (u64)(acc >> 64); }
  }
  /* subtract m while it fits: 7 times, from 64 m down, in constant time */
  _Pragma("GCC unroll 16") for (int k = 6; k >= 0; k--) {
    u64 s[7]; unsigned char b = 0;
    u64 mk[7]; u64 carry = 0;
    _Pragma("GCC unroll 16") for (int i = 0; i < 7; i++) { u64 v = m64[i]; mk[i] = (v << k) | (k ? carry >> (64 - k) : 0); carry = v; }
    _Pragma("GCC unroll 16") for (int i = 0; i < 7; i++) b = _subborrow_u64(b, w[i], mk[i], (unsigned long long *)&s[i]);
    u64 keep = (u64)0 - b; /* all ones if it went below zero */
    _Pragma("GCC unroll 16") for (int i = 0; i < 7; i++) w[i] = (w[i] & keep) | (s[i] & ~keep);
  }
  { u64 s[7]; unsigned char b = 0;
    _Pragma("GCC unroll 16") for (int i = 0; i < 7; i++) b = _subborrow_u64(b, w[i], m64[i], (unsigned long long *)&s[i]);
    u64 keep = (u64)0 - b; for (int i = 0; i < 7; i++) w[i] = (w[i] & keep) | (s[i] & ~keep); }
  /* times 2^-75, as vg_inv6: one Montgomery word, then 11 halvings */
  { u64 q = w[0] * ws[506]; unsigned __int128 acc = 0; u64 cyw = 0;
    _Pragma("GCC unroll 16") for (int i = 0; i < 6; i++) { acc = (unsigned __int128)q * m[i] + w[i] + cyw; w[i] = (u64)acc; cyw = (u64)(acc >> 64); }
    w[6] = cyw;   /* w/2^64 = w[1..6] < 2m */
    u64 s[6]; unsigned char b = 0;
    _Pragma("GCC unroll 16") for (int i = 0; i < 6; i++) b = _subborrow_u64(b, w[i + 1], m[i], (unsigned long long *)&s[i]);
    b = _subborrow_u64(b, 0, 0, (unsigned long long *)&q);
    u64 keep = (u64)0 - b;
    _Pragma("GCC unroll 16") for (int i = 0; i < 6; i++) w[i] = (w[i + 1] & keep) | (s[i] & ~keep); }
  _Pragma("GCC unroll 16") for (int k = 0; k < 11; k++) {
    u64 odd = (u64)0 - (w[0] & 1), t[6]; unsigned char cy = 0;
    _Pragma("GCC unroll 16") for (int i = 0; i < 6; i++) cy = _addcarry_u64(cy, w[i], m[i] & odd, (unsigned long long *)&t[i]);
    _Pragma("GCC unroll 16") for (int i = 0; i < 5; i++) w[i] = t[i] >> 1 | t[i + 1] << 63;
    w[5] = t[5] >> 1 | (u64)cy << 63;
  }
  _Pragma("GCC unroll 16") for (int i = 0; i < 6; i++) ws[182 + i] = w[i];
}

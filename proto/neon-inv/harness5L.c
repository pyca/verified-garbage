/* main, the scalar rewrite and the period-three NEON inversion at every word count, on a random prime of
   64 n bits (2^521 - 1 for n = 9): checked against OpenSSL, then timed, interleaved. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#ifdef __APPLE__
#include <sys/qos.h>
#endif
#include <openssl/bn.h>
void proto_unused(uint64_t *out, const uint64_t *x, const uint64_t *m, int nw, const uint64_t *start, uint64_t minv);
void proto_inv3L(uint64_t *out, const uint64_t *x, const uint64_t *m, int nw, const uint64_t *start, uint64_t minv);
void proto_inv3(uint64_t *out, const uint64_t *x, const uint64_t *m, int nw, const uint64_t *start, uint64_t minv);
void call_vg(void (*fn)(void), void *state);
#define D(n) void vg_inv##n(void), vg_inv##n##_new(void);
D(4) D(5) D(6) D(8) D(9)
static BN_CTX *ctx;
static void tobn(BIGNUM *b, const uint64_t *w, int nw) { unsigned char be[80]; for (int i = 0; i < nw; i++) for (int j = 0; j < 8; j++) be[8 * nw - 1 - 8 * i - j] = w[i] >> (8 * j); BN_bin2bn(be, 8 * nw, b); }
static void frombn(uint64_t *w, const BIGNUM *b, int nw) { unsigned char be[80]; BN_bn2binpad(b, be, 8 * nw); for (int i = 0; i < nw; i++) { w[i] = 0; for (int j = 0; j < 8; j++) w[i] |= (uint64_t)be[8 * nw - 1 - 8 * i - j] << (8 * j); } }
static uint64_t st[2] = {12345, 6789};
static uint64_t rnd(void) { uint64_t a = st[0], b = st[1]; st[0] = b; a ^= a << 23; st[1] = a ^ b ^ a >> 17 ^ b >> 26; return st[1] + b; }
static unsigned char state[16384] __attribute__((aligned(64)));
static const struct { int n, m, acc; void (*f[2])(void); } S[5] = {
  {4, 2568, 992, {vg_inv4, vg_inv4_new}}, {5, 3192, 1224, {vg_inv5, vg_inv5_new}}, {6, 3816, 1456, {vg_inv6, vg_inv6_new}},
  {8, 5104, 1920, {vg_inv8, vg_inv8_new}}, {9, 5728, 2152, {vg_inv9, vg_inv9_new}}};
static const uint64_t *M_, *K_[4]; static uint64_t MINV_; static int c;
static void run(int k, uint64_t *out, const uint64_t *x) {
  int n = S[c].n, z = 8 * n;
  if (k < 2) {
    unsigned char *p = state + S[c].m;
    memcpy(p, M_, z), memcpy(p + z, x, z), memcpy(p + 2 * z, K_[k], z), memcpy(p + 3 * z, &MINV_, 8);
    call_vg(S[c].f[k], state); memcpy(out, state + S[c].acc, z);
  } else (k == 2 ? proto_inv3 : proto_inv3L)(out, x, M_, n, K_[k], MINV_);
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmpd(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
int main(int argc, char **argv) {
#ifdef __APPLE__
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  ctx = BN_CTX_new();
  const char *who[4] = {"main", "scalar", "NEON unrolled", "NEON looped"};
  int checks = argc > 1 ? atoi(argv[1]) : 2000, C = argc > 2 ? atoi(argv[2]) : 2000, bad = 0;
  for (c = 0; c < 5; c++) {
    int n = S[c].n, z = 8 * n;
    BIGNUM *M = BN_new(), *R2 = BN_new(), *t = BN_new(), *u = BN_new(), *w64 = BN_new();
    uint64_t m[9], one[9] = {1}, x[9], a[9], kk[4][9];
    if (n == 9) BN_set_word(M, 1), BN_lshift(M, M, 521), BN_sub_word(M, 1); else BN_generate_prime_ex(M, 64 * n, 0, NULL, NULL, NULL);
    frombn(m, M, n); M_ = m;
    BN_set_word(R2, 1), BN_lshift(R2, R2, 128 * n), BN_mod(R2, R2, M, ctx);
    BN_set_word(w64, 1), BN_lshift(w64, w64, 64), BN_mod_inverse(t, M, w64, ctx), BN_sub(t, w64, t); MINV_ = BN_get_word(t);
    for (int k = 0; k < 4; k++) {
      memcpy(kk[k], one, z); K_[k] = kk[k]; run(k, a, one);
      tobn(t, a, n); BN_mod_inverse(u, t, M, ctx); BN_mod_mul(u, u, R2, M, ctx); frombn(kk[k], u, n);
    }
    int wrong[4] = {0};
    for (int i = 0; i < checks + 4; i++) {
      if (i < checks) { for (int j = 0; j < n; j++) x[j] = rnd(); tobn(t, x, n); BN_mod(t, t, M, ctx); }
      else { int q = i - checks; if (q < 3) BN_set_word(t, q); else BN_sub(t, M, BN_value_one()); }
      frombn(x, t, n);
      if (BN_is_zero(t)) BN_zero(u); else BN_mod_inverse(u, t, M, ctx), BN_mod_mul(u, u, R2, M, ctx);
      uint64_t want[9]; frombn(want, u, n);
      for (int k = 0; k < 4; k++) { run(k, a, x); wrong[k] += memcmp(a, want, z) != 0; }
    }
    enum { T = 41 }; double tt[4][T];
    for (int r = 0; r < T; r++) for (int k = 0; k < 4; k++) {
      double t0 = now(); for (int i = 0; i < C; i++) { run(k, a, x); x[0] ^= a[0] & 1; } tt[k][r] = (now() - t0) / C;
    }
    printf("RESULT n=%d checks=%d", n, checks + 4);
    for (int k = 0; k < 4; k++) { qsort(tt[k], T, 8, cmpd); printf("  %s %.0f ns (%d wrong)", who[k], tt[k][T / 2], wrong[k]); bad |= wrong[k]; }
    printf("\n");
  }
  return bad != 0;
}

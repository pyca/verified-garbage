/* Four P-384-size inversions side by side: main's vg_inv6, the other thread's vg_inv6_new, and the two NEON
   prototypes (half-delta, period-three). Each is checked against AWS-LC's BN (out = R²/x mod m) on
   P-384 p and n and brainpoolP384r1 p and q, then timed, interleaved. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#ifdef __APPLE__
#include <sys/qos.h>
#endif
#include <openssl/bn.h>
void proto_inv(uint64_t *out, const uint64_t *x, const uint64_t *m, int nw, const uint64_t *start, uint64_t minv);
void proto_inv3(uint64_t *out, const uint64_t *x, const uint64_t *m, int nw, const uint64_t *start, uint64_t minv);
void call_vg(void (*fn)(void), void *state);
void vg_inv6(void), vg_inv6_new(void);
static BN_CTX *ctx;
static void tobn(BIGNUM *b, const uint64_t *w, int nw) { unsigned char be[72]; for (int i = 0; i < nw; i++) for (int j = 0; j < 8; j++) be[8 * nw - 1 - 8 * i - j] = w[i] >> (8 * j); BN_bin2bn(be, 8 * nw, b); }
static void frombn(uint64_t *w, const BIGNUM *b, int nw) { unsigned char be[72]; BN_bn2binpad(b, be, 8 * nw); for (int i = 0; i < nw; i++) { w[i] = 0; for (int j = 0; j < 8; j++) w[i] |= (uint64_t)be[8 * nw - 1 - 8 * i - j] << (8 * j); } }
static uint64_t st[2] = {12345, 6789};
static uint64_t rnd(void) { uint64_t a = st[0], b = st[1]; st[0] = b; a ^= a << 23; st[1] = a ^ b ^ a >> 17 ^ b >> 26; return st[1] + b; }
static unsigned char state[16384] __attribute__((aligned(64)));
static const uint64_t MODS[4][6] = {
  {0xffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL, ~0ULL, ~0ULL, ~0ULL},
  {0xecec196accc52973ULL, 0x581a0db248b0a77aULL, 0xc7634d81f4372ddfULL, ~0ULL, ~0ULL, ~0ULL},
  {0x874700133107ec53ULL, 0xacd3a729901d1a71ULL, 0x12b1da197fb71123ULL, 0x152f7109ed5456b4ULL, 0x0f5d6f7e50e641dfULL, 0x8cb91e82a3386d28ULL},
  {0x3b883202e9046565ULL, 0xcf3ab6af6b7fc310ULL, 0x1f166e6cac0425a7ULL, 0x152f7109ed5456b3ULL, 0x0f5d6f7e50e641dfULL, 0x8cb91e82a3386d28ULL}};
static const char *NAMES[4] = {"P-384 p", "P-384 n", "brainpoolP384r1 p", "brainpoolP384r1 q"};
static const uint64_t *M_, *K_[4]; static uint64_t MINV_;
static void run(int k, uint64_t *out, const uint64_t *x) {
  if (k < 2) {
    memcpy(state + 3816, M_, 48), memcpy(state + 3864, x, 48), memcpy(state + 3912, K_[k], 48), memcpy(state + 3960, &MINV_, 8);
    call_vg(k ? vg_inv6_new : vg_inv6, state); memcpy(out, state + 1456, 48);
  } else (k == 2 ? proto_inv : proto_inv3)(out, x, M_, 6, K_[k], MINV_);
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmpd(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
int main(int argc, char **argv) {
#ifdef __APPLE__
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  ctx = BN_CTX_new();
  const char *who[4] = {"main vg_inv6", "vg_inv6_new (scalar)", "NEON half-delta", "NEON period-three"};
  int checks = argc > 1 ? atoi(argv[1]) : 5000, bad = 0;
  for (int c = 0; c < 4; c++) {
    BIGNUM *M = BN_new(), *R2 = BN_new(), *t = BN_new(), *u = BN_new(), *w64 = BN_new();
    uint64_t m[6], one[6] = {1}, x[6], a[6], kk[4][6];
    memcpy(m, MODS[c], 48); tobn(M, m, 6); M_ = m;
    BN_set_word(R2, 1), BN_lshift(R2, R2, 768), BN_mod(R2, R2, M, ctx);
    BN_set_word(w64, 1), BN_lshift(w64, w64, 64), BN_mod_inverse(t, M, w64, ctx), BN_sub(t, w64, t); MINV_ = BN_get_word(t);
    for (int k = 0; k < 4; k++) { /* calibrate: constant 1 on x = 1 gives K; the right constant is R²/K */
      memcpy(kk[k], one, 48); K_[k] = kk[k]; run(k, a, one);
      tobn(t, a, 6); BN_mod_inverse(u, t, M, ctx); BN_mod_mul(u, u, R2, M, ctx); frombn(kk[k], u, 6);
    }
    int wrong[4] = {0};
    for (int i = 0; i < checks + 4; i++) {
      if (i < checks) { for (int j = 0; j < 6; j++) x[j] = rnd(); tobn(t, x, 6); BN_mod(t, t, M, ctx); frombn(x, t, 6); }
      else { int z = i - checks; if (z < 3) BN_set_word(t, z); else BN_sub(t, M, BN_value_one()); frombn(x, t, 6); }
      tobn(t, x, 6);
      if (BN_is_zero(t)) BN_zero(u); else BN_mod_inverse(u, t, M, ctx), BN_mod_mul(u, u, R2, M, ctx);
      uint64_t want[6]; frombn(want, u, 6);
      for (int k = 0; k < 4; k++) { run(k, a, x); wrong[k] += memcmp(a, want, 48) != 0; }
    }
    tobn(t, m, 6); printf("[prime %d] ", BN_is_prime_ex(M, 40, ctx, NULL));
    printf("%s: %d inputs (and 0, 1, 2, m-1) wrong:", NAMES[c], checks + 4);
    for (int k = 0; k < 4; k++) printf(" %s %d%s", who[k], wrong[k], k < 3 ? "," : "\n"), bad |= wrong[k];
    enum { T = 41, C = 2000 }; double tt[4][T];
    for (int r = 0; r < T; r++) for (int k = 0; k < 4; k++) {
      double t0 = now(); for (int i = 0; i < C; i++) { run(k, a, x); x[0] ^= a[0] & 1; } tt[k][r] = (now() - t0) / C;
    }
    printf("  ns (median of %d):", T);
    for (int k = 0; k < 4; k++) { qsort(tt[k], T, 8, cmpd); printf(" %s %.0f%s", who[k], tt[k][T / 2], k < 3 ? "," : "\n"); }
  }
  return bad;
}

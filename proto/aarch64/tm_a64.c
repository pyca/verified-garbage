/* bench/ only: AArch64 harness. Bit-exactness of inva64 against main's AArch64 vg_inv6 on 20,000 inputs mod p-384 and
 * mod n-384 (x = 1, 2, 0, m - 1 among them), then best-of-N timing with cntvct_el0 (and the cycle counter if user
 * access is enabled). Under QEMU the timing is meaningless; only the correctness line counts. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
void inva64(uint64_t *ws); void vg_inv6(uint64_t *ws);
static uint64_t a[1024], b[1024], k0[1024];
static uint64_t s = 88172645463325252ULL;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static const uint64_t P[6] = {0xffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL, ~0ULL, ~0ULL, ~0ULL};
static const uint64_t N[6] = {0xecec196accc52973ULL, 0x581a0db248b0a77aULL, 0xc7634d81f4372ddfULL, ~0ULL, ~0ULL, ~0ULL};
enum { M = 477, X = 483, S = 489, MINV = 495, R = 182 };
static void setup(uint64_t *w, int t) {
  const uint64_t *m = (t & 1) ? N : P;
  memset(w, 0, 8192);
  for (int i = 0; i < 6; i++) { w[M + i] = m[i]; w[X + i] = rnd(); w[S + i] = rnd(); }
  w[X + 5] >>= 1; w[S + 5] >>= 1;
  if (t < 4) { memset(w + X, 0, 48); w[X] = t < 2 ? 1 : 2; }
  if (t >= 4 && t < 6) memset(w + X, 0, 48);
  if (t >= 6 && t < 8) { for (int i = 0; i < 6; i++) w[X + i] = m[i]; w[X] -= 1; }
  uint64_t inv = 1; for (int k = 0; k < 6; k++) inv *= 2 - m[0] * inv;
  w[MINV] = -inv;
}
static inline uint64_t ticks(void) { uint64_t v; __asm__ volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(v)); return v; }
static uint64_t freq(void) { uint64_t v; __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(v)); return v; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
int main(int argc, char **argv) {
  int bad = 0;
  for (int t = 0; t < 20000; t++) {
    setup(a, t); memcpy(b, a, sizeof a);
    vg_inv6(a); inva64(b);
    if (memcmp(a + R, b + R, 48)) { if (bad < 5) printf("differs at %d\n", t); bad++; }
  }
  printf("20000 cases, %d differ\n", bad);
  if (argc > 1 && !strcmp(argv[1], "-c")) return bad != 0;
  setup(k0, 9);
  uint64_t b1 = ~0ULL, b2 = ~0ULL;
  for (int r = 0; r < 20000; r++) {
    memcpy(a, k0, sizeof a); uint64_t t0 = ticks(); vg_inv6(a); t0 = ticks() - t0; if (t0 < b1) b1 = t0;
    memcpy(b, k0, sizeof b); t0 = ticks(); inva64(b); t0 = ticks() - t0; if (t0 < b2) b2 = t0;
  }
  printf("cntvct (%llu Hz): vg_inv6 %llu, inva64 %llu, %+.1f%%\n", (unsigned long long)freq(),
         (unsigned long long)b1, (unsigned long long)b2, 100.0 * ((double)b2 / b1 - 1));
  double n1 = 1e9, n2 = 1e9;  /* best of batches of 1000, in ns per call */
  for (int r = 0; r < 50; r++) {
    double t0 = now(); for (int i = 0; i < 1000; i++) vg_inv6(a); t0 = (now() - t0) * 1e6; if (t0 < n1) n1 = t0;
    t0 = now(); for (int i = 0; i < 1000; i++) inva64(b); t0 = (now() - t0) * 1e6; if (t0 < n2) n2 = t0;
  }
  printf("clock_gettime: vg_inv6 %.0f ns, inva64 %.0f ns, %+.1f%%\n", n1, n2, 100.0 * (n2 / n1 - 1));
}

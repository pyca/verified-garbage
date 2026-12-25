/* Prototype harness: vg_inv6_new against vg_inv6_old, bit for bit, then timing. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
void vg_inv6_old(uint64_t *ws); void vg_inv6_new(uint64_t *ws); void inva64s(uint64_t *ws); void vg_inv6_pipe(uint64_t *ws);
static uint64_t c[1024] __attribute__((aligned(64))), d2[1024] __attribute__((aligned(64)));
static uint64_t a[1024] __attribute__((aligned(64))), b[1024] __attribute__((aligned(64))), k0[1024];
static uint64_t s = 88172645463325252ULL;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static const uint64_t MODS[4][6] = {
  {0xffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL, ~0ULL, ~0ULL, ~0ULL},           /* P-384 p */
  {0xecec196accc52973ULL, 0x581a0db248b0a77aULL, 0xc7634d81f4372ddfULL, ~0ULL, ~0ULL, ~0ULL},    /* P-384 n */
  {0x874700133107ec53ULL, 0x7a2ba51e8a33b9dcULL, 0x152f71ca19bdde1aULL, 0x0f5a3cb1d89a4ad3ULL,   /* bp384 p */
   0xb4a1b2dc7a6dde72ULL, 0x8cb91e82a3386d28ULL},
  {0x3b883202e9046565ULL, 0xcf3ab6af6b7fc310ULL, 0x1f166e6cac0425a7ULL, 0x0f5a3cb1d89a4ad2ULL,   /* bp384 q */
   0xb4a1b2dc7a6dde72ULL, 0x8cb91e82a3386d28ULL}};
enum { M = 477, X = 483, S = 489, MINV = 495, R = 182 };
static void below(uint64_t *w, const uint64_t *m) { for (int i = 0; i < 6; i++) w[i] = rnd(); w[5] = rnd() % m[5]; }
static void setup(uint64_t *w, int t) {
  const uint64_t *m = MODS[t & 3];
  memset(w, 0, 8192);
  for (int i = 0; i < 6; i++) w[M + i] = m[i];
  below(w + X, m); below(w + S, m);
  if (t < 8) { memset(w + X, 0, 48); w[X] = t < 4 ? 1 : 2; }
  else if (t < 12) memset(w + X, 0, 48);
  else if (t < 16) { for (int i = 0; i < 6; i++) w[X + i] = m[i]; w[X] -= 1; }
  else if (t < 20) { for (int i = 0; i < 6; i++) w[S + i] = m[i]; w[S] -= 1; }
  uint64_t inv = 1; for (int k = 0; k < 6; k++) inv *= 2 - m[0] * inv;
  w[MINV] = -inv;
}
static inline uint64_t ticks(void) { uint64_t v; __asm__ volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(v)); return v; }
static uint64_t freq(void) { uint64_t v; __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(v)); return v; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
int main(int argc, char **argv) {
  int bad = 0, n = 40000;
  for (int t = 0; t < n; t++) {
    setup(a, t); memcpy(b, a, sizeof a);
    memcpy(c, a, sizeof a); memcpy(d2, a, sizeof a); vg_inv6_old(a); vg_inv6_new(b); inva64s(c); vg_inv6_pipe(d2);
    if (memcmp(a + R, d2 + R, 48)) { if (bad < 5) printf("pipe differs at %d\n", t); bad++; }
    if (memcmp(a + R, b + R, 48)) { if (bad < 5) printf("new differs at %d\n", t); bad++; }
    if ((t & 3) < 2 && memcmp(a + R, c + R, 48)) { if (bad < 5) printf("handover differs at %d\n", t); bad++; }
  }
  printf("%d cases, %d differ\n", n, bad);
  if (bad || (argc > 1 && !strcmp(argv[1], "-c"))) return bad != 0;
  setup(k0, 99);
  void (*fn[4])(uint64_t *) = {vg_inv6_old, vg_inv6_new, inva64s, vg_inv6_pipe};
  const char *nm[4] = {"main vg_inv6", "new vg_inv6", "handover prototype", "new, pipelined"};
  uint64_t bt[4] = {~0ULL, ~0ULL, ~0ULL, ~0ULL}; double bn[4] = {1e9, 1e9, 1e9, 1e9};
  for (int r = 0; r < 30000; r++) for (int k = 0; k < 4; k++) {
    memcpy(a, k0, sizeof a); uint64_t t0 = ticks(); fn[k](a); t0 = ticks() - t0; if (t0 < bt[k]) bt[k] = t0; }
  for (int r = 0; r < 200; r++) for (int k = 0; k < 4; k++) {
    memcpy(a, k0, sizeof a); double t0 = now(); for (int i = 0; i < 500; i++) fn[k](a);
    t0 = (now() - t0) * 2e6; if (t0 < bn[k]) bn[k] = t0; }
  printf("timer %llu Hz\n", (unsigned long long)freq());
  for (int k = 0; k < 4; k++)
    printf("%-20s %6.0f ns/call (%+.1f%%)  best single %llu ticks\n", nm[k], bn[k], 100.0 * (bn[k] / bn[0] - 1), (unsigned long long)bt[k]);
}

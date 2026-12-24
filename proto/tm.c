#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <x86intrin.h>
void inv52(uint64_t *ws); void vg_inv6(uint64_t *ws);
static uint64_t a[1024], b[1024], k0[1024];
static uint64_t s = 88172645463325252ULL;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static const uint64_t P[6] = {0xffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL, ~0ULL, ~0ULL, ~0ULL};
static const uint64_t N[6] = {0xecec196accc52973ULL, 0x581a0db248b0a77aULL, 0xc7634d81f4372ddfULL, ~0ULL, ~0ULL, ~0ULL};
static void setup(uint64_t *w, int t) {
  const uint64_t *m = (t & 1) ? N : P;
  memset(w, 0, 8192);
  for (int i = 0; i < 6; i++) { w[110 + i] = m[i]; w[116 + i] = rnd(); w[188 + i] = rnd(); }
  w[121] >>= 1; w[193] >>= 1;
  if (t < 4) { memset(w + 116, 0, 48); w[116] = t < 2 ? 1 : 2; }
  if (t >= 4 && t < 6) memset(w + 116, 0, 48);
  if (t >= 6 && t < 8) { for (int i = 0; i < 6; i++) w[116 + i] = m[i]; w[116] -= 1; }
  uint64_t inv = 1; for (int k = 0; k < 6; k++) inv *= 2 - m[0] * inv;
  w[506] = -inv;
}
int main(void) {
  int bad = 0;
  for (int t = 0; t < 20000; t++) {           /* correctness: bit-exact with vg_inv6, mod p and mod n */
    setup(a, t); memcpy(b, a, sizeof a);
    vg_inv6(a); inv52(b);
    if (memcmp(a + 182, b + 182, 48)) bad++;
  }
  printf("20000 cases, %d differ\n", bad);
  setup(k0, 9);
  uint64_t b1 = ~0ULL, b2 = ~0ULL;
  for (int r = 0; r < 20000; r++) {           /* interleaved, best of N, TSC */
    memcpy(a, k0, sizeof a); uint64_t t0 = __rdtsc(); vg_inv6(a); t0 = __rdtsc() - t0; if (t0 < b1) b1 = t0;
    memcpy(b, k0, sizeof b); t0 = __rdtsc(); inv52(b); t0 = __rdtsc() - t0; if (t0 < b2) b2 = t0;
  }
  printf("vg_inv6 %llu TSC, inv52 %llu TSC, %+.1f%%\n", (unsigned long long)b1, (unsigned long long)b2, 100.0 * ((double)b2 / b1 - 1));
}

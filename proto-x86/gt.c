#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#define static
#include "/home/user/verified-garbage/proto-x86/inv28.c"
#undef static
int main(void) {
  uint64_t s = 88172645463325252ull; long bad = 0;
  for (long it = 0; it < 20000000; it++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    u32 fl = ((u32)s | 1) & 0xfffffff, gl = (u32)(s >> 32) & 0xfffffff;
    if (it % 4 == 1) gl = 0; if (it % 8 == 3) gl = fl;   /* extremes */
    i32 c = (i32)((s >> 20) % 61) - 30; if (it % 16 == 5) c = -900; if (it % 16 == 7) c = 900;
    i32 c1 = c, t[4];
    group(fl, gl, &c1, t);
    /* reference: K divsteps on 64-bit ints with matrix */
    int64_t f = fl & 0x3fff, g = gl & 0x3fff, u = 1, v = 0, q = 0, r = 1, cc = c;
    for (int k = 0; k < K; k++) {
      if (cc >= 0 && (g & 1)) { int64_t nf = g, ng = (g - f) / 2, nu = 2*q, nv = 2*r, nq = q - u, nr = r - v; f = nf; g = ng; u = nu; v = nv; q = nq; r = nr; cc = -cc; }
      else { int64_t b = g & 1; g = (g + b * f) / 2; q = q + b * u; r = r + b * v; u *= 2; v *= 2; cc++; }
    }
    if (u != t[0] || v != t[1] || q != t[2] || r != t[3] || cc != c1) { if (bad++ < 5) printf("bad %x %x %d\n", fl, gl, c); }
  }
  printf("bad %ld\n", bad);
}

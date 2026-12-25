/* bench/ only: the prototype inversions against the generated ones (vg_p384_inv_mod_p / _n), under QEMU. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "consts.h"
typedef uint64_t u64;
void ref_inv_p(u64 *ws), ref_inv_n(u64 *ws), vgproto_inv_p(u64 *ws), vgproto_inv_n(u64 *ws);
static u64 st = 0x9e3779b97f4a7c15ull;
static u64 rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static int geq(const u64 *a, const u64 *b) { for (int i = 5; i >= 0; i--) if (a[i] != b[i]) return a[i] > b[i]; return 1; }
static void sub(u64 *a, const u64 *b) { u64 br = 0; for (int i = 0; i < 6; i++) { u64 t = a[i] - b[i] - br; br = (a[i] < b[i]) || (a[i] - b[i] < br); a[i] = t; } }
/* R mod m = 2^384 - m */
static void rmod(u64 *o, const u64 *m) { u64 z[6] = {0}; memcpy(o, z, 48); sub(o, m); }
static _Alignas(64) u64 ws1[1024], ws2[1024];
int main(int argc, char **argv) {
  int count = argc > 1 ? atoi(argv[1]) : 20000, bad = 0, verbose = argc > 2;
  static const u64 mp[6] = M64_P, mn[6] = M64_N;
  for (int which = 0; which < 2; which++) {
    const u64 *m = which ? mn : mp;
    int in = which ? 1024 / 8 : 832 / 8, one = which ? 1792 / 8 : 304 / 8;
    for (int k = 0; k < count; k++) {
      u64 x[6];
      if (k < 4) { memset(x, 0, 48); if (k < 3) x[0] = k; else { memcpy(x, m, 48); x[0] -= 1; } }
      else { for (int i = 0; i < 6; i++) x[i] = rnd(); if (k & 1) x[k % 6] = 0; if (k % 7 == 0) x[5] >>= (k % 50); while (geq(x, m)) sub(x, m); }
      for (int i = 0; i < 1024; i++) ws1[i] = ws2[i] = rnd();
      rmod(ws1 + one, m); rmod(ws2 + one, m);
      memcpy(ws1 + in, x, 48); memcpy(ws2 + in, x, 48);
      if (which) { ref_inv_n(ws1); vgproto_inv_n(ws2); } else { ref_inv_p(ws1); vgproto_inv_p(ws2); }
      if (memcmp(ws1 + 182, ws2 + 182, 48)) {
        if (bad++ < 5) { printf("mismatch %c k=%d\n x  ", "pn"[which], k);
          for (int i = 5; i >= 0; i--) printf("%016llx", (unsigned long long)x[i]); printf("\n ref ");
          for (int i = 5; i >= 0; i--) printf("%016llx", (unsigned long long)ws1[182 + i]); printf("\n new ");
          for (int i = 5; i >= 0; i--) printf("%016llx", (unsigned long long)ws2[182 + i]); printf("\n"); }
      } else if (verbose && k < 6) {
        printf("%c ", "pn"[which]); for (int i = 5; i >= 0; i--) printf("%016llx", (unsigned long long)x[i]); printf(" ");
        for (int i = 5; i >= 0; i--) printf("%016llx", (unsigned long long)ws2[182 + i]); printf("\n");
      }
    }
  }
  printf("%d inputs mod p and mod n each, %d mismatches\n", count, bad);
  return bad != 0;
}

#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include "lad.h"
typedef uint32_t u32;
extern void vg_p384_mul_mod_p(u32 *ws, u32 out, u32 a, u32 b);
extern void vg_p384_mul_mod_n(u32 *ws, u32 out, u32 a, u32 b);
void proto_inv(u32 *out, const u32 *x, int which);
void vg_proto_inv_p384_p(u32 *ws);
void vg_proto_inv_p384_n(u32 *ws);
static u32 ws[2048] __attribute__((aligned(64)));
/* the generated code's ladder: acc at 1456, tmp at 1504, x at 832 (p) or 1840 (n) */
static void ladder(int which, const u32 *x, u32 *out) {
  void (*mul)(u32 *, u32, u32, u32) = which ? vg_p384_mul_mod_n : vg_p384_mul_mod_p;
  const u32 *rm = which ? RM_n : RM_p, *e = which ? E_n : E_p;
  u32 xo = which ? 1840 : 832;
  memcpy((char *)ws + xo, x, 48); memcpy((char *)ws + 1456, rm, 48);
  for (int i = 383; i >= 0; i--) {
    mul(ws, 1456, 1456, 1456);
    mul(ws, 1504, 1456, xo);
    if ((e[i / 32] >> (i % 32)) & 1) memcpy((char *)ws + 1456, (char *)ws + 1504, 48);
  }
  memcpy(out, (char *)ws + 1456, 48);
}
static void hex2w(const char *h, u32 *w) {
  for (int i = 0; i < 12; i++) { char b[9]; memcpy(b, h + 8 * (11 - i), 8); b[8] = 0; w[i] = strtoul(b, 0, 16); }
}
int main(int argc, char **argv) {
  FILE *fp = fopen(argv[1], "r"); int which; char xs[100], ys[100]; long n = 0, bad = 0;
  int noladder = argc > 2;
  while (fscanf(fp, "%d %96s %96s", &which, xs, ys) == 3) {
    u32 x[12], y[12], a[12], b[12];
    hex2w(xs, x); hex2w(ys, y);
    proto_inv(a, x, which);
    /* also through the workspace entry points */
    memset(ws, 0x5a, sizeof ws);
    memcpy((char *)ws + (which ? 1840 : 832), x, 48);
    (which ? vg_proto_inv_p384_n : vg_proto_inv_p384_p)(ws);
    memcpy(b, (char *)ws + 1456, 48);
    int ok = !memcmp(a, y, 48) && !memcmp(b, y, 48);
    if (!noladder) { u32 l[12]; ladder(which, x, l); ok &= !memcmp(l, y, 48); }
    if (!ok) { if (bad < 5) printf("mismatch %d %s\n", which, xs); bad++; }
    n++;
  }
  printf("%ld inputs, %ld mismatches\n", n, bad);
  return bad != 0;
}

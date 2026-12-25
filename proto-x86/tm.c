#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <x86intrin.h>
typedef uint32_t u32;
#include "lad.h"
extern void vg_p384_mul_mod_p(u32 *ws, u32 out, u32 a, u32 b);
void vg_proto_inv_p384_p(u32 *ws);
static u32 ws[2048] __attribute__((aligned(64)));
int main(void) {
  for (int i = 0; i < 12; i++) ws[208 + i] = 0x12345678u * (i + 1);
  uint64_t best = ~0ull;
  for (int r = 0; r < 2000; r++) { uint64_t t = __rdtsc(); vg_proto_inv_p384_p(ws); t = __rdtsc() - t; if (t < best) best = t; }
  printf("proto: %llu ticks\n", (unsigned long long)best);
  best = ~0ull;
  for (int r = 0; r < 20; r++) {
    memcpy((char *)ws + 1456, RM_p, 48);
    uint64_t t = __rdtsc();
    for (int i = 383; i >= 0; i--) { vg_p384_mul_mod_p(ws, 1456, 1456, 1456); vg_p384_mul_mod_p(ws, 1504, 1456, 832);
      u32 m = -((E_p[i / 32] >> (i % 32)) & 1); for (int k = 0; k < 12; k++) ws[364 + k] = (ws[364 + k] & ~m) | (ws[376 + k] & m); }
    t = __rdtsc() - t; if (t < best) best = t;
  }
  printf("ladder: %llu ticks\n", (unsigned long long)best);
}

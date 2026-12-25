/* bench/ only: calls one function once, for a QEMU instruction trace (trace.py). */
#include <stdint.h>
#include <string.h>
void inva64(uint64_t *ws); void vg_inv6(uint64_t *ws);
static uint64_t a[1024];
int main(int argc, char **argv) {
  static const uint64_t P[6] = {0xffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL, ~0ULL, ~0ULL, ~0ULL};
  for (int i = 0; i < 6; i++) { a[477 + i] = P[i]; a[483 + i] = 0x9e3779b97f4a7c15ULL * (i + 1); a[489 + i] = 0x6a09e667f3bcc908ULL * (i + 3); }
  a[488] >>= 1; a[494] >>= 1;
  uint64_t inv = 1; for (int k = 0; k < 6; k++) inv *= 2 - P[0] * inv; a[495] = -inv;
  if (argc > 1) inva64(a); else vg_inv6(a);
  return (int)a[182] & 1;
}

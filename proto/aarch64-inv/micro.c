#include <stdio.h>
#include <stdint.h>
#include <time.h>
uint64_t cal(uint64_t); void steps15(uint64_t); void steps15old(uint64_t);
void vg_divsteps59_new(void); void vg_divsteps59_old(void);
void ds15(uint64_t *ws);
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static double best(void (*f)(uint64_t), uint64_t n) { double b = 1e9; for (int r = 0; r < 30; r++) { double t = now(); f(n); t = now() - t; if (t < b) b = t; } return b; }
static void calw(uint64_t n) { cal(n); }
int main(void) {
  double c = best(calw, 20000) / (20000.0 * 1000); /* seconds per cycle */
  printf("clock %.2f GHz\n", 1e-9 / c);
  printf("new step: %.2f cycles\n", best(steps15, 20000) / (20000.0 * 15) / c);
  printf("old step: %.2f cycles\n", best(steps15old, 20000) / (20000.0 * 15) / c);
  static uint64_t ws[8] = {0x123456789abcdef1ULL, 0x0fedcba987654321ULL};
  double b = 1e9; for (int r = 0; r < 300; r++) { double t = now(); for (int i = 0; i < 100; i++) ds15(ws); t = now() - t; if (t < b) b = t; }
  printf("new divsteps59 call: %.0f cycles\n", b / 1500 / c);
}

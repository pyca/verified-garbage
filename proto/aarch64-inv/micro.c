#include <stdio.h>
#include <stdint.h>
#include <time.h>
uint64_t cal(uint64_t);
#define V(x) void st_##x(uint64_t);
V(A) V(B) V(C) V(D) V(E) V(H) V(I)
void ds15(uint64_t *ws);
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static double best(void (*f)(uint64_t), uint64_t n) { double b = 1e9; for (int r = 0; r < 30; r++) { double t = now(); f(n); t = now() - t; if (t < b) b = t; } return b; }
static void calw(uint64_t n) { cal(n); }
int main(void) {
  double c = best(calw, 20000) / (20000.0 * 1000);
  printf("clock %.2f GHz\n", 1e-9 / c);
  struct { const char *n; void (*f)(uint64_t); } v[] = {{"A new11", st_A}, {"B main13", st_B}, {"C 12 d2", st_C}, {"D 12 early", st_D},
    {"E 11 fcsel", st_E}, {"H 12 presel", st_H}, {"I 13 regmask", st_I}};
  for (int i = 0; i < 7; i++) printf("step %-14s %.2f cycles\n", v[i].n, best(v[i].f, 20000) / (20000.0 * 15) / c);
  static uint64_t ws[8] = {0x123456789abcdef1ULL, 0x0fedcba987654321ULL};
  double b = 1e9; for (int r = 0; r < 300; r++) { double t = now(); for (int i = 0; i < 100; i++) ds15(ws); t = now() - t; if (t < b) b = t; }
  printf("new divsteps59 call: %.0f cycles\n", b / 1500 / c);
}

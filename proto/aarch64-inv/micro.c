#include <stdio.h>
#include <stdint.h>
#include <time.h>
uint64_t cal(uint64_t);
#define V(x) void st_##x(uint64_t);
V(A) V(B) V(C) V(D) V(E) V(H) V(I) V(F) V(G) V(F2)
void ds15(uint64_t *ws);
void lat_csel(uint64_t);
void lat_tst_csel(uint64_t);
void lat_tst_ccmp_csel(uint64_t);
void lat_ccmpreg_csel(uint64_t);
void lat_cmp_csel(uint64_t);
void lat_add_csel(uint64_t);
void lat_tst_csneg(uint64_t);
void lat_ccmp_csneg_add(uint64_t);
void lat_ccmp_csneg(uint64_t);

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static double best(void (*f)(uint64_t), uint64_t n) { double b = 1e9; for (int r = 0; r < 30; r++) { double t = now(); f(n); t = now() - t; if (t < b) b = t; } return b; }
static void calw(uint64_t n) { cal(n); }
int main(void) {
  double c = best(calw, 20000) / (20000.0 * 1000);
  printf("clock %.2f GHz\n", 1e-9 / c);
  struct { const char *n; void (*f)(uint64_t); } v[] = {{"A new11", st_A}, {"B main13", st_B}, {"C 12 d2", st_C}, {"D 12 early", st_D},
    {"E 11 fcsel", st_E}, {"H 12 presel", st_H}, {"I 13 regmask", st_I}, {"F 11 e", st_F}, {"G 10 e fcsel", st_G}, {"F2 11 e reord", st_F2}};
  for (int i = 0; i < 10; i++) printf("step %-14s %.2f cycles\n", v[i].n, best(v[i].f, 20000) / (20000.0 * 15) / c);
  struct { const char *n; void (*f)(uint64_t); } l[] = {{"csel", lat_csel}, {"tst_csel", lat_tst_csel}, {"tst_ccmp_csel", lat_tst_ccmp_csel}, {"ccmpreg_csel", lat_ccmpreg_csel}, {"cmp_csel", lat_cmp_csel}, {"add_csel", lat_add_csel}, {"tst_csneg", lat_tst_csneg}, {"ccmp_csneg_add", lat_ccmp_csneg_add}, {"ccmp_csneg", lat_ccmp_csneg}};
  for (int i = 0; i < 9; i++) printf("chain %-16s %.2f cycles\n", l[i].n, best(l[i].f, 20000) / (20000.0 * 100) / c);
  static uint64_t ws[8] = {0x123456789abcdef1ULL, 0x0fedcba987654321ULL};
  double b = 1e9; for (int r = 0; r < 300; r++) { double t = now(); for (int i = 0; i < 100; i++) ds15(ws); t = now() - t; if (t < b) b = t; }
  printf("new divsteps59 call: %.0f cycles\n", b / 1500 / c);
}

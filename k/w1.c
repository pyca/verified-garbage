
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef void fn(uint64_t *);
static inline uint64_t now(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t) :: "memory"); return t; }
static __attribute__((noinline)) void chain(uint64_t n) { uint64_t a = 1, b = 3;
  __asm__ volatile(".p2align 6; 1: .rept 80; add %0, %0, %2; .endr; subs %1, %1, 1; b.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc"); }
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }
double timed(fn *f, uint64_t *s, int reps) {
  enum { N = 41 }; double t[N], c[N];
  for (int i = 0; i < N; i++) { uint64_t a = now(); chain(2000); uint64_t b = now(); for (int k = 0; k < reps; k++) f(s); uint64_t d = now(); c[i] = b - a; t[i] = d - b; }
  qsort(t, N, sizeof *t, less); qsort(c, N, sizeof *c, less);
  return t[N / 4] / c[N / 4] * 160000 / reps; }
#include <string.h>
static uint8_t B[]={9,56,35,60,255,158,72,64,60,103,82,63,129,99,58,207,71,113,92,69,251,10,241,227,236,0,123,27,225,131,2,148,141,4,153,157,84,185,105,60,150,28,173,188,183,235,183,13,4,161,125,37,183,219,223,246,245,166,203,219,121,28,60,58,59,229,29,126,195,236,191,84,214,226,152,116,227,100,121,90,151,240,95,51,69,171,102,132,143,5,192,79,100,158,220,159,12,196,125,143,175,112,243,157,197,178,242,82,12,117,28,80,107,23,146,190,32,186,14,255,177,228,249,168,40,139,112,199,98,143,238,234,58,116,199,176,209,143,200,254,252,1,40,208,5},O[48];static uint64_t S[1024] __attribute__((aligned(64)));
unsigned vg_ecdh_p384_main(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);static void g_main(uint64_t*a){vg_ecdh_p384_main(O,B,B+48,S);}
unsigned vg_ecdh_p384_q0(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);static void g_q0(uint64_t*a){vg_ecdh_p384_q0(O,B,B+48,S);}
unsigned vg_ecdh_p384_q3(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);static void g_q3(uint64_t*a){vg_ecdh_p384_q3(O,B,B+48,S);}
int main(){for(int r=0;r<2;r++){printf("T main %.0f\n",timed(g_main,S,10));printf("T q0 %.0f\n",timed(g_q0,S,10));printf("T q3 %.0f\n",timed(g_q3,S,10));}}

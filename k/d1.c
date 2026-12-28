#include <string.h>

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

void f0(uint64_t*);
void f1(uint64_t*);
void f2(uint64_t*);
void f3(uint64_t*);
void f4(uint64_t*);
void f5(uint64_t*);
void f6(uint64_t*);
void f7(uint64_t*);
void f8(uint64_t*);
void f9(uint64_t*);
void f10(uint64_t*);
void f11(uint64_t*);
void f12(uint64_t*);
void f13(uint64_t*);
void f14(uint64_t*);
void f15(uint64_t*);
void f16(uint64_t*);
static struct{const char*n;fn*f;}T[]={{"old1891",f0},{"l0a0+0_1622",f1},{"l0a0+1_1596",f2},{"l0a0+2_1579",f3},{"l0a0+3_1558",f4},{"l1a4+0_1637",f5},{"l1a4+1_1618",f6},{"l1a4+2_1594",f7},{"l1a4+3_1574",f8},{"l3a10+0_1686",f9},{"l3a10+1_1652",f10},{"l3a10+2_1631",f11},{"l3a10+3_1607",f12},{"l6a20+0_1736",f13},{"l6a20+1_1710",f14},{"l6a20+2_1674",f15},{"l6a20+3_1642",f16}};
int main(){static uint64_t a[600] __attribute__((aligned(64)));for(int r=0;r<2;r++)for(unsigned i=0;i<sizeof T/sizeof*T;i++){for(int k=0;k<600;k++)a[k]=0x123456789abcdefull*(k+1);printf("T %s %.1f\n",T[i].n,timed(T[i].f,a,40)/50);}}

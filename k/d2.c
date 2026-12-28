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
void f17(uint64_t*);
void f18(uint64_t*);
void f19(uint64_t*);
void f20(uint64_t*);
static struct{const char*n;fn*f;}T[]={{"old",f0},{"extl0a0+0_1622",f1},{"extl0a0+3_1558",f2},{"extl1a4+0_1637",f3},{"extl1a4+3_1574",f4},{"extl3a10+0_1686",f5},{"extl3a10+3_1607",f6},{"noextl0a0+0_1697",f7},{"noextl0a0+3_1630",f8},{"noextl1a4+0_1717",f9},{"noextl1a4+3_1651",f10},{"noextl3a10+0_1758",f11},{"noextl3a10+3_1680",f12},{"extseq_1439",f13},{"noextseq_1514",f14},{"extp2_1556",f15},{"noextp2_1636",f16},{"extp3_1595",f17},{"noextp3_1668",f18},{"extp4_1677",f19},{"noextp4_1754",f20}};
int main(){static uint64_t a[600] __attribute__((aligned(64)));for(int r=0;r<2;r++)for(unsigned i=0;i<sizeof T/sizeof*T;i++){for(int k=0;k<600;k++)a[k]=0x123456789abcdefull*(k+1);printf("T %s %.1f\n",T[i].n,timed(T[i].f,a,40)/50);}}

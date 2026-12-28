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
void f21(uint64_t*);
void f22(uint64_t*);
void f23(uint64_t*);
static struct{const char*n;fn*f;}T[]={{"shPl0+0_1644",f0},{"shPl0+1_1621",f1},{"shPl0+3_1583",f2},{"shPl3+0_1713",f3},{"shPl3+1_1690",f4},{"shPl3+3_1639",f5},{"shQl0+0_1584",f6},{"shQl0+1_1562",f7},{"shQl0+3_1528",f8},{"shQl3+0_1658",f9},{"shQl3+1_1621",f10},{"shQl3+3_1579",f11},{"exPl0+0_1598",f12},{"exPl0+1_1575",f13},{"exPl0+3_1533",f14},{"exPl3+0_1672",f15},{"exPl3+1_1642",f16},{"exPl3+3_1596",f17},{"exQl0+0_1537",f18},{"exQl0+1_1515",f19},{"exQl0+3_1481",f20},{"exQl3+0_1610",f21},{"exQl3+1_1571",f22},{"exQl3+3_1532",f23}};
int main(){static uint64_t a[600] __attribute__((aligned(64)));for(int r=0;r<2;r++)for(unsigned i=0;i<sizeof T/sizeof*T;i++){for(int k=0;k<600;k++)a[k]=0x123456789abcdefull*(k+1);printf("T %s %.1f\n",T[i].n,timed(T[i].f,a,40)/50);}}

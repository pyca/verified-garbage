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
static struct{const char*n;fn*f;}T[]={{"row0tw0fu0l0_1579",f0},{"row0tw0fu0l3_1630",f1},{"row0tw0fu1l0_1533",f2},{"row0tw0fu1l3_1591",f3},{"row0tw1fu0l0_1545",f4},{"row0tw1fu0l3_1604",f5},{"row0tw1fu1l0_1502",f6},{"row0tw1fu1l3_1555",f7},{"row1tw0fu0l0_1577",f8},{"row1tw0fu0l3_1640",f9},{"row1tw0fu1l0_1540",f10},{"row1tw0fu1l3_1596",f11},{"row1tw1fu0l0_1549",f12},{"row1tw1fu0l3_1609",f13},{"row1tw1fu1l0_1510",f14},{"row1tw1fu1l3_1560",f15}};
int main(){static uint64_t a[600] __attribute__((aligned(64)));for(int r=0;r<2;r++)for(unsigned i=0;i<sizeof T/sizeof*T;i++){for(int k=0;k<600;k++)a[k]=0x123456789abcdefull*(k+1);printf("T %s %.1f\n",T[i].n,timed(T[i].f,a,40)/50);}}

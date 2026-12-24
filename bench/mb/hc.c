#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <x86intrin.h>
typedef void F(uint64_t*);
extern F *const fs[]; extern const int nf;
static uint64_t st[25] __attribute__((aligned(64)));
static inline uint64_t t0(){_mm_lfence();uint64_t t=__rdtsc();_mm_lfence();return t;}
int main(){uint64_t b[400];memset(b,255,sizeof b);uint64_t f=~0ull;
 for(int r=0;r<60;r++){for(int k=0;k<nf;k++){fs[k](st);uint64_t t=t0();fs[k](st);t=t0()-t;if(t<b[k])b[k]=t;}
 uint64_t t=t0();for(int i=0;i<2000;i++)asm volatile("xorl $1,%%eax\n xorl $1,%%eax\n xorl $1,%%eax\n xorl $1,%%eax\n xorl $1,%%eax\n":::"rax");t=t0()-t;if(t<f)f=t;}
 for(int k=0;k<nf;k++)printf("%.1f\n",b[k]/(f/10000.));}

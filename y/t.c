#include <stdio.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64; void dbl58c(u64*),madd58c(u64*),m58c(u64*),s58c(u64*),dbl58a(u64*),madd58a(u64*),m58a(u64*),s58a(u64*);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static u64 w[512] __attribute__((aligned(64))); static double cyc;
#define T(name,n,body) do{double best=1e18;for(int r=0;r<15;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-16s %8.1f ns %8.1f cycles\n",name,best,best/cyc);}while(0)
int main(){ {double best=1e18;for(int r=0;r<9;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n eor %0,%0,x9\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f cycles\n",cyc);}
 for(int i=0;i<512;i++)w[i]=(0x123456789abcdefull*(i+1))>>6;
 T("dbl58a",5000,dbl58a(w)); T("madd58a",5000,madd58a(w)); T("m58a",20000,m58a(w)); T("s58a",20000,s58a(w));
 T("dbl58c",5000,dbl58c(w)); T("madd58c",5000,madd58c(w)); T("m58c",20000,m58c(w)); T("s58c",20000,s58c(w)); T("4 dbl + madd c",2000,for(int k=0;k<4;k++)dbl58c(w); madd58c(w));
 T("4 dbl + madd",2000,for(int k=0;k<4;k++)dbl58a(w); madd58a(w)); }

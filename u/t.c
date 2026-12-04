#include <stdio.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64;
void mulp(int32_t*,int32_t*,int32_t*);void sqrp(int32_t*,int32_t*,int32_t*);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int32_t a[36],b[36],o[36],c[36]; static double cyc;
#define T(name,n,body) do{double best=1e18;for(int r=0;r<25;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-22s %9.1f ns %9.1f cycles\n",name,best,best/cyc);}while(0)
int main(){setbuf(stdout,0);
 {double best=1e18;for(int r=0;r<9;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n eor %0,%0,x9\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f cycles\n",cyc);}
 for(int i=0;i<36;i++){a[i]=i*7654321;b[i]=i*1234567;}
 T("mul dep",20000,mulp(a,a,b)); T("mul indep",20000,mulp(o,a,b)); T("sqr dep",20000,sqrp(a,a,a)); T("sqr indep",20000,sqrp(o,a,a));
 return 0;}

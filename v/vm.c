#include <stdio.h>
#include "v.c"
#include "vec.h"
int main(){ double best=1e18; for(int k=0;k<40;k++){ uint64_t t=__rdtsc(); uint64_t x=3; for(int i=0;i<333333;i++) asm volatile("imul %0,%0":"+r"(x)); t=__rdtsc()-t; if(t<best)best=t;} double fq=best/1e6;
 const char*n[]={"adx","avx2","ifma"}; int m=__builtin_cpu_supports("avx512ifma")?3:2;
 for(int k=0;k<m;k++) if(run(k,P,D,Sg)==0){printf("%s rejects cycles\n",n[k]);}
 for(int q=0;q<3;q++){ for(int k=0;k<m;k++){ static double t[3000]; for(int i=0;i<3000;i++){uint64_t a=__rdtsc();f[k](P,D,48,Sg,scr);t[i]=__rdtsc()-a;} qsort(t,3000,8,cmp); printf("%s %.0f ",n[k],t[300]/fq);} printf("cycles\n");} }

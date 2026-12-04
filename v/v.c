#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <x86intrin.h>
typedef uint32_t(*F)(const uint8_t*,const uint8_t*,size_t,const uint8_t*,uint64_t*);
uint32_t v0(),v1(),v2(); static F f[]={(F)v0,(F)v1,(F)v2};
static uint64_t scr[1024] __attribute__((aligned(64)));
int run(int k,const uint8_t*p,const uint8_t*d,const uint8_t*s){for(int i=0;i<1024;i++)scr[i]=rand()*0x1234567890123ULL;int r=f[k](p,d,48,s,scr);_mm256_zeroupper();return r;}
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return x<y?-1:x>y;}
double tm(int k,const uint8_t*p,const uint8_t*d,const uint8_t*s){static double t[2000];for(int i=0;i<2000;i++){uint64_t a=__rdtsc();f[k](p,d,48,s,scr);t[i]=__rdtsc()-a;}qsort(t,2000,8,cmp);return t[1000];}
void tm2(int n,const uint8_t*p,const uint8_t*d,const uint8_t*s,double*o){static double t[3][4000];for(int i=0;i<n;i++)for(int k=0;k<3;k++){for(int w=0;w<3;w++){uint64_t a=__rdtsc();f[k](p,d,48,s,scr);t[k][i]=__rdtsc()-a;}}for(int k=0;k<3;k++){qsort(t[k],n,8,cmp);o[2*k]=t[k][n/20];o[2*k+1]=t[k][n/2];}}

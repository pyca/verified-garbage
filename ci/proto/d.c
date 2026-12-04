#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
#include <stdint.h>
typedef uint32_t u32;typedef uint64_t u64;
#define Q 8380417
void vg_mldsa_ntt_avx2(u32*,u32*);void vg_mldsa_montgomery_inv_ntt_avx2(u32*,u32*);
void znttf(u32*,u32*,const void*);void znttinv(u32*,u32*,const void*);void zsf(u32*,u32*,const void*);void zsfn(u32*,u32*,const void*);extern const char zidx[];
__attribute__((aligned(64))) u32 MLDSA_ZETAS[256+16];
static u64 pw(u64 b,int e){u64 r=1;while(e){if(e&1)r=r*b%Q;b=b*b%Q;e>>=1;}return r;}
static int brv(int k){int r=0;for(int i=0;i<8;i++)r|=((k>>i)&1)<<(7-i);return r;}
static double ns(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define BENCH(name,call) {double best=1e18;for(int r=0;r<300;r++){double t=ns();for(int i=0;i<1000;i++){call;}t=ns()-t;if(t<best)best=t;}printf("%-12s %7.1f ns\n",name,best/1000);}
int main(){for(int k=0;k<256;k++)MLDSA_ZETAS[k]=pw(1753,brv(k))*((1ull<<32)%Q)%Q;
 static __attribute__((aligned(64))) u32 a[256],b[256],s[512];
 for(int i=0;i<256;i++)a[i]=b[i]=rand()%Q;
 vg_mldsa_ntt_avx2(a,s);znttf(b,MLDSA_ZETAS,zidx);printf("fwd %s\n",memcmp(a,b,1024)?"BAD":"ok");
 memcpy(b,a,1024);
 vg_mldsa_montgomery_inv_ntt_avx2(a,s);znttinv(b,MLDSA_ZETAS,zidx);printf("inv %s\n",memcmp(a,b,1024)?"BAD":"ok");
 {static __attribute__((aligned(64))) u32 c[256],e[256];for(int i=0;i<256;i++)c[i]=e[i]=rand()%Q;vg_mldsa_ntt_avx2(c,s);zsf(e,MLDSA_ZETAS,zidx);printf("signed %s\n",memcmp(c,e,1024)?"BAD":"ok");}
 BENCH("signed",zsf(b,MLDSA_ZETAS,zidx));BENCH("signed nonorm",zsfn(b,MLDSA_ZETAS,zidx));for(int i=0;i<256;i++)b[i]%=Q;
 BENCH("fwd avx2",vg_mldsa_ntt_avx2(a,s));BENCH("fwd zmm",znttf(b,MLDSA_ZETAS,zidx));
 BENCH("inv avx2",vg_mldsa_montgomery_inv_ntt_avx2(a,s));BENCH("inv zmm",znttinv(b,MLDSA_ZETAS,zidx));}

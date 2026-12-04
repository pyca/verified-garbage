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
void V0o(u32*,u32*,const void*);
void V0p(u32*,u32*,const void*);
void V1o(u32*,u32*,const void*);
void V1p(u32*,u32*,const void*);
int main(){for(int k=0;k<256;k++)MLDSA_ZETAS[k]=pw(1753,brv(k))*((1ull<<32)%Q)%Q;
 static __attribute__((aligned(64))) u32 a[256],b[256],s[512];
 for(int i=0;i<256;i++)a[i]=b[i]=rand()%Q;
 vg_mldsa_ntt_avx2(a,s);znttf(b,MLDSA_ZETAS,zidx);printf("fwd %s\n",memcmp(a,b,1024)?"BAD":"ok");
 memcpy(b,a,1024);
 vg_mldsa_montgomery_inv_ntt_avx2(a,s);znttinv(b,MLDSA_ZETAS,zidx);printf("inv %s\n",memcmp(a,b,1024)?"BAD":"ok");
{for(int i=0;i<256;i++)a[i]=b[i]=rand()%Q;vg_mldsa_ntt_avx2(a,s);V0o(b,MLDSA_ZETAS,zidx);if(memcmp(a,b,1024))puts("BAD");}BENCH("V0o",V0o(b,MLDSA_ZETAS,zidx));{for(int i=0;i<256;i++)a[i]=b[i]=rand()%Q;vg_mldsa_ntt_avx2(a,s);V0p(b,MLDSA_ZETAS,zidx);if(memcmp(a,b,1024))puts("BAD");}BENCH("V0p",V0p(b,MLDSA_ZETAS,zidx));{for(int i=0;i<256;i++)a[i]=b[i]=rand()%Q;vg_mldsa_ntt_avx2(a,s);V1o(b,MLDSA_ZETAS,zidx);if(memcmp(a,b,1024))puts("BAD");}BENCH("V1o",V1o(b,MLDSA_ZETAS,zidx));{for(int i=0;i<256;i++)a[i]=b[i]=rand()%Q;vg_mldsa_ntt_avx2(a,s);V1p(b,MLDSA_ZETAS,zidx);if(memcmp(a,b,1024))puts("BAD");}BENCH("V1p",V1p(b,MLDSA_ZETAS,zidx));}
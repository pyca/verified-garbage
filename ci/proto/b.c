#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <immintrin.h>
#include <x86intrin.h>
#include <time.h>
#define Q 8380417
#define QINV 58728449 /* q^-1 mod 2^32 */
typedef uint32_t u32; typedef int32_t i32; typedef uint64_t u64; typedef int64_t i64;
__attribute__((aligned(64))) u32 MLDSA_ZETAS[256];
void vg_mldsa_ntt_avx2(u32*,u32*);
void vg_mldsa_montgomery_inv_ntt_avx2(u32*,u32*);
static u64 pw(u64 b,u64 e){u64 r=1;b%=Q;while(e){if(e&1)r=r*b%Q;b=b*b%Q;e>>=1;}return r;}
static int brv(int x){int r=0;for(int i=0;i<8;i++)r|=((x>>i)&1)<<(7-i);return r;}
static i32 Z[256], ZP[256]; // centered zeta*2^32, times qinv
static void ref(u32*w){int m=0;for(int len=128;len>=1;len/=2)for(int s=0;s<256;s+=2*len){m++;u64 z=pw(1753,brv(m));for(int j=s;j<s+len;j++){u64 t=z*w[j+len]%Q;w[j+len]=(w[j]+Q-t)%Q;w[j]=(w[j]+t)%Q;}}}
#define V __m256i
static __attribute__((aligned(64))) i32 T[8][4][2][8]; 
static inline __attribute__((always_inline)) void bf(V*a,V*b,V z,V zp,V zo,V zpo){
 const V q=_mm256_set1_epi32(Q);
 V bo=_mm256_srli_epi64(*b,32);
 V me=_mm256_mul_epi32(*b,zp), mo=_mm256_mul_epi32(bo,zpo);
 V pe=_mm256_mul_epi32(*b,z), po=_mm256_mul_epi32(bo,zo);
 me=_mm256_mul_epi32(me,q); mo=_mm256_mul_epi32(mo,q);
 V e=_mm256_sub_epi64(pe,me), o=_mm256_sub_epi64(po,mo);
 V t=_mm256_blend_epi32(_mm256_srli_epi64(e,32),o,0xAA);
 *b=_mm256_sub_epi32(*a,t); *a=_mm256_add_epi32(*a,t);
}
#define BC(k) _mm256_set1_epi32(Z[k]),_mm256_set1_epi32(ZP[k]),_mm256_set1_epi32(Z[k]),_mm256_set1_epi32(ZP[k])
// tables for the last three layers: per block of 32 coefs
static __attribute__((aligned(64))) i32 L4[8][2][2][8], L2[8][2][2][8], L1[8][2][4][8];
static void ntt2(i32*w){
 for(int i=0;i<4;i++){
  V r[8]; for(int k=0;k<8;k++) r[k]=_mm256_loadu_si256((V*)(w+32*k+8*i));
  for(int k=0;k<4;k++) bf(r+k,r+k+4,BC(1));
  for(int k=0;k<2;k++) bf(r+k,r+k+2,BC(2)); for(int k=4;k<6;k++) bf(r+k,r+k+2,BC(3));
  for(int k=0;k<8;k+=2) bf(r+k,r+k+1,BC(4+k/2));
  for(int k=0;k<8;k++) _mm256_storeu_si256((V*)(w+32*k+8*i),r[k]);
 }
 for(int b=0;b<8;b++){
  V r0=_mm256_loadu_si256((V*)(w+32*b)),r1=_mm256_loadu_si256((V*)(w+32*b+8)),r2=_mm256_loadu_si256((V*)(w+32*b+16)),r3=_mm256_loadu_si256((V*)(w+32*b+24));
  bf(&r0,&r2,BC(8+b)); bf(&r1,&r3,BC(8+b)); bf(&r0,&r1,BC(16+2*b)); bf(&r2,&r3,BC(17+2*b));
  V*rr[2][2]={{&r0,&r1},{&r2,&r3}};
  const V q=_mm256_set1_epi32(Q);
  for(int h=0;h<2;h++){
   V x=*rr[h][0],y=*rr[h][1];
   // len 4: low halves with high halves
   V a=_mm256_permute2x128_si256(x,y,0x20), c=_mm256_permute2x128_si256(x,y,0x31);
   #define LD(p) _mm256_load_si256((V*)(p))
   V z=LD(L4[b][h][0]),zp=LD(L4[b][h][1]);
   bf(&a,&c,z,zp,z,zp); // each lane one zeta
   V d=_mm256_unpacklo_epi64(a,c), e=_mm256_unpackhi_epi64(a,c);
   z=LD(L2[b][h][0]);zp=LD(L2[b][h][1]);
   bf(&d,&e,z,zp,z,zp); // each qword one zeta
   // d: lanes [c0 c1 | c4 c5], e: [c2 c3|c6 c7]..., need even vs odd
   V f=_mm256_blend_epi32(d,_mm256_slli_epi64(e,32),0xAA), g=_mm256_blend_epi32(_mm256_srli_epi64(d,32),e,0xAA);
   bf(&f,&g,LD(L1[b][h][0]),LD(L1[b][h][1]),LD(L1[b][h][2]),LD(L1[b][h][3]));
   // back
   V u=_mm256_unpacklo_epi32(f,g), v=_mm256_unpackhi_epi32(f,g);
   // reduce
   #define RED(x) ({V t_=_mm256_srai_epi32(_mm256_add_epi32(x,_mm256_set1_epi32(1<<22)),23); V y_=_mm256_sub_epi32(x,_mm256_mullo_epi32(t_,q)); _mm256_add_epi32(y_,_mm256_and_si256(_mm256_srai_epi32(y_,31),q));})
   x=_mm256_permute2x128_si256(u,v,0x20); y=_mm256_permute2x128_si256(u,v,0x31);
   *rr[h][0]=RED(x); *rr[h][1]=RED(y);
  }
  _mm256_storeu_si256((V*)(w+32*b),r0);_mm256_storeu_si256((V*)(w+32*b+8),r1);_mm256_storeu_si256((V*)(w+32*b+16),r2);_mm256_storeu_si256((V*)(w+32*b+24),r3);
 }
}
static void init(){
 for(int k=0;k<256;k++){u64 z=pw(1753,brv(k))*((1ull<<32)%Q)%Q; MLDSA_ZETAS[k]=z; i32 c=z>Q/2?(i32)z-Q:z; Z[k]=c; ZP[k]=(i32)((u32)c*(u32)QINV);}
 for(int b=0;b<8;b++)for(int h=0;h<2;h++){
  int k4=32+4*b+2*h,k2=64+8*b+4*h,k1=128+16*b+8*h;
  for(int l=0;l<2;l++)for(int i=0;i<4;i++){L4[b][h][0][4*l+i]=Z[k4+l];L4[b][h][1][4*l+i]=ZP[k4+l];}
 // layout found by simulation below
 }
}
// find layouts of last two layers by tracking indices
static void init2(){
 // pos tracking: x=[0..7], y=[8..15]
 for(int b=0;b<8;b++)for(int h=0;h<2;h++){
  int k4=32+4*b+2*h,k2=64+8*b+4*h,k1=128+16*b+8*h;
  int x[8],y[8],a[8],c[8],d[8],e[8],f[8],g[8];for(int i=0;i<8;i++)x[i]=i,y[i]=8+i;
  for(int i=0;i<4;i++)a[i]=x[i],a[4+i]=y[i],c[i]=x[4+i],c[4+i]=y[4+i];
  for(int l=0;l<8;l+=4){d[l]=a[l];d[l+1]=a[l+1];d[l+2]=c[l];d[l+3]=c[l+1];e[l]=a[l+2];e[l+1]=a[l+3];e[l+2]=c[l+2];e[l+3]=c[l+3];}
  for(int i=0;i<8;i++){L4[b][h][0][i]=Z[k4+a[i]/8];L4[b][h][1][i]=ZP[k4+a[i]/8];L2[b][h][0][i]=Z[k2+d[i]/4];L2[b][h][1][i]=ZP[k2+d[i]/4];}
  for(int i=0;i<8;i+=2){f[i]=d[i];f[i+1]=e[i];g[i]=d[i+1];g[i+1]=e[i+1];}
  for(int i=0;i<8;i++){L1[b][h][0][i]=Z[k1+f[i]/2];L1[b][h][1][i]=ZP[k1+f[i]/2];}
  for(int i=0;i<8;i+=2){L1[b][h][2][i]=L1[b][h][0][i+1];L1[b][h][3][i]=L1[b][h][1][i+1];}
 }
}
#include "z.h"
#include "f.h"
static double ns(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define BENCH(name,call) {double best=1e18;for(int r=0;r<200;r++){double t=ns();for(int i=0;i<1000;i++){call;}t=ns()-t;if(t<best)best=t;}printf("%-12s %7.1f ns\n",name,best/1000);}
int main(){init();init2();zinit();finit();
 __attribute__((aligned(64))) u32 a[256],s[512],r[256],c[256],d[256],f[256];
 for(int i=0;i<256;i++)a[i]=r[i]=c[i]=d[i]=f[i]=rand()%Q;
 ref(r);vg_mldsa_ntt_avx2(a,s);ntt2((i32*)c);ntt5((i32*)d);nttf(f);printf("ifma %d\n",memcmp(f,r,1024));
 printf("old %d new %d z %d\n",memcmp(a,r,1024),memcmp(c,r,1024),memcmp(d,r,1024));
 BENCH("old",vg_mldsa_ntt_avx2(a,s)); BENCH("avx2",ntt2((i32*)c)); BENCH("ifma",nttf(f)); BENCH("zmm",ntt5((i32*)d));
 {volatile u64 x=1;double t=ns();u64 y=1;for(long i=0;i<300000000;i++){__asm__("imul %0,%0":"+r"(y));}t=ns()-t;printf("GHz %.2f\n",3*3e8/t);x=y;}
}

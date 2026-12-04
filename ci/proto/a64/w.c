#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <stdlib.h>
#define Q 8380417
int tabl[4096] __attribute__((aligned(4096)));
extern long vg_mldsa_fused_pair_z(void*,void*,void*,void*,void*,long,long);
extern long vg_mldsa_fused_pair_r0(void*,void*,void*,void*,void*,long,long);
extern long vg_mldsa_ntt_positive(void*,void*);
#define TAU 49
extern void o4ldp(void*,void*,void*,long);extern void o4ldr(void*,void*,void*,long);extern void o4mix(void*,void*,void*,long);extern void o8ldp(void*,void*,void*,long);extern void o8ldr(void*,void*,void*,long);extern void o8mix(void*,void*,void*,long);extern void o16mix1(void*,void*,void*,long);extern void o16ldr1(void*,void*,void*,long);
extern void mulwin(void*,void*,void*,long,long,long);extern long vg_mldsa_signed_add_norm(void*,void*,long);static uint32_t off32[61],off0[61];

// sum of windows for 128 coefficients, into 16-bit
static inline void sum(const int8_t*t,const uint16_t*off,int16x8_t*o,int base){
  int8x16_t a[8];int16x8_t h[16];
  const int G=2; int w=0;
  for(int g=0;g<G;g++){int e=g?TAU:25;
    const int8_t*p=t+off[w]+base;w++;
    for(int i=0;i<8;i++)a[i]=vld1q_s8(p+16*i);
    for(;w<e;w++){p=t+off[w]+base;for(int i=0;i<8;i++)a[i]=vaddq_s8(a[i],vld1q_s8(p+16*i));}
    for(int i=0;i<8;i++){if(!g){h[2*i]=vmovl_s8(vget_low_s8(a[i]));h[2*i+1]=vmovl_high_s8(a[i]);}
      else{h[2*i]=vaddw_s8(h[2*i],vget_low_s8(a[i]));h[2*i+1]=vaddw_high_s8(h[2*i+1],a[i]);}}}
  for(int i=0;i<16;i++)o[i]=h[i];}
__attribute__((noinline)) long wz(const int8_t*t,const uint16_t*off,int32_t*y,int bound){
  uint32x4_t bad=vdupq_n_u32(0);int32x4_t b=vdupq_n_s32(bound);
  for(int k=0;k<256;k+=128){int16x8_t h[16];sum(t,off,h,k);
    for(int i=0;i<16;i++){int32x4_t l=vaddw_s16(vld1q_s32(y+k+8*i),vget_low_s16(h[i])),u=vaddw_high_s16(vld1q_s32(y+k+8*i+4),h[i]);
      vst1q_s32(y+k+8*i,l);vst1q_s32(y+k+8*i+4,u);bad=vorrq_u32(bad,vorrq_u32(vcgeq_s32(vabsq_s32(l),b),vcgeq_s32(vabsq_s32(u),b)));}}
  return vmaxvq_u32(bad);}
// r0 = low(w - cs2): decompose with gamma2=261888
__attribute__((noinline)) long wr(const int8_t*t,const uint16_t*off,int32_t*w,int32_t*lo,int bound){
  uint32x4_t bad=vdupq_n_u32(0);int32x4_t b=vdupq_n_s32(bound),q=vdupq_n_s32(Q),g2=vdupq_n_s32(523776),hq=vdupq_n_s32((Q-1)/2);
  for(int k=0;k<256;k+=128){int16x8_t h[16];sum(t,off,h,k);
    for(int i=0;i<32;i++){int32x4_t x=vld1q_s32(w+k+4*i);
      x=(i&1)?vsubq_s32(x,vmovl_high_s16(h[i/2])):vsubw_s16(x,vget_low_s16(h[i/2]));
      x=vmlaq_s32(x,vreinterpretq_s32_u32(vcltzq_s32(x)),vnegq_s32(q));
      int32x4_t a1=vrshrq_n_s32(vqdmulhq_s32(x,vdupq_n_s32(1074791425)),18);
      vst1q_s32(w+k+4*i,a1);int32x4_t a0=vmlsq_s32(x,a1,g2);
      a0=vsubq_s32(a0,vandq_s32(vreinterpretq_s32_u32(vcgtq_s32(a0,hq)),q));
      vst1q_s32(lo+k+4*i,a0);bad=vorrq_u32(bad,vcgeq_s32(vabsq_s32(a0),b));}}
  return vmaxvq_u32(bad);}
__attribute__((noinline)) long sublow(int32_t*w,int32_t*cs,int32_t*lo,int bound){
  uint32x4_t bad=vdupq_n_u32(0);int32x4_t b=vdupq_n_s32(bound),q=vdupq_n_s32(Q),g2=vdupq_n_s32(523776),hq=vdupq_n_s32((Q-1)/2);
  for(int k=0;k<256;k+=4){int32x4_t x=vsubq_s32(vld1q_s32(w+k),vld1q_s32(cs+k));
      x=vmlsq_s32(x,vshrq_n_s32(vaddq_s32(x,vdupq_n_s32(1<<22)),23),q);
      x=vaddq_s32(x,vandq_s32(vshrq_n_s32(x,31),q));
      int32x4_t a1=vrshrq_n_s32(vqdmulhq_s32(x,vdupq_n_s32(1074791425)),18);
      vst1q_s32(w+k,a1);int32x4_t a0=vmlsq_s32(x,a1,g2);
      a0=vsubq_s32(a0,vandq_s32(vshrq_n_s32(vsubq_s32(hq,a0),31),q));
      vst1q_s32(lo+k,a0);bad=vorrq_u32(bad,vcgeq_u32(vreinterpretq_u32_s32(vaddq_s32(a0,b)),vreinterpretq_u32_s32(vaddq_s32(b,b))));}
  return vmaxvq_u32(bad);}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static int32_t c[256] __attribute__((aligned(64))),s[2048],y[512],o[512],tmp[4096];static int8_t t[2][1024];static uint16_t off[60];
#define T(n,e) {double best=1e18;for(int r=0;r<200;r++){double a=now();for(int i=0;i<200;i++){e;}a=(now()-a)/200;if(a<best)best=a;}printf("%-14s %.1f ns\n",n,best);}
int main(){for(int i=0;i<60;i++)off0[i]=rand()%32*16;for(int i=0;i<60;i++)off32[i]=off[i]=rand()%512;for(int i=0;i<1024;i++)t[0][i]=t[1][i]=rand()%9-4;
 for(int j=0;j<3;j++){
 T("fused z pair",vg_mldsa_fused_pair_z(c,s,y,tmp,tmp,1<<19,(1<<19)-196))
 T("window z pair",(wz(t[0],off,y,(1<<19)-196),wz(t[1],off,y+256,(1<<19)-196)))
 T("fused r0 pair",vg_mldsa_fused_pair_r0(c,s,y,o,tmp,261888,261888-196))
 T("window r0 pair",(wr(t[0],off,y,o,261692),wr(t[1],off,y+256,o+256,261692)))
 T("mulwin g11",mulwin(tmp,off32,t[0],49,11,49*11))
 T("mulwin g25",mulwin(tmp,off32,t[0],49,25,49*11))
 T("addnorm",vg_mldsa_signed_add_norm(y,tmp,(1<<19)-196))
 T("z single",(mulwin(tmp,off32,t[0],49,11,49*11),vg_mldsa_signed_add_norm(y,tmp,(1<<19)-196)))
 T("sublow",sublow(y,tmp,o,261692))
 T("o4ldp",o4ldp(tmp,off32,t[0],49))
 T("o4ldr",o4ldr(tmp,off32,t[0],49))
 T("o4mix",o4mix(tmp,off32,t[0],49))
 T("o8ldp",o8ldp(tmp,off32,t[0],49))
 T("o8ldr",o8ldr(tmp,off32,t[0],49))
 T("o8mix",o8mix(tmp,off32,t[0],49))
 T("o16mix1",o16mix1(tmp,off32,t[0],49))
 T("o16ldr1",o16ldr1(tmp,off32,t[0],49))
 T("aligned o8mix",o8mix(tmp,off0,t[0],49))
 T("ntt",vg_mldsa_ntt_positive(c,tmp))}
}

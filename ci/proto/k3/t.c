#include <stdio.h>
#include <time.h>
#include <stdint.h>
#include <string.h>
#include <arm_neon.h>
extern unsigned vg_mldsa_rej_ntt_poly4_sha3(const void*,void*,void*);
extern unsigned poly4b(const void*,void*,void*);static uint8_t seeds[136] __attribute__((aligned(16)));static uint32_t out4[1024],out3[768];static uint64_t sc4[1100];static uint8_t bufs[3][1032];
static void parse(const uint8_t*b,uint32_t*o){
 register const void*x2 asm("x2")=b;register void*x3 asm("x3")=o;register uint64_t x4 asm("x4")=256,x5 asm("x5")=280,x9 asm("x9")=8380417,x10 asm("x10")=127;
 asm volatile("bl vg_mldsa_rej_ntt_parse":"+r"(x2),"+r"(x3),"+r"(x4),"+r"(x5),"+r"(x9),"+r"(x10)::"x0","x1","x6","x7","x8","x11","x12","x13","x14","x15","x16","x17","x30","v0","v1","v2","v3","v4","v5","v6","v7","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31","memory","cc");
}

extern void vg_keccak_f1600_x2_sha3(void*,void*),vg_keccak_f1600_x3_sha3(void*,void*,void*),vg_keccak_f1600_sha3(void*,void*),vg_keccak_f1600(void*,void*);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static uint64_t s[64] __attribute__((aligned(64))),u[64],v[128],w[64] __attribute__((aligned(64)));
static uint64_t P[80] __attribute__((aligned(64))),Z[25],W[64];
static void sq3(int parsed,int n){
 memset(P,0,400);memset(Z,0,200);
 for(int i=0;i<4;i++){memcpy(&P[2*i],seeds+8*i,8);memcpy(&P[2*i+1],seeds+34+8*i,8);memcpy(&Z[i],seeds+68+8*i,8);}
 P[8]=0x1f0000|seeds[32]|seeds[33]<<8;P[9]=0x1f0000|seeds[66]|seeds[67]<<8;Z[4]=0x1f0000|seeds[100]|seeds[101]<<8;
 P[40]=P[41]=Z[20]=1ull<<63;
 for(int k=0;k<n;k++){vg_keccak_f1600_x3_sha3(P,Z,W);
  uint8_t*a=bufs[0]+168*k,*b=bufs[1]+168*k,*c=bufs[2]+168*k;
  for(int i=0;i<20;i+=2){uint64x2_t x=vld1q_u64(P+2*i),y=vld1q_u64(P+2*i+2);vst1q_u64((uint64_t*)(a+8*i),vzip1q_u64(x,y));vst1q_u64((uint64_t*)(b+8*i),vzip2q_u64(x,y));vst1q_u64((uint64_t*)(c+8*i),vld1q_u64(Z+i));}
  memcpy(a+160,P+40,8);memcpy(b+160,P+41,8);memcpy(c+160,Z+20,8);}
 if(parsed)for(int i=0;i<3;i++)parse(bufs[i],out3+256*i);
}
#define T(n,e) {double best=1e18;for(int r=0;r<400;r++){double a=now();for(int i=0;i<200;i++){e;}a=(now()-a)/200;if(a<best)best=a;}printf("%-14s %.1f ns\n",n,best);}
int main(){
 /* agreement */
 for(int i=0;i<25;i++){v[i]=i*0x9e3779b97f4a7c15ull;u[i]=v[i];s[2*i]=v[i];s[2*i+1]=v[i];}
 memcpy(w,v,200);
 vg_keccak_f1600_x3_sha3(s,u,v+32);vg_keccak_f1600(w,v+32);
 int bad=0;for(int i=0;i<25;i++)bad|=(s[2*i]!=w[i])|(s[2*i+1]!=w[i])<<1|(u[i]!=w[i])<<2;printf("bad %d\n",bad);
 for(int i=0;i<136;i++)seeds[i]=i*37+5;
 vg_mldsa_rej_ntt_poly4_sha3(seeds,out4,sc4);sq3(1,6);printf("rej3 bad %d\n",memcmp(out3,out4,3072));
 static uint32_t o5[1024];poly4b(seeds,o5,sc4);printf("poly4b bad %d\n",memcmp(o5,out4,4096));
 for(int j=0;j<3;j++){
 T("poly4",vg_mldsa_rej_ntt_poly4_sha3(seeds,out4,sc4))
 T("poly4 sched",poly4b(seeds,out4,sc4))
 T("poly3",sq3(1,5))
 T("poly3 noparse",sq3(0,5))
 T("x2 sha3",vg_keccak_f1600_x2_sha3(s,v))
 T("x3 sha3",vg_keccak_f1600_x3_sha3(s,u,v))
 T("x1 sha3",vg_keccak_f1600_sha3(u,v))
 T("x1 scalar",vg_keccak_f1600(u,v))}
}

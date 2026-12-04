s=open('t.c').read()
s=s.replace('#include <string.h>','''#include <string.h>
#include <arm_neon.h>
extern unsigned vg_mldsa_rej_ntt_poly4_sha3(const void*,void*,void*);
static uint8_t seeds[136] __attribute__((aligned(16)));static uint32_t out4[1024],out3[768];static uint64_t sc4[1100];static uint8_t bufs[3][1032];
static void parse(const uint8_t*b,uint32_t*o){
 register const void*x2 asm("x2")=b;register void*x3 asm("x3")=o;register uint64_t x4 asm("x4")=256,x5 asm("x5")=280,x9 asm("x9")=8380417,x10 asm("x10")=127;
 asm volatile("bl vg_mldsa_rej_ntt_parse":"+r"(x2),"+r"(x3),"+r"(x4),"+r"(x5),"+r"(x9),"+r"(x10)::"x0","x1","x6","x7","x8","x11","x12","x13","x14","x15","x16","x17","x30","v0","v1","v2","v3","v4","v5","v6","v7","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31","memory","cc");
}
''',1)
s=s.replace('#define T(','''static uint64_t P[80] __attribute__((aligned(64))),Z[25],W[64];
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
#define T(''',1)
s=s.replace(' for(int j=0;j<3;j++){',''' for(int i=0;i<136;i++)seeds[i]=i*37+5;
 vg_mldsa_rej_ntt_poly4_sha3(seeds,out4,sc4);sq3(1,6);printf("rej3 bad %d\\n",memcmp(out3,out4,3072));
 for(int j=0;j<3;j++){
 T("poly4",vg_mldsa_rej_ntt_poly4_sha3(seeds,out4,sc4))
 T("poly3",sq3(1,5))
 T("poly3 noparse",sq3(0,5))''',1)
open('t.c','w').write(s)

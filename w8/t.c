#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <x86intrin.h>
#define P(a,b) a##b
#define L(X) X(o384_sqr,n384_sqr) X(o384_mul,n384_mul) X(o521_sqr,n521_sqr) X(o521_mul,n521_mul)
#define X(q,r) void q(void),r(void);
L(X)
#undef X
#define X(q,r) {#r,{q,r}},
struct{const char*n;void(*f[2])(void);}tab[]={L(X)};
static uint64_t A[4096]__attribute__((aligned(64))),K[2][256]__attribute__((aligned(64)));static __m256i R[32],R0[32],Rs[32];
#define RUN(F,kp,cnt) ({uint64_t t;register uint64_t di asm("rdi")=(uint64_t)(A),r10 asm("r10")=(uint64_t)(kp),r11 asm("r11")=(uint64_t)(F),r9 asm("r9")=(cnt),rsi asm("rsi")=(uint64_t)R;\
 t=__rdtsc();asm volatile(".irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21\nvmovdqu64 ymm\\i,[rsi+32*\\i]\n.endr\n 1: call r11;dec r9;jnz 1b\n.irp i,0,1,2,3,4,5,6,7,8,9,10\nvmovdqu [rsi+32*\\i],ymm\\i\n.endr":"+r"(di),"+r"(r10),"+r"(r11),"+r"(r9),"+r"(rsi)::"rax","rcx","rdx","r8","memory","cc","xmm0","xmm1","xmm2","xmm3","xmm4","xmm5","xmm6","xmm7","xmm8","xmm9","xmm10","xmm11","xmm12","xmm13","xmm14","xmm15","xmm16","xmm17","xmm18","xmm19","xmm20","xmm21","xmm22","xmm23","xmm24","xmm25","xmm26","xmm27","xmm28","xmm29","xmm30","xmm31");__rdtsc()-t;})
#include "kt.h"
int main(){
 double fr;uint64_t best=-1;for(int k=0;k<50;k++){uint64_t t=__rdtsc();uint64_t x=3;for(int i=0;i<100000;i++)asm volatile("imul %0,%0;imul %0,%0;imul %0,%0;imul %0,%0;imul %0,%0;":"+r"(x));t=__rdtsc()-t;if(t<best)best=t;}fr=best/1.5e6;
 memcpy(K[0],K384,sizeof K384);memcpy(K[1],K521,sizeof K521);
 for(int c=0;c<4;c++){int ok=1;int n=c<2?8:11;
  for(int tr=0;tr<3000;tr++){for(int i=0;i<128;i++)((uint64_t*)R0)[i]=(((uint64_t)_rdrand64_step?0:0)+(__rdtsc()*0x9e3779b97f4a7c15ull*(i+7+tr*131)))<<(tr&1)>>(tr%7+1);
   if(tr==0)memset(R0,0x3f,sizeof R0);
   for(int w=0;w<2;w++){memcpy(R,R0,sizeof R);RUN(tab[c].f[w],K[c/2],1);if(tr<40){fprintf(stderr,"%d %d %d",c,tr,w);for(int i=0;i<4*n;i++)fprintf(stderr," %ld",((int64_t*)R)[i]);fputs("\n",stderr);}if(w){if(memcmp(R,Rs,32*n))ok=0;}else memcpy(Rs,R,sizeof R);}}
  uint64_t b[2]={-1,-1};for(int r=0;r<4000;r++)for(int w=0;w<2;w++){memcpy(R,R0,sizeof R);uint64_t t=RUN(tab[c].f[w],K[c/2],50);if(t<b[w])b[w]=t;}
  printf("%s same=%d old %.1f new %.1f\n",tab[c].n,ok,b[0]/50./fr,b[1]/50./fr);}}

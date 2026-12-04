#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <x86intrin.h>
void vg_p384_double_ifma(void),vg_p521_double_ifma(void),md384(void),md521(void);
static uint64_t A[2][4096]__attribute__((aligned(64))),K[2][256]__attribute__((aligned(64)));
static __m256i R[32];
#define RUN(F,buf,kp,cnt) ({uint64_t t;register uint64_t di asm("rdi")=(uint64_t)(buf),r10 asm("r10")=(uint64_t)(kp),r11 asm("r11")=(uint64_t)(F),r9 asm("r9")=(cnt),rsi asm("rsi")=(uint64_t)R;\
 t=__rdtsc();asm volatile(".irp i,0,1,2,3,4,5,6,7,8,9,10\nvmovdqu ymm\\i,[rsi+32*\\i]\n.endr\n mov eax,1;kmovw k1,eax;mov eax,3;kmovw k2,eax;mov eax,7;kmovw k3,eax;mov eax,8;kmovw k4,eax;mov eax,12;kmovw k5,eax;mov eax,11;kmovw k6,eax;\n1: call r11;dec r9;jnz 1b\n.irp i,0,1,2,3,4,5,6,7,8,9,10\nvmovdqu [rsi+32*\\i],ymm\\i\n.endr":"+r"(di),"+r"(r10),"+r"(r11),"+r"(r9),"+r"(rsi)::"rax","rcx","rdx","r8","memory","cc","xmm0","xmm1","xmm2","xmm3","xmm4","xmm5","xmm6","xmm7","xmm8","xmm9","xmm10","xmm11","xmm12","xmm13","xmm14","xmm15","xmm16","xmm17","xmm18","xmm19","xmm20","xmm21","xmm22","xmm23","xmm24","xmm25","xmm26","xmm27","xmm28","xmm29","xmm30","xmm31");__rdtsc()-t;})
static void all(uint64_t*k,uint64_t v){for(int i=0;i<4;i++)k[i]=v;}
static void init(void){for(int b=0;b<2;b++){for(int i=0;i<4096;i++)A[b][i]=(0x9e3779b97f4a7c15ull*(i+1))>>17;}
 for(int i=0;i<32;i++)for(int j=0;j<4;j++)((uint64_t*)(R+i))[j]=(0x9e3779b97f4a7c15ull*(4*i+j+99))>>17;}
int main(){ uint64_t m=-1; uint64_t mask[]={1,1,0,0,0,1,1,0,1,0,0,0,1,0}; uint64_t T=1;
 all(K[0],(1ull<<62)-(1<<14)+(1ull<<46));all(K[0]+4,(1ull<<62)-(1<<14));all(K[0]+8,(1ull<<62)-(1<<15)-(1ull<<46));all(K[0]+12,(1ull<<48)-1);
 all(K[1],(1ull<<62)-(1<<15));all(K[1]+4,(1ull<<62)-(1<<14));all(K[1]+8,(1ull<<47)-1);all(K[1]+12,(1ull<<48)-1);
 for(int b=0;b<2;b++)for(int i=0;i<14;i++)K[b][16+i]=mask[i]?m:0;
 void*f[2][2]={{vg_p384_double_ifma,md384},{vg_p521_double_ifma,md521}};
 double fr;uint64_t best=-1;for(int k=0;k<50;k++){uint64_t t=__rdtsc();uint64_t x=3;for(int i=0;i<100000;i++)asm volatile("imul %0,%0;imul %0,%0;imul %0,%0;imul %0,%0;imul %0,%0;":"+r"(x));t=__rdtsc()-t;if(t<best)best=t;}fr=best/1.5e6;
 for(int c=0;c<2;c++){ static uint64_t sav[4096];static __m256i sr[32];int n=c?11:8; uint64_t bs[2]={-1,-1};
  for(int w=0;w<2;w++){init();RUN(f[c][w],A[0],K[c],7);if(!w){memcpy(sav,A[0],sizeof sav);memcpy(sr,R,sizeof R);}else printf("%s same: regs %d mem %d\n",c?"521":"384",!memcmp(sr,R,32*n),!memcmp(sav,A[0],sizeof sav));}
  for(int r=0;r<2000;r++)for(int w=0;w<2;w++){uint64_t t=RUN(f[c][w],A[0],K[c],50);if(t<bs[w])bs[w]=t;}
  printf("cycles %s double: old %.1f new %.1f\n",c?"521":"384",bs[0]/50./fr,bs[1]/50./fr);}}

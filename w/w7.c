#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <x86intrin.h>
void mulh(),mulh();
static uint64_t B[8192] __attribute__((aligned(64))),K[128] __attribute__((aligned(64)));
static void call(void(*f)(),uint64_t*b){ register uint64_t r10 asm("r10")=(uint64_t)K; asm volatile("call *%0"::"a"(f),"D"(b),"r"(r10):"memory","cc","ymm0","ymm1","ymm2","ymm3","ymm4","ymm5","ymm6","ymm7","ymm8","ymm9","ymm10","ymm11","ymm12","ymm13","ymm14","ymm15"); }
int main(int c,char**v){ for(int l=0;l<4;l++){K[l]=(1ull<<48)-1;K[4+l]=(1<<24)-1; uint64_t B62=1ull<<62; K[8+l]=B62-(1<<14)+(1ull<<46);K[12+l]=B62-(1<<14);K[16+l]=B62-(1<<15)-(1ull<<46);K[20+l]=1ull<<62;K[24+l]=1ull<<46;}
 if(c>1){ // stdin: 64 words hex -> out 32 words
  while(1){ for(int i=0;i<64;i++) if(scanf("%lx",&B[i])!=1) return 0; call(c>2?mulh:mulh,B); for(int i=0;i<32;i++)printf("%lx ",B[i]); puts(""); } }
 uint64_t t,best=-1; for(int k=0;k<40;k++){ t=__rdtsc(); uint64_t x=3; for(int i=0;i<333333;i++) asm volatile("imul %0,%0":"+r"(x)); t=__rdtsc()-t; if(t<best)best=t;} double f=best/1e6;
 best=-1; for(int k=0;k<4000;k++){t=__rdtsc(); for(int i=0;i<100;i++)call(mulh,B); t=__rdtsc()-t; if(t<best)best=t;} printf("w7step %.1f cycles\n",best/100./f); best=-1; for(int k=0;k<4000;k++){t=__rdtsc(); for(int i=0;i<100;i++)call(mulh,B); t=__rdtsc()-t; if(t<best)best=t;} printf("w7step again %.1f cycles\n",best/100./f);}

#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <x86intrin.h>
void dbl(),add4p(),vg_p384_double_in_adx(),vg_p384_jac_add_affine_adx();
static uint64_t buf0[4096] __attribute__((aligned(4096))),*buf=buf0+3072/8,K[128] __attribute__((aligned(64)));
static void call(void(*f)(),uint64_t*b){ register uint64_t si asm("rsi")=832, dx asm("rdx")=880, cx asm("rcx")=832, r10 asm("r10")=(uint64_t)K; 
 asm volatile("push %%rbp;push %%rbx;sub $256,%%rsp;call *%0;add $256,%%rsp;pop %%rbx;pop %%rbp"::"a"(f),"D"(b),"r"(si),"r"(dx),"r"(cx),"r"(r10):"r8","r9","r11","r12","r13","r14","r15","memory","cc","ymm0","ymm1","ymm2","ymm3","ymm4","ymm5","ymm6","ymm7","ymm8","ymm9","ymm10","ymm11","ymm12","ymm13","ymm14","ymm15"); }
int main(){ uint64_t t,best=-1; for(int k=0;k<40;k++){ t=__rdtsc(); uint64_t x=3; for(int i=0;i<333333;i++) asm volatile("imul %0,%0":"+r"(x)); t=__rdtsc()-t; if(t<best)best=t;} double f=best/1e6;
 for(int i=0;i<4;i++)K[i]=(1<<28)-1; for(int i=4;i<12;i++)K[i]=1ull<<31;
 for(int i=0;i<2048;i++)buf[i]=i*12345+9; uint64_t p[6]={0xffffffff,0xffffffff00000000,0xfffffffffffffffe,-1,-1,-1}; 
 void(*tab[])()={dbl,add4p,vg_p384_double_in_adx,vg_p384_jac_add_affine_adx}; const char*n[]={"avx2 dbl","avx2 add","adx dbl","adx add"};
 for(int j=0;j<6;j++){best=-1; if(j==2){for(int i=0;i<2048;i++)buf[i]=0x123456789abcdefULL*(i+7);memcpy(buf+8,p,48); memset(buf+26,0,48);}
  if(j==4){for(int i=0;i<2048;i++)buf[i]=i*12345+9;} 
  for(int k=0;k<400;k++){t=__rdtsc(); for(int i=0;i<200;i++){ if(j<4)call(tab[j],buf); else if(j==4){for(int q=0;q<5;q++)call(dbl,buf);call(add4p,buf);} else {for(int q=0;q<5;q++)call(vg_p384_double_in_adx,buf);call(vg_p384_jac_add_affine_adx,buf);}} t=__rdtsc()-t; if(t<best)best=t;} printf("%-12s %.0f cycles\n",j<4?n[j]:j==4?"avx2 5d+a":"adx 5d+a",best/200./f);} }

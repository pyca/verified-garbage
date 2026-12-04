#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <x86intrin.h>
#include <time.h>
void p384_y(void*),p384_z(void*),p521_y(void*),p521_z(void*);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static double best(void(*f)(void*),void*a,void*c){double b=1e18;for(int i=0;i<3000;i++){double s=now();for(int j=0;j<5;j++){register void*r10 asm("r10")=c;asm volatile(""::"r"(r10));
 asm volatile("call *%[f]"::[f]"a"(f),"D"(a),"r"(r10):"rcx","rdx","rsi","r8","r9","r11","memory","cc");}double e=(now()-s)/5;if(e<b)b=e;}return b;}
static double add(){double b=1e18;for(int i=0;i<300;i++){double s=now();long x=100000;asm volatile("1: dec %0\njnz 1b":"+r"(x));double e=now()-s;if(e<b)b=e;}return 100000/b;}
int main(){char*a=aligned_alloc(4096,1<<16);memset(a,1,1<<16);double g=add();
printf("GHz %.2f\n",g);
for(int k=0;k<2;k++){
#define R(f) {double t=best(f,a,a+32768);printf("%s %.0f ns %.0f cycles\n",#f,t,t*g);}
R(p384_y)R(p384_z)R(p521_y)R(p521_z)}}

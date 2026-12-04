#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <x86intrin.h>
void nb384(void*),nb521(void*),o_vg_p384_mul_base_ifma(void*),o_vg_p521_mul_base_ifma(void*);
static uint8_t buf[8192] __attribute__((aligned(64)));
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static void set(int n){ uint64_t*w=(uint64_t*)(buf+64); memset(buf,0,8192);
 if(n==6){uint64_t p[6]={0xffffffff,0xffffffff00000000,0xfffffffffffffffe,-1,-1,-1};memcpy(w,p,48);uint64_t q[6]={0xecec196accc52973,0x581a0db248b0a77a,0xc7634d81f4372ddf,-1,-1,-1};memcpy(w+6,q,48);}
 else {for(int i=0;i<8;i++)w[i]=-1;w[8]=511;}
 w[4*n]=1; for(int i=0;i<n-1;i++)w[31*n+i]=0x123456789abcdef1ull*(i*7+3); }
int main(){ for(int r=0;r<3;r++){ void(*f[4])(void*)={o_vg_p384_mul_base_ifma,nb384,o_vg_p521_mul_base_ifma,nb521}; const char*nm[]={"384 old","384 new","521 old","521 new"};
 static uint64_t t[4][4001]; for(int i=0;i<4000;i++)for(int k=0;k<4;k++){ set(k<2?6:9); f[k](buf); set(k<2?6:9); unsigned a;uint64_t s=__rdtscp(&a); f[k](buf); t[k][i]=__rdtscp(&a)-s;}
 for(int k=0;k<4;k++){qsort(t[k],4000,8,cmp);printf("cycles %s %lu %lu\n",nm[k],t[k][400],t[k][2000]);}} }

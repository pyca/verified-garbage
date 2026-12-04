#include <stdio.h>
#include <time.h>
#include <stdint.h>
#include <string.h>
extern void vg_keccak_f1600_x2_sha3(void*,void*),vg_keccak_f1600_x3_sha3(void*,void*,void*),vg_keccak_f1600_sha3(void*,void*),vg_keccak_f1600(void*,void*);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static uint64_t s[64] __attribute__((aligned(64))),u[64],v[128],w[64] __attribute__((aligned(64)));
#define T(n,e) {double best=1e18;for(int r=0;r<400;r++){double a=now();for(int i=0;i<200;i++){e;}a=(now()-a)/200;if(a<best)best=a;}printf("%-14s %.1f ns\n",n,best);}
int main(){
 /* agreement */
 for(int i=0;i<25;i++){v[i]=i*0x9e3779b97f4a7c15ull;u[i]=v[i];s[2*i]=v[i];s[2*i+1]=v[i];}
 memcpy(w,v,200);
 vg_keccak_f1600_x3_sha3(s,u,v+32);vg_keccak_f1600(w,v+32);
 int bad=0;for(int i=0;i<25;i++)bad|=(s[2*i]!=w[i])|(s[2*i+1]!=w[i])<<1|(u[i]!=w[i])<<2;printf("bad %d\n",bad);
 for(int j=0;j<3;j++){
 T("x2 sha3",vg_keccak_f1600_x2_sha3(s,v))
 T("x3 sha3",vg_keccak_f1600_x3_sha3(s,u,v))
 T("x1 sha3",vg_keccak_f1600_sha3(u,v))
 T("x1 scalar",vg_keccak_f1600(u,v))}
}

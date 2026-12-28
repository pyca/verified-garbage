#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <x86intrin.h>
#include "vec.h"
typedef uint32_t (*F)(uint8_t *, const uint8_t *, const uint8_t *, uint64_t *);
extern uint32_t vg_ecdh_p384_ifma(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
extern uint32_t c_vg_ecdh_p384_ifma(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
extern uint32_t d_vg_ecdh_p384_ifma(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
extern uint32_t e_vg_ecdh_p384_ifma(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
extern uint32_t f_vg_ecdh_p384_ifma(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
extern uint32_t s_vg_ecdh_p384_ifma(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
static void hex(const char *s, uint8_t *o, int n){for(int i=0;i<n;i++){unsigned v;sscanf(s+2*i,"%2x",&v);o[i]=v;}}
static uint64_t scr[1024] __attribute__((aligned(64)));
static int check(F f){int bad=0,N=sizeof(V)/sizeof(V[0]);
  for(int i=0;i<N;i++){uint8_t d[48],peer[97],x[48],out[48];hex(V[i][0],d,48);hex(V[i][1],peer,97);hex(V[i][2],x,48);
    memset(out,0,48);f(out,d,peer,scr);if(memcmp(out,x,48))bad++;}return bad;}
int main(int argc,char**argv){
  F fs[]={vg_ecdh_p384_ifma,s_vg_ecdh_p384_ifma,c_vg_ecdh_p384_ifma,d_vg_ecdh_p384_ifma,e_vg_ecdh_p384_ifma,f_vg_ecdh_p384_ifma}; const char*nm[]={"main","split","plane","plch","leanpl","leanall"}; int K=6;
  for(int k=0;k<K;k++) printf("%s: %d bad\n",nm[k],check(fs[k]));
  uint8_t d[48],peer[97],out[48]; hex(V[10][0],d,48);hex(V[10][1],peer,97);
  uint64_t best[8]; for(int k=0;k<K;k++)best[k]=~0ULL;
  for(int r=0;r<40;r++) for(int k=0;k<K;k++) for(int j=0;j<50;j++){uint64_t t=__rdtsc();fs[k](out,d,peer,scr);t=__rdtsc()-t;if(t<best[k])best[k]=t;}
  for(int k=0;k<K;k++) printf("%s min %lu ticks (%.3f)\n",nm[k],best[k],(double)best[k]/best[0]);
}

#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
void callw(void *f, void *area, long n); void spin(long);
uint32_t hx_ecdh_p521(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*), vg_ecdh_p521(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*), vg_ecdh_p521_neon(uint8_t*,const uint8_t*,const uint8_t*,uint64_t*);
#define F(x) void x(void);
F(vg_p521_dbl58)F(vg_p521_dbl58_neon)F(vg_p521_dbl58_neon_tail)F(vg_p521_madd58)F(vg_p521_madd58_neon)F(vg_p521_mul58)F(vg_p521_sqr58)F(vg_p521_ecdh_digit58)
#ifndef __APPLE__
void theirs5(uint64_t*,const uint64_t*,const uint64_t*), theirs10(uint64_t*,const uint64_t*,const uint64_t*);
#endif
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static double ghz;
#define BEST(name,div,n,code) do{double b=1e18;for(int r=0;r<41;r++){double t=now();for(int i=0;i<(n);i++){code;}t=(now()-t)/(n);if(t<b)b=t;}printf("%-28s %9.1f ns %9.0f cycles\n",name,b/(div),b/(div)*ghz);}while(0)
static const char*GX="00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66";
static const char*GY="011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650";
static void hex(const char*s,uint8_t*o){for(int i=0;i<66;i++){unsigned v;sscanf(s+2*i,"%2x",&v);o[i]=v;}}
static void limbs(const uint8_t*b,uint64_t*l){memset(l,0,72);for(int i=0;i<521;i++)if(b[65-i/8]>>(i%8)&1)l[i/58]|=1ull<<(i%58);}
#include "/tmp/dbl.h"
void callh(void*,void*,long);
int main(void){setvbuf(stdout,0,_IONBF,0);
  static uint8_t area[65536] __attribute__((aligned(64)));static uint64_t scr[2048] __attribute__((aligned(64)));
  uint8_t peer[133],d[66],out[66],out2[66];peer[0]=4;hex(GX,peer+1);hex(GY,peer+67);
  for(int i=0;i<66;i++)d[i]=i*37+5;d[0]=0;
  double b=1e18;for(int r=0;r<200;r++){double t=now();spin(20000);t=now()-t;if(t<b)b=t;}ghz=160000/b;printf("clock %.3f GHz\n",ghz);
  srand(1);for(size_t i=0;i<sizeof area/8;i++)((uint64_t*)area)[i]=(((uint64_t)rand()<<31)^rand())&((1ull<<58)-1);
  uint32_t r1=vg_ecdh_p521(out,d,peer,scr),r2=vg_ecdh_p521_neon(out2,d,peer,scr);
  printf("ours ok %u %u same %d\n",r1,r2,!memcmp(out,out2,66));
  uint64_t k[9]={0},P[27]={0},R[27];for(int i=0;i<66;i++)k[i/8]|=(uint64_t)d[65-i]<<(8*(i%8));
  limbs(peer+1,P);limbs(peer+67,P+9);P[18]=1;
  uint32_t r3=hx_ecdh_p521(out2,d,peer,scr);printf("ours new ok %u same %d\n",r3,!memcmp(out,out2,66));
  BEST("ours NEW",1,40,hx_ecdh_p521(out2,d,peer,scr));BEST("ours ecdh",1,40,vg_ecdh_p521(out,d,peer,scr));
  BEST("ours ecdh neon",1,40,vg_ecdh_p521_neon(out,d,peer,scr));
#ifndef __APPLE__
  BEST("theirs [k]P",1,40,theirs5(R,k,P));
  BEST("theirs [k]P +435 dbl",1,40,theirs10(R,k,P));
#endif
#define H(f) BEST(#f,1000,1,callh((void*)f,area,1000))
}

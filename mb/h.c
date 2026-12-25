#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
void run(void *f, void *buf, long n, long dummy, int outoff); void nop_fn(void); long addchain(long n);
void vg_p384_mul_mod_p(void), vg_p384_sqr_mod_p(void), vg_p384_plain_double(void), vg_p521_mul58(void), vg_p521_sqr58(void), vg_p521_dbl58(void);
void fe48_mul(uint64_t *o, const uint64_t *a, const uint64_t *b);
void fe48_mul_apart(void),fe48_mul_chain(void),fe48_sqr_apart(void),fe48_sqr_chain(void);
static double now(){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }
static uint8_t buf[8192] __attribute__((aligned(64)));
static int outoff=0;
static double best(void *f, long n){ double b=1e9; for(int r=0;r<7;r++){ double t=now(); run(f,buf,n,0,outoff); t=now()-t; if(t<b)b=t;} return b/n; }
int main(){
  for(int i=0;i<8192;i++) buf[i]=(uint8_t)(i*131+7);
  // clear top bits of 48-bit? not needed for timing of constant-time code
  double t=now(); addchain(100000000); t=now()-t; double ghz = 8e8/t/1e9;
  printf("freq ~ %.3f GHz (dependent adds)\n", ghz);
  long n=200000; double c0=best((void*)nop_fn,n)*ghz*1e9;
  printf("call overhead %.1f cycles\n", c0);
  struct { const char *name; void *f; } fs[] = { {"vg_p384_mul_mod_p",(void*)vg_p384_mul_mod_p},{"vg_p384_sqr_mod_p",(void*)vg_p384_sqr_mod_p},{"vg_p384_plain_double",(void*)vg_p384_plain_double},{"vg_p521_mul58",(void*)vg_p521_mul58},{"vg_p521_sqr58",(void*)vg_p521_sqr58},{"vg_p521_dbl58",(void*)vg_p521_dbl58} };
  for(unsigned i=0;i<sizeof fs/sizeof fs[0];i++){ double c=best(fs[i].f,n)*ghz*1e9 - c0; printf("%-24s %7.1f cycles\n", fs[i].name, c); }
  outoff=64; printf("chained (out = a):\n");
  { void *g[]={(void*)vg_p384_mul_mod_p,(void*)vg_p384_sqr_mod_p}; const char*nm[]={"vg_p384_mul_mod_p","vg_p384_sqr_mod_p"}; for(int i=0;i<2;i++) printf("%-24s %7.1f cycles\n", nm[i], best(g[i],n)*ghz*1e9-c0); }
  outoff=0;
  for(int i=0;i<8192;i+=8) *(uint64_t*)(buf+i) &= (1ULL<<48)-1;
  { void *g[]={(void*)fe48_mul_apart,(void*)fe48_mul_chain,(void*)fe48_sqr_apart,(void*)fe48_sqr_chain}; const char*nm[]={"fe48_mul apart","fe48_mul chain","fe48_sqr apart","fe48_sqr chain"}; for(int i=0;i<4;i++) printf("%-24s %7.1f cycles\n", nm[i], best(g[i],n)*ghz*1e9-c0); }
  uint64_t a[8],b[8],o[8]; for(int i=0;i<8;i++){a[i]=(0x123456789abcULL*(i+3))&((1ULL<<48)-1); b[i]=(0xfedcba987654ULL*(i+5))&((1ULL<<48)-1);}
  double bb=1e9; for(int r=0;r<7;r++){ double t=now(); for(long i=0;i<n;i++){ fe48_mul(o,a,b); memcpy(a,o,64); __asm__ volatile("":::"memory"); } t=now()-t; if(t<bb)bb=t; }
  printf("%-24s %7.1f cycles (dependent chain)\n", "fe48_mul (C, mine)", bb/n*ghz*1e9);
  bb=1e9; uint64_t oo[4][8]; for(int r=0;r<7;r++){ double t=now(); for(long i=0;i<n;i++){ fe48_mul(oo[i&3],a,b); __asm__ volatile("":::"memory"); } t=now()-t; if(t<bb)bb=t; }
  printf("%-24s %7.1f cycles (independent)\n", "fe48_mul (C, mine)", bb/n*ghz*1e9);
  return 0;
}

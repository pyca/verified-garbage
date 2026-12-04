#include "p58.h"
#undef L
#include "p36.h"
#include <stdio.h>
#include <time.h>
#ifdef __APPLE__
#define SY "_"
#else
#define SY ""
#endif
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define CALL(f,o,a,b) do{register void*r0 asm("x0")=mem;register u64 r1 asm("x1")=o;register u64 r2 asm("x2")=a;register u64 r3 asm("x3")=b;asm volatile("bl " SY #f:"+r"(r0),"+r"(r1),"+r"(r2),"+r"(r3)::"x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x19","x20","x21","x22","x23","x24","x25","x26","x27","x28","x30","cc","memory","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31");}while(0)
static u64 mem[4096] __attribute__((aligned(64)));
static double cyc;
#define T(name,n,body) do{double best=1e18;for(int r=0;r<9;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-16s %8.1f ns %8.1f cycles\n",name,best,best/cyc);}while(0)
static void canon(u64*a){ for(int r=0;r<4;r++){u64 c=0;for(int i=0;i<9;i++){a[i]+=c;c=a[i]>>58;a[i]&=M58;}a[0]+=2*c;} u64 t=a[8]>>57; a[8]&=M58>>1; a[0]+=t; u64 c=0;for(int i=0;i<9;i++){a[i]+=c;c=a[i]>>58;a[i]&=M58;} }
int main(){setbuf(stdout,0);
 {double best=1e18;for(int r=0;r<9;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n eor %0,%0,x9\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f cycles\n",cyc);}
 for(int i=0;i<4096;i++){mem[i]=0x123456789abcdefull*(i+1);if(i%9==8)mem[i]&=255;}
 u64 a[9],b[9],d[9],e[9],p[27],q[27];
 for(int i=0;i<9;i++){a[i]=(mem[i]*77)&M58;b[i]=(mem[i+9]*91)&M58;}
 m58(d,a,b);m36(e,a,b);canon(d);canon(e);printf("mul agree %d cycles\n",!memcmp(d,e,72));
 s58(d,a);s36(e,a);canon(d);canon(e);printf("sqr agree %d cycles\n",!memcmp(d,e,72));
 for(int i=0;i<27;i++)p[i]=q[i]=(mem[i]*55)&M58;
 dbl58(p);dbl36(q);for(int i=0;i<3;i++){canon(p+9*i);canon(q+9*i);}printf("dbl agree %d cycles\n",!memcmp(p,q,216));
 T("cur double",5000,CALL(vg_p521_window_double,0,0,0));
 T("cur prod",20000,CALL(vg_p521_prod_mod_p,1600,1600,1800)); T("cur sqr",20000,CALL(vg_p521_sqr_mod_p,1600,1600,1800));
 T("m58",20000,m58(a,a,b)); T("s58",20000,s58(a,a)); T("m36",20000,m36(a,a,b)); T("s36",20000,s36(a,a));
 T("m58 thr",20000,m58(d,a,b);asm volatile("":::"memory")); T("m36 thr",20000,m36(d,a,b);asm volatile("":::"memory"));
 T("dbl58",5000,dbl58(p)); T("dbl36",5000,dbl36(p)); T("dbl36m",5000,dbl36m(p));
 printf("%llx\n",(unsigned long long)(a[0]^d[1]^p[3]));
 return 0;}

#include "p58.h"
#undef M58
#undef NI
#define u128 u128_
#define u64 u64_
#include "k.h"
#undef u128
#undef u64
#include <stdio.h>
#include <time.h>
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define CL "x1","x2","x3","x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x19","x20","x21","x22","x23","x24","x25","x26","x27","x28","x30","cc","memory","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31"
#define CALL(f,o,a,b) do{register void*r0 asm("x0")=mem;register u64 r1 asm("x1")=o;register u64 r2 asm("x2")=a;register u64 r3 asm("x3")=b;asm volatile("bl _" #f:"+r"(r0),"+r"(r1),"+r"(r2),"+r"(r3)::"x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x19","x20","x21","x22","x23","x24","x25","x26","x27","x28","x30","cc","memory","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31");}while(0)
static u64 mem[2048] __attribute__((aligned(64)));
static double cyc;
#define CALLP(f) do{register void*r0 asm("x0")=mem;register u64 r1 asm("x1")=(u64)(mem+200);register u64 r2 asm("x3")=(u64)(mem+200);register u64 r3 asm("x4")=(u64)(mem+230);register u64 r5 asm("x5")=(u64)(mem+200);register u64 r15 asm("x15")=(u64)(mem+200);asm volatile("bl _" #f:"+r"(r0),"+r"(r1),"+r"(r2),"+r"(r3),"+r"(r5),"+r"(r15)::"x2","x6","x7","x8","x9","x10","x11","x12","x13","x14","x16","x17","x19","x20","x21","x22","x23","x24","x25","x26","x27","x28","x30","cc","memory");}while(0)
#define T(name,n,body) do{double best=1e18;for(int r=0;r<7;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-28s %8.1f ns %8.1f cyc\n",name,best,best/cyc);}while(0)
#define T2(name,k,code) do{double best=1e18;for(int r=0;r<5;r++){double t=now();asm volatile("mov x9,#1\n mov x28,#2000\n1: .rept 50\n" code "\n .endr\n subs x28,x28,#1\n b.ne 1b":::"x1","x2","x3","x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x20","x21","x22","x28","cc","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12");t=(now()-t)/(100000.*k);if(t<best)best=t;}printf("%-28s %8.3f ns %8.3f cyc\n",name,best,best/cyc);}while(0)
int main(){setbuf(stdout,0);
 {double best=1e18;for(int r=0;r<5;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n add %0,%0,#1\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f\n",cyc);}
 for(int i=0;i<2048;i++)mem[i]=0x123456789abcdefull*(i+1);
#define LAT(f) T(#f " lat",20000,CALL(f,1600,1600,1800));T(#f " thr",20000,CALL(f,1600,2000,1800));
#define LATP(f) T(#f " lat",20000,CALLP(f));
 for(int i=0;i<2048;i++)if(i%9==8)mem[i]&=255;
 LAT(vg_p521_mul_mod_p) LAT(vg_p521_prod_mod_p) LAT(vg_p521_sqr_mod_p) LATP(vg_p521_add_mod_p)
 LAT(vg_p384_mul_mod_p) LAT(vg_p384_sqr_mod_p) LATP(vg_p384_add_mod_p)
 T("p384 window_double",5000,CALL(vg_p384_window_double,0,0,0));
 T("p521 window_double",5000,CALL(vg_p521_window_double,0,0,0));
 u64 a[9],b[9],d[9],p[27];for(int i=0;i<9;i++)a[i]=b[i]=mem[i]&M58;for(int i=0;i<27;i++)p[i]=mem[i]&M58;
 T("m58 lat",20000,m58(a,a,b)); T("m58 thr",20000,m58(d,a,b);asm volatile("":::"memory")); T("s58 lat",20000,s58(a,a)); T("s58 thr",20000,s58(d,a);asm volatile("":::"memory"));
 {u64 A[9],B[9],D[9];for(int i=0;i<9;i++)A[i]=B[i]=mem[i+9]; T("km lat",20000,km((void*)A,(void*)A,(void*)B));T("km thr",20000,km((void*)D,(void*)A,(void*)B);asm volatile("":::"memory"));T("ks lat",20000,ks((void*)A,(void*)A));T("ks thr",20000,ks((void*)D,(void*)A);asm volatile("":::"memory"));}
 T("dbl58",5000,dbl58(p));
 printf("%llx\n",(unsigned long long)(a[0]^d[1]^p[3]));
 return 0;}

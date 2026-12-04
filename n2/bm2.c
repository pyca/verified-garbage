#include <stdio.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64;
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define CLB "x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x20","x21","x22","x23","x24","x25","x26","x27","x28","x30","cc","memory","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31"
#define CALL(f,a0,o,a,b) do{register u64 r0 asm("x0")=(u64)(a0);register u64 r1 asm("x1")=(u64)(o);register u64 r2 asm("x2")=(u64)(a);register u64 r3 asm("x3")=(u64)(b);register u64 r19 asm("x19")=5;asm volatile("bl _" #f:"+r"(r0),"+r"(r1),"+r"(r2),"+r"(r3),"+r"(r19)::CLB);}while(0)
static u64 mem[4096] __attribute__((aligned(64)));
static double cyc;
#define T(name,n,body) do{double best=1e18;for(int r=0;r<9;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-22s %9.1f ns %9.1f cycles\n",name,best,best/cyc);}while(0)
int main(){setbuf(stdout,0);
 {double best=1e18;for(int r=0;r<9;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n add %0,%0,#1\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f cycles\n",cyc);}
 for(int i=0;i<4096;i++){mem[i]=0x123456789abcdefull*(i+1);if(i%9==8)mem[i]&=255;}
 static uint8_t out[66],d[66],peer[133]; for(int i=0;i<66;i++)d[i]=i+1; d[0]=0; peer[0]=4; for(int i=1;i<133;i++)peer[i]=i; peer[1]=peer[67]=0;
 T("ecdh",300,CALL(vg_ecdh_p521,out,d,peer,mem));
 T("double",5000,CALL(vg_p521_window_double,mem,0,0,0));
 T("madd",5000,CALL(vg_madd,mem,0,0,0));
 T("entry",5000,CALL(vg_p521_window_entry,mem,0,0,0));
 T("inv9",2000,CALL(vg_inv9,mem,0,0,0));
 T("window_add",5000,CALL(vg_p521_window_add,mem,0,0,0));
 T("check_point",3000,CALL(vg_p521_check_point,mem,0,0,0));
 T("prod",20000,CALL(vg_p521_prod_mod_p,mem,1600,1600,1800));
 T("sqr",20000,CALL(vg_p521_sqr_mod_p,mem,1600,1600,1800));
 for(int i=0;i<3;i++){CALL(vg_p521_window_double,mem,0,0,0);}
 T("4dbl+entry+madd",3000,CALL(vg_p521_window_double,mem,0,0,0);CALL(vg_p521_window_double,mem,0,0,0);CALL(vg_p521_window_double,mem,0,0,0);CALL(vg_p521_window_double,mem,0,0,0);CALL(vg_p521_window_entry,mem,0,0,0);CALL(vg_madd,mem,0,0,0));
 return 0;}

#include <stdio.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64;
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#ifdef __APPLE__
#define U "_"
#else
#define U ""
#endif
#define CLB "x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x20","x21","x22","x23","x24","x25","x26","x27","x28","x30","cc","memory","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31"
#define CALL(f) do{register u64 r0 asm("x0")=(u64)mem;register u64 r1 asm("x1")=0;register u64 r2 asm("x2")=0;register u64 r3 asm("x3")=0;register u64 r19 asm("x19")=5;asm volatile("bl " U #f:"+r"(r0),"+r"(r1),"+r"(r2),"+r"(r3),"+r"(r19)::CLB);}while(0)
static u64 mem[4096] __attribute__((aligned(64)));
static double cyc;
#define T(name,n,body) do{double best=1e18;for(int r=0;r<15;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-22s %9.1f ns %9.1f cycles\n",name,best,best/cyc);}while(0)
int main(){setbuf(stdout,0);
 {double best=1e18;for(int r=0;r<9;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n eor %0,%0,x9\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f cycles\n",cyc);}
 for(int i=0;i<4096;i++){mem[i]=0x123456789abcdefull*(i+1);if(i%9==8)mem[i]&=255;}
#define D CALL(vg_p521_window_double)
 T("old double",5000,D); T("old madd",5000,CALL(vg_madd)); T("old entry",5000,CALL(vg_p521_window_entry));
 T("old 4d+entry+m",2000,D;D;D;D;CALL(vg_p521_window_entry);CALL(vg_madd));
 for(int i=0;i<4096;i++){mem[i]=0x123456789abcdefull*(i+1);} for(int i=0;i<40;i++)mem[8+9*i+8]&=255;
 T("- dbl",5000,CALL(dblf)); T("- madd",5000,CALL(maddf)); T("- window",2000,CALL(winf));
 T("p dbl",5000,CALL(dblfp)); T("p madd",5000,CALL(maddfp)); T("p window",2000,CALL(winfp));
 T("c dbl",5000,CALL(dblfc)); T("c madd",5000,CALL(maddfc)); T("c window",2000,CALL(winfc));
 T("pc dbl",5000,CALL(dblfpc)); T("pc madd",5000,CALL(maddfpc)); T("pc window",2000,CALL(winfpc));
 return 0;}
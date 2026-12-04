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
#define CLB2 "x1","x2","x3","x19","x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x20","x21","x22","x23","x24","x25","x26","x30","cc","memory","v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31"
#define CALL(f) do{register u64 r0 asm("x0")=(u64)mem;register u64 r1 asm("x1")=0;register u64 r2 asm("x2")=0;register u64 r3 asm("x3")=0;register u64 r19 asm("x19")=5;asm volatile("bl " U #f:"+r"(r0),"+r"(r1),"+r"(r2),"+r"(r3),"+r"(r19)::CLB);}while(0)
void go(u64,u64*);
static u64 mem[4096] __attribute__((aligned(64)));
static double cyc;
#define T(name,n,body) do{double best=1e18;for(int r=0;r<15;r++){double t=now();for(int it=0;it<n;it++){body;}t=(now()-t)/(n);if(t<best)best=t;}printf("%-22s %9.1f ns %9.1f cycles\n",name,best,best/cyc);}while(0)
u64 VG_P384_COMB[43000]={1};
int main(){setbuf(stdout,0);
 {double best=1e18;for(int r=0;r<9;r++){double t=now();u64 x=1;asm volatile("mov x9,#0x10000\n1: .rept 100\n eor %0,%0,x9\n .endr\n subs x9,x9,#1\n b.ne 1b":"+r"(x)::"x9","cc");t=now()-t;if(t<best)best=t;}cyc=best/6553600;printf("ns/cycle %.4f cycles\n",cyc);}
 for(int i=0;i<4096;i++){VG_P384_COMB[i]=mem[i]=0x123456789abcdefull*(i+1);if(i%9==8)mem[i]&=255;}


#define C2(f) do{register u64 r0 asm("x0")=(u64)mem;asm volatile("add x26,x0,#96\nadd x27,x0,#192\nadd x28,x0,#96\nadd x1,x0,#1024\nins v29.d[1],x1\nbl " U #f:"+r"(r0)::CLB2,"x27","x28");}while(0)
#define C0(f) do{register u64 r0 asm("x0")=(u64)mem;asm volatile("bl " U #f:"+r"(r0)::CLB2,"x27","x28");}while(0)

 T("old",300,C0(vg_p384_comb));
 T("new",300,C0(comb));
 T("new0",300,C0(comb0));
 T("new1",300,C0(comb1));
 T("new2",300,C0(comb2));
 T("new3",300,C0(comb3));
 T("new4",300,C0(comb4));
 T("new5",300,C0(comb5));
 T("new",300,C0(comb));
 T("new0",300,C0(comb0));
 T("new1",300,C0(comb1));
 T("new2",300,C0(comb2));
 T("new3",300,C0(comb3));
 T("new4",300,C0(comb4));
 T("new5",300,C0(comb5));
 return 0;}

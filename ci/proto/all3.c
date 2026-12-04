#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef uint32_t u32;typedef uint64_t u64;
#define D(x) void x(u32*,u32*);
D(new_ntt)D(s0)D(cg)D(cgr)D(s2)D(s123)D(s13)D(s2o)D(s123o)D(s3)D(s23)D(mg)D(mp)D(mi)D(mo)D(fz)D(wa)D(fpa)D(fpb)D(fpc)void zsf(u32*,const void*,const void*);extern const char zidx[];void zsfn(u32*,const void*,const void*);
#define Q 8380417
__attribute__((aligned(64))) u32 MLDSA_ZETAS[256+16];
static u64 pw(u64 b,int e){u64 r=1;while(e){if(e&1)r=r*b%Q;b=b*b%Q;e>>=1;}return r;}
static int brv(int k){int r=0;for(int i=0;i<8;i++)r|=((k>>i)&1)<<(7-i);return r;}
static double ns(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define BENCH(name,call) {double best=1e18;for(int r=0;r<300;r++){double t=ns();for(int i=0;i<1000;i++){u32*b=B[i%6];call;}t=ns()-t;if(t<best)best=t;}printf("%-12s %7.1f ns\n",name,best/1000);}
static u32 B[6][256] __attribute__((aligned(64)));
int main(){for(int k=0;k<256;k++)MLDSA_ZETAS[k]=pw(1753,brv(k))*((1ull<<32)%Q)%Q;static u32 s[2048] __attribute__((aligned(64)));
static u32 a[256] __attribute__((aligned(64))),d[256] __attribute__((aligned(64)));{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);cg(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad cg %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);cgr(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad cgr %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s0(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s0 %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s2(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s2 %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s123(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s123 %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s13(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s13 %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s2o(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s2o %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s123o(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s123o %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s3(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s3 %d\n",y);}{int y=0;for(int t=0;t<100;t++){for(int i=0;i<256;i++)a[i]=d[i]=rand()%8380417;new_ntt(a,s);s23(d,s);y+=!!memcmp(a,d,1024);}if(y)printf("bad s23 %d\n",y);}BENCH("tbl",wa(b,s));BENCH("mg",mg(b,s));BENCH("mp",mp(b,s));BENCH("mi",mi(b,s));BENCH("mo",mo(b,s));BENCH("fz",fz(b,s));BENCH("unmerged",zsf(b,MLDSA_ZETAS,zidx));
BENCH("s0",s0(b,s));BENCH("cg",cg(b,s));BENCH("cgr",cgr(b,s));BENCH("s2",s2(b,s));BENCH("s123",s123(b,s));BENCH("s13",s13(b,s));BENCH("s2o",s2o(b,s));BENCH("s123o",s123o(b,s));BENCH("s3",s3(b,s));BENCH("s23",s23(b,s));}

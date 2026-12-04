#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef uint32_t u32;typedef uint64_t u64;void new_ntt(u32*,u32*);void new_montgomery_inv_ntt(u32*,u32*);void fz(u32*,u32*);void iz(u32*,u32*);void wa(u32*,u32*);void wi(u32*,u32*);
void dz(u32*,u32*,u32*);void vg_mldsa_dot5_avx2(u32*,u32*,u32*);
void icg(u32*,u32*);void iz_s23(u32*,u32*);void iz_s23a(u32*,u32*);void iz_s23b(u32*,u32*);void iz_s23ab(u32*,u32*);void iz_s23ac(u32*,u32*);void iz_s23abc(u32*,u32*);void iz_s23bc(u32*,u32*);void iz_s23c(u32*,u32*);void iz_s23abo(u32*,u32*);
#define Q 8380417
__attribute__((aligned(64))) u32 MLDSA_ZETAS[256+16];
static u64 pw(u64 b,int e){u64 r=1;while(e){if(e&1)r=r*b%Q;b=b*b%Q;e>>=1;}return r;}
static int brv(int k){int r=0;for(int i=0;i<8;i++)r|=((k>>i)&1)<<(7-i);return r;}
static double ns(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define BENCH(name,call) {double best=1e18;for(int r=0;r<300;r++){double t=ns();for(int i=0;i<1000;i++){u32*b=B[i%6];call;}t=ns()-t;if(t<best)best=t;}printf("%-12s %7.1f ns\n",name,best/1000);}
static u32 B[6][256] __attribute__((aligned(64)));
static u32 A[7*256] __attribute__((aligned(64))),C[7*256] __attribute__((aligned(64)));
int main(){for(int k=0;k<256;k++)MLDSA_ZETAS[k]=pw(1753,brv(k))*((1ull<<32)%Q)%Q;
static u32 a[256] __attribute__((aligned(64))),b[256] __attribute__((aligned(64))),s[2048] __attribute__((aligned(64)));
int x=0,y=0,z=0;for(int t=0;t<1000;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;if(t%5==0)for(int i=0;i<256;i++)a[i]=b[i]=rand()%2*8380416;new_ntt(a,s);fz(b,s);
x+=!!memcmp(a,b,1024);for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz(b,s);y+=!!memcmp(a,b,1024);
for(int i=0;i<5*256;i++)A[i]=rand()%Q,C[i]=rand()%Q;dz(a,A,C);vg_mldsa_dot5_avx2(b,A,C);z+=!!memcmp(a,b,1024);}printf("bad %d %d %d\n",x,y,z);
{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23 %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23a(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23a %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23b(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23b %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23ab(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23ab %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23ac(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23ac %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23abc(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23abc %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23bc(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23bc %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23c(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23c %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);iz_s23abo(b,s);y+=!!memcmp(a,b,1024);}if(y)printf("bad s23abo %d\n",y);}{int y=0;for(int t=0;t<200;t++){for(int i=0;i<256;i++)a[i]=b[i]=rand()%8380417;new_montgomery_inv_ntt(a,s);icg(b,s);y+=!!memcmp(a,b,1024);}printf("icg bad %d\n",y);}BENCH("icg",icg(b,s));BENCH("inv tbl",wi(b,s));BENCH("iz_s23",iz_s23(b,s));BENCH("iz_s23a",iz_s23a(b,s));BENCH("iz_s23b",iz_s23b(b,s));BENCH("iz_s23ab",iz_s23ab(b,s));BENCH("iz_s23ac",iz_s23ac(b,s));BENCH("iz_s23abc",iz_s23abc(b,s));BENCH("iz_s23bc",iz_s23bc(b,s));BENCH("iz_s23c",iz_s23c(b,s));BENCH("iz_s23abo",iz_s23abo(b,s));}
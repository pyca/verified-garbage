#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
typedef void F(uint64_t*,uint64_t*,uint64_t*);
extern F *const fs[]; extern const int nf,kind;
static uint64_t st[64] __attribute__((aligned(64))),s1[32] __attribute__((aligned(64))),sc[256] __attribute__((aligned(64)));
static inline double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return t.tv_sec*1e9+t.tv_nsec;}
#ifndef R
#define R 14
#endif
#define K 24
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return x<y?-1:x>y;}
static void run(int k){if(kind==3)fs[k](st,s1,sc);else fs[k](st,sc,sc);}
int main(){static double b[200][R];uint64_t h=0;
 for(int k=0;k<nf;k++){memset(st,0,sizeof st);memset(s1,0,sizeof s1);run(k);uint64_t g=1;for(int i=0;i<(kind==1?25:50);i++)g=(g^st[i])*0x100000001b3ull;if(kind==3)for(int i=0;i<25;i++)g=(g^s1[i])*0x100000001b3ull;
  if(st[0]!=0xF1258F7940E1DDE7ull||(kind==3&&s1[1]!=0x84D5CCF933C0478Aull)||(k&&g!=h)){fprintf(stderr,"WRONG %d %llx\n",k,(unsigned long long)st[0]);return 1;}h=g;}
 for(int r=0;r<R;r++)for(int k=0;k<nf;k++){run(k);double t=now();for(int i=0;i<K;i++)run(k);b[k][r]=(now()-t)/K;}
 for(int k=0;k<nf;k++){qsort(b[k],R,8,cmp);double s=0;for(int i=0;i<4;i++)s+=b[k][i];printf("%.3f\n",s/4);}}

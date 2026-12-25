#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
typedef void F(void*,void*,void*,void*,void*,void*,void*,void*);
extern F *const fs[]; extern const int nf;
#define B 16384
static uint8_t b[8][B+4096] __attribute__((aligned(4096))),s[8][B];
static inline double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);return t.tv_sec*1e9+t.tv_nsec;}
#ifndef R
#define R 14
#endif
#define K 12
static int cmp(const void*a,const void*b){double x=*(double*)a,y=*(double*)b;return x<y?-1:x>y;}
static void run(int k){for(int i=0;i<2;i++)fs[k](b[0]+4096,b[1],b[2],b[3],b[4],b[5],b[6],b[7]);}
int main(){static double t[200][R];uint64_t h=0;for(int i=0;i<8;i++)for(int j=0;j<B;j+=4){uint32_t v=strstr(NAME,"mlkem")?(rand()%3329)|(rand()%3329)<<16:rand()%8380417;memcpy(s[i]+j,&v,4);}
 for(int k=0;k<nf;k++){memset(b,0,sizeof b);for(int i=0;i<8;i++)memcpy(b[i]+(i?0:4096),s[i],B);run(k);uint64_t g=1;for(int i=0;i<8;i++)for(int j=0;j<B+4096;j+=8)g=(g^*(uint64_t*)(b[i]+j))*0x100000001b3ull,g^=g>>29;
  if(k&&g!=h){fprintf(stderr,"WRONG %d\n",k);return 1;}h=g;}
 for(int r=0;r<R;r++)for(int k=0;k<nf;k++){run(k);double u=now();for(int i=0;i<K;i++)run(k);t[k][r]=(now()-u)/K/2;}
 for(int k=0;k<nf;k++){qsort(t[k],R,8,cmp);double q=0;for(int i=0;i<4;i++)q+=t[k][i];printf("%.3f\n",q/4);}}

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef int F(const void*,const void*,const void*,void*,void*,const void*,uint64_t);
#define D(x) extern F o##x##_sign, n##x##_sign;
D(g44) D(g65) D(g87) D(v44) D(v65) D(v87)
static uint8_t sk[6000],mu[64],rnd[32],s1[6000],s2[6000]; static uint8_t *sc;
static uint64_t r=88172645463325252ull; static uint64_t rn(){r^=r<<13;r^=r>>7;r^=r<<17;return r;}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static void key(int k,int l,int eta){int i=0;for(;i<128;i++)sk[i]=rn();int n=(eta==2?96:128)*(k+l);
 if(eta==4)for(;i<128+n;i++)sk[i]=(rn()%9)|((rn()%9)<<4);
 else for(;i<128+n;i+=3){uint32_t w=0;for(int j=0;j<8;j++)w|=(rn()%5)<<(3*j);sk[i]=w;sk[i+1]=w>>8;sk[i+2]=w>>16;}
 for(int j=0;j<416*k;j++)sk[i+j]=rn();}
static void run(const char*nm,F*o,F*n,int k,int l,int eta,int sl,int reps){key(k,l,eta);int bad=0;double to=1e18,tn=1e18;
 int M=64; static uint8_t mus[64][64];for(int i=0;i<M;i++)for(int j=0;j<64;j++)mus[i][j]=rn();
 for(int q=0;q<reps;q++){double a=now();for(int i=0;i<M;i++)o(sk,mus[i],rnd,s1,sc,sk,0);double b=now();for(int i=0;i<M;i++)n(sk,mus[i],rnd,s2,sc,sk,0);double c=now();
  if(b-a<to)to=b-a;if(c-b<tn)tn=c-b;}
 for(int i=0;i<M;i++){memset(s1,0,6000);memset(s2,1,sl);int x=o(sk,mus[i],rnd,s1,sc,sk,0),y=n(sk,mus[i],rnd,s2,sc,sk,0);bad+=(x!=1)||(y!=1)||memcmp(s1,s2,sl);}
 printf("%s bad %d old %.0f new %.0f ns %+.1f%%\n",nm,bad,to/M,tn/M,(tn/to-1)*100);}
int main(int c,char**v){int R=c>1?atoi(v[1]):200;sc=aligned_alloc(64,1<<20);
 run("44 gen",og44_sign,ng44_sign,4,4,2,2420,R);run("65 gen",og65_sign,ng65_sign,6,5,4,3309,R);run("87 gen",og87_sign,ng87_sign,8,7,2,4627,R);
 run("44 sha3",ov44_sign,nv44_sign,4,4,2,2420,R);run("65 sha3",ov65_sign,nv65_sign,6,5,4,3309,R);run("87 sha3",ov87_sign,nv87_sign,8,7,2,4627,R);}

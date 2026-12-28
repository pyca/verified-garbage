#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
u64 tramp(void*,u64*,u64);u64 cal(void);
#define X(n) extern void n(void);
#include "fns.h"
#undef X
struct{const char*n;void*f;}F[]={
#define X(n) {#n,n},
#include "fns.h"
};
static _Alignas(4096) uint8_t ws[262144];
static const u64 P[6]={0xffffffffull,0xffffffff00000000ull,0xfffffffffffffffeull,-1ull,-1ull,-1ull};
static void rnd(void){for(int j=0;j<8192;j++)((u64*)ws)[j]=(j*0x9e3779b97f4a7c15ull)>>17; memcpy(ws+64,P,48);}
int main(int c,char**v){
 u64 r[12]={0};r[10]=(u64)ws+16384;r[11]=(u64)ws+17408;r[9]=(u64)ws+49152; r[0]=(u64)ws;
 if(!strcmp(v[1],"test")){ uint8_t k[48];
  while(fread(k,1,48,stdin)==48) for(unsigned i=0;i<sizeof F/sizeof*F;i++) if(strstr(F[i].n,"mul_base")){
   memset(ws,0xa5,sizeof ws); memcpy(ws+64,P,48); memcpy(ws+1552,k,48); tramp(F[i].f,r,1);
   for(int j=2136;j<2240;j++) if(ws[j]!=0xa5){fprintf(stderr,"%s wrote %d\n",F[i].n,j);exit(1);}
   for(int j=8192;j<65536;j++) if(ws[j]!=0xa5&&F[i].n[1]<0x67){fprintf(stderr,"%s wrote %d\n",F[i].n,j);exit(1);}
   printf("%s ",F[i].n); for(int j=0;j<144;j++)printf("%02x",ws[736+j]); puts(""); if(getenv("DUMP"))fwrite(ws+65536,1,131072,stderr); }
 } else { int n=sizeof F/sizeof*F; u64 best[256]; double cl=1e9; for(int i=0;i<30;i++){double x=cal()/4800000.;if(x<cl)cl=x;} printf("tsc per core cycle %.3f\n",cl); memset(best,255,sizeof best);
  int R=c>2?atoi(v[2]):300;
  for(int rep=0;rep<R;rep++) for(int i=0;i<n;i++){ int b=!!strstr(F[i].n,"mul_base"); int m=b?20:200;
   rnd();
   r[0]=(u64)ws; r[4]=(u64)ws+8192;r[5]=(u64)ws+9216;r[2]=(u64)ws+12288;r[3]=(u64)ws+13312;r[6]=(u64)ws+24576;r[7]=(u64)ws+14336;r[8]=(u64)ws+15360;
   r[1]=0; if(strstr(F[i].n,"mod_p")){r[1]=r[2]=736;r[3]=880;} if(strstr(F[i].n,"divsteps")||strstr(F[i].n,"inv"))continue;
   if(getenv("V"))fprintf(stderr,"%s\n",F[i].n); u64 t=tramp(F[i].f,r,m)*10/m; if(t<best[i])best[i]=t; }
  for(int i=0;i<n;i++)if(best[i]!=-1ull)printf("%-32s %8.1f\n",F[i].n,best[i]/10./cl);
 } }

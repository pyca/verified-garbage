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
static _Alignas(4096) uint8_t ws[65536];
int main(int c,char**v){
 // h test k(hex words le 72 bytes) M | h time
 u64 r[10]={0};r[9]=(u64)ws+49152; r[0]=(u64)ws;
 if(!strcmp(v[1],"test")){ uint8_t k[144]; 
  while(fread(k,1,144,stdin)==144) for(unsigned i=0;i<sizeof F/sizeof*F;i++) if(strstr(F[i].n,"mul_base")){
   memset(ws,0xa5,sizeof ws); memcpy(ws+2296,k,72); memcpy(ws+2224,k+72,72); tramp(F[i].f,r,1);
   printf("%s ",F[i].n); for(int j=0;j<216;j++)printf("%02x",ws[1072+j]); puts(""); }
 } else { int n=sizeof F/sizeof*F; u64 best[128]; double cl=1e9; for(int i=0;i<30;i++){double x=cal()/4800000.;if(x<cl)cl=x;} printf("tsc per core cycle %.3f\n",cl); memset(best,255,sizeof best);
  for(int rep=0;rep<200;rep++) for(int i=0;i<n;i++){ int b=!!strstr(F[i].n,"mul_base"); int m=b?20:200;
   for(int j=0;j<8192;j++)((u64*)ws)[j]=(j*0x9e3779b97f4a7c15ull)>>17;
   r[4]=(u64)ws+8192;r[5]=(u64)ws+9216;r[2]=(u64)ws+12288;r[6]=(u64)ws+24576;r[7]=3;r[8]=(u64)ws+8192;r[0]=(u64)ws;
   r[1]=r[3]=0; if(strstr(F[i].n,"mod_p")){r[1]=r[2]=1072;r[3]=2224;} if(getenv("V"))fprintf(stderr,"%s\n",F[i].n); u64 t=tramp(F[i].f,r,m)*10/m; if(t<best[i])best[i]=t; }
  for(int i=0;i<n;i++)printf("%-32s %8.1f\n",F[i].n,best[i]/10./cl);
 } }

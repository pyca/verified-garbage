#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "/tmp/dbl.h"
void callh(void*f,void*area,long n); void hyb_dbl(void);
int main(int c,char**v){ static uint8_t a[16384] __attribute__((aligned(64))); 
 for(unsigned i=0;i<sizeof bias/sizeof*bias;i++) memcpy(a+bias[i].at,bias[i].w,80);
 unsigned at; unsigned long long w; while(scanf("%u %llx",&at,&w)==2) memcpy(a+at,&w,8);
 long n; sscanf(v[1],"%ld",&n);
 if(n) callh((void*)hyb_dbl,a,n); if(c>2) callh((void*)hyb_add,a,1); if(c>3) callh((void*)hyb_dbl,a,3);
 for(int i=0;i<AREA;i+=8) printf("%llx\n",*(unsigned long long*)(a+i)); }

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
typedef void (*F)(void*,void*,void*,void*,void*,void*);
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
static uint8_t ct[1088],a[4608],t[1184],r[3584],m[32],z[1<<15] __attribute__((aligned(64)));
int main(){uint8_t*p=mmap(0,0xdd000,7,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);FILE*f=fopen("img","rb");if(fread(p,1,0xdd000,f)!=0xdd000)return 1;
 F e=(F)(p+0x89b80);double v[2];
 for(int k=0;k<2;k++){if(k){int32_t d=0x8db07-0x89e52-5;p[0x89e52]=0xe9;memcpy(p+0x89e53,&d,4);}
  double b=1e18;for(int i=0;i<3000;i++){double s=now();for(int j=0;j<50;j++)e(ct,a,t,r,m,z);double n=now()-s;if(n<b)b=n;}v[k]=b/50;}
 printf("now: K-PKE.Encrypt %.1f ns, of which products and transforms %.1f ns\n",v[0],v[0]-v[1]);}

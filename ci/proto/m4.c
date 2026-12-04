#include <stdio.h>
#include <stdint.h>
#include <time.h>
extern void x4(void*,void*,void*,void*),x8(void*,void*,void*,void*);
static char st[1600] __attribute__((aligned(64))),rc[24*64] __attribute__((aligned(64)));
static double ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define T(f,B) {double m=1e9;for(int k=0;k<300;k++){double a=ns();for(int i=0;i<200;i++)f(st,0,rc,rc+24*B);double b=(ns()-a)/200;if(b<m)m=b;}printf("%s %.1f ns = %.1f cycles/round\n",#f,m,m*4.1/24);}
int main(){T(x4,32);T(x8,64);}

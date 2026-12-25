#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include "v.h"
extern void run(void(*f)(void), void *buf, long n);
static int fd;
#include <time.h>
static uint64_t cyc(void){uint64_t c; if(fd<0){struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec*1000000000ull+t.tv_nsec;} if(read(fd,&c,8)!=8) return 0; return c;}
int main(int argc,char**argv){ long N=argc>1?1:1000;
  struct perf_event_attr a; memset(&a,0,sizeof a); a.type=PERF_TYPE_HARDWARE; a.size=sizeof a; a.config=PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel=1;
  fd=syscall(SYS_perf_event_open,&a,0,-1,-1,0);
  if(fd<0) perror("perf_event_open (falling back to ns)");
  static uint64_t buf[4096] __attribute__((aligned(64)));
  for(int i=0;i<4096;i++) buf[i]=0x123456789abcdefull*(i+1);
  FILE*c=fopen("/proc/cpuinfo","r"); char l[256]; while(c&&fgets(l,256,c)) if(strstr(l,"CPU part")){printf("%s",l);break;}
  for(int r=0;r<3;r++) for(unsigned v=0;v<sizeof V/sizeof V[0];v++){
    uint64_t best=~0ull;
    for(int t=0;t<50;t++){ memset(buf,0x5a,1024); for(int i=12;i<40;i++) buf[i]=0x123456789abcdefull*(i+1)>>1;
      uint64_t s=cyc(); run(V[v].f,buf,N); uint64_t e=cyc(); if(e-s<best) best=e-s; }
    printf("%-12s scalar %4d neon %3d : %.1f cycles/call\n",V[v].n,V[v].m,V[v].e,(double)best/N);
  }
  return 0;
}

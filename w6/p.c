#define _GNU_SOURCE
#include <signal.h>
#include <sys/time.h>
#include <ucontext.h>
#include <stdio.h>
#include <link.h>
#include <string.h>
#define M (1<<20)
static unsigned long ip[M]; static volatile int n; static unsigned long base;
static void h(int s, siginfo_t*i, void*u){ if(n<M) ip[n++]=((ucontext_t*)u)->uc_mcontext.pc; }
static int cb(struct dl_phdr_info*i,size_t z,void*d){ if(!base) base=i->dlpi_addr?i->dlpi_addr:1; return 1; }
__attribute__((constructor)) void st(void){ dl_iterate_phdr(cb,0); struct sigaction a; memset(&a,0,sizeof a); a.sa_sigaction=h; a.sa_flags=SA_SIGINFO|SA_RESTART|SA_ONSTACK; sigaction(SIGPROF,&a,0); struct itimerval t={{0,1000},{0,1000}}; setitimer(ITIMER_PROF,&t,0); }
__attribute__((destructor)) void en(void){ struct itimerval t={{0,0},{0,0}}; setitimer(ITIMER_PROF,&t,0); FILE*f=fopen("ips.txt","w"); for(int k=0;k<n;k++)fprintf(f,"%lx\n",ip[k]-base); fclose(f); }

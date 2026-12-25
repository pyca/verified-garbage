#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
void callw(void *f, void *area);
void ref_mult(void), proto7(void), proto8(void), proto9(void), proto10(void), proto11(void);
static uint8_t buf[8192] __attribute__((aligned(64)));
static double now(){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }
static void setk(const uint64_t *k){ memcpy(buf+4096+480,k,48); }
static void out(const char *tag){ uint64_t *o=(uint64_t*)(buf+4096); printf("%s",tag); for(int i=0;i<18;i++) printf(" %016llx",(unsigned long long)o[i]); printf("\n"); }
int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IONBF,0);
  void *fs[6]={(void*)ref_mult,(void*)proto7,(void*)proto8,(void*)proto9,(void*)proto10,(void*)proto11}; const char*nm[6]={"ref","proto7 (fine weave)","proto8 (group weave, stepIC)","proto9 (no weave, stepIC)","proto10 (no weave, base regs)","proto11 (fine weave, stepIC)"};
  if(argc>1){
    uint64_t k[6]={0x1234567890abcdefULL,0xfedcba0987654321ULL,0x0f1e2d3c4b5a6978ULL,0x1122334455667788ULL,0x99aabbccddeeff00ULL,0x7766554433221100ULL};
    double b[6]={1e9,1e9,1e9,1e9,1e9,1e9};
    for(int rep=0;rep<7;rep++) for(int f=0;f<6;f++){ double t=now(); for(int i=0;i<2000;i++){ setk(k); callw(fs[f],buf+4096);} t=now()-t; if(t<b[f])b[f]=t; }
    for(int f=0;f<6;f++) printf("%s %.3f us\n",nm[f],b[f]/2000*1e6);
    return 0;
  }
  uint64_t k[6];
  while(scanf("%llx %llx %llx %llx %llx %llx",(unsigned long long*)&k[0],(unsigned long long*)&k[1],(unsigned long long*)&k[2],(unsigned long long*)&k[3],(unsigned long long*)&k[4],(unsigned long long*)&k[5])==6){
    for(int f=0;f<6;f++){ memset(buf,0x5a+f,sizeof buf); setk(k); callw(fs[f],buf+4096); out("R"); }
  }
  return 0;
}

#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
void callw(void *f, void *area);
void ref_mult(void), proto_mult(void), proto_ns(void), proto2(void), proto3(void), proto4(void), proto5(void), proto6(void), proto7(void), vg_p384_tree_col7l(void), vg_p384_tree_col6(void), vg_p384_tree_col3l(void), vg_p384_tree_col6l(void), vg_p384_tree_look(void), vg_p384_tree_col2(void), vg_p384_tree_colC(void), look_shim(void), look2_shim(void), look1_shim(void), vg_p384_comb_madd(void), madd_shim(void), vg_p384_tree_col(void), vg_p384_tree_col_ns(void), vg_p384_tree_scan(void);
static uint8_t buf[8192] __attribute__((aligned(64)));
static double now(){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+t.tv_nsec*1e-9; }
static void setk(const uint64_t *k){ memcpy(buf+4096+480,k,48); }
static void out(const char *tag){ uint64_t *o=(uint64_t*)(buf+4096); printf("%s",tag); for(int i=0;i<18;i++) printf(" %016llx",(unsigned long long)o[i]); printf("\n"); }
int main(int argc,char**argv){
  setvbuf(stdout,NULL,_IONBF,0);
  if(argc>1){ // timing
    uint64_t k[6]={0x1234567890abcdefULL,0xfedcba0987654321ULL,0x0f1e2d3c4b5a6978ULL,0x1122334455667788ULL,0x99aabbccddeeff00ULL,0x7766554433221100ULL};
    for(int rep=0;rep<3;rep++){
    void *fs[7]={(void*)ref_mult,(void*)proto_mult,(void*)proto_ns,(void*)proto2,(void*)proto3,(void*)proto6,(void*)proto7}; const char*nm[7]={"ref","proto","proto_noscan","proto2 (tbl)","proto3 (calls, tbl woven)","proto6 (products by calls, tbl woven)","proto7 (as 6, six columns a pass)"};
    for(int f=0;f<7;f++){ printf("[%s]\n",nm[f]); double b=1e9; for(int r=0;r<7;r++){ double t=now(); for(int i=0;i<2000;i++){ setk(k); callw(fs[f],buf+4096);} t=now()-t; if(t<b)b=t;} printf("%s %.3f us\n",nm[f],b/2000*1e6); }
    }
    void *gs[10]={(void*)madd_shim,(void*)vg_p384_tree_col,(void*)vg_p384_tree_col_ns,(void*)look_shim,(void*)vg_p384_tree_col2,(void*)vg_p384_tree_colC,(void*)vg_p384_tree_col6,(void*)vg_p384_tree_col3l,(void*)vg_p384_tree_col6l,(void*)vg_p384_tree_col7l}; const char*gn[10]={"madd (old, with scan)","tree_col","tree_col no scan","tree_look (tbl 4 regs)","tree_col2 (inline)","tree_colC (calls)","tree_col6 (products by calls)","tree_col3l (calls + pass)","tree_col6l (products by calls + pass)","tree_col7l (pass of six)"};
    memset(buf,0,sizeof buf);
    for(int f=0;f<10;f++){ printf("[%s]\n",gn[f]); double b=1e9; for(int r=0;r<7;r++){ double t=now(); for(int i=0;i<20000;i++){ callw(gs[f],buf+4096);} t=now()-t; if(t<b)b=t;} printf("%s %.1f ns\n",gn[f],b/20000*1e9); }
    return 0;
  }
  { static uint8_t ref[1536]; int bad=0; void *ls[2]={(void*)look2_shim,(void*)look1_shim};
    for(int i=0;i<8192;i++) buf[i]=(uint8_t)(i*167+13);
    callw((void*)look_shim,buf+4096); memcpy(ref,buf+4096+1936,1536);
    for(int f=0;f<2;f++){ memset(buf+4096+1936,0,1536); callw(ls[f],buf+4096); if(memcmp(ref,buf+4096+1936,1536)) bad|=1<<f; }
    printf("lookcmp %d\n",bad); }
  uint64_t k[6];
  while(scanf("%llx %llx %llx %llx %llx %llx",(unsigned long long*)&k[0],(unsigned long long*)&k[1],(unsigned long long*)&k[2],(unsigned long long*)&k[3],(unsigned long long*)&k[4],(unsigned long long*)&k[5])==6){
    memset(buf,0x5a,sizeof buf); setk(k); callw((void*)ref_mult,buf+4096); out("R");
    memset(buf,0xa5,sizeof buf); setk(k); callw((void*)proto_mult,buf+4096); out("P");
    memset(buf,0x3c,sizeof buf); setk(k); callw((void*)proto2,buf+4096); out("Q");
    memset(buf,0x77,sizeof buf); setk(k); callw((void*)proto3,buf+4096); out("S");
    memset(buf,0x11,sizeof buf); setk(k); callw((void*)proto4,buf+4096); out("T");
    memset(buf,0x22,sizeof buf); setk(k); callw((void*)proto5,buf+4096); out("U");
    memset(buf,0x33,sizeof buf); setk(k); callw((void*)proto6,buf+4096); out("V");
    memset(buf,0x44,sizeof buf); setk(k); callw((void*)proto7,buf+4096); out("W");
  }
  return 0;
}

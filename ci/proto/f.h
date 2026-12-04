// IFMA: 64-bit lanes
static __attribute__((aligned(64))) u64 ZF[256],ZFP[256]; // zeta, floor(zeta 2^52/q)
static __attribute__((aligned(64))) u64 F4[16][2][2][8],F2[16][2][2][8];
#define M52 ((1ull<<52)-1)
static inline __attribute__((always_inline)) void fb(W*a,W*b,W z,W zp){
 const W nq=_mm512_set1_epi64((1ull<<52)-Q);
 W t=_mm512_madd52hi_epu64(_mm512_setzero_si512(),*b,zp);
 W r=_mm512_madd52lo_epu64(_mm512_setzero_si512(),*b,z);
 r=_mm512_madd52lo_epu64(r,t,nq);
 *b=_mm512_sub_epi64(*a,r); *a=_mm512_add_epi64(*a,r);
}
#define FC(k) _mm512_set1_epi64(ZF[k]),_mm512_set1_epi64(ZFP[k])
static __attribute__((aligned(64))) u64 FL4[16][2][8],FL2[16][2][8],FL1[16][2][8];
static __attribute__((aligned(64))) u64 XA[4][8],XB[4][8];
static void finit(){
 for(int k=0;k<256;k++){u64 z=pw(1753,brv(k));ZF[k]=z;ZFP[k]=(u64)(((unsigned __int128)z<<52)/Q);}
 int cur[16];for(int i=0;i<16;i++)cur[i]=i;
 for(int l=0;l<4;l++){int nx[16],na=0,nb=0;for(int i=0;i<16;i++){int len=4>>l;int want=l<3?((i%(2*len))<len):(i<8);int p=0;for(;cur[p]!=i;p++);if(want){XA[l][na]=p;nx[na++]=i;}else{XB[l][nb]=p;nx[8+nb++]=i;}}
  memcpy(cur,nx,sizeof cur);
  if(l<3)for(int b=0;b<16;b++)for(int i=0;i<8;i++){int len=4>>l;int k=128/len+(16*b+cur[i])/(2*len);u64(*T)[8]=l==0?FL4[b]:l==1?FL2[b]:FL1[b];T[0][i]=ZF[k];T[1][i]=ZFP[k];}}
}
static void nttf(u32*w){
 W t[2][16];
 const W bias=_mm512_set1_epi64(16ull*Q);
 for(int h=0;h<2;h++){
  W r[16];for(int k=0;k<16;k++)r[k]=_mm512_add_epi64(_mm512_cvtepu32_epi64(_mm256_loadu_si256((__m256i*)(w+16*k+8*h))),bias);
  for(int k=0;k<8;k++)fb(r+k,r+k+8,FC(1));
  for(int k=0;k<4;k++)fb(r+k,r+k+4,FC(2));for(int k=8;k<12;k++)fb(r+k,r+k+4,FC(3));
  for(int g=0;g<4;g++)for(int k=0;k<2;k++)fb(r+4*g+k,r+4*g+k+2,FC(4+g));
  for(int g=0;g<8;g++)fb(r+2*g,r+2*g+1,FC(8+g));
  for(int k=0;k<16;k++)_mm512_store_si512(&t[h][k],r[k]);
 }
 for(int g=0;g<16;g++){
  W x=t[0][g],y=t[1][g];
  fb(&x,&y,FC(16+g));
  #define PM(l) W a##l=_mm512_permutex2var_epi64(x,_mm512_load_si512(XA[l]),y),b##l=_mm512_permutex2var_epi64(x,_mm512_load_si512(XB[l]),y);x=a##l;y=b##l;
  #define LZF(T) _mm512_load_si512(T[g][0]),_mm512_load_si512(T[g][1])
  PM(0) fb(&x,&y,LZF(FL4)); PM(1) fb(&x,&y,LZF(FL2)); PM(2) fb(&x,&y,LZF(FL1)); 
  // pack to 32-bit in order: permutex2var_epi32 on x,y (low dwords)
  W o=_mm512_permutex2var_epi32(x,_mm512_setr_epi32(0,16,2,18,4,20,6,22,8,24,10,26,12,28,14,30),y);
  const W q=_mm512_set1_epi32(Q);
  W u=_mm512_srli_epi32(o,23); W v=_mm512_sub_epi32(o,_mm512_mullo_epi32(u,q));
  v=_mm512_min_epu32(v,_mm512_sub_epi32(v,q));
  _mm512_storeu_si512(w+16*g,v);
 }
}

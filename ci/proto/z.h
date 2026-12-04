#define W __m512i
static __attribute__((aligned(64))) i32 P[8][16]; 
static inline __attribute__((always_inline)) void zb(W*a,W*b,W z,W zp,W zo,W zpo){
 const W q=_mm512_set1_epi32(Q);
 W bo=_mm512_srli_epi64(*b,32);
 W me=_mm512_mul_epi32(*b,zp), mo=_mm512_mul_epi32(bo,zpo);
 W pe=_mm512_mul_epi32(*b,z), po=_mm512_mul_epi32(bo,zo);
 me=_mm512_mul_epi32(me,q); mo=_mm512_mul_epi32(mo,q);
 W e=_mm512_sub_epi64(pe,me), o=_mm512_sub_epi64(po,mo);
 W t=_mm512_mask_srli_epi64(o,0,o,0); t=_mm512_mask_shuffle_epi32(o,0x5555,e,0xF5);
 *b=_mm512_sub_epi32(*a,t); *a=_mm512_add_epi32(*a,t);
}
#define ZC(k) _mm512_set1_epi32(Z[k]),_mm512_set1_epi32(ZP[k]),_mm512_set1_epi32(Z[k]),_mm512_set1_epi32(ZP[k])
// last 4 layers on pairs of regs (32 coefs): permutations IA[l],IB[l] gather a,b of the layer from (x,y)
static __attribute__((aligned(64))) i32 IA[6][16],IB[6][16],LZ[8][4][4][16];
static void zinit(){
 int cur[32];for(int i=0;i<32;i++)cur[i]=i;
 for(int l=0;l<5;l++){ // layers len 8,4,2,1, then back
  int nx[32];int na=0,nb=0;
  for(int i=0;i<32;i++){int len=8>>l; int want = l<4 ? ((i%(len*2))<len) : (i<16);
    int p=0;for(;cur[p]!=i;p++); if(want){IA[l][na]=p;nx[na++]=i;}else{IB[l][nb]=p;nx[16+nb++]=i;} }
  memcpy(cur,nx,sizeof cur);
  if(l<4)for(int b=0;b<8;b++)for(int i=0;i<16;i++){int len=8>>l;int k=(128/len)+ (32*b+cur[i])/(2*len);LZ[b][l][0][i]=Z[k];LZ[b][l][1][i]=ZP[k];}
 }
 for(int b=0;b<8;b++)for(int l=0;l<4;l++)for(int i=0;i<16;i+=2)for(int t=0;t<2;t++)LZ[b][l][2+t][i]=LZ[b][l][t][i+1];
}
static void ntt5(i32*w){
 W r[16];for(int k=0;k<16;k++)r[k]=_mm512_loadu_si512(w+16*k);
 for(int k=0;k<8;k++)zb(r+k,r+k+8,ZC(1));
 for(int k=0;k<4;k++)zb(r+k,r+k+4,ZC(2));for(int k=8;k<12;k++)zb(r+k,r+k+4,ZC(3));
 for(int g=0;g<4;g++)for(int k=0;k<2;k++)zb(r+4*g+k,r+4*g+k+2,ZC(4+g));
 for(int g=0;g<8;g++)zb(r+2*g,r+2*g+1,ZC(8+g));
 const W q=_mm512_set1_epi32(Q);
 for(int g=0;g<8;g++){
  W x=r[2*g],y=r[2*g+1];
  for(int l=0;l<4;l++){
   W a=_mm512_permutex2var_epi32(x,_mm512_load_si512(IA[l]),y),b=_mm512_permutex2var_epi32(x,_mm512_load_si512(IB[l]),y);
   zb(&a,&b,_mm512_load_si512(LZ[g][l][0]),_mm512_load_si512(LZ[g][l][1]),_mm512_load_si512(LZ[g][l][2]),_mm512_load_si512(LZ[g][l][3]));x=a;y=b;}
  W a=_mm512_permutex2var_epi32(x,_mm512_load_si512(IA[4]),y),b=_mm512_permutex2var_epi32(x,_mm512_load_si512(IB[4]),y);
  #define ZR(x) ({W t_=_mm512_srai_epi32(_mm512_add_epi32(x,_mm512_set1_epi32(1<<22)),23); W y_=_mm512_sub_epi32(x,_mm512_mullo_epi32(t_,q)); _mm512_min_epu32(y_,_mm512_add_epi32(y_,q));})
  _mm512_storeu_si512(w+32*g,ZR(a));_mm512_storeu_si512(w+32*g+16,ZR(b));
 }
}

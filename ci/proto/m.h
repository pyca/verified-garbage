// layered, with precomputed zeta'
static __attribute__((aligned(64))) u32 ZQ[256];
static __attribute__((aligned(64))) u32 TZ[4][8][16],TP[4][8][16],TZo[4][8][16],TPo[4][8][16];
static inline __attribute__((always_inline)) void lb2(W*a,W*b,W z,W zo,W zp,W zpo){
 const W q=_mm512_set1_epi32(Q),q2=_mm512_set1_epi32(2*Q);
 W d=*b,u=_mm512_shuffle_epi32(d,0xF5);
 W m=_mm512_mul_epu32(d,zp),n=_mm512_mul_epu32(u,zpo); d=_mm512_mul_epu32(d,z); u=_mm512_mul_epu32(u,zo);
 d=_mm512_add_epi64(d,_mm512_mul_epu32(m,q)); u=_mm512_add_epi64(u,_mm512_mul_epu32(n,q));
 __asm__("":"+v"(u));
 W t=_mm512_or_si512(_mm512_srli_epi64(d,32),u);
 W s=_mm512_add_epi32(*a,q2); *b=_mm512_sub_epi32(s,t); *a=_mm512_add_epi32(*a,t);
}
static void minit(){ for(int i=0;i<256;i++)ZQ[i]=MLDSA_ZETAS[i]*QN;
 for(int l=0;l<4;l++)for(int g=0;g<8;g++)for(int i=0;i<16;i++){int k=(16<<l)+((2<<l)*g)+ZI[l][i];TZ[l][g][i]=MLDSA_ZETAS[k];TP[l][g][i]=ZQ[k];}
 for(int l=0;l<4;l++)for(int g=0;g<8;g++)for(int i=0;i<16;i++){TZo[l][g][i]=TZ[l][g][i|1];TPo[l][g][i]=TP[l][g][i|1];}
}
#define B1(k) ({W z_=_mm512_set1_epi32(MLDSA_ZETAS[k]),p_=_mm512_set1_epi32(ZQ[k]);(struct zz4){z_,z_,p_,p_};})
struct zz4{W a,b,c,d;};
#define LB(x_,y_,zz) lb2(x_,y_,(zz).a,(zz).b,(zz).c,(zz).d)
#define TT(l,g) ((struct zz4){L(TZ[l][g]),_mm512_shuffle_epi32(L(TZ[l][g]),0xF5),L(TP[l][g]),_mm512_shuffle_epi32(L(TP[l][g]),0xF5)})
static inline __attribute__((always_inline)) void tail(u32*w){
 const W q=_mm512_set1_epi32(Q);
 #pragma GCC unroll 1
 for(int g=0;g<8;g++){int i=32*g;W x=L(w+i),y=L(w+i+16); W a=QQ(x,y,0x44),b=QQ(x,y,0xEE);struct zz4 z=TT(0,g);LB(&a,&b,z);S(w+i,QQ(a,b,0x44));S(w+i+16,QQ(a,b,0xEE));}
 #pragma GCC unroll 1
 for(int g=0;g<8;g++){int i=32*g;W x=L(w+i),y=L(w+i+16); W a=QQ(x,y,0x88),b=QQ(x,y,0xDD);struct zz4 z=TT(1,g);LB(&a,&b,z);x=QQ(a,b,0x44);y=QQ(a,b,0xEE);S(w+i,QQ(x,x,0xD8));S(w+i+16,QQ(y,y,0xD8));}
 #pragma GCC unroll 1
 for(int g=0;g<8;g++){int i=32*g;W x=L(w+i),y=L(w+i+16); W a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);struct zz4 z=TT(2,g);LB(&a,&b,z);S(w+i,_mm512_unpacklo_epi64(a,b));S(w+i+16,_mm512_unpackhi_epi64(a,b));}
 #pragma GCC unroll 1
 for(int g=0;g<8;g++){int i=32*g;W x=_mm512_shuffle_epi32(L(w+i),0xD8),y=_mm512_shuffle_epi32(L(w+i+16),0xD8);
  W a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);struct zz4 z=TT(3,g);LB(&a,&b,z);
  x=_mm512_unpacklo_epi32(a,b);y=_mm512_unpackhi_epi32(a,b);S(w+i,R1(x));S(w+i+16,R1(y));}
}
static inline __attribute__((always_inline)) void tailm(u32*w){
 const W q=_mm512_set1_epi32(Q);
 #pragma GCC unroll 1
 for(int g=0;g<8;g++){int i=32*g;W x=L(w+i),y=L(w+i+16); W a=QQ(x,y,0x44),b=QQ(x,y,0xEE);struct zz4 z=TT(0,g);LB(&a,&b,z);
  x=QQ(a,b,0x88);y=QQ(a,b,0xDD); // x=(X0,Y0,X2,Y2)
  // twiddles differ; timing only
  z=TT(1,g);LB(&x,&y,z);
  a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);z=TT(2,g);LB(&a,&b,z);
  x=_mm512_unpacklo_epi32(a,b);y=_mm512_unpackhi_epi32(a,b);a=_mm512_unpacklo_epi64(x,y);b=_mm512_unpackhi_epi64(x,y);z=TT(3,g);LB(&a,&b,z);
  x=_mm512_unpacklo_epi32(a,b);y=_mm512_unpackhi_epi32(a,b);
  a=QQ(x,y,0x88);b=QQ(x,y,0xDD);x=QQ(a,a,0xD8);y=QQ(b,b,0xD8);
  S(w+i,R1(x));S(w+i+16,R1(y));}
}
static __attribute__((noinline)) void nttp(u32*w){ int k=1;
 for(int len=128;len>=16;len/=2) for(int s=0;s<256;s+=2*len){struct zz4 z=B1(k);k++; 
   #pragma GCC unroll 1
   for(int j=s;j<s+len;j+=16){W a=L(w+j),b=L(w+j+len);LB(&a,&b,z);S(w+j,a);S(w+j+len,b);}}
 tail(w);}
#define R4(b,h,k1,n) {struct zz4 z1=B1(k1),z2=B1(2*(k1)),z3=B1(2*(k1)+1); _Pragma("GCC unroll 1") for(int j=0;j<n;j+=16){u32*p=w+b+j;W r0=L(p),r1=L(p+h),r2=L(p+2*h),r3=L(p+3*h);LB(&r0,&r2,z1);LB(&r1,&r3,z1);LB(&r0,&r1,z2);LB(&r2,&r3,z3);S(p,r0);S(p+h,r1);S(p+2*h,r2);S(p+3*h,r3);}}
static __attribute__((noinline)) void nttr(u32*w){ R4(0,64,1,64); for(int b=0;b<4;b++)R4(64*b,16,4+b,16); tail(w);}
static __attribute__((noinline)) void nttrm(u32*w){ R4(0,64,1,64); for(int b=0;b<4;b++)R4(64*b,16,4+b,16); tailm(w);}

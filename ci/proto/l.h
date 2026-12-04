// layer-by-layer zmm NTT, unsigned montgomery as the AVX2 code
#define QN 4236238847u
static __attribute__((aligned(64))) u32 ZI[4][16]; // zeta index perms (dword) for len 8,4,2,1 from 16 loaded zetas (or fewer)
static inline __attribute__((always_inline)) W vm(W d,W z,W zo){
 const W q=_mm512_set1_epi32(Q),qn=_mm512_set1_epi32(QN);
 W u=_mm512_shuffle_epi32(d,0xF5); d=_mm512_mul_epu32(d,z); u=_mm512_mul_epu32(u,zo);
 d=_mm512_add_epi64(d,_mm512_mul_epu32(_mm512_mul_epu32(d,qn),q));
 u=_mm512_add_epi64(u,_mm512_mul_epu32(_mm512_mul_epu32(u,qn),q));
 __asm__("":"+v"(u));
 return _mm512_or_si512(_mm512_srli_epi64(d,32),u);
}
static inline __attribute__((always_inline)) void lb(W*a,W*b,W z){
 W zo=_mm512_shuffle_epi32(z,0xF5); const W q2=_mm512_set1_epi32(2*Q);
 W t=vm(*b,z,zo); W s=_mm512_add_epi32(*a,q2); *b=_mm512_sub_epi32(s,t); *a=_mm512_add_epi32(*a,t);
}
static void linit(){
 // len 8: zetas k,k+1 -> x=[b0 low,high], lanes after gather: a=(x0,x1,y0,y1)
 for(int i=0;i<16;i++){ZI[0][i]=i/8;
  ZI[1][i]=i/4; /* a=(x0,x2,y0,y2): zetas 0,1,2,3 */
 }
 for(int l=0;l<4;l++){ // len2: lane l: [x lo, y lo] blocks x:l, y:4+l
  ZI[2][4*l]=ZI[2][4*l+1]=l; ZI[2][4*l+2]=ZI[2][4*l+3]=4+l;
  ZI[3][4*l]=2*l;ZI[3][4*l+1]=2*l+1;ZI[3][4*l+2]=8+2*l;ZI[3][4*l+3]=8+2*l+1;}
}
#define L(p) _mm512_loadu_si512(p)
#define S(p,v) _mm512_storeu_si512(p,v)
#define QQ(a,b,i) _mm512_shuffle_i32x4(a,b,i)
static __attribute__((noinline)) void nttl(u32*w){
 const u32*z=MLDSA_ZETAS; int k=1;
 for(int len=128;len>=16;len/=2) for(int s=0;s<256;s+=2*len){W zz=_mm512_set1_epi32(z[k++]); 
   #pragma GCC unroll 1
   for(int j=s;j<s+len;j+=16){W a=L(w+j),b=L(w+j+len);lb(&a,&b,zz);S(w+j,a);S(w+j+len,b);}}
 k=16;
 for(int i=0;i<256;i+=32,k+=2){W x=L(w+i),y=L(w+i+16);W zz=_mm512_permutexvar_epi32(L(ZI[0]),_mm512_castsi128_si512(_mm_loadl_epi64((void*)(z+k))));
  W a=QQ(x,y,0x44),b=QQ(x,y,0xEE);lb(&a,&b,zz);S(w+i,QQ(a,b,0x44));S(w+i+16,QQ(a,b,0xEE));}
 for(int i=0;i<256;i+=32,k+=4){W x=L(w+i),y=L(w+i+16);W zz=_mm512_permutexvar_epi32(L(ZI[1]),_mm512_castsi128_si512(_mm_loadu_si128((void*)(z+k))));
  W a=QQ(x,y,0x88),b=QQ(x,y,0xDD);lb(&a,&b,zz);x=QQ(a,b,0x44);y=QQ(a,b,0xEE);S(w+i,QQ(x,x,0xD8));S(w+i+16,QQ(y,y,0xD8));}
 for(int i=0;i<256;i+=32,k+=8){W x=L(w+i),y=L(w+i+16);W zz=_mm512_permutexvar_epi32(L(ZI[2]),_mm512_castsi256_si512(_mm256_loadu_si256((void*)(z+k))));
  W a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);lb(&a,&b,zz);S(w+i,_mm512_unpacklo_epi64(a,b));S(w+i+16,_mm512_unpackhi_epi64(a,b));}
 const W q=_mm512_set1_epi32(Q);
 for(int i=0;i<256;i+=32,k+=16){W x=_mm512_shuffle_epi32(L(w+i),0xD8),y=_mm512_shuffle_epi32(L(w+i+16),0xD8);W zz=_mm512_permutexvar_epi32(L(ZI[3]),L(z+k));
  W a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);lb(&a,&b,zz);
  // a=[x0,x2,y0,y2] b=[x1,x3,y1,y3]
  x=_mm512_unpacklo_epi32(a,b);y=_mm512_unpackhi_epi32(a,b);
  #define R1(x) ({W h=_mm512_srli_epi32(x,23);W r=_mm512_sub_epi32(x,_mm512_slli_epi32(h,23));r=_mm512_sub_epi32(_mm512_add_epi32(r,_mm512_slli_epi32(h,13)),h);W c=_mm512_sub_epi32(r,q);_mm512_add_epi32(c,_mm512_and_si512(_mm512_srai_epi32(c,31),q));})
  S(w+i,R1(x));S(w+i+16,R1(y));}
}
static __attribute__((noinline)) void nttlm(u32*w){ // last four layers merged in registers
 const u32*z=MLDSA_ZETAS; int k=1;
 for(int len=128;len>=16;len/=2) for(int s=0;s<256;s+=2*len){W zz=_mm512_set1_epi32(z[k++]); for(int j=s;j<s+len;j+=16){W a=L(w+j),b=L(w+j+len);lb(&a,&b,zz);S(w+j,a);S(w+j+len,b);}}
 const W q=_mm512_set1_epi32(Q);
 for(int g=0;g<8;g++){int i=32*g;W x=L(w+i),y=L(w+i+16);
  W a=QQ(x,y,0x44),b=QQ(x,y,0xEE);lb(&a,&b,_mm512_permutexvar_epi32(L(ZI[0]),_mm512_castsi128_si512(_mm_loadl_epi64((void*)(z+16+2*g)))));
  x=QQ(a,b,0x44);y=QQ(a,b,0xEE);
  a=QQ(x,y,0x88),b=QQ(x,y,0xDD);lb(&a,&b,_mm512_permutexvar_epi32(L(ZI[1]),_mm512_castsi128_si512(_mm_loadu_si128((void*)(z+32+4*g)))));x=QQ(a,b,0x44);y=QQ(a,b,0xEE);x=QQ(x,x,0xD8);y=QQ(y,y,0xD8);
  a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);lb(&a,&b,_mm512_permutexvar_epi32(L(ZI[2]),_mm512_castsi256_si512(_mm256_loadu_si256((void*)(z+64+8*g)))));x=_mm512_unpacklo_epi64(a,b);y=_mm512_unpackhi_epi64(a,b);
  x=_mm512_shuffle_epi32(x,0xD8),y=_mm512_shuffle_epi32(y,0xD8);
  a=_mm512_unpacklo_epi64(x,y),b=_mm512_unpackhi_epi64(x,y);lb(&a,&b,_mm512_permutexvar_epi32(L(ZI[3]),L(z+128+16*g)));
  x=_mm512_unpacklo_epi32(a,b);y=_mm512_unpackhi_epi32(a,b);
  S(w+i,R1(x));S(w+i+16,R1(y));}
}

#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define Q 3329
typedef __m512i V;
static int brv7(int x){int r=0;for(int i=0;i<7;i++)r|=((x>>i)&1)<<(6-i);return r;}
static int pw(int b,int e){long r=1;for(int i=0;i<e;i++)r=r*b%Q;return r;}
static int Z[128]; // zetas plain
static int16_t cen(long x){x%=Q;if(x<0)x+=Q;if(x>Q/2)x-=Q;return x;}
static inline V mont(V a,V z,V zn,V q){V t=_mm512_mullo_epi16(a,zn);V h=_mm512_mulhi_epi16(a,z);t=_mm512_mulhi_epi16(t,q);return _mm512_sub_epi16(h,t);}
#define W(x) (*(const V*)(x))
// tables
static int16_t zt[64][32] __attribute__((aligned(64))); 
static int32_t ixT[16][16] __attribute__((aligned(64)));
static int16_t gam[8][2][32] __attribute__((aligned(64)));
// layer tables: for layers 16,8,4,2 : per pair p (0..3): 2 rows
static int16_t lz[4][4][2][32] __attribute__((aligned(64)));
static int16_t liz[4][4][2][32] __attribute__((aligned(64)));
static int16_t R1[2][32] __attribute__((aligned(64)));
static int32_t ixA[5][2][16] __attribute__((aligned(64))); // forward perms; [4]=back to natural
static int32_t ixI[5][2][16] __attribute__((aligned(64)));
static int16_t bz[8][2],biz[8][2],fin[2],finz[2];
#define QINV 62209
static void set(int16_t*z,int16_t*zn,int plain){ // montgomery form
  int v=cen((long)plain*65536%Q); *z=v; *zn=(int16_t)((uint16_t)v*QINV);}
static void init(void){
 for(int i=0;i<128;i++)Z[i]=pw(17,brv7(i));
 for(int i=1;i<8;i++){set(&bz[i][0],&bz[i][1],Z[i]);set(&biz[i][0],&biz[i][1],Z[(i>=4?11:i>=2?5:2)-i]);}
 for(int j=0;j<32;j++)set(&R1[0][j],&R1[1][j],1);
 // arrangement of 64 coefs of pair as 32 dwords
 int cur[32];for(int i=0;i<32;i++)cur[i]=i;
 int lens[4]={16,8,4,2};
 for(int l=0;l<4;l++){int L=lens[l]/2; int nx[32];int c=0;
  for(int i=0;i<32;i++)if(!(i&L)){nx[c]=i;nx[c+16]=i+L;c++;}
  for(int i=0;i<32;i++){int k=0;while(cur[k]!=nx[i])k++;ixA[l][i/16][i%16]=k;}
  for(int p=0;p<4;p++)for(int d=0;d<16;d++){int co=64*p+2*nx[d]; int k=128/lens[l]+co/(2*lens[l]);
    for(int w=0;w<2;w++){set(&lz[l][p][0][2*d+w],&lz[l][p][1][2*d+w],Z[k]);
     int ki=256/lens[l]-1-co/(2*lens[l]); set(&liz[l][p][0][2*d+w],&liz[l][p][1][2*d+w],Z[ki]);}}
  memcpy(cur,nx,sizeof cur);}
 for(int i=0;i<32;i++){int k=0;while(cur[k]!=i)k++;ixA[4][i/16][i%16]=k;}
 // inverse perms: from natural to layer-2 arrangement, then back down
 int arr[5][32];for(int i=0;i<32;i++)arr[4][i]=i;
 for(int l=0;l<4;l++){int L=lens[l]/2,c=0;for(int i=0;i<32;i++)if(!(i&L)){arr[l][c]=i;arr[l][c+16]=i+L;c++;}}
 int ord[6]={4,3,2,1,0,4};
 for(int s=0;s<5;s++)for(int i=0;i<32;i++){int k=0;while(arr[ord[s]][k]!=arr[ord[s+1]][i])k++;ixI[s][i/16][i%16]=k;}
 for(int b=0;b<8;b++)for(int d=0;d<16;d++){int pair=16*b+d; long g=Z[64+pair/2]; if(pair&1)g=Q-g;
   set(&gam[b][0][2*d],&gam[b][1][2*d],1); set(&gam[b][0][2*d+1],&gam[b][1][2*d+1],g);}
 int f=3303; // 128^-1
 set(&fin[0],&fin[1],(long)f*65536%Q); // also removes R^-1 of product
 set(&finz[0],&finz[1],(long)f*65536%Q*Z[1]%Q);
}
#define B16(x) _mm512_set1_epi16(x)
__attribute__((noinline)) void ntt(int16_t*o,const int16_t*in){
 V q=B16(Q),a[8];for(int i=0;i<8;i++)a[i]=_mm512_loadu_si512(in+32*i);
 #define BF(i,j,z,zn){V t=mont(a[j],z,zn,q);a[j]=_mm512_sub_epi16(a[i],t);a[i]=_mm512_add_epi16(a[i],t);}
 for(int i=0;i<4;i++)BF(i,i+4,B16(bz[1][0]),B16(bz[1][1]));
 for(int h=0;h<2;h++)for(int i=0;i<2;i++)BF(4*h+i,4*h+i+2,B16(bz[2+h][0]),B16(bz[2+h][1]));
 for(int h=0;h<4;h++)BF(2*h,2*h+1,B16(bz[4+h][0]),B16(bz[4+h][1]));
 for(int p=0;p<4;p++){V x=a[2*p],y=a[2*p+1];
  for(int l=0;l<4;l++){V u=_mm512_permutex2var_epi32(x,W(ixA[l][0]),y),v=_mm512_permutex2var_epi32(x,W(ixA[l][1]),y);
   v=mont(v,W(lz[l][p][0]),W(lz[l][p][1]),q); x=_mm512_add_epi16(u,v);y=_mm512_sub_epi16(u,v);}
  _mm512_storeu_si512(o+64*p,_mm512_permutex2var_epi32(x,W(ixA[4][0]),y));
  _mm512_storeu_si512(o+64*p+32,_mm512_permutex2var_epi32(x,W(ixA[4][1]),y));}
}
__attribute__((noinline)) void prep(int16_t*A,int16_t*Bq,const int16_t*g){V q=B16(Q);
 for(int b=0;b<8;b++){V x=_mm512_loadu_si512(g+32*b);
  _mm512_store_si512(A+32*b,mont(x,W(gam[b][0]),W(gam[b][1]),q));
  V y=mont(x,W(R1[0]),W(R1[1]),q);
  _mm512_store_si512(Bq+32*b,_mm512_rol_epi32(y,16));}}
__attribute__((noinline)) void row(int16_t*o,const int16_t*f,int step,const int16_t*A,const int16_t*Bq,int k){
 V qi=B16((int16_t)QINV),q=_mm512_set1_epi32(Q),m=_mm512_set1_epi32(0xffff0000);
 for(int b=0;b<8;b++){V s0=_mm512_setzero_si512(),s1=s0;
  for(int j=0;j<k;j++){V x=_mm512_loadu_si512(f+step*j+32*b);
   V p0=_mm512_madd_epi16(x,W(A+256*j+32*b)),p1=_mm512_madd_epi16(x,W(Bq+256*j+32*b));
   if(j){s0=_mm512_add_epi32(s0,p0);s1=_mm512_add_epi32(s1,p1);}else{s0=p0;s1=p1;}}
  s0=_mm512_sub_epi32(s0,_mm512_madd_epi16(_mm512_mullo_epi16(s0,qi),q));
  s1=_mm512_sub_epi32(s1,_mm512_madd_epi16(_mm512_mullo_epi16(s1,qi),q));
  s0=_mm512_srli_epi32(s0,16);
  _mm512_storeu_si512(o+32*b,_mm512_ternarylogic_epi32(s0,s1,m,0xF8)); // s0 | (s1&m)
 }}
__attribute__((noinline)) void intt(int16_t*o,const int16_t*in){
 V q=B16(Q),a[8];
 for(int p=0;p<4;p++){V x=_mm512_loadu_si512(in+64*p),y=_mm512_loadu_si512(in+64*p+32);
  for(int s=0;s<4;s++){int l=3-s;V u=_mm512_permutex2var_epi32(x,W(ixI[s][0]),y),v=_mm512_permutex2var_epi32(x,W(ixI[s][1]),y);
   x=_mm512_add_epi16(u,v);y=_mm512_sub_epi16(v,u);y=mont(y,W(liz[l][p][0]),W(liz[l][p][1]),q);
   if(s==2)x=mont(x,W(R1[0]),W(R1[1]),q);}
  a[2*p]=_mm512_permutex2var_epi32(x,W(ixI[4][0]),y);a[2*p+1]=_mm512_permutex2var_epi32(x,W(ixI[4][1]),y);}
 #define GS(i,j,z,zn){V u=a[i];a[i]=_mm512_add_epi16(u,a[j]);a[j]=mont(_mm512_sub_epi16(a[j],u),z,zn,q);}
 for(int h=0;h<4;h++)GS(2*h,2*h+1,B16(biz[4+h][0]),B16(biz[4+h][1]));
 for(int h=0;h<2;h++)for(int i=0;i<2;i++)GS(4*h+i,4*h+i+2,B16(biz[2+h][0]),B16(biz[2+h][1]));
 for(int i=0;i<4;i++){V u=a[i],v=a[i+4];
  V s=mont(_mm512_add_epi16(u,v),B16(fin[0]),B16(fin[1]),q),d=mont(_mm512_sub_epi16(v,u),B16(finz[0]),B16(finz[1]),q);
  s=_mm512_min_epu16(s,_mm512_add_epi16(s,q));d=_mm512_min_epu16(d,_mm512_add_epi16(d,q));
  _mm512_storeu_si512(o+32*i,s);_mm512_storeu_si512(o+32*(i+4),d);}
}
static void sntt(int*f){int k=1;for(int l=128;l>=2;l/=2)for(int s=0;s<256;s+=2*l){int z=Z[k++];for(int j=s;j<s+l;j++){int t=(long)z*f[j+l]%Q;f[j+l]=(f[j]-t+Q)%Q;f[j]=(f[j]+t)%Q;}}}
static void sintt(int*f){int k=127;for(int l=2;l<=128;l*=2)for(int s=0;s<256;s+=2*l){int z=Z[k--];for(int j=s;j<s+l;j++){int t=f[j];f[j]=(t+f[j+l])%Q;f[j+l]=(long)z*(f[j+l]-t+Q)%Q;}}for(int i=0;i<256;i++)f[i]=(long)f[i]*3303%Q;}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
#define K 3
static int16_t a[K][K][256],t[K][256],y[K][256],e[256],yh[K][256] __attribute__((aligned(64))),A[K][256] __attribute__((aligned(64))),Bb[K][256] __attribute__((aligned(64))),o[K+1][256];
static int16_t MT[K+1][K][256];
__attribute__((noinline)) void enc(){for(int j=0;j<K;j++){ntt(yh[j],y[j]);prep(A[j],Bb[j],yh[j]);}
 for(int i=0;i<=K;i++){int16_t r[256];row(r,(int16_t*)MT[i],256,(int16_t*)A,(int16_t*)Bb,K);intt(o[i],r);}}
int main(){init();
 for(int i=0;i<=K;i++)for(int j=0;j<K;j++)for(int c=0;c<256;c++)MT[i][j][c]=rand()%Q;
 for(int j=0;j<K;j++)for(int c=0;c<256;c++)y[j][c]=rand()%Q;
 enc(); int bad=0;
 int sy[K][256];for(int j=0;j<K;j++){for(int c=0;c<256;c++)sy[j][c]=y[j][c];sntt(sy[j]);for(int c=0;c<256;c++)if(((yh[j][c]%Q)+Q)%Q!=sy[j][c])bad++;}
 printf("ntt bad %d\n",bad);bad=0;
 for(int i=0;i<=K;i++){int r[256]={0};for(int j=0;j<K;j++)for(int p=0;p<128;p++){long g=Z[64+p/2];if(p&1)g=Q-g;long f0=MT[i][j][2*p],f1=MT[i][j][2*p+1],g0=sy[j][2*p],g1=sy[j][2*p+1];
   r[2*p]=(r[2*p]+f0*g0+f1*g1%Q*g)%Q;r[2*p+1]=(r[2*p+1]+f0*g1+f1*g0)%Q;}
  sintt(r);for(int c=0;c<256;c++)if(o[i][c]!=r[c])bad++;}
 printf("enc bad %d\n",bad);
 #define T(x) {double b=1e18;for(int r=0;r<2000;r++){double s=now();for(int i=0;i<100;i++){x;asm volatile(""::: "memory");}double n=now()-s;if(n<b)b=n;}printf("%-6s %.1f ns\n",#x,b/100);}
 T(ntt(yh[0],y[0])) T(prep(A[0],Bb[0],yh[0])) T(row(o[0],(int16_t*)MT[0],256,(int16_t*)A,(int16_t*)Bb,K)) T(intt(o[0],o[0])) T(enc())
}

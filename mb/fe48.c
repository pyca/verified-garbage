// 8 x 48-bit limb P-384 product, columns summed twice (no carry flags), my own prototype.
#include <stdint.h>
typedef unsigned __int128 u128;
#define M48 ((1ULL<<48)-1)
static inline uint64_t hi(uint64_t a, uint64_t b){ return (uint64_t)(((u128)a*b)>>64); }
// a, b: limbs < 2^48 (b) and < 2^48 (a). out: limbs < 2^48 + small, value == a*b mod p (not fully reduced)
void fe48_mul(uint64_t *o, const uint64_t *a, const uint64_t *b){
  uint64_t bs[8]; for(int j=0;j<8;j++) bs[j]=b[j]<<16;
  uint64_t L[16], H[16];
  for(int k=0;k<15;k++){ uint64_t l=0,h=0;
    for(int i=(k<8?0:k-7); i<=k && i<8; i++){ l += a[i]*b[k-i]; h += hi(a[i], bs[k-i]); }
    L[k]=l; H[k]=h; }
  // exact column = q*2^48 + r
  uint64_t c[17]; uint64_t carry=0;
  for(int k=0;k<15;k++){ uint64_t q = H[k] + (((L[k]>>48) - H[k]) & 0xFFFF); uint64_t r = L[k]&M48;
    uint64_t t = r + carry; c[k] = t & M48; carry = q + (t>>48); }
  c[15] = carry & M48; c[16] = carry>>48;
  // value = sum c_k 2^(48k), k<17. 2^384 = 2^128 + 2^96 - 2^32 + 1 (mod p). high limbs h_j = c_{8+j}, j=0..8
  // fold: h*2^384 -> h*(1 + 2^96 - 2^32 + 2^128); 2^96 = limb shift 2; 2^128 = shift 2 + 32 bits; 2^32 = 32 bits
  int64_t s[12]={0};
  for(int j=0;j<9;j++){ int64_t h=(int64_t)c[8+j];
    s[j] += h; s[j+2] += h;
    // h*2^32 at limb j: low part (h<<32)&M48 at j, h>>16 at j+1
    int64_t lo=(int64_t)((c[8+j]<<32)&M48), up=(int64_t)(c[8+j]>>16);
    s[j]-=lo; s[j+1]-=up; s[j+2]+=lo; s[j+3]+=up; }
  for(int k=0;k<8;k++) s[k]+=(int64_t)c[k];
  // carry signed
  int64_t cy=0; for(int k=0;k<12;k++){ int64_t t=s[k]+cy; s[k]=t&M48; cy=t>>48; }
  // second fold of s[8..11] (+cy) : small
  int64_t g[4]={s[8],s[9],s[10],s[11]+ (cy<<48)};
  for(int k=8;k<12;k++) s[k]=0;
  for(int j=0;j<4;j++){ int64_t h=g[j]; int64_t lo=(int64_t)(((uint64_t)h<<32)&M48), up=h>>16;
    s[j]+=h; s[j+2]+=h; s[j]-=lo; s[j+1]-=up; s[j+2]+=lo; s[j+3]+=up; }
  cy=0; for(int k=0;k<8;k++){ int64_t t=s[k]+cy; s[k]=t&M48; cy=t>>48; }
  // cy*2^384 small: fold once more into limb 0..3 (cy tiny, maybe negative)
  int64_t h=cy; s[0]+=h; s[2]+=h; int64_t lo=(int64_t)(((uint64_t)h<<32)&M48), up=h>>16; s[0]-=lo; s[1]-=up; s[2]+=lo; s[3]+=up;
  cy=0; for(int k=0;k<8;k++){ int64_t t=s[k]+cy; s[k]=t&M48; cy=t>>48; }
  s[7] += cy<<48;  // leave top limb slightly large / value may be >= p or carry; fine for prototype timing
  for(int k=0;k<8;k++) o[k]=(uint64_t)s[k];
}

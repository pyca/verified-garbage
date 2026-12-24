#include <stdio.h>
#include <stdint.h>
#include <string.h>
void call_vg(void *fn, uint64_t *ws);
void vg_p384_inv_mod_p(void); void vg_p384_inv_mod_n(void);
uint64_t *inv51_p(uint64_t *ws); uint64_t *inv51_n(uint64_t *ws);
static uint64_t a[1024], b[1024];
static uint64_t s = 88172645463325252ULL;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static const uint64_t P[6] = {0xffffffffULL, 0xffffffff00000000ULL, 0xfffffffffffffffeULL, ~0ULL, ~0ULL, ~0ULL};
static const uint64_t N[6] = {0xecec196accc52973ULL, 0x581a0db248b0a77aULL, 0xc7634d81f4372ddfULL, ~0ULL, ~0ULL, ~0ULL};
static int lt(const uint64_t *x, const uint64_t *m) { for (int i = 5; i >= 0; i--) if (x[i] != m[i]) return x[i] < m[i]; return 0; }
int main(int argc, char **argv) {
  int bad[2] = {0, 0}, cnt = argc > 1 ? 20000 : 2000;
  for (int t = 0; t < cnt; t++) {
    int nmod = t & 1; const uint64_t *m = nmod ? N : P; int off = nmod ? 230 : 104;
    memset(a, 0, sizeof a);
    uint64_t *x = a + off;
    int kind = t >> 1;
    if (kind < 4) { x[0] = kind; }                                  /* 0, 1, 2, 3 */
    else if (kind < 6) { memcpy(x, m, 48); x[0] -= kind - 3; }     /* m-1, m-2 */
    else if (kind < 8) { x[0] = rnd(); x[5] = 0; for (int i = 1; i < 5; i++) x[i] = kind == 6 ? 0 : rnd(); } /* small */
    else { do { for (int i = 0; i < 6; i++) x[i] = rnd(); if (kind & 2) x[5] >>= (rnd() % 64); } while (!lt(x, m)); }
    memcpy(b, a, sizeof a);
    call_vg(nmod ? (void*)vg_p384_inv_mod_n : (void*)vg_p384_inv_mod_p, a);
    uint64_t *r = nmod ? inv51_n(b) : inv51_p(b);
    if (r != b || memcmp(a + 182, b + 182, 48)) { if (bad[nmod]++ < 3) printf("differ: mod %c case %d\n", nmod ? 'n' : 'p', kind); }
  }
  printf("%d cases: %d differ mod p, %d mod n\n", cnt, bad[0], bad[1]);
  return bad[0] + bad[1] != 0;
}

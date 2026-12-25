#include <stdio.h>
#include <stdint.h>
#include <string.h>
extern void base(void); extern void split(void); extern void frontw(void); extern void front45w(void);
extern void run(void(*f)(void), void *buf, long n);
static void call(void (*f)(void), uint64_t *b) {
  __asm__ volatile("mov x0, %0\n\tblr %1" : : "r"(b), "r"(f) : "x0","x1","x2","x3","x4","x5","x6","x7","x8","x9","x10","x11","x12","x13","x14","x15","x16","x17","x20","x21","x22","x23","x24","x25","x26","x27","x30","memory","cc",
   "v0","v1","v2","v3","v4","v5","v6","v7","v8","v9","v10","v11","v12","v13","v14","v15","v16","v17","v18","v19","v20","v21","v22","v23","v24","v25","v26","v27","v28","v29","v30","v31");
}
int main() {
  static uint64_t a[4096], b[4096]; uint64_t in[18]; int bad = 0, n = 0;
  while (fread(in, 8, 18, stdin) == 18) {
    memset(a, 0, sizeof a); memcpy(a, in, 144); memcpy(b, a, sizeof a);
    call(base, a); call(SPLITFN, b);
    if (memcmp(a, b, 144)) { bad++; if (bad < 3) { for (int i = 0; i < 18; i++) printf("%016llx %016llx %s\n", (unsigned long long)a[i], (unsigned long long)b[i], a[i]==b[i]?"":"<"); } }
    n++;
  }
  printf("cases %d bad %d\n", n, bad);
}

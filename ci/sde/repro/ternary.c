// Bug 5 of ../README.md. Checks every vpternlog against its definition (each
// truth table, element and vector size, with the third operand in a register or
// in memory, and each kind of masking), then times it against vpxorq. SDE
// emulates both (with -force_emulate, on any host). Exits with 1 if vpternlogq
// takes over 5 times as long as vpxorq, and with 2 if a result is wrong.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#define FORMS (2 * 3 * 2 * 3)
#define MASK 0xa5c3u

static uint64_t in[3][8] __attribute__((aligned(64)));
static uint8_t out[FORMS][64] __attribute__((aligned(64)));

// One instruction, storing all of zmm0.
#define ONE(op, r, src, mask, imm)                                              \
    "vmovdqa64 (%[in]), %%zmm0\n"                                               \
    op " $" imm ", " src ", %%" r "mm1, %%" r "mm0" mask "\n"                   \
    "vmovdqa64 %%zmm0, (%%rax)\n add $64, %%rax\n"
#define MASKS(op, r, src, imm)                                                  \
    ONE(op, r, src, "", imm) ONE(op, r, src, "%{%%k1%}", imm)                   \
    ONE(op, r, src, "%{%%k1%}%{z%}", imm)
#define SOURCES(op, r, imm)                                                     \
    MASKS(op, r, "%%" r "mm2", imm) MASKS(op, r, "128(%[in])", imm)
#define SIZES(op, imm) SOURCES(op, "x", imm) SOURCES(op, "y", imm) SOURCES(op, "z", imm)

#define CASE(i)                                                                 \
    case i:                                                                     \
        __asm__ volatile("mov %[out], %%rax\n kmovw %[mask], %%k1\n"            \
                         "vmovdqa64 64(%[in]), %%zmm1\n"                        \
                         "vmovdqa64 128(%[in]), %%zmm2\n"                       \
                         SIZES("vpternlogd", "%c[imm]")                         \
                         SIZES("vpternlogq", "%c[imm]")                         \
                         :: [in] "r"(in), [out] "r"(out), [mask] "r"(MASK),     \
                            [imm] "i"(i)                                        \
                         : "rax", "memory", "xmm0", "xmm1", "xmm2");            \
        break;
#define CASES4(i) CASE(i) CASE(i + 1) CASE(i + 2) CASE(i + 3)
#define CASES16(i) CASES4(i) CASES4(i + 4) CASES4(i + 8) CASES4(i + 12)
#define CASES64(i) CASES16(i) CASES16(i + 16) CASES16(i + 32) CASES16(i + 48)

static void run(int imm) {
    switch (imm) { CASES64(0) CASES64(64) CASES64(128) CASES64(192) }
}

static int bit(const void *p, int i) {
    return ((const uint8_t *)p)[i / 8] >> (i % 8) & 1;
}

static int check(int imm) {
    for (int form = 0; form < FORMS; form++) {
        int element = form < FORMS / 2 ? 32 : 64, size = 128 << (form / 6 % 3), masking = form % 3;
        for (int i = 0; i < 512; i++) {
            int want = imm >> (bit(in[0], i) << 2 | bit(in[1], i) << 1 | bit(in[2], i)) & 1;
            if (masking && !(MASK >> (i / element) & 1))
                want = masking == 1 && bit(in[0], i);
            if (i >= size)
                want = 0;
            if (bit(out[form], i) != want) {
                printf("wrong: vpternlog%c, %d bits, form %d, table %#x, bit %d\n",
                       element == 32 ? 'd' : 'q', size, form, imm, i);
                return 0;
            }
        }
    }
    return 1;
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

#define TIME(name, instruction)                                                 \
    static double name(void) {                                                  \
        double start = now();                                                   \
        for (int i = 0; i < 20000; i++)                                         \
            __asm__ volatile(".rept 20\n" instruction "\n.endr" ::: "xmm0");    \
        return now() - start;                                                   \
    }
TIME(ternary, "vpternlogq $0x96, %%zmm2, %%zmm1, %%zmm0")
TIME(xor, "vpxorq %%zmm2, %%zmm1, %%zmm0")

int main(void) {
    uint64_t x = 1;
    for (int imm = 0; imm < 256; imm++) {
        for (int i = 0; i < 24; i++) {
            x = x * 0x5851f42d4c957f2d + 0x14057b7ef767814f;
            in[i / 8][i % 8] = x ^ x >> 29;
        }
        memset(out, 0xff, sizeof out);
        run(imm);
        if (!check(imm))
            return 2;
    }
    double ratio = ternary() / xor();
    printf("vpternlogq takes %.1f times as long as vpxorq\n", ratio);
    return ratio > 5;
}

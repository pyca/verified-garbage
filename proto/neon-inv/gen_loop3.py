"""divide3_<NL>: groups of 30 period-three divsteps (crypto-notes note 000002, gen/a64invert.go: the step, its
counter, and how the matrix is read off the markers), each beside the NEON update of f, g, d, e (NL limbs of 30 bits,
the loop of go/invert_arm64.s, unrolled) by the matrix of the group before.
void divide3_NL(uint64_t l[NL+1][2], const uint32_t m[24], uint64_t inverse, long count)"""
import sys
NL = 20
pairs = [(2, 3), (4, 5), (6, 7), (16, 17)]
P = pairs[:3] if NL % 3 == 0 else pairs[:4] if NL % 4 == 0 else None
L = len(P)
o = []
op = o.append
fn = "divide3_loop3"
op(f"""#ifdef __APPLE__
#define FN(n) _##n
#else
#define FN(n) n
#endif
	.text
	.p2align 6
	.globl FN({fn})
FN({fn}):
	stp x19, x20, [sp, #-32]!
	stp x21, x22, [sp, #16]
	mov x19, x4
	fmov d30, x2
	mov x2, x3
	movi v25.16b, #0x55
	mov w7, #0x3fffffff
	dup v29.4s, w7
	mov x4, #0
	mov x12, #(1 << 30)
	mov x13, xzr
	mov x14, xzr
	mov x15, x12
1:
	ldr x5, [x0, #16]
	ldr x7, [x0, #32]
	eor x5, x5, #0x5555555555555555
	eor x7, x7, #0x5555555555555555
	lsr x6, x5, #32
	lsr x8, x7, #32
	mov w5, w5
	mov w7, w7
	orr x5, x5, x7, lsl #30
	orr x6, x6, x8, lsl #30
	mul x10, x12, x5
	madd x10, x13, x6, x10
	ubfx x10, x10, #30, #30
	mul x11, x14, x5
	madd x11, x15, x6, x11
	ubfx x11, x11, #30, #30
	ldr q0, [x0, #16]
	eor v0.16b, v0.16b, v25.16b
	dup v26.2s, w12
	mov v26.s[1], w14
	dup v27.2s, w13
	mov v27.s[1], w15
	mul v28.2s, v26.2s, v0.s[2]
	mla v28.2s, v27.2s, v0.s[3]
	mul v28.2s, v28.2s, v30.s[0]
	and v28.8b, v28.8b, v29.8b
	movi v{P[-1][0]}.16b, #0
	movi v{P[-1][1]}.16b, #0
	mov x16, x0
	mov x17, x1
	mov x5, x10
	lsl x6, x11, #2
	orr x8, x11, #(1 << 61)
	add x9, x10, x10, lsl #1
	eor x9, x9, #2
	mov x21, #2""")
for _ in range(3):
    op("\tmsub x7, x10, x9, x21\n\tmul x9, x9, x7")
def step(k):
    s = ["sub", "sub", "add"][k % 3]; sw = ["le", "ge", "ge"][k % 3]
    if k % 2 == 0:
        op("\ttst x6, #4")
        if k > 0: op("\tasr x8, x6, #2")
        op(f"\t{s} x7, x8, x5\n\tcsel x6, x7, x8, ne")
    else:
        op(f"\ttst x6, #2\n\t{s} x7, x6, x5, lsl #1\n\tasr x8, x6, #1\n\tcsel x6, x7, x6, ne")
    op("\t" + ["ccmp x4, #0, #0, ne", "ccmp x20, #0, #8, ne", "ccmp x20, #0, #8, ne"][k % 3])
    op(f"\tcsel x5, x8, x5, {sw}")
    op("\t" + ["csneg x20, x4, x4, le", "csinc x20, x4, x20, ge", "csinv x4, x20, x20, ge"][k % 3])
def limb(i):
    mreg = [1, 31][i // 4 % 2]
    if i % 4 == 0: op(f"\tldr q{mreg}, [x17, #{4 * i}]")
    fg, de = P[i % L]; lfg, lde = P[(i - 1) % L]
    op(f"""	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v{fg}.2d, v26.2s, v0.s[0]
	smull v{de}.2d, v26.2s, v0.s[2]
	smlal v{fg}.2d, v27.2s, v0.s[1]
	smlal v{de}.2d, v27.2s, v0.s[3]
	smlal v{de}.2d, v28.2s, v{mreg}.s[{i % 4}]
	ssra v{fg}.2d, v{lfg}.2d, #30
	ssra v{de}.2d, v{lde}.2d, #30
	uzp1 v0.4s, v{fg}.4s, v{de}.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16""")
def limbL(j, post):
    # limb 4c+j of a chunk; m's four limbs are loaded at j == 0 and x17 moves on
    fg, de = P[j]; lfg, lde = P[(j - 1) % 4]
    if j == 0: op("\tldr q1, [x17], #16")
    op(f"""	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v{fg}.2d, v26.2s, v0.s[0]
	smull v{de}.2d, v26.2s, v0.s[2]
	smlal v{fg}.2d, v27.2s, v0.s[1]
	smlal v{de}.2d, v27.2s, v0.s[3]
	smlal v{de}.2d, v28.2s, v1.s[{j}]
	ssra v{fg}.2d, v{lfg}.2d, #30
	ssra v{de}.2d, v{lde}.2d, #30
	uzp1 v0.4s, v{fg}.4s, v{de}.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16""")
step(0)
op("\tmov x22, x19\n2:")
order = {1: 0, 2: 1, 4: 2, 6: 3}  # a limb after these steps of the chunk
for k in range(1, 7):
    step(k)
    if k in order: limbL(order[k], True)
op("\tsubs x22, x22, #1\n\tb.ne 2b\n\tmov x22, #4\n\tsub x22, x22, x19\n\tcbz x22, 3f\n4:")
for k in range(19, 25): step(k)  # chunks of six steps without limbs, 4 - chunks of them
op("\tsubs x22, x22, #1\n\tb.ne 4b\n3:")
tail = {25: 0, 26: 1, 28: 2, 29: 3}
for k in range(25, 30):
    step(k)
    if k in tail: limbL(tail[k], True)
tf, td = P[(NL - 1) % L]
op(f"""	ushr v{tf}.2d, v{tf}.2d, #30
	ushr v{td}.2d, v{td}.2d, #30
	uzp1 v0.4s, v{tf}.4s, v{td}.4s
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16]
	mov x7, #(1 << 30)
	add x13, x7, x5
	add x15, x6, x7, lsl #2
	lsl x12, x5, #30
	lsl x14, x6, #28
	asr x13, x13, #31
	asr x15, x15, #33
	msub x12, x13, x11, x12
	msub x14, x15, x11, x14
	mul w12, w12, w9
	mul w14, w14, w9
	sxtw x12, w12
	sxtw x14, w14
	subs x2, x2, #1
	b.ne 1b
	ldp x21, x22, [sp, #16]
	ldp x19, x20, [sp], #32
	ret""")
print("\n".join(o))

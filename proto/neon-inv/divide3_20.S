#ifdef __APPLE__
#define FN(n) _##n
#else
#define FN(n) n
#endif
	.text
	.p2align 6
	.globl FN(divide3_20)
FN(divide3_20):
	stp x19, x20, [sp, #-32]!
	stp x21, x22, [sp, #16]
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
	movi v16.16b, #0
	movi v17.16b, #0
	mov x16, x0
	mov x17, x1
	mov x5, x10
	lsl x6, x11, #2
	orr x8, x11, #(1 << 61)
	add x9, x10, x10, lsl #1
	eor x9, x9, #2
	mov x21, #2
	msub x7, x10, x9, x21
	mul x9, x9, x7
	msub x7, x10, x9, x21
	mul x9, x9, x7
	msub x7, x10, x9, x21
	mul x9, x9, x7
	tst x6, #4
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #0]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v1.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q31, [x17, #16]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v31.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v31.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v31.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #32]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v1.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q31, [x17, #48]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v31.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v31.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v31.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #64]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v1.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	ushr v16.2d, v16.2d, #30
	ushr v17.2d, v17.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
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
	ret

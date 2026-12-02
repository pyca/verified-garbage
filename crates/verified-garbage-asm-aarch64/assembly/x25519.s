// The functions of `src/x25519.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519_exchange:
	str x30, [sp, #-16]!
	add x9, sp, #0
	str x0, [x9, #8]
	bl {vg_x25519}
	add x9, sp, #0
	ldr x9, [x9, #8]
	movz x10, #0, lsl #0
	ldrb w11, [x9, #0]
	orr x10, x10, x11
	ldrb w11, [x9, #1]
	orr x10, x10, x11
	ldrb w11, [x9, #2]
	orr x10, x10, x11
	ldrb w11, [x9, #3]
	orr x10, x10, x11
	ldrb w11, [x9, #4]
	orr x10, x10, x11
	ldrb w11, [x9, #5]
	orr x10, x10, x11
	ldrb w11, [x9, #6]
	orr x10, x10, x11
	ldrb w11, [x9, #7]
	orr x10, x10, x11
	ldrb w11, [x9, #8]
	orr x10, x10, x11
	ldrb w11, [x9, #9]
	orr x10, x10, x11
	ldrb w11, [x9, #10]
	orr x10, x10, x11
	ldrb w11, [x9, #11]
	orr x10, x10, x11
	ldrb w11, [x9, #12]
	orr x10, x10, x11
	ldrb w11, [x9, #13]
	orr x10, x10, x11
	ldrb w11, [x9, #14]
	orr x10, x10, x11
	ldrb w11, [x9, #15]
	orr x10, x10, x11
	ldrb w11, [x9, #16]
	orr x10, x10, x11
	ldrb w11, [x9, #17]
	orr x10, x10, x11
	ldrb w11, [x9, #18]
	orr x10, x10, x11
	ldrb w11, [x9, #19]
	orr x10, x10, x11
	ldrb w11, [x9, #20]
	orr x10, x10, x11
	ldrb w11, [x9, #21]
	orr x10, x10, x11
	ldrb w11, [x9, #22]
	orr x10, x10, x11
	ldrb w11, [x9, #23]
	orr x10, x10, x11
	ldrb w11, [x9, #24]
	orr x10, x10, x11
	ldrb w11, [x9, #25]
	orr x10, x10, x11
	ldrb w11, [x9, #26]
	orr x10, x10, x11
	ldrb w11, [x9, #27]
	orr x10, x10, x11
	ldrb w11, [x9, #28]
	orr x10, x10, x11
	ldrb w11, [x9, #29]
	orr x10, x10, x11
	ldrb w11, [x9, #30]
	orr x10, x10, x11
	ldrb w11, [x9, #31]
	orr x10, x10, x11
	sub x10, x10, #1
	lsr x0, x10, #63
	movz x11, #1, lsl #0
	eor x0, x0, x11
	ldr x30, [sp], #16
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x3, x3
	mov v8.d[1], x3
	mov v9.d[1], x3
	mov v10.d[1], x3
	mov v11.d[1], x3
	mov v12.d[1], x3
	mov v13.d[1], x3
	mov v14.d[1], x3
	mov v15.d[1], x3
	add w0, w0, #0
	sub sp, sp, #16
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	add sp, sp, #16
	ret
	.p2align 6

vg_x25519_base:
	str x19, [x2, #0]
	str x20, [x2, #8]
	str x21, [x2, #16]
	str x22, [x2, #24]
	str x23, [x2, #32]
	str x24, [x2, #40]
	str x0, [x2, #48]
	add x0, x2, #0
	movz x11, #15, lsl #0
	ldrb w8, [x1, #0]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #768]
	strb w9, [x0, #769]
	ldrb w8, [x1, #1]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #770]
	strb w9, [x0, #771]
	ldrb w8, [x1, #2]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #772]
	strb w9, [x0, #773]
	ldrb w8, [x1, #3]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #774]
	strb w9, [x0, #775]
	ldrb w8, [x1, #4]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #776]
	strb w9, [x0, #777]
	ldrb w8, [x1, #5]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #778]
	strb w9, [x0, #779]
	ldrb w8, [x1, #6]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #780]
	strb w9, [x0, #781]
	ldrb w8, [x1, #7]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #782]
	strb w9, [x0, #783]
	ldrb w8, [x1, #8]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #784]
	strb w9, [x0, #785]
	ldrb w8, [x1, #9]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #786]
	strb w9, [x0, #787]
	ldrb w8, [x1, #10]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #788]
	strb w9, [x0, #789]
	ldrb w8, [x1, #11]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #790]
	strb w9, [x0, #791]
	ldrb w8, [x1, #12]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #792]
	strb w9, [x0, #793]
	ldrb w8, [x1, #13]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #794]
	strb w9, [x0, #795]
	ldrb w8, [x1, #14]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #796]
	strb w9, [x0, #797]
	ldrb w8, [x1, #15]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #798]
	strb w9, [x0, #799]
	ldrb w8, [x1, #16]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #800]
	strb w9, [x0, #801]
	ldrb w8, [x1, #17]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #802]
	strb w9, [x0, #803]
	ldrb w8, [x1, #18]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #804]
	strb w9, [x0, #805]
	ldrb w8, [x1, #19]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #806]
	strb w9, [x0, #807]
	ldrb w8, [x1, #20]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #808]
	strb w9, [x0, #809]
	ldrb w8, [x1, #21]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #810]
	strb w9, [x0, #811]
	ldrb w8, [x1, #22]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #812]
	strb w9, [x0, #813]
	ldrb w8, [x1, #23]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #814]
	strb w9, [x0, #815]
	ldrb w8, [x1, #24]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #816]
	strb w9, [x0, #817]
	ldrb w8, [x1, #25]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #818]
	strb w9, [x0, #819]
	ldrb w8, [x1, #26]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #820]
	strb w9, [x0, #821]
	ldrb w8, [x1, #27]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #822]
	strb w9, [x0, #823]
	ldrb w8, [x1, #28]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #824]
	strb w9, [x0, #825]
	ldrb w8, [x1, #29]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #826]
	strb w9, [x0, #827]
	ldrb w8, [x1, #30]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #828]
	strb w9, [x0, #829]
	ldrb w8, [x1, #31]
	lsr x9, x8, #4
	and x8, x8, x11
	strb w8, [x0, #830]
	strb w9, [x0, #831]
	ldrb w8, [x0, #768]
	movz w9, #8, lsl #0
	and x8, x8, x9
	strb w8, [x0, #768]
	ldrb w8, [x0, #831]
	movz w9, #3, lsl #0
	and x8, x8, x9
	movz w9, #4, lsl #0
	orr x8, x8, x9
	strb w8, [x0, #831]
	dup v0.2d, x30
	bl {vg_ed25519_comb}
	umov x30, v0.d[0]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #128]
	ldr x9, [x0, #96]
	adds x4, x4, x9
	ldr x5, [x0, #136]
	ldr x9, [x0, #104]
	adcs x5, x5, x9
	ldr x6, [x0, #144]
	ldr x9, [x0, #112]
	adcs x6, x6, x9
	ldr x7, [x0, #152]
	ldr x9, [x0, #120]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	csel x8, x11, x10, hs
	add x4, x4, x8
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #128]
	ldr x9, [x0, #96]
	subs x4, x4, x9
	ldr x5, [x0, #136]
	ldr x9, [x0, #104]
	sbcs x5, x5, x9
	ldr x6, [x0, #144]
	ldr x9, [x0, #112]
	sbcs x6, x6, x9
	ldr x7, [x0, #152]
	ldr x9, [x0, #120]
	sbcs x7, x7, x9
	sbcs x8, x10, x10
	and x8, x8, x11
	subs x4, x4, x8
	sbcs x5, x5, x10
	sbcs x6, x6, x10
	sbcs x7, x7, x10
	sbcs x8, x10, x10
	and x8, x8, x11
	sub x4, x4, x8
	str x4, [x0, #128]
	str x5, [x0, #136]
	str x6, [x0, #144]
	str x7, [x0, #152]
	add x21, x30, #0
	bl {vg_gf25519_r64_invert}
	add x30, x21, #0
	movz w10, #0, lsl #0
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	ldr x3, [x0, #64]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #72]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #80]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #88]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	str x4, [x0, #64]
	str x5, [x0, #72]
	str x6, [x0, #80]
	str x7, [x0, #88]
	movz w10, #0, lsl #0
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	ldr x3, [x0, #96]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #104]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #112]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #120]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	str x4, [x0, #96]
	str x5, [x0, #104]
	str x6, [x0, #112]
	str x7, [x0, #120]
	movz w10, #0, lsl #0
	movz w11, #19, lsl #0
	movz x2, #65535, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #32767, lsl #48
	ldr x4, [x0, #64]
	ldr x5, [x0, #72]
	ldr x6, [x0, #80]
	ldr x7, [x0, #88]
	lsr x8, x7, #63
	and x7, x7, x2
	mul x3, x8, x11
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adds x21, x4, x11
	adcs x22, x5, x10
	adcs x23, x6, x10
	adcs x24, x7, x10
	lsr x8, x24, #63
	and x24, x24, x2
	sub x3, x10, x8
	eor x21, x21, x4
	and x21, x21, x3
	eor x4, x4, x21
	eor x22, x22, x5
	and x22, x22, x3
	eor x5, x5, x22
	eor x23, x23, x6
	and x23, x23, x3
	eor x6, x6, x23
	eor x24, x24, x7
	and x24, x24, x3
	eor x7, x7, x24
	add x2, x0, #0
	ldr x0, [x0, #48]
	ldr x19, [x2, #0]
	ldr x20, [x2, #8]
	ldr x21, [x2, #16]
	ldr x22, [x2, #24]
	ldr x23, [x2, #32]
	ldr x24, [x2, #40]
	str x4, [x0, #0]
	str x5, [x0, #8]
	str x6, [x0, #16]
	str x7, [x0, #24]
	movz x1, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	tst x1, x1
	ret
	.p2align 6

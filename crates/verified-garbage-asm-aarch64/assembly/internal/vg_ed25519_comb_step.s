// The functions of `src/internal/vg_ed25519_comb_step.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb_step:
	add x8, x0, x19
	ldrb w9, [x8, #1028]
	ldrb w2, [x8, #1027]
	add x9, x9, x9
	add x9, x9, x2
	ldrb w2, [x8, #1026]
	add x9, x9, x9
	add x9, x9, x2
	ldrb w2, [x8, #1025]
	add x9, x9, x9
	add x9, x9, x2
	ldrb w2, [x8, #1024]
	add x9, x9, x9
	add x9, x9, x2
	add x8, x9, #0
	sub x8, x8, #16
	lsr x9, x8, #63
	sub x9, x10, x9
	eor x8, x8, x9
	sub x8, x8, x9
	movz w4, #1, lsl #0
	movz w5, #0, lsl #0
	movz w6, #0, lsl #0
	movz w7, #0, lsl #0
	movz w12, #1, lsl #0
	movz w13, #0, lsl #0
	movz w14, #0, lsl #0
	movz w15, #0, lsl #0
	movz w21, #0, lsl #0
	movz w22, #0, lsl #0
	movz w23, #0, lsl #0
	movz w24, #0, lsl #0
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x8, x8, #1
	tst x8, x8
	ldp x2, x3, [x1, #0]
	csel x4, x2, x4, eq
	csel x5, x3, x5, eq
	ldp x2, x3, [x1, #16]
	csel x6, x2, x6, eq
	csel x7, x3, x7, eq
	ldp x2, x3, [x1, #32]
	csel x12, x2, x12, eq
	csel x13, x3, x13, eq
	ldp x2, x3, [x1, #48]
	csel x14, x2, x14, eq
	csel x15, x3, x15, eq
	ldp x2, x3, [x1, #64]
	csel x21, x2, x21, eq
	csel x22, x3, x22, eq
	ldp x2, x3, [x1, #80]
	csel x23, x2, x23, eq
	csel x24, x3, x24, eq
	add x1, x1, #96
	sub x2, x10, #19
	sub x3, x10, #1
	lsr x8, x3, #1
	subs x2, x2, x21
	sbcs x17, x3, x22
	sbcs x20, x3, x23
	sbc x8, x8, x24
	tst x9, x9
	csel x16, x12, x4, ne
	csel x12, x4, x12, ne
	csel x4, x13, x5, ne
	csel x13, x5, x13, ne
	csel x5, x14, x6, ne
	csel x14, x6, x14, ne
	csel x6, x15, x7, ne
	csel x15, x7, x15, ne
	csel x21, x2, x21, ne
	csel x22, x17, x22, ne
	csel x23, x20, x23, ne
	csel x24, x8, x24, ne
	stp x16, x4, [x0, #192]
	stp x5, x6, [x0, #208]
	stp x12, x13, [x0, #224]
	stp x14, x15, [x0, #240]
	stp x21, x22, [x0, #256]
	stp x23, x24, [x0, #272]
	ldp x4, x5, [x0, #96]
	ldp x6, x7, [x0, #112]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	subs x12, x4, x21
	sbcs x13, x5, x22
	movz w2, #38, lsl #0
	sbcs x14, x6, x23
	sbcs x15, x7, x24
	csel x3, x10, x2, hs
	subs x12, x12, x3
	sbcs x13, x13, x10
	sbcs x14, x14, x10
	sbc x15, x15, x10
	ldr x3, [x0, #192]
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
	ldr x3, [x0, #200]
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
	ldr x3, [x0, #208]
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
	ldr x3, [x0, #216]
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
	stp x4, x5, [x0, #320]
	stp x6, x7, [x0, #336]
	ldp x4, x5, [x0, #96]
	ldp x6, x7, [x0, #112]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	adds x12, x4, x21
	adcs x13, x5, x22
	movz w2, #38, lsl #0
	adcs x14, x6, x23
	adcs x15, x7, x24
	csel x3, x2, x10, hs
	adds x12, x12, x3
	adcs x13, x13, x10
	adc x14, x14, x10
	ldr x3, [x0, #224]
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
	ldr x3, [x0, #232]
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
	ldr x3, [x0, #240]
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
	ldr x3, [x0, #248]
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
	stp x4, x5, [x0, #352]
	stp x6, x7, [x0, #368]
	ldp x12, x13, [x0, #256]
	ldp x14, x15, [x0, #272]
	ldr x3, [x0, #160]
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
	ldr x3, [x0, #168]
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
	ldr x3, [x0, #176]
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
	ldr x3, [x0, #184]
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
	stp x4, x5, [x0, #384]
	stp x6, x7, [x0, #400]
	ldp x4, x5, [x0, #352]
	ldp x6, x7, [x0, #368]
	ldp x21, x22, [x0, #320]
	ldp x23, x24, [x0, #336]
	subs x12, x4, x21
	sbcs x13, x5, x22
	movz w2, #38, lsl #0
	sbcs x14, x6, x23
	sbcs x15, x7, x24
	csel x3, x10, x2, hs
	subs x12, x12, x3
	sbcs x13, x13, x10
	sbcs x14, x14, x10
	sbc x15, x15, x10
	stp x12, x13, [x0, #288]
	stp x14, x15, [x0, #304]
	adds x4, x4, x21
	adcs x5, x5, x22
	movz w2, #38, lsl #0
	adcs x6, x6, x23
	adcs x7, x7, x24
	csel x3, x2, x10, hs
	adds x4, x4, x3
	adcs x5, x5, x10
	adc x6, x6, x10
	stp x4, x5, [x0, #416]
	stp x6, x7, [x0, #432]
	ldp x4, x5, [x0, #128]
	ldp x6, x7, [x0, #144]
	adds x4, x4, x4
	adcs x5, x5, x5
	movz w2, #38, lsl #0
	adcs x6, x6, x6
	adcs x7, x7, x7
	csel x3, x2, x10, hs
	adds x4, x4, x3
	adcs x5, x5, x10
	adc x6, x6, x10
	ldp x21, x22, [x0, #384]
	ldp x23, x24, [x0, #400]
	subs x12, x4, x21
	sbcs x13, x5, x22
	movz w2, #38, lsl #0
	sbcs x14, x6, x23
	sbcs x15, x7, x24
	csel x3, x10, x2, hs
	subs x12, x12, x3
	sbcs x13, x13, x10
	sbcs x14, x14, x10
	sbc x15, x15, x10
	adds x4, x4, x21
	adcs x5, x5, x22
	movz w2, #38, lsl #0
	adcs x6, x6, x23
	adcs x7, x7, x24
	csel x3, x2, x10, hs
	adds x4, x4, x3
	adcs x5, x5, x10
	adcs x6, x6, x10
	adc x7, x7, x10
	stp x4, x5, [x0, #480]
	stp x6, x7, [x0, #496]
	ldr x3, [x0, #480]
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
	ldr x3, [x0, #488]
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
	ldr x3, [x0, #496]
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
	ldr x3, [x0, #504]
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
	stp x4, x5, [x0, #128]
	stp x6, x7, [x0, #144]
	ldr x3, [x0, #288]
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
	ldr x3, [x0, #296]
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
	ldr x3, [x0, #304]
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
	ldr x3, [x0, #312]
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
	stp x4, x5, [x0, #64]
	stp x6, x7, [x0, #80]
	ldp x12, x13, [x0, #416]
	ldp x14, x15, [x0, #432]
	ldr x3, [x0, #480]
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
	ldr x3, [x0, #488]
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
	ldr x3, [x0, #496]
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
	ldr x3, [x0, #504]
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
	stp x4, x5, [x0, #96]
	stp x6, x7, [x0, #112]
	ldr x3, [x0, #288]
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
	ldr x3, [x0, #296]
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
	ldr x3, [x0, #304]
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
	ldr x3, [x0, #312]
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
	stp x4, x5, [x0, #160]
	stp x6, x7, [x0, #176]
	movz w10, #0, lsl #0
	ret
	.p2align 6

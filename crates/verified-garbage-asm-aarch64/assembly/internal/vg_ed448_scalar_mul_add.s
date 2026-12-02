// The functions of `src/internal/vg_ed448_scalar_mul_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_scalar_mul_add:
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x26, [x4, #56]
	ldr x5, [x2, #0]
	str x5, [x4, #64]
	ldr x5, [x2, #8]
	str x5, [x4, #72]
	ldr x5, [x2, #16]
	str x5, [x4, #80]
	ldr x5, [x2, #24]
	str x5, [x4, #88]
	ldr x5, [x2, #32]
	str x5, [x4, #96]
	ldr x5, [x2, #40]
	str x5, [x4, #104]
	ldr x5, [x2, #48]
	str x5, [x4, #112]
	ldrb w5, [x2, #56]
	str x5, [x4, #120]
	ldr x5, [x1, #0]
	str x5, [x4, #320]
	ldr x5, [x1, #8]
	str x5, [x4, #328]
	ldr x5, [x1, #16]
	str x5, [x4, #336]
	ldr x5, [x1, #24]
	str x5, [x4, #344]
	ldr x5, [x1, #32]
	str x5, [x4, #352]
	ldr x5, [x1, #40]
	str x5, [x4, #360]
	ldr x5, [x1, #48]
	str x5, [x4, #368]
	ldrb w5, [x1, #56]
	str x5, [x4, #376]
	ldr x5, [x3, #0]
	str x5, [x4, #192]
	ldr x5, [x3, #8]
	str x5, [x4, #200]
	ldr x5, [x3, #16]
	str x5, [x4, #208]
	ldr x5, [x3, #24]
	str x5, [x4, #216]
	ldr x5, [x3, #32]
	str x5, [x4, #224]
	ldr x5, [x3, #40]
	str x5, [x4, #232]
	ldr x5, [x3, #48]
	str x5, [x4, #240]
	ldrb w5, [x3, #56]
	str x5, [x4, #248]
	add x2, x4, #0
	movz x26, #0, lsl #0
	add x1, x2, #0
	movz x3, #8, lsl #0
20:
	ldr x12, [x1, #64]
	movz x6, #0, lsl #0
	ldr x13, [x2, #192]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #320]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #320]
	ldr x13, [x2, #200]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #328]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #328]
	ldr x13, [x2, #208]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #336]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #336]
	ldr x13, [x2, #216]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #344]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #344]
	ldr x13, [x2, #224]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #352]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #352]
	ldr x13, [x2, #232]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #360]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #360]
	ldr x13, [x2, #240]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #368]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #368]
	ldr x13, [x2, #248]
	mul x14, x12, x13
	umulh x15, x12, x13
	ldr x7, [x1, #376]
	adds x14, x14, x6
	adc x15, x15, x26
	adds x14, x14, x7
	adc x6, x15, x26
	str x14, [x1, #376]
	str x6, [x1, #384]
	add x1, x1, #8
	sub x3, x3, #1
	cbnz x3, 20b
	movz x21, #47885, lsl #0
	movk x21, #21671, lsl #16
	movk x21, #15725, lsl #32
	movk x21, #56455, lsl #48
	movz x22, #28842, lsl #0
	movk x22, #29242, lsl #16
	movk x22, #15757, lsl #32
	movk x22, #56979, lsl #48
	movz x23, #51567, lsl #0
	movk x23, #20777, lsl #16
	movk x23, #9398, lsl #32
	movk x23, #15281, lsl #48
	movz x24, #56342, lsl #0
	movk x24, #33589, lsl #16
	movk x24, #0, lsl #32
	movk x24, #0, lsl #48
	movz x25, #49152, lsl #48
	movz x26, #0, lsl #0
	add x1, x2, #320
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x3, #128, lsl #0
21:
	sub x3, x3, #8
	add x4, x1, x3
	ldr x4, [x4, #0]
	extr x11, x11, x10, #62
	lsl x10, x10, #2
	lsr x10, x10, #2
	mul x12, x11, x21
	umulh x16, x11, x21
	mul x13, x11, x22
	umulh x17, x11, x22
	mul x14, x11, x23
	umulh x19, x11, x23
	mul x15, x11, x24
	umulh x20, x11, x24
	adds x13, x13, x16
	adcs x14, x14, x17
	adcs x15, x15, x19
	adcs x20, x20, x26
	adds x4, x4, x12
	adcs x5, x5, x13
	adcs x6, x6, x14
	adcs x7, x7, x15
	adcs x8, x8, x20
	adcs x9, x9, x26
	adcs x10, x10, x26
	adds x12, x4, x21
	adcs x13, x5, x22
	adcs x14, x6, x23
	adcs x15, x7, x24
	adcs x16, x8, x26
	adcs x17, x9, x26
	adcs x19, x10, x25
	sbcs x20, x26, x26
	eor x10, x10, x19
	and x10, x10, x20
	eor x11, x19, x10
	eor x9, x9, x17
	and x9, x9, x20
	eor x10, x17, x9
	eor x8, x8, x16
	and x8, x8, x20
	eor x9, x16, x8
	eor x7, x7, x15
	and x7, x7, x20
	eor x8, x15, x7
	eor x6, x6, x14
	and x6, x6, x20
	eor x7, x14, x6
	eor x5, x5, x13
	and x5, x5, x20
	eor x6, x13, x5
	eor x4, x4, x12
	and x4, x4, x20
	eor x5, x12, x4
	cbnz x3, 21b
	ldr x19, [x2, #0]
	ldr x20, [x2, #8]
	ldr x21, [x2, #16]
	ldr x22, [x2, #24]
	ldr x23, [x2, #32]
	ldr x24, [x2, #40]
	ldr x25, [x2, #48]
	ldr x26, [x2, #56]
	str x5, [x0, #0]
	str x6, [x0, #8]
	str x7, [x0, #16]
	str x8, [x0, #24]
	str x9, [x0, #32]
	str x10, [x0, #40]
	str x11, [x0, #48]
	movz x12, #0, lsl #0
	strb w12, [x0, #56]
	ret
	.p2align 6

// The functions of `src/internal/vg_mont_square_wide.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mont_square_wide:
	add x16, x8, #0
	add x14, x12, x12
	add x14, x14, #2
20:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 20b
	add x5, x8, #8
	add x11, x9, #8
	movz x13, #1, lsl #0
	sub x6, x12, #1
21:
	ldr x1, [x11, #0]
	add x16, x5, #0
	add x17, x9, #0
	adds x2, x7, x7
	lsr x14, x13, #2
	cbnz x14, 22f
	b 23f
22:
24:
	ldr x3, [x17, #0]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #0]
	adds x4, x4, x3
	str x4, [x16, #0]
	ldr x3, [x17, #8]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #8]
	adds x4, x4, x3
	str x4, [x16, #8]
	ldr x3, [x17, #16]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #16]
	adds x4, x4, x3
	str x4, [x16, #16]
	ldr x3, [x17, #24]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #24]
	adds x4, x4, x3
	str x4, [x16, #24]
	add x16, x16, #32
	add x17, x17, #32
	sub x14, x14, #1
	cbnz x14, 24b
23:
	movz x3, #3, lsl #0
	and x14, x13, x3
	cbnz x14, 25f
	b 26f
25:
27:
	ldr x3, [x17, #0]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #0]
	adds x4, x4, x3
	str x4, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 27b
26:
	adc x2, x2, x7
	str x2, [x16, #0]
	add x5, x5, #8
	add x11, x11, #8
	add x13, x13, #1
	sub x6, x6, #1
	cbnz x6, 21b
	add x16, x8, #0
	add x11, x9, #0
	add x14, x12, #0
	movz x5, #0, lsl #0
28:
	ldr x1, [x11, #0]
	mul x2, x1, x1
	umulh x1, x1, x1
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	adds x3, x3, x3
	adcs x4, x4, x4
	adc x6, x7, x7
	adds x3, x3, x2
	adcs x4, x4, x1
	adc x6, x6, x7
	adds x3, x3, x5
	adcs x4, x4, x7
	adc x5, x6, x7
	str x3, [x16, #0]
	str x4, [x16, #8]
	add x16, x16, #16
	add x11, x11, #8
	sub x14, x14, #1
	cbnz x14, 28b
	str x5, [x16, #0]
	ret
	.p2align 6

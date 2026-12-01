// The functions of `src/internal/vg_mont_square_redc.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mont_square_redc:
	add x13, x12, #0
	movz x5, #0, lsl #0
20:
	ldr x3, [x8, #0]
	mul x1, x3, x15
	add x16, x8, #0
	add x17, x10, #0
	adds x2, x7, x7
	lsr x14, x12, #2
	cbnz x14, 21f
	b 22f
21:
23:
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
	cbnz x14, 23b
22:
	movz x3, #3, lsl #0
	and x14, x12, x3
	cbnz x14, 24f
	b 25f
24:
26:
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
	cbnz x14, 26b
25:
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	adc x6, x7, x7
	adds x3, x3, x5
	adc x5, x6, x7
	str x3, [x16, #0]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 20b
	add x16, x16, #8
	str x5, [x16, #0]
	str x7, [x16, #8]
	ret
	.p2align 6

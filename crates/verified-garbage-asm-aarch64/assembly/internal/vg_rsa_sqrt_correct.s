// The functions of `src/internal/vg_rsa_sqrt_correct.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_sqrt_correct:
	sub x15, x7, x9
	and x4, x1, x15
	sub x5, x1, #1
	and x5, x5, x15
	ldr x3, [x8, #0]
	adds x3, x3, x4
	adc x13, x7, x7
	adds x3, x3, x5
	adc x13, x13, x7
	str x3, [x8, #0]
	add x16, x8, #8
	ldr x6, [x0, #208]
	lsr x3, x12, #1
	sub x3, x3, x6
	lsl x3, x3, #3
	add x17, x11, x3
	movz x2, #0, lsl #0
	add x14, x6, #1
20:
	ldr x3, [x17, #0]
	lsl x4, x3, #1
	lsr x5, x2, #63
	orr x4, x4, x5
	add x2, x3, #0
	and x4, x4, x15
	ldr x5, [x16, #0]
	adds x5, x5, x13
	adc x13, x7, x7
	adds x5, x5, x4
	adc x13, x13, x7
	str x5, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 20b
	ldr x3, [x16, #0]
	adds x3, x3, x13
	str x3, [x16, #0]
	adc x4, x7, x7
	sub x1, x1, x9
	movz x5, #1, lsl #0
	eor x4, x4, x5
	and x9, x9, x4
	ret
	.p2align 6

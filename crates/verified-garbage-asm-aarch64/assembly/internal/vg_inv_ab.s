// The functions of `src/internal/vg_inv_ab.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv_ab:
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x2, [x0, #8]
	ldr x3, [x21, #8]
	mul x24, x4, x2
	madd x24, x5, x3, x24
	mul x24, x24, x8
	mul x25, x6, x2
	madd x25, x7, x3, x25
	mul x25, x25, x8
	movz x15, #0, lsl #0
	movz x23, #0, lsl #0
20:
	ldr x2, [x0, #8]
	ldr x3, [x21, #8]
	mul x8, x4, x2
	umulh x16, x4, x2
	and x17, x2, x9
	sub x16, x16, x17
	mul x17, x5, x3
	adds x8, x8, x17
	umulh x17, x5, x3
	adc x16, x16, x17
	and x17, x3, x10
	sub x16, x16, x17
	asr x17, x13, #63
	adds x8, x8, x13
	adc x13, x16, x17
	ldr x17, [x1, #0]
	mul x16, x24, x17
	umulh x17, x24, x17
	adds x16, x16, x15
	csinc x17, x17, x17, lo
	adds x8, x8, x16
	csinc x15, x17, x17, lo
	str x8, [x0, #0]
	mul x8, x6, x2
	umulh x16, x6, x2
	and x17, x2, x11
	sub x16, x16, x17
	mul x17, x7, x3
	adds x8, x8, x17
	umulh x17, x7, x3
	adc x16, x16, x17
	and x17, x3, x12
	sub x16, x16, x17
	asr x17, x14, #63
	adds x8, x8, x14
	adc x14, x16, x17
	ldr x17, [x1, #0]
	mul x16, x25, x17
	umulh x17, x25, x17
	adds x16, x16, x23
	csinc x17, x17, x17, lo
	adds x8, x8, x16
	csinc x23, x17, x17, lo
	str x8, [x21, #0]
	add x0, x0, #8
	add x21, x21, #8
	add x1, x1, #8
	sub x22, x22, #1
	cbnz x22, 20b
	ldr x2, [x0, #8]
	ldr x3, [x21, #8]
	mul x8, x4, x2
	madd x8, x5, x3, x8
	add x8, x8, x13
	asr x16, x8, #63
	adds x8, x8, x15
	csinc x16, x16, x16, lo
	str x8, [x0, #0]
	str x16, [x0, #8]
	mul x8, x6, x2
	madd x8, x7, x3, x8
	add x8, x8, x14
	asr x16, x8, #63
	adds x8, x8, x23
	csinc x16, x16, x16, lo
	str x8, [x21, #0]
	str x16, [x21, #8]
	ret
	.p2align 6

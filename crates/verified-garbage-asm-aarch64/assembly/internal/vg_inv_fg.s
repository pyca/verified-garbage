// The functions of `src/internal/vg_inv_fg.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv_fg:
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
20:
	ldr x2, [x24, #8]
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
	extr x17, x8, x15, #59
	str x17, [x24, #0]
	mov x15, x8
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
	extr x17, x8, x23, #59
	str x17, [x21, #0]
	mov x23, x8
	add x24, x24, #8
	add x21, x21, #8
	sub x22, x22, #1
	cbnz x22, 20b
	asr x17, x15, #59
	str x17, [x24, #0]
	asr x17, x23, #59
	str x17, [x21, #0]
	ret
	.p2align 6

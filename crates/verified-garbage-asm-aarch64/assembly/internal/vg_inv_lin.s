// The functions of `src/internal/vg_inv_lin.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv_lin:
	lsr x10, x4, #63
	sub x10, x12, x10
	lsr x11, x5, #63
	sub x11, x12, x11
	movz x13, #0, lsl #0
20:
	ldr x14, [x2, #0]
	ldr x15, [x3, #0]
	mul x16, x4, x14
	umulh x17, x4, x14
	and x14, x14, x10
	sub x17, x17, x14
	mul x14, x5, x15
	adds x16, x16, x14
	umulh x14, x5, x15
	and x15, x15, x11
	sub x14, x14, x15
	adc x17, x17, x14
	lsr x14, x13, #63
	sub x17, x17, x14
	adds x16, x16, x13
	adc x13, x17, x12
	str x16, [x8, #0]
	add x2, x2, #8
	add x3, x3, #8
	add x8, x8, #8
	sub x9, x9, #1
	cbnz x9, 20b
	ret
	.p2align 6

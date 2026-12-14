// The functions of `src/internal/vg_rsa_shl_words.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_shl_words:
	movz x4, #1, lsl #0
	and x3, x10, x4
	movz x7, #0, lsl #0
	sub x15, x7, x3
	lsl x3, x12, #3
	add x16, x8, x3
	sub x16, x16, #8
	lsl x3, x14, #3
	sub x17, x16, x3
	sub x13, x12, x14
20:
	ldr x3, [x17, #0]
	ldr x4, [x16, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x16, #0]
	sub x16, x16, #8
	sub x17, x17, #8
	sub x13, x13, #1
	cbnz x13, 20b
	add x13, x14, #0
21:
	ldr x4, [x16, #0]
	and x3, x4, x15
	eor x4, x4, x3
	str x4, [x16, #0]
	sub x16, x16, #8
	sub x13, x13, #1
	cbnz x13, 21b
	ret
	.p2align 6

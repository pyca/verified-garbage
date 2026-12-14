// The functions of `src/internal/vg_rsa_shr_bits_4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_shr_bits_4:
	lsr x3, x10, #4
	movz x4, #1, lsl #0
	and x3, x3, x4
	movz x7, #0, lsl #0
	sub x15, x7, x3
	lsl x3, x12, #3
	add x16, x8, x3
	sub x16, x16, #8
	add x14, x12, #0
	movz x2, #0, lsl #0
20:
	ldr x3, [x16, #0]
	lsr x4, x3, #16
	orr x4, x4, x2
	lsl x2, x3, #48
	eor x4, x4, x3
	and x4, x4, x15
	eor x3, x3, x4
	str x3, [x16, #0]
	sub x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 20b
	ret
	.p2align 6

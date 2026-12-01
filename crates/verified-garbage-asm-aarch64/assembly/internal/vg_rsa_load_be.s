// The functions of `src/internal/vg_rsa_load_be.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_load_be:
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
20:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 21f
	b 22f
21:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
22:
	cbnz x2, 20b
	ret
	.p2align 6

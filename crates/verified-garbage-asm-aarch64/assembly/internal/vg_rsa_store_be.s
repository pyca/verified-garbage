// The functions of `src/internal/vg_rsa_store_be.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_store_be:
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
20:
	and x5, x2, x6
	cbz x5, 21f
	b 22f
21:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
22:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 20b
	ret
	.p2align 6

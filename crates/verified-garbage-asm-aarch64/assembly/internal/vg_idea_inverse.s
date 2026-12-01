// The functions of `src/internal/vg_idea_inverse.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_inverse:
	add x6, x5, #0
	movz x7, #15, lsl #0
20:
	sub x11, x6, #1
	and x11, x11, x15
	add x11, x11, #1
	sub x12, x6, #1
	and x12, x12, x15
	add x12, x12, #1
	mul x11, x11, x12
	and x12, x11, x15
	lsr x11, x11, #16
	sub x12, x12, x11
	lsr x11, x12, #63
	add x12, x12, x11
	lsl x11, x11, #16
	add x12, x12, x11
	and x6, x12, x15
	sub x11, x6, #1
	and x11, x11, x15
	add x11, x11, #1
	sub x12, x5, #1
	and x12, x12, x15
	add x12, x12, #1
	mul x11, x11, x12
	and x12, x11, x15
	lsr x11, x11, #16
	sub x12, x12, x11
	lsr x11, x12, #63
	add x12, x12, x11
	lsl x11, x11, #16
	add x12, x12, x11
	and x6, x12, x15
	sub x7, x7, #1
	cbnz x7, 20b
	add x3, x6, #0
	ret
	.p2align 6

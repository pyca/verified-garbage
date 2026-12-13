// The functions of `src/internal/vg_ecw_select.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecw_select:
	movz x9, #248, lsl #0
	mul x9, x3, x9
	add x5, x0, x9
	add x5, x5, #64
	lsr x6, x2, #1
	add x5, x5, x6
	ldrb w7, [x5, #0]
	movz x9, #15, lsl #0
	and x6, x7, x9
	lsr x7, x7, #4
	lsl x8, x2, #63
	lsr x8, x8, #63
	movz x9, #0, lsl #0
	sub x8, x9, x8
	eor x7, x7, x6
	and x7, x7, x8
	eor x6, x6, x7
	dup v19.2d, x6
	movz x9, #1, lsl #0
	dup v28.2d, x9
	movz x10, #3, lsl #0
	mul x10, x3, x10
	add x10, x10, #1
	lsr x10, x10, #1
	lsl x12, x10, #4
	movz x13, #360, lsl #0
	mul x13, x3, x13
	add x13, x13, #79
	lsr x13, x13, #4
	lsl x13, x13, #4
	add x13, x0, x13
	movz x9, #160, lsl #0
	mul x9, x3, x9
	add x14, x0, x9
	add x14, x14, #64
20:
	movi v16.2d, #0
	movi v0.2d, #0
	add x8, x13, #0
	movz x17, #16, lsl #0
21:
	cmeq v17.2d, v16.2d, v19.2d
	ldr q1, [x8, #0]
	bit v0.16b, v1.16b, v17.16b
	add x8, x8, x12
	add v16.2d, v16.2d, v28.2d
	sub x17, x17, #1
	cbnz x17, 21b
	str q0, [x14, #0]
	add x14, x14, #16
	add x13, x13, #16
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6

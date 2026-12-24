// The functions of `src/internal/vg_mldsa_small_table2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_small_table2:
	movz x3, #4095, lsl #0
	movk x3, #4095, lsl #32
	movz x4, #63, lsl #0
	movk x4, #63, lsl #16
	movk x4, #63, lsl #32
	movk x4, #63, lsl #48
	movz x5, #1799, lsl #0
	movk x5, #1799, lsl #16
	movk x5, #1799, lsl #32
	movk x5, #1799, lsl #48
	movz x6, #30583, lsl #0
	movk x6, #30583, lsl #16
	movk x6, #30583, lsl #32
	movk x6, #30583, lsl #48
	movz x11, #32, lsl #0
20:
	ldrb w7, [x0, #0]
	ldrb w9, [x0, #1]
	ldrb w10, [x0, #2]
	lsl x9, x9, #8
	lsl x10, x10, #16
	orr x7, x7, x9
	orr x7, x7, x10
	add x0, x0, #3
	lsl x9, x7, #20
	orr x7, x7, x9
	and x7, x7, x3
	lsl x9, x7, #10
	orr x7, x7, x9
	and x7, x7, x4
	lsl x9, x7, #5
	orr x7, x7, x9
	and x7, x7, x5
	ldrb w8, [x1, #0]
	ldrb w9, [x1, #1]
	ldrb w10, [x1, #2]
	lsl x9, x9, #8
	lsl x10, x10, #16
	orr x8, x8, x9
	orr x8, x8, x10
	add x1, x1, #3
	lsl x9, x8, #20
	orr x8, x8, x9
	and x8, x8, x3
	lsl x9, x8, #10
	orr x8, x8, x9
	and x8, x8, x4
	lsl x9, x8, #5
	orr x8, x8, x9
	and x8, x8, x5
	lsl x8, x8, #4
	orr x7, x7, x8
	sub x8, x6, x7
	str x7, [x2, #0]
	str x8, [x2, #256]
	str x7, [x2, #512]
	str xzr, [x2, #768]
	add x2, x2, #8
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

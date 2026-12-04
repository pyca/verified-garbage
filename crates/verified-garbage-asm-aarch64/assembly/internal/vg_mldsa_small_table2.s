// The functions of `src/internal/vg_mldsa_small_table2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_small_table2:
	movz x2, #4095, lsl #0
	movk x2, #4095, lsl #32
	movz x3, #63, lsl #0
	movk x3, #63, lsl #16
	movk x3, #63, lsl #32
	movk x3, #63, lsl #48
	movz x4, #1799, lsl #0
	movk x4, #1799, lsl #16
	movk x4, #1799, lsl #32
	movk x4, #1799, lsl #48
	movz x5, #771, lsl #0
	movk x5, #771, lsl #16
	movk x5, #771, lsl #32
	movk x5, #771, lsl #48
	movz x6, #32, lsl #0
20:
	ldrb w7, [x0, #0]
	ldrb w8, [x0, #1]
	ldrb w9, [x0, #2]
	lsl x8, x8, #8
	lsl x9, x9, #16
	orr x7, x7, x8
	orr x7, x7, x9
	add x0, x0, #3
	lsl x8, x7, #20
	orr x7, x7, x8
	and x7, x7, x2
	lsl x8, x7, #10
	orr x7, x7, x8
	and x7, x7, x3
	lsl x8, x7, #5
	orr x7, x7, x8
	and x7, x7, x4
	sub x8, x4, x7
	add x7, x7, x5
	str x7, [x1, #0]
	str x8, [x1, #256]
	str x7, [x1, #512]
	str x8, [x1, #768]
	add x1, x1, #8
	sub x6, x6, #1
	cbnz x6, 20b
	ret
	.p2align 6

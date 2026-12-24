// The functions of `src/internal/vg_mldsa_small_table4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_small_table4:
	movz x3, #65535, lsl #0
	movk x3, #65535, lsl #32
	movz x4, #255, lsl #0
	movk x4, #255, lsl #16
	movk x4, #255, lsl #32
	movk x4, #255, lsl #48
	movz x5, #3855, lsl #0
	movk x5, #3855, lsl #16
	movk x5, #3855, lsl #32
	movk x5, #3855, lsl #48
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	movz x11, #32, lsl #0
20:
	ldr w7, [x0, #0]
	add x0, x0, #4
	lsl x9, x7, #16
	orr x7, x7, x9
	and x7, x7, x3
	lsl x9, x7, #8
	orr x7, x7, x9
	and x7, x7, x4
	lsl x9, x7, #4
	orr x7, x7, x9
	and x7, x7, x5
	ldr w8, [x1, #0]
	add x1, x1, #4
	lsl x9, x8, #16
	orr x8, x8, x9
	and x8, x8, x3
	lsl x9, x8, #8
	orr x8, x8, x9
	and x8, x8, x4
	lsl x9, x8, #4
	orr x8, x8, x9
	and x8, x8, x5
	lsl x8, x8, #4
	orr x7, x7, x8
	sub x8, x6, x7
	str x7, [x2, #0]
	str x8, [x2, #256]
	str x7, [x2, #512]
	add x2, x2, #8
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

// The functions of `src/internal/vg_p384_tree_move.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_tree_move:
	umov x2, v30.d[0]
	lsl x4, x2, #5
	add x4, x4, x0
	movz x3, #43, lsl #0
	mul x3, x2, x3
	lsr x3, x3, #8
	movz x5, #6, lsl #0
	mul x3, x3, x5
	sub x2, x2, x3
	lsl x3, x2, #8
	lsl x2, x2, #7
	add x3, x3, x2
	add x3, x3, x0
	add x3, x3, #1424
	add x25, x0, #0
	movz x7, #4, lsl #0
20:
	ldp x17, x22, [x3, #0]
	ldp x23, x11, [x3, #16]
	ldp x12, x13, [x3, #32]
	stp x17, x22, [x25, #0]
	stp x23, x11, [x25, #16]
	stp x12, x13, [x25, #32]
	ldr x5, [x4, #960]
	lsr x5, x5, #7
	eor x5, x5, x6
	ldp x17, x22, [x3, #48]
	ldp x23, x11, [x3, #64]
	ldp x12, x13, [x3, #80]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x25, #192]
	stp x23, x11, [x25, #208]
	stp x12, x13, [x25, #224]
	add x3, x3, #96
	add x4, x4, #8
	add x25, x25, #48
	sub x7, x7, #1
	cbnz x7, 20b
	ret
	.p2align 6

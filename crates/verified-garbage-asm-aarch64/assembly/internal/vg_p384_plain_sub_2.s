// The functions of `src/internal/vg_p384_plain_sub_2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_plain_sub_2:
	movz x7, #0, lsl #0
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbc x24, x7, x7
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	adcs x13, x13, x24
	lsr x6, x13, #63
	extr x13, x13, x12, #63
	extr x12, x12, x11, #63
	extr x11, x11, x23, #63
	extr x23, x23, x22, #63
	extr x22, x22, x17, #63
	lsl x17, x17, #1
	add x6, x6, #1
	lsl x1, x6, #32
	sub x2, x1, x6
	subs x8, x7, x2
	sbc x9, x1, x7
	adds x17, x17, x8
	adcs x22, x22, x9
	adcs x23, x23, x6
	adcs x11, x11, x7
	adcs x12, x12, x7
	adcs x13, x13, x7
	sbc x24, x7, x7
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x5, #0]
	stp x23, x11, [x5, #16]
	stp x12, x13, [x5, #32]
	ret
	.p2align 6

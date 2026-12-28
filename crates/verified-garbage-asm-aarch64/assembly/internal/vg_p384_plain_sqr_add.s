// The functions of `src/internal/vg_p384_plain_sqr_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_plain_sqr_add:
	movz x7, #0, lsl #0
	ldp x8, x9, [x26, #0]
	ldp x10, x16, [x26, #16]
	ldp x24, x25, [x26, #32]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	lsr x6, x5, #63
	extr x5, x5, x4, #63
	extr x4, x4, x21, #63
	extr x21, x21, x15, #63
	extr x15, x15, x14, #63
	extr x14, x14, x13, #63
	extr x13, x13, x12, #63
	extr x12, x12, x11, #63
	extr x11, x11, x23, #63
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
	adc x6, x6, x2
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	adds x1, x1, x1
	adcs x2, x2, x2
	adcs x8, x8, x8
	adcs x9, x9, x9
	adcs x10, x10, x10
	adcs x16, x16, x16
	adc x24, x7, x7
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	movz x10, #1, lsl #0
	adc x10, x10, x24
	extr x8, x7, x6, #32
	extr x3, x6, x5, #32
	extr x2, x5, x4, #32
	lsl x1, x4, #32
	adds x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adcs x14, x14, x5
	adcs x15, x15, x6
	adc x9, x7, x7
	subs x11, x11, x1
	sbcs x1, x1, x2
	sbcs x2, x2, x3
	sbcs x3, x3, x8
	sbc x8, x8, x7
	adds x2, x2, x4
	adcs x3, x3, x10
	adc x8, x8, x7
	adds x12, x12, x1
	adcs x13, x13, x2
	adcs x14, x14, x3
	adcs x15, x15, x8
	adcs x21, x21, x9
	adc x4, x7, x7
	extr x8, x4, x21, #32
	extr x3, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x15
	adcs x12, x12, x21
	adc x9, x4, x7
	subs x17, x17, x1
	sbcs x1, x1, x2
	sbcs x2, x2, x3
	sbcs x3, x3, x8
	sbc x8, x8, x7
	adds x2, x2, x14
	adcs x3, x3, x4
	adc x8, x8, x7
	adds x22, x22, x1
	adcs x23, x23, x2
	adcs x11, x11, x3
	adcs x12, x12, x8
	adcs x13, x13, x9
	sbc x24, x7, x7
	lsr x14, x24, #32
	sub x15, x7, x14
	lsr x21, x24, #63
	subs x17, x17, x15
	sbcs x22, x22, x14
	sbcs x23, x23, x21
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	umov x26, v22.d[0]
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ret
	.p2align 6

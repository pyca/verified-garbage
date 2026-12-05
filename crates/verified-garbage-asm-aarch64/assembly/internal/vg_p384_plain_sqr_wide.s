// The functions of `src/internal/vg_p384_plain_sqr_wide.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_plain_sqr_wide:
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
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	adc x6, x7, x7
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
	stp x17, x22, [x0, #384]
	stp x23, x11, [x0, #400]
	stp x12, x13, [x0, #416]
	stp x14, x15, [x0, #432]
	stp x21, x4, [x0, #448]
	stp x5, x6, [x0, #464]
	ret
	.p2align 6

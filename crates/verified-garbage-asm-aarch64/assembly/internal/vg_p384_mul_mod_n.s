// The functions of `src/internal/vg_p384_mul_mod_n.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_mod_n:
	add w1, w1, #0
	add w2, w2, #0
	add w3, w3, #0
	mov v16.d[0], x21
	mov v16.d[1], x22
	mov v17.d[0], x23
	mov v17.d[1], x24
	mov v18.d[0], x25
	mov v18.d[1], x26
	mov v19.d[0], x27
	mov v19.d[1], x19
	add x19, x0, x1
	add x27, x0, x2
	add x3, x0, x3
	ldr x4, [x3, #0]
	ldr x5, [x3, #8]
	ldr x16, [x3, #16]
	ldr x17, [x3, #24]
	ldr x21, [x3, #32]
	ldr x22, [x3, #40]
	movz x23, #54925, lsl #0
	movk x23, #13114, lsl #16
	movk x23, #59029, lsl #32
	movk x23, #4883, lsl #48
	movz x24, #22661, lsl #0
	movk x24, #46927, lsl #16
	movk x24, #62029, lsl #32
	movk x24, #42981, lsl #48
	movz x25, #53792, lsl #0
	movk x25, #3016, lsl #16
	movk x25, #45694, lsl #32
	movk x25, #14492, lsl #48
	movz x6, #56389, lsl #0
	movk x6, #59535, lsl #16
	movk x6, #24713, lsl #32
	movk x6, #28372, lsl #48
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x3, #6, lsl #0
20:
	ldr x1, [x27, #0]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	mul x2, x1, x21
	adcs x12, x12, x2
	mul x2, x1, x22
	adcs x13, x13, x2
	adc x14, x14, x7
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x21
	adcs x13, x13, x2
	umulh x2, x1, x22
	adcs x14, x14, x2
	adc x15, x7, x7
	mul x1, x8, x6
	umulh x8, x1, x23
	mul x2, x1, x24
	adds x8, x8, x2
	umulh x26, x1, x24
	mul x2, x1, x25
	adcs x26, x26, x2
	umulh x2, x1, x25
	adc x2, x2, x7
	adds x14, x14, x1
	adcs x15, x15, x7
	subs x8, x9, x8
	sbcs x9, x10, x26
	sbcs x10, x11, x2
	sbcs x11, x12, x7
	sbcs x12, x13, x7
	sbcs x13, x14, x7
	sbcs x14, x15, x7
	add x27, x27, #8
	sub x3, x3, #1
	cbnz x3, 20b
	movn x3, #0, lsl #0
	adds x4, x8, x23
	adcs x5, x9, x24
	adcs x6, x10, x25
	adcs x16, x11, x7
	adcs x17, x12, x7
	adcs x1, x13, x7
	adcs x14, x14, x3
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	csel x11, x16, x11, hs
	csel x12, x17, x12, hs
	csel x13, x1, x13, hs
	str x8, [x19, #0]
	str x9, [x19, #8]
	str x10, [x19, #16]
	str x11, [x19, #24]
	str x12, [x19, #32]
	str x13, [x19, #40]
	sub x27, x27, #48
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x19, v19.d[1]
	ret
	.p2align 6

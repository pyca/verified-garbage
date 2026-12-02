// The functions of `src/internal/vg_gf448_r56_sqr.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf448_r56_sqr:
	mov v21.d[0], x30
	mov v21.d[1], x21
	mov v22.d[0], x22
	mov v22.d[1], x23
	mov v23.d[0], x24
	mov v23.d[1], x25
	mov v24.d[0], x26
	mov v24.d[1], x27
	mov v25.d[0], x28
	add x10, x0, x2
	add x30, x3, #0
	add x1, x0, x1
	add x3, x0, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
20:
	ldr x0, [x10, #0]
	ldr x2, [x10, #8]
	ldr x4, [x10, #16]
	ldr x5, [x10, #24]
	ldr x6, [x10, #32]
	ldr x7, [x10, #40]
	ldr x8, [x10, #48]
	ldr x9, [x10, #56]
	movz x25, #65535, lsl #0
	movk x25, #65535, lsl #16
	movk x25, #65535, lsl #32
	movk x25, #255, lsl #48
	movz x26, #0, lsl #0
	add x10, x0, x6
	add x11, x2, x7
	add x13, x4, x8
	add x14, x5, x9
	add x15, x0, x0
	str x15, [x3, #3648]
	add x15, x6, x6
	str x15, [x3, #3672]
	add x15, x10, x10
	str x15, [x3, #3696]
	add x15, x2, x2
	str x15, [x3, #3656]
	add x15, x7, x7
	str x15, [x3, #3680]
	add x15, x11, x11
	str x15, [x3, #3704]
	add x15, x4, x4
	str x15, [x3, #3664]
	add x15, x8, x8
	str x15, [x3, #3688]
	add x15, x13, x13
	str x15, [x3, #3712]
	mul x21, x6, x6
	umulh x22, x6, x6
	ldr x17, [x3, #3680]
	mul x27, x17, x9
	umulh x28, x17, x9
	mul x15, x8, x8
	umulh x16, x8, x8
	adds x27, x27, x15
	adc x28, x28, x16
	mul x15, x10, x10
	umulh x16, x10, x10
	adds x27, x27, x15
	adc x28, x28, x16
	ldr x17, [x3, #3704]
	mul x15, x17, x14
	umulh x16, x17, x14
	adds x21, x21, x15
	adc x22, x22, x16
	adds x27, x27, x15
	adc x28, x28, x16
	mul x15, x13, x13
	umulh x16, x13, x13
	adds x21, x21, x15
	adc x22, x22, x16
	adds x27, x27, x15
	adc x28, x28, x16
	mul x15, x0, x0
	umulh x16, x0, x0
	adds x21, x21, x15
	adc x22, x22, x16
	subs x27, x27, x15
	sbc x28, x28, x16
	ldr x17, [x3, #3656]
	mul x15, x17, x5
	umulh x16, x17, x5
	subs x21, x21, x15
	sbc x22, x22, x16
	mul x15, x4, x4
	umulh x16, x4, x4
	subs x21, x21, x15
	sbc x22, x22, x16
	and x15, x21, x25
	str x15, [x1, #0]
	extr x23, x22, x21, #56
	and x15, x27, x25
	str x15, [x1, #32]
	extr x24, x28, x27, #56
	ldr x17, [x3, #3672]
	mul x21, x17, x7
	umulh x22, x17, x7
	ldr x17, [x3, #3688]
	mul x27, x17, x9
	umulh x28, x17, x9
	ldr x17, [x3, #3696]
	mul x15, x17, x11
	umulh x16, x17, x11
	adds x27, x27, x15
	adc x28, x28, x16
	ldr x17, [x3, #3712]
	mul x15, x17, x14
	umulh x16, x17, x14
	adds x21, x21, x15
	adc x22, x22, x16
	adds x27, x27, x15
	adc x28, x28, x16
	ldr x17, [x3, #3648]
	mul x15, x17, x2
	umulh x16, x17, x2
	adds x21, x21, x15
	adc x22, x22, x16
	subs x27, x27, x15
	sbc x28, x28, x16
	ldr x17, [x3, #3664]
	mul x15, x17, x5
	umulh x16, x17, x5
	subs x21, x21, x15
	sbc x22, x22, x16
	adds x21, x21, x23
	adc x22, x22, x26
	and x15, x21, x25
	str x15, [x1, #8]
	extr x23, x22, x21, #56
	adds x27, x27, x24
	adc x28, x28, x26
	and x15, x27, x25
	str x15, [x1, #40]
	extr x24, x28, x27, #56
	ldr x17, [x3, #3672]
	mul x21, x17, x8
	umulh x22, x17, x8
	mul x15, x7, x7
	umulh x16, x7, x7
	adds x21, x21, x15
	adc x22, x22, x16
	mul x27, x9, x9
	umulh x28, x9, x9
	ldr x17, [x3, #3696]
	mul x15, x17, x13
	umulh x16, x17, x13
	adds x27, x27, x15
	adc x28, x28, x16
	mul x15, x11, x11
	umulh x16, x11, x11
	adds x27, x27, x15
	adc x28, x28, x16
	mul x15, x14, x14
	umulh x16, x14, x14
	adds x21, x21, x15
	adc x22, x22, x16
	adds x27, x27, x15
	adc x28, x28, x16
	ldr x17, [x3, #3648]
	mul x15, x17, x4
	umulh x16, x17, x4
	adds x21, x21, x15
	adc x22, x22, x16
	subs x27, x27, x15
	sbc x28, x28, x16
	mul x15, x2, x2
	umulh x16, x2, x2
	adds x21, x21, x15
	adc x22, x22, x16
	subs x27, x27, x15
	sbc x28, x28, x16
	mul x15, x5, x5
	umulh x16, x5, x5
	subs x21, x21, x15
	sbc x22, x22, x16
	adds x21, x21, x23
	adc x22, x22, x26
	and x15, x21, x25
	str x15, [x1, #16]
	extr x23, x22, x21, #56
	adds x27, x27, x24
	adc x28, x28, x26
	and x15, x27, x25
	str x15, [x1, #48]
	extr x24, x28, x27, #56
	ldr x17, [x3, #3672]
	mul x21, x17, x9
	umulh x22, x17, x9
	ldr x17, [x3, #3680]
	mul x15, x17, x8
	umulh x16, x17, x8
	adds x21, x21, x15
	adc x22, x22, x16
	ldr x17, [x3, #3696]
	mul x27, x17, x14
	umulh x28, x17, x14
	ldr x17, [x3, #3704]
	mul x15, x17, x13
	umulh x16, x17, x13
	adds x27, x27, x15
	adc x28, x28, x16
	ldr x17, [x3, #3648]
	mul x15, x17, x5
	umulh x16, x17, x5
	adds x21, x21, x15
	adc x22, x22, x16
	subs x27, x27, x15
	sbc x28, x28, x16
	ldr x17, [x3, #3656]
	mul x15, x17, x4
	umulh x16, x17, x4
	adds x21, x21, x15
	adc x22, x22, x16
	subs x27, x27, x15
	sbc x28, x28, x16
	adds x21, x21, x23
	adc x22, x22, x26
	and x15, x21, x25
	str x15, [x1, #24]
	extr x23, x22, x21, #56
	adds x27, x27, x24
	adc x28, x28, x26
	and x15, x27, x25
	str x15, [x1, #56]
	extr x24, x28, x27, #56
	ldr x4, [x1, #0]
	ldr x5, [x1, #8]
	ldr x6, [x1, #32]
	ldr x7, [x1, #40]
	add x4, x4, x24
	add x6, x6, x24
	add x6, x6, x23
	lsr x8, x4, #56
	and x4, x4, x25
	add x5, x5, x8
	lsr x8, x6, #56
	and x6, x6, x25
	add x7, x7, x8
	str x4, [x1, #0]
	str x5, [x1, #8]
	str x6, [x1, #32]
	str x7, [x1, #40]
	add x10, x1, #0
	sub x30, x30, #1
	cbnz x30, 20b
	umov x30, v21.d[0]
	umov x21, v21.d[1]
	umov x22, v22.d[0]
	umov x23, v22.d[1]
	umov x24, v23.d[0]
	umov x25, v23.d[1]
	umov x26, v24.d[0]
	umov x27, v24.d[1]
	umov x28, v25.d[0]
	ret
	.p2align 6

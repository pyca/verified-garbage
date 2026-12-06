	.text
	.p2align 6
pp_vg_p384_plain_add:
	movz x7, #0, lsl #0
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x1, x2, [x27, #0]
	ldp x8, x9, [x27, #16]
	ldp x10, x16, [x27, #32]
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_sub:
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
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_mul:
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x26, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x26, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x26, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x26, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x26, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_mul_3_2:
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x26, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x26, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x26, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x26, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x26, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movz x5, #1, lsl #0
	and x24, x17, x5
	sub x24, x7, x24
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x1, x17, x14
	adcs x2, x22, x15
	adcs x8, x23, x21
	adcs x9, x11, x24
	adcs x10, x12, x24
	adcs x16, x13, x24
	adc x3, x6, x7
	extr x1, x2, x1, #1
	extr x2, x8, x2, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x16, x10, #1
	extr x16, x3, x16, #1
	lsr x3, x3, #1
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	adc x6, x6, x3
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
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_mul_add:
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x26, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x26, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x26, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x26, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x26, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	ldp x1, x2, [x0, #384]
	ldp x8, x9, [x0, #400]
	ldp x10, x16, [x0, #416]
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	ldp x1, x2, [x0, #432]
	ldp x8, x9, [x0, #448]
	ldp x10, x16, [x0, #464]
	adcs x14, x14, x1
	adcs x15, x15, x2
	adcs x21, x21, x8
	adcs x4, x4, x9
	adcs x5, x5, x10
	adcs x6, x6, x16
	adc x20, x7, x7
	extr x24, x20, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x20, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x20, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_mul_neg:
	movz x7, #0, lsl #0
	ldp x8, x9, [x27, #0]
	ldp x10, x16, [x27, #16]
	ldp x24, x25, [x27, #32]
	ldr x1, [x26, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x26, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x26, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x26, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x26, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x26, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x17, x14, x17
	sbcs x22, x15, x22
	sbcs x23, x21, x23
	sbcs x11, x24, x11
	sbcs x12, x24, x12
	sbcs x13, x24, x13
	sbc x24, x7, x6
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x24
	adcs x12, x12, x24
	adcs x13, x13, x24
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_sqr:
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
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_sqr_add:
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
	extr x24, x7, x6, #32
	extr x16, x6, x5, #32
	extr x10, x5, x4, #32
	extr x9, x4, x21, #32
	extr x8, x21, x15, #32
	extr x2, x15, x14, #32
	lsl x1, x14, #32
	adds x17, x17, x14
	adcs x22, x22, x15
	adcs x23, x23, x21
	adcs x11, x11, x4
	adcs x12, x12, x5
	adcs x13, x13, x6
	adc x25, x7, x7
	adds x14, x2, x14
	adcs x15, x8, x15
	adcs x21, x9, x21
	adcs x4, x10, x4
	adcs x5, x16, x5
	adcs x6, x24, x6
	adc x3, x7, x7
	adds x22, x22, x1
	adcs x23, x23, x14
	adcs x11, x11, x15
	adcs x12, x12, x21
	adcs x13, x13, x4
	adcs x25, x25, x5
	adcs x6, x6, x7
	adcs x3, x3, x7
	subs x17, x17, x1
	sbcs x22, x22, x2
	sbcs x23, x23, x8
	sbcs x11, x11, x9
	sbcs x12, x12, x10
	sbcs x13, x13, x16
	sbcs x25, x25, x24
	sbcs x6, x6, x7
	sbcs x3, x3, x7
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
	adcs x25, x25, x24
	adcs x6, x6, x7
	adcs x3, x3, x7
	extr x8, x3, x6, #32
	extr x2, x6, x25, #32
	lsl x1, x25, #32
	adds x9, x6, x1
	adcs x10, x25, x2
	adcs x16, x6, x8
	adcs x24, x3, x7
	sub x8, x8, x3
	subs x25, x25, x1
	sbcs x9, x9, x2
	sbcs x10, x10, x8
	sbcs x16, x16, x7
	sbcs x24, x24, x7
	adds x17, x17, x25
	adcs x22, x22, x9
	adcs x23, x23, x10
	adcs x11, x11, x16
	adcs x12, x12, x24
	adcs x13, x13, x7
	adc x6, x7, x7
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x17, x14
	sbcs x2, x22, x15
	sbcs x8, x23, x21
	sbcs x9, x11, x24
	sbcs x10, x12, x24
	sbcs x16, x13, x24
	sbcs x6, x6, x7
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.p2align 6
pp_vg_p384_plain_sqr_wide:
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
	.p2align 6
pp_vg_p384_plain_double:
	mov v31.d[0], x30
	add x28, x0, #144
	add x26, x0, #96
	add x27, x0, #0
	bl pp_vg_p384_plain_sqr
	add x28, x0, #192
	add x26, x0, #48
	add x27, x0, #0
	bl pp_vg_p384_plain_sqr
	add x28, x0, #240
	add x26, x0, #0
	add x27, x0, #192
	bl pp_vg_p384_plain_mul_neg
	add x28, x0, #288
	add x26, x0, #0
	add x27, x0, #144
	bl pp_vg_p384_plain_sub
	add x28, x0, #336
	add x26, x0, #0
	add x27, x0, #144
	bl pp_vg_p384_plain_add
	add x28, x0, #288
	add x26, x0, #288
	add x27, x0, #336
	bl pp_vg_p384_plain_mul_3_2
	add x28, x0, #96
	add x26, x0, #48
	add x27, x0, #96
	bl pp_vg_p384_plain_mul_neg
	add x28, x0, #0
	add x26, x0, #288
	add x27, x0, #240
	bl pp_vg_p384_plain_sqr_add
	add x28, x0, #336
	add x26, x0, #0
	add x27, x0, #240
	bl pp_vg_p384_plain_add
	add x28, x0, #384
	add x26, x0, #192
	add x27, x0, #0
	bl pp_vg_p384_plain_sqr_wide
	add x28, x0, #48
	add x26, x0, #288
	add x27, x0, #336
	bl pp_vg_p384_plain_mul_add
	umov x30, v31.d[0]
	ret
	.p2align 6
	.p2align 6
	.globl pp_mul_lat
pp_mul_lat:
	stp x29, x30, [sp, #-128]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	add x26, x0, #0
	add x27, x0, #0
	add x28, x0, #0
	bl pp_vg_p384_plain_mul
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #128
	ret
	.p2align 6
	.globl pp_mul_tp
pp_mul_tp:
	stp x29, x30, [sp, #-128]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	add x26, x0, #0
	add x27, x0, #48
	add x28, x0, #96
	bl pp_vg_p384_plain_mul
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #128
	ret
	.p2align 6
	.globl pp_sqr_lat
pp_sqr_lat:
	stp x29, x30, [sp, #-128]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	add x26, x0, #0
	add x27, x0, #0
	add x28, x0, #0
	bl pp_vg_p384_plain_sqr
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #128
	ret
	.p2align 6
	.globl pp_sqr_tp
pp_sqr_tp:
	stp x29, x30, [sp, #-128]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	add x26, x0, #0
	add x27, x0, #48
	add x28, x0, #96
	bl pp_vg_p384_plain_sqr
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #128
	ret
	.p2align 6
	.globl pp_dbl
pp_dbl:
	stp x29, x30, [sp, #-128]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pp_vg_p384_plain_double
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #128
	ret
	.p2align 6
	.globl pp_clk
pp_clk:
	mov x2, #0
	mov x3, #1
1:
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	add x2, x2, x3
	subs x1, x1, #1
	b.ne 1b
	ret

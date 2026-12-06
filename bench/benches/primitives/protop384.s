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
	.globl _pp_mul_lat
pp_mul_lat:
_pp_mul_lat:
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
	.globl _pp_mul_tp
pp_mul_tp:
_pp_mul_tp:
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
	.globl _pp_sqr_lat
pp_sqr_lat:
_pp_sqr_lat:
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
	.globl _pp_sqr_tp
pp_sqr_tp:
_pp_sqr_tp:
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
	.globl _pp_dbl
pp_dbl:
_pp_dbl:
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
	.globl _pp_clk
pp_clk:
_pp_clk:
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
	.p2align 6
pp_kmul:
	ldp x1, x2, [x26, #0]
	ldr x3, [x26, #16]
	ldr x4, [x26, #24]
	ldp x5, x6, [x26, #32]
	subs x1, x1, x4
	sbcs x2, x2, x5
	sbcs x3, x3, x6
	csetm x7, lo
	eor x1, x1, x7
	eor x2, x2, x7
	eor x3, x3, x7
	subs x1, x1, x7
	sbcs x2, x2, x7
	sbc x3, x3, x7
	ldp x4, x5, [x27, #0]
	ldr x6, [x27, #16]
	ldr x8, [x27, #24]
	ldp x9, x10, [x27, #32]
	subs x4, x8, x4
	sbcs x5, x9, x5
	sbcs x6, x10, x6
	csetm x8, lo
	eor x4, x4, x8
	eor x5, x5, x8
	eor x6, x6, x8
	subs x4, x4, x8
	sbcs x5, x5, x8
	sbc x6, x6, x8
	eor x7, x7, x8
	mul x9, x1, x4
	mul x10, x1, x5
	mul x11, x1, x6
	umulh x15, x1, x4
	adds x10, x10, x15
	umulh x15, x1, x5
	adcs x11, x11, x15
	umulh x15, x1, x6
	adc x12, x15, xzr
	mul x15, x2, x4
	adds x10, x10, x15
	mul x15, x2, x5
	adcs x11, x11, x15
	mul x15, x2, x6
	adcs x12, x12, x15
	adc x13, xzr, xzr
	umulh x15, x2, x4
	adds x11, x11, x15
	umulh x15, x2, x5
	adcs x12, x12, x15
	umulh x15, x2, x6
	adc x13, x13, x15
	mul x15, x3, x4
	adds x11, x11, x15
	mul x15, x3, x5
	adcs x12, x12, x15
	mul x15, x3, x6
	adcs x13, x13, x15
	adc x14, xzr, xzr
	umulh x15, x3, x4
	adds x12, x12, x15
	umulh x15, x3, x5
	adcs x13, x13, x15
	umulh x15, x3, x6
	adc x14, x14, x15
	ldp x1, x2, [x26, #0]
	ldr x3, [x26, #16]
	ldp x4, x5, [x27, #0]
	ldr x6, [x27, #16]
	mul x16, x1, x4
	mul x17, x1, x5
	mul x19, x1, x6
	umulh x15, x1, x4
	adds x17, x17, x15
	umulh x15, x1, x5
	adcs x19, x19, x15
	umulh x15, x1, x6
	adc x20, x15, xzr
	mul x15, x2, x4
	adds x17, x17, x15
	mul x15, x2, x5
	adcs x19, x19, x15
	mul x15, x2, x6
	adcs x20, x20, x15
	adc x21, xzr, xzr
	umulh x15, x2, x4
	adds x19, x19, x15
	umulh x15, x2, x5
	adcs x20, x20, x15
	umulh x15, x2, x6
	adc x21, x21, x15
	mul x15, x3, x4
	adds x19, x19, x15
	mul x15, x3, x5
	adcs x20, x20, x15
	mul x15, x3, x6
	adcs x21, x21, x15
	adc x22, xzr, xzr
	umulh x15, x3, x4
	adds x20, x20, x15
	umulh x15, x3, x5
	adcs x21, x21, x15
	umulh x15, x3, x6
	adc x22, x22, x15
	eor x9, x9, x7
	eor x10, x10, x7
	eor x11, x11, x7
	eor x12, x12, x7
	eor x13, x13, x7
	eor x14, x14, x7
	cmn x7, #1
	adcs x9, x16, x9
	adcs x10, x17, x10
	adcs x11, x19, x11
	adcs x12, x20, x12
	adcs x13, x21, x13
	adcs x14, x22, x14
	adc x8, x7, xzr
	ldr x4, [x27, #24]
	ldp x5, x6, [x27, #32]
	ldr x1, [x26, #24]
	mul x23, x1, x4
	mul x24, x1, x5
	mul x25, x1, x6
	umulh x15, x1, x4
	adds x24, x24, x15
	umulh x15, x1, x5
	adcs x25, x25, x15
	umulh x15, x1, x6
	adc x7, x15, xzr
	ldr x1, [x26, #32]
	mul x15, x1, x4
	adds x24, x24, x15
	mul x15, x1, x5
	adcs x25, x25, x15
	mul x15, x1, x6
	adcs x7, x7, x15
	adc x2, xzr, xzr
	umulh x15, x1, x4
	adds x25, x25, x15
	umulh x15, x1, x5
	adcs x7, x7, x15
	umulh x15, x1, x6
	adc x2, x2, x15
	ldr x1, [x26, #40]
	mul x15, x1, x4
	adds x25, x25, x15
	mul x15, x1, x5
	adcs x7, x7, x15
	mul x15, x1, x6
	adcs x2, x2, x15
	adc x3, xzr, xzr
	umulh x15, x1, x4
	adds x7, x7, x15
	umulh x15, x1, x5
	adcs x2, x2, x15
	umulh x15, x1, x6
	adc x3, x3, x15
	adds x9, x9, x23
	adcs x10, x10, x24
	adcs x11, x11, x25
	adcs x12, x12, x7
	adcs x13, x13, x2
	adcs x14, x14, x3
	adc x8, x8, xzr
	adds x20, x20, x9
	adcs x21, x21, x10
	adcs x22, x22, x11
	adcs x23, x23, x12
	adcs x24, x24, x13
	adcs x25, x25, x14
	adcs x7, x7, x8
	adcs x2, x2, xzr
	adc x3, x3, xzr
	mov x1, #0
	extr x12, x1, x3, #32
	extr x11, x3, x2, #32
	extr x10, x2, x7, #32
	extr x9, x7, x25, #32
	extr x8, x25, x24, #32
	extr x5, x24, x23, #32
	lsl x4, x23, #32
	adds x16, x16, x23
	adcs x17, x17, x24
	adcs x19, x19, x25
	adcs x20, x20, x7
	adcs x21, x21, x2
	adcs x22, x22, x3
	adc x13, x1, x1
	adds x23, x5, x23
	adcs x24, x8, x24
	adcs x25, x9, x25
	adcs x7, x10, x7
	adcs x2, x11, x2
	adcs x3, x12, x3
	adc x6, x1, x1
	adds x17, x17, x4
	adcs x19, x19, x23
	adcs x20, x20, x24
	adcs x21, x21, x25
	adcs x22, x22, x7
	adcs x13, x13, x2
	adcs x3, x3, x1
	adcs x6, x6, x1
	subs x16, x16, x4
	sbcs x17, x17, x5
	sbcs x19, x19, x8
	sbcs x20, x20, x9
	sbcs x21, x21, x10
	sbcs x22, x22, x11
	sbcs x13, x13, x12
	sbcs x3, x3, x1
	sbcs x6, x6, x1
	extr x8, x6, x3, #32
	extr x5, x3, x13, #32
	lsl x4, x13, #32
	adds x9, x3, x4
	adcs x10, x13, x5
	adcs x11, x3, x8
	adcs x12, x6, x1
	sub x8, x8, x6
	subs x13, x13, x4
	sbcs x9, x9, x5
	sbcs x10, x10, x8
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	adds x16, x16, x13
	adcs x17, x17, x9
	adcs x19, x19, x10
	adcs x20, x20, x11
	adcs x21, x21, x12
	adcs x22, x22, x1
	adc x3, x1, x1
	movn x12, #0, lsl #0
	lsr x23, x12, #32
	lsl x24, x12, #32
	add x25, x12, x12
	subs x4, x16, x23
	sbcs x5, x17, x24
	sbcs x8, x19, x25
	sbcs x9, x20, x12
	sbcs x10, x21, x12
	sbcs x11, x22, x12
	sbcs x3, x3, x1
	csel x16, x4, x16, hs
	csel x17, x5, x17, hs
	csel x19, x8, x19, hs
	csel x20, x9, x20, hs
	csel x21, x10, x21, hs
	csel x22, x11, x22, hs
	stp x16, x17, [x28, #0]
	stp x19, x20, [x28, #16]
	stp x21, x22, [x28, #32]
	ret

	.p2align 6
	.globl pp_kmul_lat
	.globl _pp_kmul_lat
pp_kmul_lat:
_pp_kmul_lat:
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
	bl pp_kmul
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
	.globl pp_kmul_tp
	.globl _pp_kmul_tp
pp_kmul_tp:
_pp_kmul_tp:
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
	bl pp_kmul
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
pp_nfmul:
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
	stp x17, x22, [x28, #0]
	stp x23, x11, [x28, #16]
	stp x12, x13, [x28, #32]
	ret
	.p2align 6
	.globl pp_nfmul_lat
	.globl _pp_nfmul_lat
pp_nfmul_lat:
_pp_nfmul_lat:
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
	bl pp_nfmul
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
	.globl pp_nfmul_tp
	.globl _pp_nfmul_tp
pp_nfmul_tp:
_pp_nfmul_tp:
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
	bl pp_nfmul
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
	.globl pp_u_add
	.globl _pp_u_add
pp_u_add:
_pp_u_add:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	add x2, x2, x10
	add x3, x3, x10
	add x4, x4, x10
	add x5, x5, x10
	add x6, x6, x10
	add x7, x7, x10
	add x8, x8, x10
	add x9, x9, x10
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_adds
	.globl _pp_u_adds
pp_u_adds:
_pp_u_adds:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	adds x2, x2, x10
	adds x3, x3, x10
	adds x4, x4, x10
	adds x5, x5, x10
	adds x6, x6, x10
	adds x7, x7, x10
	adds x8, x8, x10
	adds x9, x9, x10
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_adcs4
	.globl _pp_u_adcs4
pp_u_adcs4:
_pp_u_adcs4:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adds x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_adcs8
	.globl _pp_u_adcs8
pp_u_adcs8:
_pp_u_adcs8:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	adds x2, x2, x10
	adcs x3, x3, x10
	adcs x4, x4, x10
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	adcs x8, x8, x10
	adcs x9, x9, x10
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_mul
	.globl _pp_u_mul
pp_u_mul:
_pp_u_mul:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	mul x2, x10, x11
	mul x3, x10, x11
	mul x4, x10, x11
	mul x5, x10, x11
	mul x6, x10, x11
	mul x7, x10, x11
	mul x8, x10, x11
	mul x9, x10, x11
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_umulh
	.globl _pp_u_umulh
pp_u_umulh:
_pp_u_umulh:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	umulh x2, x10, x11
	umulh x3, x10, x11
	umulh x4, x10, x11
	umulh x5, x10, x11
	umulh x6, x10, x11
	umulh x7, x10, x11
	umulh x8, x10, x11
	umulh x9, x10, x11
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_muladcs
	.globl _pp_u_muladcs
pp_u_muladcs:
_pp_u_muladcs:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	mul x12, x10, x2
	adds x2, x2, x12
	mul x12, x10, x3
	adcs x3, x3, x12
	mul x12, x10, x4
	adcs x4, x4, x12
	mul x12, x10, x5
	adcs x5, x5, x12
	mul x12, x10, x6
	adcs x6, x6, x12
	mul x12, x10, x7
	adcs x7, x7, x12
	sub x1, x1, #1
	cbnz x1, 1b
	ret
	.p2align 6
	.globl pp_u_csel
	.globl _pp_u_csel
pp_u_csel:
_pp_u_csel:
	mov x2, #1
	mov x3, #2
	mov x4, #3
	mov x5, #4
	mov x6, #5
	mov x7, #6
	mov x8, #7
	mov x9, #8
	mov x10, #9
	mov x11, #10
	mov x12, #11
	mov x13, #12
1:
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	csel x2, x10, x11, hs
	csel x3, x10, x11, hs
	csel x4, x10, x11, hs
	csel x5, x10, x11, hs
	csel x6, x10, x11, hs
	csel x7, x10, x11, hs
	csel x8, x10, x11, hs
	csel x9, x10, x11, hs
	sub x1, x1, #1
	cbnz x1, 1b
	ret

.text
.globl vg_p384_mul_mod_p
.p2align 6
vg_p384_mul_mod_p:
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
	movz x7, #0, lsl #0
	ldr x8, [x3, #0]
	ldr x9, [x3, #8]
	ldr x10, [x3, #16]
	ldr x16, [x3, #24]
	ldr x24, [x3, #32]
	ldr x25, [x3, #40]
	ldr x1, [x27, #0]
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
	ldr x1, [x27, #8]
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
	ldr x1, [x27, #16]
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
	ldr x1, [x27, #24]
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
	ldr x1, [x27, #32]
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
	ldr x1, [x27, #40]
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
	lsl x8, x17, #32
	extr x1, x22, x17, #32
	adds x8, x17, x8
	adc x1, x22, x1
	add x9, x1, x17
	lsl x17, x8, #32
	extr x1, x9, x8, #32
	lsr x2, x9, #32
	adds x3, x9, x17
	adcs x16, x8, x1
	adcs x24, x9, x2
	adc x25, x7, x7
	subs x17, x8, x17
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x23, x23, x16
	sbcs x11, x11, x24
	sbcs x12, x12, x25
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	sbc x9, x9, x7
	lsl x10, x23, #32
	extr x1, x11, x23, #32
	adds x10, x23, x10
	adc x1, x11, x1
	add x22, x1, x23
	lsl x23, x10, #32
	extr x1, x22, x10, #32
	lsr x2, x22, #32
	adds x3, x22, x23
	adcs x16, x10, x1
	adcs x24, x22, x2
	adc x25, x7, x7
	subs x23, x10, x23
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x12, x12, x16
	sbcs x13, x13, x24
	sbcs x8, x8, x25
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbc x22, x22, x7
	lsl x11, x12, #32
	extr x1, x13, x12, #32
	adds x11, x12, x11
	adc x1, x13, x1
	add x12, x1, x12
	lsl x13, x11, #32
	extr x1, x12, x11, #32
	lsr x2, x12, #32
	adds x3, x12, x13
	adcs x16, x11, x1
	adcs x24, x12, x2
	adc x25, x7, x7
	subs x13, x11, x13
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x8, x8, x16
	sbcs x9, x9, x24
	sbcs x10, x10, x25
	sbcs x22, x22, x7
	sbcs x11, x11, x7
	sbc x12, x12, x7
	adds x8, x8, x14
	adcs x9, x9, x15
	adcs x10, x10, x21
	adcs x22, x22, x4
	adcs x11, x11, x5
	adcs x12, x12, x6
	adc x13, x7, x7
	sub x26, x7, #1
	lsr x23, x26, #32
	lsl x24, x26, #32
	sub x25, x26, #1
	subs x1, x8, x23
	sbcs x3, x9, x24
	sbcs x4, x10, x25
	sbcs x5, x22, x26
	sbcs x6, x11, x26
	sbcs x16, x12, x26
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x22, x5, x22, hs
	csel x11, x6, x11, hs
	csel x12, x16, x12, hs
	str x8, [x19, #0]
	str x9, [x19, #8]
	str x10, [x19, #16]
	str x22, [x19, #24]
	str x11, [x19, #32]
	str x12, [x19, #40]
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
.globl vg_p384_sqr_mod_p
.p2align 6
vg_p384_sqr_mod_p:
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
	movz x7, #0, lsl #0
	ldr x8, [x27, #0]
	ldr x9, [x27, #8]
	ldr x10, [x27, #16]
	ldr x16, [x27, #24]
	ldr x24, [x27, #32]
	ldr x25, [x27, #40]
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
	lsl x8, x17, #32
	extr x1, x22, x17, #32
	adds x8, x17, x8
	adc x1, x22, x1
	add x9, x1, x17
	lsl x17, x8, #32
	extr x1, x9, x8, #32
	lsr x2, x9, #32
	adds x3, x9, x17
	adcs x16, x8, x1
	adcs x24, x9, x2
	adc x25, x7, x7
	subs x17, x8, x17
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x23, x23, x16
	sbcs x11, x11, x24
	sbcs x12, x12, x25
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	sbc x9, x9, x7
	lsl x10, x23, #32
	extr x1, x11, x23, #32
	adds x10, x23, x10
	adc x1, x11, x1
	add x22, x1, x23
	lsl x23, x10, #32
	extr x1, x22, x10, #32
	lsr x2, x22, #32
	adds x3, x22, x23
	adcs x16, x10, x1
	adcs x24, x22, x2
	adc x25, x7, x7
	subs x23, x10, x23
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x12, x12, x16
	sbcs x13, x13, x24
	sbcs x8, x8, x25
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbc x22, x22, x7
	lsl x11, x12, #32
	extr x1, x13, x12, #32
	adds x11, x12, x11
	adc x1, x13, x1
	add x12, x1, x12
	lsl x13, x11, #32
	extr x1, x12, x11, #32
	lsr x2, x12, #32
	adds x3, x12, x13
	adcs x16, x11, x1
	adcs x24, x12, x2
	adc x25, x7, x7
	subs x13, x11, x13
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x8, x8, x16
	sbcs x9, x9, x24
	sbcs x10, x10, x25
	sbcs x22, x22, x7
	sbcs x11, x11, x7
	sbc x12, x12, x7
	adds x8, x8, x14
	adcs x9, x9, x15
	adcs x10, x10, x21
	adcs x22, x22, x4
	adcs x11, x11, x5
	adcs x12, x12, x6
	adc x13, x7, x7
	sub x26, x7, #1
	lsr x23, x26, #32
	lsl x24, x26, #32
	sub x25, x26, #1
	subs x1, x8, x23
	sbcs x3, x9, x24
	sbcs x4, x10, x25
	sbcs x5, x22, x26
	sbcs x6, x11, x26
	sbcs x16, x12, x26
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x22, x5, x22, hs
	csel x11, x6, x11, hs
	csel x12, x16, x12, hs
	str x8, [x19, #0]
	str x9, [x19, #8]
	str x10, [x19, #16]
	str x22, [x19, #24]
	str x11, [x19, #32]
	str x12, [x19, #40]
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
.globl vg_p384_plain_double
.p2align 6
vg_p384_plain_double:
	mov v22.d[1], x19
	ldr x1, [x0, #96]
	ldr x2, [x0, #104]
	ldr x3, [x0, #112]
	ldr x4, [x0, #120]
	ldr x5, [x0, #128]
	ldr x6, [x0, #136]
	movz x7, #0, lsl #0
	mul x8, x1, x3
	mul x9, x1, x4
	mul x10, x1, x5
	mul x11, x1, x6
	umulh x12, x1, x2
	adds x12, x8, x12
	umulh x8, x1, x3
	adcs x9, x9, x8
	umulh x8, x1, x4
	adcs x10, x10, x8
	umulh x8, x1, x5
	adcs x11, x11, x8
	umulh x8, x1, x6
	adc x8, x8, x7
	mul x13, x2, x3
	adds x9, x9, x13
	mul x13, x2, x4
	adcs x13, x10, x13
	mul x10, x2, x5
	adcs x11, x11, x10
	mul x10, x2, x6
	adcs x8, x8, x10
	adc x10, x7, x7
	umulh x14, x2, x3
	adds x14, x13, x14
	umulh x13, x2, x4
	adcs x11, x11, x13
	umulh x13, x2, x5
	adcs x8, x8, x13
	umulh x13, x2, x6
	adc x10, x10, x13
	mul x13, x3, x4
	adds x13, x11, x13
	mul x11, x3, x5
	adcs x11, x8, x11
	mul x8, x3, x6
	adcs x10, x10, x8
	adc x8, x7, x7
	umulh x15, x3, x4
	adds x15, x11, x15
	umulh x11, x3, x5
	adcs x11, x10, x11
	umulh x10, x3, x6
	adc x10, x8, x10
	mul x8, x4, x5
	adds x8, x11, x8
	mul x11, x4, x6
	adcs x10, x10, x11
	adc x11, x7, x7
	umulh x16, x4, x5
	adds x16, x10, x16
	umulh x10, x4, x6
	adc x10, x11, x10
	mul x11, x5, x6
	adds x10, x10, x11
	umulh x11, x5, x6
	adc x11, x11, x7
	mul x17, x1, x2
	adds x17, x17, x17
	adcs x12, x12, x12
	adcs x9, x9, x9
	adcs x14, x14, x14
	adcs x13, x13, x13
	adcs x15, x15, x15
	adcs x8, x8, x8
	adcs x16, x16, x16
	adcs x10, x10, x10
	adcs x11, x11, x11
	adc x20, x7, x7
	umulh x21, x1, x1
	adds x21, x17, x21
	mul x17, x2, x2
	adcs x17, x12, x17
	umulh x12, x2, x2
	adcs x12, x9, x12
	mul x9, x3, x3
	adcs x9, x14, x9
	umulh x14, x3, x3
	adcs x14, x13, x14
	mul x13, x4, x4
	adcs x15, x15, x13
	umulh x13, x4, x4
	adcs x8, x8, x13
	mul x13, x5, x5
	adcs x16, x16, x13
	umulh x13, x5, x5
	adcs x10, x10, x13
	mul x13, x6, x6
	adcs x13, x11, x13
	umulh x11, x6, x6
	adc x11, x20, x11
	mul x20, x1, x1
	extr x22, x7, x11, #32
	extr x23, x11, x13, #32
	extr x24, x13, x10, #32
	extr x25, x10, x16, #32
	extr x26, x16, x8, #32
	extr x27, x8, x15, #32
	adds x20, x20, x15
	adcs x21, x21, x8
	adcs x17, x17, x16
	adcs x12, x12, x10
	adcs x9, x9, x13
	adcs x14, x14, x11
	adc x19, x7, x7
	adds x1, x27, x15
	adcs x8, x26, x8
	adcs x16, x25, x16
	adcs x10, x24, x10
	adcs x13, x23, x13
	adcs x11, x22, x11
	adc x6, x7, x7
	lsl x15, x15, #32
	adds x21, x21, x15
	adcs x1, x17, x1
	adcs x8, x12, x8
	adcs x9, x9, x16
	adcs x10, x14, x10
	adcs x13, x19, x13
	adcs x11, x11, x7
	adcs x6, x6, x7
	subs x15, x20, x15
	sbcs x21, x21, x27
	sbcs x1, x1, x26
	sbcs x8, x8, x25
	sbcs x24, x9, x24
	sbcs x23, x10, x23
	sbcs x13, x13, x22
	sbcs x11, x11, x7
	sbcs x6, x6, x7
	extr x22, x6, x11, #32
	extr x10, x11, x13, #32
	lsl x9, x13, #32
	adds x25, x11, x9
	adcs x26, x13, x10
	adcs x11, x11, x22
	adcs x27, x6, x7
	sub x22, x22, x6
	subs x9, x13, x9
	sbcs x25, x25, x10
	sbcs x26, x26, x22
	sbcs x11, x11, x7
	sbcs x27, x27, x7
	adds x15, x15, x9
	adcs x25, x21, x25
	adcs x1, x1, x26
	adcs x11, x8, x11
	adcs x24, x24, x27
	adcs x23, x23, x7
	adc x27, x7, x7
	movn x8, #0, lsl #0
	lsr x26, x8, #32
	lsl x21, x8, #32
	add x9, x8, x8
	subs x26, x15, x26
	sbcs x21, x25, x21
	sbcs x9, x1, x9
	sbcs x22, x11, x8
	sbcs x10, x24, x8
	sbcs x8, x23, x8
	sbcs x7, x27, x7
	csel x15, x26, x15, hs
	csel x21, x21, x25, hs
	csel x1, x9, x1, hs
	csel x22, x22, x11, hs
	csel x10, x10, x24, hs
	csel x8, x8, x23, hs
	ldr x23, [x0, #0]
	ldr x24, [x0, #8]
	ldr x11, [x0, #16]
	ldr x9, [x0, #24]
	ldr x25, [x0, #32]
	ldr x26, [x0, #40]
	movz x7, #0, lsl #0
	adds x27, x23, x15
	adcs x13, x24, x21
	adcs x6, x11, x1
	adcs x20, x9, x22
	adcs x19, x25, x10
	adcs x14, x26, x8
	adc x16, x7, x7
	movn x12, #0, lsl #0
	lsr x17, x12, #32
	lsl x5, x12, #32
	add x4, x12, x12
	subs x17, x27, x17
	sbcs x5, x13, x5
	sbcs x4, x6, x4
	sbcs x3, x20, x12
	sbcs x2, x19, x12
	sbcs x12, x14, x12
	sbcs x16, x16, x7
	csel x17, x17, x27, hs
	csel x13, x5, x13, hs
	csel x4, x4, x6, hs
	csel x3, x3, x20, hs
	csel x19, x2, x19, hs
	csel x12, x12, x14, hs
	movz x14, #0, lsl #0
	subs x15, x23, x15
	sbcs x21, x24, x21
	sbcs x1, x11, x1
	sbcs x22, x9, x22
	sbcs x10, x25, x10
	sbcs x8, x26, x8
	sbc x14, x14, x14
	lsr x2, x14, #32
	lsl x20, x14, #32
	add x6, x14, x14
	adds x15, x15, x2
	adcs x20, x21, x20
	adcs x1, x1, x6
	adcs x22, x22, x14
	adcs x10, x10, x14
	adcs x14, x8, x14
	ldr x8, [x0, #48]
	ldr x6, [x0, #56]
	ldr x21, [x0, #64]
	ldr x2, [x0, #72]
	ldr x5, [x0, #80]
	ldr x27, [x0, #88]
	movz x16, #0, lsl #0
	mul x7, x8, x21
	mul x26, x8, x2
	mul x25, x8, x5
	mul x9, x8, x27
	umulh x11, x8, x6
	adds x11, x7, x11
	umulh x7, x8, x21
	adcs x7, x26, x7
	umulh x26, x8, x2
	adcs x25, x25, x26
	umulh x26, x8, x5
	adcs x26, x9, x26
	umulh x9, x8, x27
	adc x9, x9, x16
	mul x24, x6, x21
	adds x24, x7, x24
	mul x7, x6, x2
	adcs x7, x25, x7
	mul x25, x6, x5
	adcs x25, x26, x25
	mul x26, x6, x27
	adcs x26, x9, x26
	adc x9, x16, x16
	umulh x23, x6, x21
	adds x23, x7, x23
	umulh x7, x6, x2
	adcs x7, x25, x7
	umulh x25, x6, x5
	adcs x25, x26, x25
	umulh x26, x6, x27
	adc x9, x9, x26
	mul x26, x21, x2
	adds x26, x7, x26
	mul x7, x21, x5
	adcs x25, x25, x7
	mul x7, x21, x27
	adcs x7, x9, x7
	adc x9, x16, x16
	str x14, [x0, #144]
	umulh x14, x21, x2
	adds x14, x25, x14
	umulh x25, x21, x5
	adcs x7, x7, x25
	umulh x25, x21, x27
	adc x9, x9, x25
	mul x25, x2, x5
	adds x7, x7, x25
	mul x25, x2, x27
	adcs x25, x9, x25
	adc x9, x16, x16
	str x10, [x0, #152]
	umulh x10, x2, x5
	adds x25, x25, x10
	umulh x10, x2, x27
	adc x10, x9, x10
	mul x9, x5, x27
	adds x10, x10, x9
	umulh x9, x5, x27
	adc x9, x9, x16
	str x22, [x0, #160]
	mul x22, x8, x6
	adds x22, x22, x22
	adcs x11, x11, x11
	adcs x24, x24, x24
	adcs x23, x23, x23
	adcs x26, x26, x26
	adcs x14, x14, x14
	adcs x7, x7, x7
	adcs x25, x25, x25
	adcs x10, x10, x10
	adcs x9, x9, x9
	str x1, [x0, #168]
	adc x1, x16, x16
	str x20, [x0, #176]
	umulh x20, x8, x8
	adds x20, x22, x20
	mul x22, x6, x6
	adcs x11, x11, x22
	umulh x22, x6, x6
	adcs x22, x24, x22
	mul x24, x21, x21
	adcs x24, x23, x24
	umulh x23, x21, x21
	adcs x23, x26, x23
	mul x26, x2, x2
	adcs x26, x14, x26
	umulh x14, x2, x2
	adcs x7, x7, x14
	mul x14, x5, x5
	adcs x25, x25, x14
	umulh x14, x5, x5
	adcs x14, x10, x14
	mul x10, x27, x27
	adcs x9, x9, x10
	umulh x10, x27, x27
	adc x1, x1, x10
	mul x10, x8, x8
	extr x27, x16, x1, #32
	extr x5, x1, x9, #32
	extr x2, x9, x14, #32
	extr x21, x14, x25, #32
	extr x6, x25, x7, #32
	extr x8, x7, x26, #32
	adds x10, x10, x26
	adcs x20, x20, x7
	adcs x11, x11, x25
	adcs x22, x22, x14
	adcs x24, x24, x9
	adcs x23, x23, x1
	str x17, [x0, #184]
	adc x17, x16, x16
	str x12, [x0, #240]
	adds x12, x8, x26
	adcs x7, x6, x7
	adcs x25, x21, x25
	adcs x14, x2, x14
	adcs x9, x5, x9
	adcs x1, x27, x1
	str x19, [x0, #248]
	adc x19, x16, x16
	lsl x26, x26, #32
	adds x20, x20, x26
	adcs x11, x11, x12
	adcs x22, x22, x7
	adcs x24, x24, x25
	adcs x23, x23, x14
	adcs x9, x17, x9
	adcs x1, x1, x16
	adcs x19, x19, x16
	subs x10, x10, x26
	sbcs x8, x20, x8
	sbcs x11, x11, x6
	sbcs x22, x22, x21
	sbcs x24, x24, x2
	sbcs x23, x23, x5
	sbcs x9, x9, x27
	sbcs x1, x1, x16
	sbcs x19, x19, x16
	extr x27, x19, x1, #32
	extr x5, x1, x9, #32
	lsl x2, x9, #32
	adds x21, x1, x2
	adcs x6, x9, x5
	adcs x1, x1, x27
	adcs x20, x19, x16
	sub x27, x27, x19
	subs x2, x9, x2
	sbcs x5, x21, x5
	sbcs x6, x6, x27
	sbcs x1, x1, x16
	sbcs x20, x20, x16
	adds x10, x10, x2
	adcs x8, x8, x5
	adcs x6, x11, x6
	adcs x22, x22, x1
	adcs x24, x24, x20
	adcs x23, x23, x16
	adc x20, x16, x16
	movn x1, #0, lsl #0
	lsr x11, x1, #32
	lsl x5, x1, #32
	add x2, x1, x1
	subs x11, x10, x11
	sbcs x5, x8, x5
	sbcs x2, x6, x2
	sbcs x27, x22, x1
	sbcs x21, x24, x1
	sbcs x1, x23, x1
	sbcs x16, x20, x16
	csel x11, x11, x10, hs
	csel x8, x5, x8, hs
	csel x2, x2, x6, hs
	csel x27, x27, x22, hs
	csel x24, x21, x24, hs
	csel x23, x1, x23, hs
	str x11, [x0, #192]
	str x8, [x0, #200]
	str x2, [x0, #208]
	str x27, [x0, #216]
	str x24, [x0, #224]
	str x23, [x0, #232]
	movz x1, #0, lsl #0
	mul x21, x15, x13
	mul x22, x15, x4
	mul x6, x15, x3
	ldr x5, [x0, #248]
	mul x10, x15, x5
	ldr x16, [x0, #240]
	mul x20, x15, x16
	ldr x9, [x0, #184]
	umulh x19, x15, x9
	adds x21, x21, x19
	umulh x19, x15, x13
	adcs x22, x22, x19
	umulh x19, x15, x4
	adcs x6, x6, x19
	umulh x19, x15, x3
	adcs x10, x10, x19
	umulh x19, x15, x5
	adcs x20, x20, x19
	umulh x19, x15, x16
	adc x19, x19, x1
	ldr x26, [x0, #176]
	mul x17, x26, x9
	adds x21, x21, x17
	mul x17, x26, x13
	adcs x17, x22, x17
	mul x22, x26, x4
	adcs x6, x6, x22
	mul x22, x26, x3
	adcs x10, x10, x22
	mul x22, x26, x5
	adcs x22, x20, x22
	mul x20, x26, x16
	adcs x19, x19, x20
	adc x20, x1, x1
	umulh x14, x26, x9
	adds x14, x17, x14
	umulh x17, x26, x13
	adcs x17, x6, x17
	umulh x6, x26, x4
	adcs x10, x10, x6
	umulh x6, x26, x3
	adcs x6, x22, x6
	umulh x22, x26, x5
	adcs x22, x19, x22
	umulh x26, x26, x16
	adc x26, x20, x26
	ldr x20, [x0, #168]
	mul x19, x20, x9
	adds x19, x14, x19
	mul x14, x20, x13
	adcs x14, x17, x14
	mul x17, x20, x4
	adcs x10, x10, x17
	mul x17, x20, x3
	adcs x17, x6, x17
	mul x6, x20, x5
	adcs x6, x22, x6
	mul x22, x20, x16
	adcs x26, x26, x22
	adc x22, x1, x1
	umulh x25, x20, x9
	adds x14, x14, x25
	umulh x25, x20, x13
	adcs x25, x10, x25
	umulh x10, x20, x4
	adcs x17, x17, x10
	umulh x10, x20, x3
	adcs x6, x6, x10
	umulh x10, x20, x5
	adcs x26, x26, x10
	umulh x20, x20, x16
	adc x22, x22, x20
	ldr x20, [x0, #160]
	mul x10, x20, x9
	adds x14, x14, x10
	mul x10, x20, x13
	adcs x25, x25, x10
	mul x10, x20, x4
	adcs x10, x17, x10
	mul x17, x20, x3
	adcs x17, x6, x17
	mul x6, x20, x5
	adcs x26, x26, x6
	mul x6, x20, x16
	adcs x22, x22, x6
	adc x6, x1, x1
	umulh x7, x20, x9
	adds x25, x25, x7
	umulh x7, x20, x13
	adcs x7, x10, x7
	umulh x10, x20, x4
	adcs x10, x17, x10
	umulh x17, x20, x3
	adcs x17, x26, x17
	umulh x26, x20, x5
	adcs x26, x22, x26
	umulh x20, x20, x16
	adc x20, x6, x20
	ldr x6, [x0, #152]
	mul x22, x6, x9
	adds x25, x25, x22
	mul x22, x6, x13
	adcs x7, x7, x22
	mul x22, x6, x4
	adcs x10, x10, x22
	mul x22, x6, x3
	adcs x22, x17, x22
	mul x17, x6, x5
	adcs x26, x26, x17
	mul x17, x6, x16
	adcs x17, x20, x17
	adc x20, x1, x1
	umulh x12, x6, x9
	adds x12, x7, x12
	umulh x7, x6, x13
	adcs x7, x10, x7
	umulh x10, x6, x4
	adcs x10, x22, x10
	umulh x22, x6, x3
	adcs x22, x26, x22
	umulh x26, x6, x5
	adcs x17, x17, x26
	umulh x6, x6, x16
	adc x20, x20, x6
	ldr x6, [x0, #144]
	mul x26, x6, x9
	adds x12, x12, x26
	mul x26, x6, x13
	adcs x26, x7, x26
	mul x7, x6, x4
	adcs x7, x10, x7
	mul x10, x6, x3
	adcs x10, x22, x10
	mul x22, x6, x5
	adcs x17, x17, x22
	mul x22, x6, x16
	adcs x22, x20, x22
	adc x20, x1, x1
	str x12, [x0, #152]
	umulh x12, x6, x9
	adds x12, x26, x12
	umulh x13, x6, x13
	adcs x13, x7, x13
	umulh x4, x6, x4
	adcs x10, x10, x4
	umulh x3, x6, x3
	adcs x17, x17, x3
	umulh x5, x6, x5
	adcs x5, x22, x5
	umulh x16, x6, x16
	adc x16, x20, x16
	movz x20, #0, lsl #0
	ldr x6, [x0, #0]
	mul x22, x6, x8
	mul x3, x6, x2
	mul x4, x6, x27
	mul x7, x6, x24
	mul x26, x6, x23
	str x25, [x0, #144]
	umulh x25, x6, x11
	adds x22, x22, x25
	umulh x25, x6, x8
	adcs x3, x3, x25
	umulh x25, x6, x2
	adcs x4, x4, x25
	umulh x25, x6, x27
	adcs x7, x7, x25
	umulh x25, x6, x24
	adcs x25, x26, x25
	umulh x26, x6, x23
	adc x26, x26, x20
	mul x15, x15, x9
	extr x9, x1, x16, #32
	extr x6, x16, x5, #32
	extr x20, x5, x17, #32
	str x26, [x0, #160]
	extr x26, x17, x10, #32
	str x23, [x0, #168]
	extr x23, x10, x13, #32
	str x25, [x0, #176]
	extr x25, x13, x12, #32
	adds x15, x15, x12
	adcs x21, x21, x13
	adcs x19, x19, x10
	adcs x14, x14, x17
	str x15, [x0, #184]
	ldr x15, [x0, #144]
	adcs x15, x15, x5
	str x24, [x0, #144]
	ldr x24, [x0, #152]
	adcs x24, x24, x16
	str x7, [x0, #152]
	adc x7, x1, x1
	str x27, [x0, #240]
	adds x27, x25, x12
	adcs x13, x23, x13
	adcs x10, x26, x10
	adcs x17, x20, x17
	adcs x5, x6, x5
	adcs x16, x9, x16
	str x9, [x0, #248]
	adc x9, x1, x1
	lsl x12, x12, #32
	str x6, [x0, #256]
	ldr x6, [x0, #8]
	str x20, [x0, #264]
	mul x20, x6, x11
	adds x21, x21, x12
	adcs x27, x19, x27
	adcs x14, x14, x13
	adcs x15, x15, x10
	adcs x24, x24, x17
	adcs x5, x7, x5
	adcs x16, x16, x1
	adcs x9, x9, x1
	adds x20, x22, x20
	mul x22, x6, x8
	adcs x3, x3, x22
	mul x22, x6, x2
	adcs x4, x4, x22
	ldr x22, [x0, #240]
	mul x7, x6, x22
	ldr x17, [x0, #152]
	adcs x7, x17, x7
	ldr x17, [x0, #144]
	mul x10, x6, x17
	ldr x13, [x0, #176]
	adcs x13, x13, x10
	ldr x10, [x0, #168]
	mul x19, x6, x10
	str x20, [x0, #152]
	ldr x20, [x0, #160]
	adcs x20, x20, x19
	movz x19, #0, lsl #0
	str x10, [x0, #168]
	adc x10, x19, x19
	ldr x19, [x0, #184]
	subs x12, x19, x12
	sbcs x25, x21, x25
	sbcs x23, x27, x23
	sbcs x14, x14, x26
	ldr x26, [x0, #264]
	sbcs x26, x15, x26
	ldr x15, [x0, #256]
	sbcs x24, x24, x15
	ldr x15, [x0, #248]
	sbcs x15, x5, x15
	sbcs x16, x16, x1
	sbcs x9, x9, x1
	umulh x5, x6, x11
	adds x5, x3, x5
	umulh x3, x6, x8
	adcs x4, x4, x3
	umulh x3, x6, x2
	adcs x7, x7, x3
	umulh x3, x6, x22
	adcs x13, x13, x3
	umulh x3, x6, x17
	adcs x20, x20, x3
	ldr x3, [x0, #168]
	umulh x6, x6, x3
	adc x6, x10, x6
	extr x10, x9, x16, #32
	extr x27, x16, x15, #32
	lsl x21, x15, #32
	adds x19, x16, x21
	str x24, [x0, #160]
	adcs x24, x15, x27
	adcs x16, x16, x10
	str x26, [x0, #176]
	adcs x26, x9, x1
	sub x9, x10, x9
	subs x15, x15, x21
	sbcs x19, x19, x27
	sbcs x24, x24, x9
	sbcs x16, x16, x1
	sbcs x26, x26, x1
	ldr x9, [x0, #16]
	mul x27, x9, x11
	adds x5, x5, x27
	mul x27, x9, x8
	adcs x4, x4, x27
	mul x27, x9, x2
	adcs x7, x7, x27
	mul x27, x9, x22
	adcs x27, x13, x27
	mul x13, x9, x17
	adcs x20, x20, x13
	mul x13, x9, x3
	adcs x13, x6, x13
	movz x6, #0, lsl #0
	adc x21, x6, x6
	adds x12, x12, x15
	adcs x19, x25, x19
	adcs x24, x23, x24
	adcs x14, x14, x16
	ldr x16, [x0, #176]
	adcs x16, x16, x26
	ldr x26, [x0, #160]
	adcs x26, x26, x1
	adc x23, x1, x1
	movz x25, #1, lsl #0
	and x25, x12, x25
	umulh x15, x9, x11
	sub x25, x1, x25
	adds x4, x4, x15
	umulh x15, x9, x8
	adcs x7, x7, x15
	umulh x15, x9, x2
	adcs x27, x27, x15
	umulh x15, x9, x22
	adcs x20, x20, x15
	umulh x15, x9, x17
	adcs x13, x13, x15
	umulh x9, x9, x3
	adc x21, x21, x9
	lsr x9, x25, #32
	lsl x15, x25, #32
	add x10, x25, x25
	adds x9, x12, x9
	adcs x15, x19, x15
	adcs x10, x24, x10
	str x5, [x0, #160]
	adcs x5, x14, x25
	adcs x6, x16, x25
	adcs x25, x26, x25
	str x21, [x0, #176]
	adc x21, x23, x1
	extr x9, x15, x9, #1
	extr x15, x10, x15, #1
	extr x10, x5, x10, #1
	extr x5, x6, x5, #1
	extr x6, x25, x6, #1
	extr x25, x21, x25, #1
	lsr x21, x21, #1
	adds x9, x12, x9
	adcs x19, x19, x15
	adcs x10, x24, x10
	adcs x5, x14, x5
	adcs x16, x16, x6
	adcs x26, x26, x25
	adc x23, x23, x21
	ldr x21, [x0, #24]
	mul x25, x21, x11
	adds x25, x4, x25
	mul x4, x21, x8
	adcs x7, x7, x4
	mul x4, x21, x2
	adcs x27, x27, x4
	mul x4, x21, x22
	adcs x4, x20, x4
	mul x20, x21, x17
	adcs x13, x13, x20
	mul x20, x21, x3
	ldr x6, [x0, #176]
	adcs x6, x6, x20
	movz x20, #0, lsl #0
	adc x14, x20, x20
	lsl x24, x23, #32
	sub x15, x24, x23
	subs x15, x1, x15
	sbc x24, x24, x1
	adds x15, x9, x15
	adcs x19, x19, x24
	adcs x23, x10, x23
	adcs x5, x5, x1
	adcs x16, x16, x1
	adcs x26, x26, x1
	adc x10, x1, x1
	umulh x24, x21, x11
	adds x7, x7, x24
	umulh x24, x21, x8
	adcs x24, x27, x24
	umulh x27, x21, x2
	adcs x4, x4, x27
	umulh x27, x21, x22
	adcs x13, x13, x27
	umulh x27, x21, x17
	adcs x6, x6, x27
	umulh x21, x21, x3
	adc x21, x14, x21
	movn x14, #0, lsl #0
	lsr x27, x14, #32
	lsl x9, x14, #32
	add x12, x14, x14
	subs x27, x15, x27
	sbcs x9, x19, x9
	sbcs x12, x23, x12
	str x25, [x0, #176]
	sbcs x25, x5, x14
	sbcs x20, x16, x14
	sbcs x14, x26, x14
	sbcs x1, x10, x1
	csel x15, x27, x15, hs
	csel x9, x9, x19, hs
	csel x12, x12, x23, hs
	csel x5, x25, x5, hs
	csel x20, x20, x16, hs
	csel x14, x14, x26, hs
	ldr x26, [x0, #32]
	mul x16, x26, x11
	adds x16, x7, x16
	mul x7, x26, x8
	adcs x7, x24, x7
	mul x24, x26, x2
	adcs x4, x4, x24
	mul x24, x26, x22
	adcs x13, x13, x24
	mul x24, x26, x17
	adcs x24, x6, x24
	mul x6, x26, x3
	adcs x6, x21, x6
	movz x21, #0, lsl #0
	adc x25, x21, x21
	movz x23, #0, lsl #0
	mul x19, x15, x12
	mul x27, x15, x5
	mul x1, x15, x20
	mul x10, x15, x14
	str x16, [x0, #184]
	umulh x16, x15, x9
	adds x16, x19, x16
	umulh x19, x15, x12
	adcs x27, x27, x19
	umulh x19, x15, x5
	adcs x1, x1, x19
	umulh x19, x15, x20
	adcs x19, x10, x19
	umulh x10, x15, x14
	adc x10, x10, x23
	str x16, [x0, #248]
	umulh x16, x26, x11
	adds x16, x7, x16
	umulh x7, x26, x8
	adcs x4, x4, x7
	umulh x7, x26, x2
	adcs x7, x13, x7
	umulh x13, x26, x22
	adcs x24, x24, x13
	umulh x13, x26, x17
	adcs x6, x6, x13
	umulh x26, x26, x3
	adc x25, x25, x26
	mul x26, x9, x12
	adds x27, x27, x26
	mul x26, x9, x5
	adcs x1, x1, x26
	mul x26, x9, x20
	adcs x26, x19, x26
	mul x19, x9, x14
	adcs x10, x10, x19
	adc x19, x23, x23
	ldr x13, [x0, #40]
	str x27, [x0, #256]
	mul x27, x13, x11
	adds x16, x16, x27
	mul x27, x13, x8
	adcs x27, x4, x27
	mul x4, x13, x2
	adcs x4, x7, x4
	mul x7, x13, x22
	adcs x7, x24, x7
	mul x24, x13, x17
	adcs x24, x6, x24
	mul x6, x13, x3
	adcs x6, x25, x6
	adc x25, x21, x21
	str x15, [x0, #264]
	umulh x15, x9, x12
	adds x1, x1, x15
	umulh x15, x9, x5
	adcs x26, x26, x15
	umulh x15, x9, x20
	adcs x10, x10, x15
	umulh x15, x9, x14
	adc x15, x19, x15
	mul x19, x12, x5
	adds x19, x26, x19
	mul x26, x12, x20
	adcs x26, x10, x26
	mul x10, x12, x14
	adcs x10, x15, x10
	adc x15, x23, x23
	str x19, [x0, #272]
	umulh x19, x13, x11
	adds x19, x27, x19
	umulh x27, x13, x8
	adcs x27, x4, x27
	umulh x4, x13, x2
	adcs x4, x7, x4
	umulh x7, x13, x22
	adcs x7, x24, x7
	umulh x24, x13, x17
	adcs x24, x6, x24
	umulh x13, x13, x3
	adc x13, x25, x13
	umulh x25, x12, x5
	adds x26, x26, x25
	umulh x25, x12, x20
	adcs x10, x10, x25
	umulh x25, x12, x14
	adc x15, x15, x25
	mul x25, x5, x20
	adds x10, x10, x25
	mul x25, x5, x14
	adcs x15, x15, x25
	adc x25, x23, x23
	umulh x6, x5, x20
	str x8, [x0, #280]
	ldr x8, [x0, #0]
	mul x8, x8, x11
	str x3, [x0, #168]
	extr x3, x21, x13, #32
	str x17, [x0, #144]
	extr x17, x13, x24, #32
	str x22, [x0, #240]
	extr x22, x24, x7, #32
	str x2, [x0, #288]
	extr x2, x7, x4, #32
	str x11, [x0, #296]
	extr x11, x4, x27, #32
	str x12, [x0, #304]
	extr x12, x27, x19, #32
	adds x15, x15, x6
	umulh x6, x5, x14
	adc x25, x25, x6
	adds x8, x8, x19
	ldr x6, [x0, #152]
	adcs x6, x6, x27
	str x5, [x0, #152]
	ldr x5, [x0, #160]
	adcs x5, x5, x4
	str x8, [x0, #160]
	ldr x8, [x0, #176]
	adcs x8, x8, x7
	str x8, [x0, #176]
	ldr x8, [x0, #184]
	adcs x8, x8, x24
	adcs x16, x16, x13
	str x16, [x0, #184]
	adc x16, x21, x21
	str x16, [x0, #312]
	adds x16, x12, x19
	adcs x27, x11, x27
	adcs x4, x2, x4
	adcs x7, x22, x7
	adcs x24, x17, x24
	adcs x13, x3, x13
	str x3, [x0, #320]
	adc x3, x21, x21
	str x17, [x0, #328]
	mul x17, x20, x14
	adds x25, x25, x17
	umulh x17, x20, x14
	adc x17, x17, x23
	str x14, [x0, #336]
	ldr x14, [x0, #264]
	str x20, [x0, #344]
	mul x20, x14, x9
	adds x20, x20, x20
	str x9, [x0, #352]
	ldr x9, [x0, #248]
	adcs x9, x9, x9
	str x9, [x0, #248]
	ldr x9, [x0, #256]
	adcs x9, x9, x9
	adcs x1, x1, x1
	str x1, [x0, #256]
	ldr x1, [x0, #272]
	adcs x1, x1, x1
	adcs x26, x26, x26
	adcs x10, x10, x10
	adcs x15, x15, x15
	adcs x25, x25, x25
	adcs x17, x17, x17
	str x17, [x0, #272]
	adc x17, x23, x23
	lsl x19, x19, #32
	adds x6, x6, x19
	adcs x5, x5, x16
	ldr x16, [x0, #176]
	adcs x27, x16, x27
	adcs x4, x8, x4
	ldr x8, [x0, #184]
	adcs x8, x8, x7
	ldr x7, [x0, #312]
	adcs x24, x7, x24
	adcs x13, x13, x21
	adcs x3, x3, x21
	ldr x7, [x0, #160]
	subs x7, x7, x19
	sbcs x12, x6, x12
	sbcs x5, x5, x11
	sbcs x2, x27, x2
	sbcs x4, x4, x22
	ldr x22, [x0, #328]
	sbcs x22, x8, x22
	ldr x8, [x0, #320]
	sbcs x8, x24, x8
	sbcs x13, x13, x21
	sbcs x3, x3, x21
	umulh x24, x14, x14
	adds x20, x20, x24
	ldr x24, [x0, #352]
	mul x27, x24, x24
	ldr x11, [x0, #248]
	adcs x11, x11, x27
	umulh x27, x24, x24
	adcs x27, x9, x27
	ldr x9, [x0, #304]
	mul x6, x9, x9
	ldr x19, [x0, #256]
	adcs x19, x19, x6
	umulh x6, x9, x9
	adcs x1, x1, x6
	ldr x6, [x0, #152]
	mul x16, x6, x6
	adcs x26, x26, x16
	umulh x16, x6, x6
	adcs x16, x10, x16
	ldr x10, [x0, #344]
	str x6, [x0, #152]
	mul x6, x10, x10
	adcs x6, x15, x6
	umulh x15, x10, x10
	adcs x15, x25, x15
	ldr x25, [x0, #336]
	str x10, [x0, #344]
	mul x10, x25, x25
	str x9, [x0, #304]
	ldr x9, [x0, #272]
	adcs x10, x9, x10
	umulh x9, x25, x25
	adc x17, x17, x9
	extr x9, x3, x13, #32
	str x25, [x0, #336]
	extr x25, x13, x8, #32
	str x24, [x0, #352]
	lsl x24, x8, #32
	str x1, [x0, #160]
	adds x1, x13, x24
	str x19, [x0, #176]
	adcs x19, x8, x25
	adcs x13, x13, x9
	str x27, [x0, #184]
	adcs x27, x3, x21
	sub x9, x9, x3
	subs x24, x8, x24
	sbcs x1, x1, x25
	sbcs x19, x19, x9
	sbcs x13, x13, x21
	sbcs x27, x27, x21
	adds x7, x7, x24
	adcs x1, x12, x1
	adcs x5, x5, x19
	adcs x13, x2, x13
	adcs x4, x4, x27
	adcs x22, x22, x21
	adc x27, x21, x21
	mul x2, x14, x14
	extr x19, x23, x17, #32
	extr x12, x17, x10, #32
	extr x24, x10, x15, #32
	extr x9, x15, x6, #32
	extr x25, x6, x16, #32
	extr x8, x16, x26, #32
	adds x2, x2, x26
	adcs x20, x20, x16
	adcs x11, x11, x6
	ldr x3, [x0, #184]
	adcs x3, x3, x15
	str x14, [x0, #264]
	ldr x14, [x0, #176]
	adcs x14, x14, x10
	str x2, [x0, #176]
	ldr x2, [x0, #160]
	adcs x2, x2, x17
	str x2, [x0, #160]
	adc x2, x23, x23
	str x2, [x0, #184]
	adds x2, x8, x26
	adcs x16, x25, x16
	adcs x6, x9, x6
	adcs x15, x24, x15
	adcs x10, x12, x10
	adcs x17, x19, x17
	str x19, [x0, #248]
	adc x19, x23, x23
	str x12, [x0, #256]
	movn x12, #0, lsl #0
	str x24, [x0, #272]
	lsr x24, x12, #32
	str x9, [x0, #312]
	lsl x9, x12, #32
	str x25, [x0, #320]
	add x25, x12, x12
	subs x7, x24, x7
	sbcs x9, x9, x1
	sbcs x5, x25, x5
	sbcs x13, x12, x13
	sbcs x4, x12, x4
	sbcs x22, x12, x22
	sbc x27, x21, x27
	lsl x26, x26, #32
	adds x20, x20, x26
	adcs x11, x11, x2
	adcs x3, x3, x16
	adcs x6, x14, x6
	ldr x14, [x0, #160]
	adcs x15, x14, x15
	ldr x14, [x0, #184]
	adcs x14, x14, x10
	adcs x17, x17, x23
	adcs x19, x19, x23
	lsr x10, x27, #32
	lsl x16, x27, #32
	add x2, x27, x27
	adds x10, x7, x10
	adcs x9, x9, x16
	adcs x5, x5, x2
	adcs x13, x13, x27
	adcs x4, x4, x27
	adcs x22, x22, x27
	ldr x27, [x0, #176]
	subs x26, x27, x26
	sbcs x8, x20, x8
	ldr x20, [x0, #320]
	sbcs x11, x11, x20
	ldr x20, [x0, #312]
	sbcs x20, x3, x20
	ldr x3, [x0, #272]
	sbcs x6, x6, x3
	ldr x3, [x0, #256]
	sbcs x3, x15, x3
	ldr x15, [x0, #248]
	sbcs x14, x14, x15
	sbcs x17, x17, x23
	sbcs x19, x19, x23
	adds x15, x10, x10
	adcs x27, x9, x9
	adcs x2, x5, x5
	adcs x16, x13, x13
	adcs x7, x4, x4
	adcs x21, x22, x22
	adc x12, x23, x23
	adds x15, x26, x15
	adcs x27, x8, x27
	adcs x2, x11, x2
	adcs x16, x20, x16
	adcs x7, x6, x7
	adcs x21, x3, x21
	adcs x14, x14, x12
	adcs x17, x17, x23
	adcs x19, x19, x23
	extr x12, x19, x17, #32
	extr x3, x17, x14, #32
	lsl x6, x14, #32
	adds x20, x17, x6
	adcs x11, x14, x3
	adcs x17, x17, x12
	adcs x8, x19, x23
	sub x12, x12, x19
	subs x14, x14, x6
	sbcs x20, x20, x3
	sbcs x12, x11, x12
	sbcs x17, x17, x23
	sbcs x8, x8, x23
	adds x15, x15, x14
	adcs x20, x27, x20
	adcs x12, x2, x12
	adcs x17, x16, x17
	adcs x7, x7, x8
	adcs x21, x21, x23
	adc x8, x23, x23
	movn x16, #0, lsl #0
	lsr x2, x16, #32
	lsl x27, x16, #32
	add x14, x16, x16
	subs x2, x15, x2
	sbcs x27, x20, x27
	sbcs x14, x12, x14
	sbcs x11, x17, x16
	sbcs x3, x7, x16
	sbcs x16, x21, x16
	sbcs x8, x8, x23
	csel x2, x2, x15, hs
	csel x27, x27, x20, hs
	csel x12, x14, x12, hs
	csel x11, x11, x17, hs
	csel x3, x3, x7, hs
	csel x21, x16, x21, hs
	str x2, [x0, #0]
	str x27, [x0, #8]
	str x12, [x0, #16]
	str x11, [x0, #24]
	str x3, [x0, #32]
	str x21, [x0, #40]
	movz x16, #0, lsl #0
	adds x2, x2, x10
	adcs x9, x27, x9
	adcs x12, x12, x5
	adcs x13, x11, x13
	adcs x3, x3, x4
	adcs x21, x21, x22
	adc x22, x16, x16
	movn x4, #0, lsl #0
	lsr x11, x4, #32
	lsl x5, x4, #32
	add x27, x4, x4
	subs x11, x2, x11
	sbcs x5, x9, x5
	sbcs x27, x12, x27
	sbcs x10, x13, x4
	sbcs x7, x3, x4
	sbcs x4, x21, x4
	sbcs x16, x22, x16
	csel x11, x11, x2, hs
	csel x9, x5, x9, hs
	csel x12, x27, x12, hs
	csel x10, x10, x13, hs
	csel x7, x7, x3, hs
	csel x4, x4, x21, hs
	movz x21, #0, lsl #0
	ldr x3, [x0, #264]
	mul x13, x3, x9
	mul x27, x3, x12
	mul x5, x3, x10
	mul x2, x3, x7
	mul x16, x3, x4
	umulh x22, x3, x11
	adds x22, x13, x22
	umulh x13, x3, x9
	adcs x27, x27, x13
	umulh x13, x3, x12
	adcs x13, x5, x13
	umulh x5, x3, x10
	adcs x5, x2, x5
	umulh x2, x3, x7
	adcs x2, x16, x2
	umulh x16, x3, x4
	adc x16, x16, x21
	ldr x17, [x0, #352]
	mul x14, x17, x11
	movz x20, #0, lsl #0
	ldr x15, [x0, #48]
	ldr x8, [x0, #104]
	mul x23, x15, x8
	ldr x6, [x0, #112]
	mul x19, x15, x6
	ldr x26, [x0, #120]
	mul x25, x15, x26
	ldr x1, [x0, #128]
	mul x24, x15, x1
	str x3, [x0, #264]
	ldr x3, [x0, #136]
	str x11, [x0, #160]
	mul x11, x15, x3
	ldr x20, [x0, #96]
	umulh x3, x15, x20
	adds x22, x22, x14
	mul x14, x17, x9
	adcs x27, x27, x14
	mul x14, x17, x12
	adcs x13, x13, x14
	mul x14, x17, x10
	adcs x5, x5, x14
	mul x14, x17, x7
	adcs x14, x2, x14
	mul x2, x17, x4
	adcs x16, x16, x2
	adc x2, x21, x21
	adds x23, x23, x3
	umulh x3, x15, x8
	adcs x19, x19, x3
	umulh x3, x15, x6
	adcs x25, x25, x3
	umulh x3, x15, x26
	adcs x3, x24, x3
	umulh x24, x15, x1
	adcs x24, x11, x24
	ldr x11, [x0, #136]
	str x22, [x0, #176]
	umulh x22, x15, x11
	movz x15, #0, lsl #0
	adc x22, x22, x15
	ldr x21, [x0, #56]
	str x2, [x0, #184]
	mul x2, x21, x20
	ldr x20, [x0, #160]
	str x4, [x0, #248]
	umulh x4, x17, x20
	adds x23, x23, x2
	mul x2, x21, x8
	adcs x2, x19, x2
	mul x19, x21, x6
	adcs x25, x25, x19
	mul x19, x21, x26
	adcs x3, x3, x19
	mul x19, x21, x1
	adcs x24, x24, x19
	mul x19, x21, x11
	adcs x22, x22, x19
	adc x19, x15, x15
	adds x4, x27, x4
	umulh x27, x17, x9
	adcs x13, x13, x27
	umulh x27, x17, x12
	adcs x5, x5, x27
	umulh x27, x17, x10
	adcs x27, x14, x27
	umulh x14, x17, x7
	adcs x14, x16, x14
	ldr x16, [x0, #248]
	umulh x17, x17, x16
	str x23, [x0, #256]
	ldr x23, [x0, #184]
	adc x23, x23, x17
	ldr x17, [x0, #304]
	mul x15, x17, x20
	str x20, [x0, #160]
	ldr x20, [x0, #96]
	str x19, [x0, #184]
	umulh x19, x21, x20
	adds x15, x4, x15
	mul x4, x17, x9
	adcs x4, x13, x4
	mul x13, x17, x12
	adcs x5, x5, x13
	mul x13, x17, x10
	adcs x27, x27, x13
	mul x13, x17, x7
	adcs x14, x14, x13
	mul x13, x17, x16
	adcs x23, x23, x13
	movz x13, #0, lsl #0
	str x15, [x0, #272]
	adc x15, x13, x13
	adds x19, x2, x19
	umulh x2, x21, x8
	adcs x2, x25, x2
	umulh x25, x21, x6
	adcs x25, x3, x25
	umulh x3, x21, x26
	adcs x3, x24, x3
	umulh x24, x21, x1
	adcs x24, x22, x24
	umulh x21, x21, x11
	ldr x22, [x0, #184]
	adc x22, x22, x21
	ldr x21, [x0, #64]
	mul x13, x21, x20
	ldr x20, [x0, #160]
	str x15, [x0, #184]
	umulh x15, x17, x20
	adds x19, x19, x13
	mul x13, x21, x8
	adcs x2, x2, x13
	mul x13, x21, x6
	adcs x25, x25, x13
	mul x13, x21, x26
	adcs x13, x3, x13
	mul x3, x21, x1
	adcs x3, x24, x3
	mul x24, x21, x11
	adcs x24, x22, x24
	movz x22, #0, lsl #0
	str x19, [x0, #312]
	adc x19, x22, x22
	adds x4, x4, x15
	umulh x15, x17, x9
	adcs x15, x5, x15
	umulh x5, x17, x12
	adcs x27, x27, x5
	umulh x5, x17, x10
	adcs x5, x14, x5
	umulh x14, x17, x7
	adcs x14, x23, x14
	umulh x17, x17, x16
	ldr x23, [x0, #184]
	adc x23, x23, x17
	ldr x17, [x0, #152]
	mul x22, x17, x20
	str x20, [x0, #160]
	ldr x20, [x0, #96]
	str x19, [x0, #184]
	umulh x19, x21, x20
	adds x4, x4, x22
	mul x22, x17, x9
	adcs x22, x15, x22
	mul x15, x17, x12
	adcs x15, x27, x15
	mul x27, x17, x10
	adcs x27, x5, x27
	mul x5, x17, x7
	adcs x14, x14, x5
	mul x5, x17, x16
	adcs x5, x23, x5
	movz x23, #0, lsl #0
	str x4, [x0, #304]
	adc x4, x23, x23
	adds x2, x2, x19
	umulh x19, x21, x8
	adcs x19, x25, x19
	umulh x25, x21, x6
	adcs x13, x13, x25
	umulh x25, x21, x26
	adcs x25, x3, x25
	umulh x3, x21, x1
	adcs x3, x24, x3
	umulh x21, x21, x11
	ldr x24, [x0, #184]
	adc x21, x24, x21
	ldr x24, [x0, #72]
	mul x23, x24, x20
	ldr x20, [x0, #160]
	str x4, [x0, #184]
	umulh x4, x17, x20
	adds x2, x2, x23
	mul x23, x24, x8
	adcs x23, x19, x23
	mul x19, x24, x6
	adcs x19, x13, x19
	mul x13, x24, x26
	adcs x13, x25, x13
	mul x25, x24, x1
	adcs x3, x3, x25
	mul x25, x24, x11
	adcs x25, x21, x25
	movz x21, #0, lsl #0
	str x2, [x0, #320]
	adc x2, x21, x21
	adds x4, x22, x4
	umulh x22, x17, x9
	adcs x22, x15, x22
	umulh x15, x17, x12
	adcs x15, x27, x15
	umulh x27, x17, x10
	adcs x27, x14, x27
	umulh x14, x17, x7
	adcs x5, x5, x14
	umulh x17, x17, x16
	ldr x14, [x0, #184]
	adc x14, x14, x17
	ldr x17, [x0, #344]
	mul x21, x17, x20
	str x20, [x0, #160]
	ldr x20, [x0, #96]
	str x2, [x0, #152]
	umulh x2, x24, x20
	adds x4, x4, x21
	mul x21, x17, x9
	adcs x22, x22, x21
	mul x21, x17, x12
	adcs x15, x15, x21
	mul x21, x17, x10
	adcs x21, x27, x21
	mul x27, x17, x7
	adcs x27, x5, x27
	mul x5, x17, x16
	adcs x5, x14, x5
	movz x14, #0, lsl #0
	str x4, [x0, #184]
	adc x4, x14, x14
	adds x2, x23, x2
	umulh x23, x24, x8
	adcs x19, x19, x23
	umulh x23, x24, x6
	adcs x23, x13, x23
	umulh x13, x24, x26
	adcs x3, x3, x13
	umulh x13, x24, x1
	adcs x25, x25, x13
	umulh x24, x24, x11
	ldr x13, [x0, #152]
	adc x24, x13, x24
	ldr x13, [x0, #80]
	mul x14, x13, x20
	ldr x20, [x0, #160]
	str x4, [x0, #152]
	umulh x4, x17, x20
	adds x2, x2, x14
	mul x14, x13, x8
	adcs x19, x19, x14
	mul x14, x13, x6
	adcs x23, x23, x14
	mul x14, x13, x26
	adcs x3, x3, x14
	mul x14, x13, x1
	adcs x25, x25, x14
	mul x14, x13, x11
	adcs x24, x24, x14
	movz x14, #0, lsl #0
	str x2, [x0, #328]
	adc x2, x14, x14
	adds x4, x22, x4
	umulh x22, x17, x9
	adcs x15, x15, x22
	umulh x22, x17, x12
	adcs x22, x21, x22
	umulh x21, x17, x10
	adcs x21, x27, x21
	umulh x27, x17, x7
	adcs x5, x5, x27
	umulh x17, x17, x16
	ldr x27, [x0, #152]
	adc x17, x27, x17
	ldr x27, [x0, #336]
	mul x14, x27, x20
	str x20, [x0, #160]
	ldr x20, [x0, #96]
	str x2, [x0, #152]
	umulh x2, x13, x20
	adds x14, x4, x14
	mul x4, x27, x9
	adcs x4, x15, x4
	mul x15, x27, x12
	adcs x22, x22, x15
	mul x15, x27, x10
	adcs x15, x21, x15
	mul x21, x27, x7
	adcs x5, x5, x21
	mul x21, x27, x16
	adcs x17, x17, x21
	movz x21, #0, lsl #0
	str x14, [x0, #344]
	adc x14, x21, x21
	adds x19, x19, x2
	umulh x2, x13, x8
	adcs x23, x23, x2
	umulh x2, x13, x6
	adcs x2, x3, x2
	umulh x3, x13, x26
	adcs x25, x25, x3
	umulh x3, x13, x1
	adcs x24, x24, x3
	umulh x13, x13, x11
	ldr x3, [x0, #152]
	adc x13, x3, x13
	ldr x3, [x0, #88]
	mul x21, x3, x20
	ldr x20, [x0, #160]
	str x14, [x0, #152]
	umulh x14, x27, x20
	adds x21, x19, x21
	mul x19, x3, x8
	adcs x19, x23, x19
	mul x23, x3, x6
	adcs x2, x2, x23
	mul x23, x3, x26
	adcs x25, x25, x23
	mul x23, x3, x1
	adcs x23, x24, x23
	mul x24, x3, x11
	adcs x13, x13, x24
	movz x24, #0, lsl #0
	str x21, [x0, #352]
	adc x21, x24, x24
	adds x14, x4, x14
	umulh x9, x27, x9
	adcs x22, x22, x9
	umulh x12, x27, x12
	adcs x15, x15, x12
	umulh x10, x27, x10
	adcs x10, x5, x10
	umulh x7, x27, x7
	adcs x17, x17, x7
	umulh x27, x27, x16
	ldr x16, [x0, #152]
	adc x16, x16, x27
	ldr x27, [x0, #264]
	mul x20, x27, x20
	ldr x27, [x0, #96]
	umulh x7, x3, x27
	adds x7, x19, x7
	umulh x8, x3, x8
	adcs x2, x2, x8
	umulh x6, x3, x6
	adcs x6, x25, x6
	umulh x26, x3, x26
	adcs x26, x23, x26
	umulh x1, x3, x1
	adcs x1, x13, x1
	umulh x11, x3, x11
	adc x11, x21, x11
	ldr x21, [x0, #48]
	mul x21, x21, x27
	extr x27, x24, x11, #32
	extr x3, x11, x1, #32
	extr x13, x1, x26, #32
	extr x23, x26, x6, #32
	extr x25, x6, x2, #32
	extr x8, x2, x7, #32
	adds x21, x21, x7
	ldr x19, [x0, #256]
	adcs x19, x19, x2
	ldr x5, [x0, #312]
	adcs x5, x5, x6
	ldr x12, [x0, #320]
	adcs x12, x12, x26
	ldr x9, [x0, #328]
	adcs x9, x9, x1
	ldr x4, [x0, #352]
	adcs x4, x4, x11
	str x16, [x0, #152]
	adc x16, x24, x24
	str x17, [x0, #160]
	adds x17, x8, x7
	adcs x2, x25, x2
	adcs x6, x23, x6
	adcs x26, x13, x26
	adcs x1, x3, x1
	adcs x11, x27, x11
	str x10, [x0, #248]
	adc x10, x24, x24
	lsl x7, x7, #32
	adds x19, x19, x7
	adcs x17, x5, x17
	adcs x2, x12, x2
	adcs x6, x9, x6
	adcs x4, x4, x26
	adcs x1, x16, x1
	adcs x11, x11, x24
	adcs x10, x10, x24
	subs x7, x21, x7
	sbcs x8, x19, x8
	sbcs x17, x17, x25
	sbcs x23, x2, x23
	sbcs x6, x6, x13
	sbcs x4, x4, x3
	sbcs x27, x1, x27
	sbcs x11, x11, x24
	sbcs x10, x10, x24
	extr x1, x10, x11, #32
	extr x3, x11, x27, #32
	lsl x13, x27, #32
	adds x2, x11, x13
	adcs x25, x27, x3
	adcs x11, x11, x1
	adcs x19, x10, x24
	sub x10, x1, x10
	subs x27, x27, x13
	sbcs x3, x2, x3
	sbcs x25, x25, x10
	sbcs x11, x11, x24
	sbcs x19, x19, x24
	adds x27, x7, x27
	adcs x8, x8, x3
	adcs x25, x17, x25
	adcs x11, x23, x11
	adcs x6, x6, x19
	adcs x4, x4, x24
	adc x19, x24, x24
	movn x23, #0, lsl #0
	lsr x17, x23, #32
	lsl x3, x23, #32
	add x7, x23, x23
	movn x10, #0, lsl #0
	subs x27, x17, x27
	sbcs x8, x3, x8
	sbcs x25, x7, x25
	sbcs x11, x23, x11
	sbcs x6, x23, x6
	sbcs x23, x23, x4
	sbc x24, x24, x19
	lsr x19, x10, #32
	lsl x4, x10, #32
	add x7, x10, x10
	lsr x3, x24, #32
	lsl x17, x24, #32
	add x2, x24, x24
	adds x3, x27, x3
	adcs x8, x8, x17
	adcs x25, x25, x2
	adcs x11, x11, x24
	adcs x6, x6, x24
	adcs x24, x23, x24
	str x3, [x0, #96]
	str x8, [x0, #104]
	str x25, [x0, #112]
	str x11, [x0, #120]
	str x6, [x0, #128]
	str x24, [x0, #136]
	movz x24, #0, lsl #0
	ldr x6, [x0, #296]
	ldr x11, [x0, #288]
	mul x25, x6, x11
	ldr x8, [x0, #240]
	mul x3, x6, x8
	ldr x23, [x0, #144]
	mul x2, x6, x23
	ldr x17, [x0, #168]
	mul x27, x6, x17
	ldr x13, [x0, #280]
	umulh x1, x6, x13
	adds x25, x25, x1
	umulh x1, x6, x11
	adcs x3, x3, x1
	umulh x1, x6, x8
	adcs x2, x2, x1
	umulh x1, x6, x23
	adcs x27, x27, x1
	umulh x1, x6, x17
	adc x1, x1, x24
	mul x21, x13, x11
	adds x21, x3, x21
	mul x3, x13, x8
	adcs x2, x2, x3
	mul x3, x13, x23
	adcs x3, x27, x3
	mul x27, x13, x17
	adcs x1, x1, x27
	adc x27, x24, x24
	umulh x16, x13, x11
	adds x2, x2, x16
	umulh x16, x13, x8
	adcs x3, x3, x16
	umulh x16, x13, x23
	adcs x1, x1, x16
	umulh x16, x13, x17
	adc x27, x27, x16
	mul x16, x11, x8
	adds x3, x3, x16
	mul x16, x11, x23
	adcs x16, x1, x16
	mul x1, x11, x17
	adcs x27, x27, x1
	adc x1, x24, x24
	umulh x26, x11, x8
	adds x16, x16, x26
	umulh x26, x11, x23
	adcs x26, x27, x26
	umulh x27, x11, x17
	adc x27, x1, x27
	mul x1, x8, x23
	adds x1, x26, x1
	mul x26, x8, x17
	adcs x26, x27, x26
	adc x27, x24, x24
	umulh x9, x8, x23
	adds x26, x26, x9
	umulh x9, x8, x17
	adc x27, x27, x9
	mul x9, x23, x17
	adds x9, x27, x9
	umulh x27, x23, x17
	adc x27, x27, x24
	mul x12, x6, x13
	adds x12, x12, x12
	adcs x25, x25, x25
	adcs x21, x21, x21
	adcs x2, x2, x2
	adcs x3, x3, x3
	adcs x16, x16, x16
	adcs x1, x1, x1
	adcs x26, x26, x26
	adcs x9, x9, x9
	adcs x27, x27, x27
	adc x24, x24, x24
	umulh x5, x6, x6
	adds x12, x12, x5
	mul x5, x13, x13
	adcs x25, x25, x5
	umulh x13, x13, x13
	adcs x21, x21, x13
	mul x13, x11, x11
	adcs x2, x2, x13
	umulh x11, x11, x11
	adcs x3, x3, x11
	mul x11, x8, x8
	adcs x11, x16, x11
	umulh x8, x8, x8
	adcs x8, x1, x8
	mul x1, x23, x23
	adcs x1, x26, x1
	umulh x23, x23, x23
	adcs x9, x9, x23
	mul x23, x17, x17
	adcs x23, x27, x23
	umulh x17, x17, x17
	adc x24, x24, x17
	mul x6, x6, x6
	adds x6, x20, x6
	ldr x20, [x0, #176]
	adcs x20, x20, x12
	ldr x12, [x0, #272]
	adcs x25, x12, x25
	ldr x12, [x0, #304]
	adcs x12, x12, x21
	ldr x21, [x0, #184]
	adcs x2, x21, x2
	ldr x21, [x0, #344]
	adcs x3, x21, x3
	adcs x14, x14, x11
	adcs x22, x22, x8
	adcs x15, x15, x1
	ldr x1, [x0, #248]
	adcs x9, x1, x9
	ldr x1, [x0, #160]
	adcs x1, x1, x23
	ldr x23, [x0, #152]
	adcs x23, x23, x24
	movz x24, #0, lsl #0
	adc x8, x24, x24
	extr x11, x8, x23, #32
	extr x21, x23, x1, #32
	extr x17, x1, x9, #32
	extr x27, x9, x15, #32
	extr x26, x15, x22, #32
	extr x16, x22, x14, #32
	adds x6, x6, x14
	adcs x20, x20, x22
	adcs x25, x25, x15
	adcs x12, x12, x9
	adcs x2, x2, x1
	adcs x3, x3, x23
	adc x13, x8, x24
	adds x5, x16, x14
	adcs x22, x26, x22
	adcs x15, x27, x15
	adcs x9, x17, x9
	adcs x1, x21, x1
	adcs x23, x11, x23
	adc x8, x8, x24
	lsl x14, x14, #32
	adds x20, x20, x14
	adcs x5, x25, x5
	adcs x22, x12, x22
	adcs x2, x2, x15
	adcs x3, x3, x9
	adcs x13, x13, x1
	adcs x23, x23, x24
	adcs x8, x8, x24
	subs x14, x6, x14
	sbcs x16, x20, x16
	sbcs x26, x5, x26
	sbcs x22, x22, x27
	sbcs x2, x2, x17
	sbcs x21, x3, x21
	sbcs x11, x13, x11
	sbcs x23, x23, x24
	sbcs x8, x8, x24
	extr x13, x8, x23, #32
	extr x3, x23, x11, #32
	lsl x17, x11, #32
	adds x27, x23, x17
	adcs x5, x11, x3
	adcs x23, x23, x13
	adcs x20, x8, x24
	sub x8, x13, x8
	subs x17, x11, x17
	sbcs x27, x27, x3
	sbcs x5, x5, x8
	sbcs x23, x23, x24
	sbcs x20, x20, x24
	adds x17, x14, x17
	adcs x16, x16, x27
	adcs x26, x26, x5
	adcs x22, x22, x23
	adcs x2, x2, x20
	adcs x21, x21, x24
	adc x20, x24, x24
	subs x19, x17, x19
	sbcs x4, x16, x4
	sbcs x7, x26, x7
	sbcs x23, x22, x10
	sbcs x5, x2, x10
	sbcs x10, x21, x10
	sbcs x20, x20, x24
	csel x19, x19, x17, hs
	csel x16, x4, x16, hs
	csel x26, x7, x26, hs
	csel x22, x23, x22, hs
	csel x5, x5, x2, hs
	csel x21, x10, x21, hs
	str x19, [x0, #48]
	str x16, [x0, #56]
	str x26, [x0, #64]
	str x22, [x0, #72]
	str x5, [x0, #80]
	str x21, [x0, #88]
	umov x19, v22.d[1]
	ret
	.p2align 6
.globl vg_p521_mul58
.p2align 6
vg_p521_mul58:
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_sqr58
.p2align 6
vg_p521_sqr58:
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_mul58_add
.p2align 6
vg_p521_mul58_add:
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_sqr58_add
.p2align 6
vg_p521_sqr58_add:
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_dbl58
.p2align 6
vg_p521_dbl58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl vg_p521_sqr58
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	ldr x16, [x0, #432]
	add x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x16
	add x27, x0, #432
	bl vg_p521_sqr58_add
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #512]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #520]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #528]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #536]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #544]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #552]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #560]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #568]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl vg_p521_mul58
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl vg_p521_mul58
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	bl vg_p521_sqr58
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
	bl vg_p521_sqr58_add
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	bl vg_p521_mul58_add
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

.text
.p2align 6
.global protom_madd_cur
.global _protom_madd_cur
protom_madd_cur:
_protom_madd_cur:
	sub sp, sp, #256
	stp q8, q9, [sp, #0]
	stp q10, q11, [sp, #32]
	stp q12, q13, [sp, #64]
	stp q14, q15, [sp, #96]
	stp x19, x20, [sp, #128]
	stp x21, x22, [sp, #144]
	stp x23, x24, [sp, #160]
	stp x25, x26, [sp, #176]
	stp x27, x28, [sp, #192]
	stp x29, x30, [sp, #208]
	movn x28, #0
	lsr x28, x28, #6

	str x1, [sp, #224]
.p2align 4
1:
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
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
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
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
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #288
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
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
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ldr x1, [sp, #224]
	subs x1, x1, #1
	str x1, [sp, #224]
	b.ne 1b

	ldp q8, q9, [sp, #0]
	ldp q10, q11, [sp, #32]
	ldp q12, q13, [sp, #64]
	ldp q14, q15, [sp, #96]
	ldp x19, x20, [sp, #128]
	ldp x21, x22, [sp, #144]
	ldp x23, x24, [sp, #160]
	ldp x25, x26, [sp, #176]
	ldp x27, x28, [sp, #192]
	ldp x29, x30, [sp, #208]
	add sp, sp, #256
	ret

.p2align 6
.global protom_madd_neon
.global _protom_madd_neon
protom_madd_neon:
_protom_madd_neon:
	sub sp, sp, #256
	stp q8, q9, [sp, #0]
	stp q10, q11, [sp, #32]
	stp q12, q13, [sp, #64]
	stp q14, q15, [sp, #96]
	stp x19, x20, [sp, #128]
	stp x21, x22, [sp, #144]
	stp x23, x24, [sp, #160]
	stp x25, x26, [sp, #176]
	stp x27, x28, [sp, #192]
	stp x29, x30, [sp, #208]
	movn x28, #0
	lsr x28, x28, #6

	str x1, [sp, #224]
.p2align 4
1:
	str q8, [x0, #1744]
	str q9, [x0, #1760]
	str q10, [x0, #1776]
	str q11, [x0, #1792]
	str q12, [x0, #1808]
	str q13, [x0, #1824]
	str q14, [x0, #1840]
	str q15, [x0, #1856]
	movi v29.2d, #0
	not v29.16b, v29.16b
	ushr v29.2d, v29.2d, #6
	ushr v31.2d, v29.2d, #29
	shl v29.2d, v29.2d, #2
	movz x16, #4, lsl #0
	movi v28.2d, #0
	mov v28.d[0], x16
	sub v28.2d, v29.2d, v28.2d
	str q28, [x0, #1728]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ldr q9, [x0, #432]
	ldr q10, [x0, #928]
	ldr q11, [x0, #944]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #448]
	ldr q10, [x0, #944]
	ldr q11, [x0, #960]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #464]
	ldr q10, [x0, #960]
	ldr q11, [x0, #976]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #480]
	ldr q10, [x0, #976]
	ldr q11, [x0, #992]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #496]
	ldr q10, [x0, #992]
	ldr q11, [x0, #1008]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #496]
	ldr q11, [x0, #512]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #496]
	ldr q11, [x0, #512]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #512]
	ldr q11, [x0, #528]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #512]
	ldr q11, [x0, #528]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #528]
	ldr q11, [x0, #544]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #528]
	ldr q11, [x0, #544]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #544]
	ldr q11, [x0, #560]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #544]
	ldr q11, [x0, #560]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #560]
	ldr q11, [x0, #576]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #560]
	ldr q11, [x0, #576]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	ext v11.16b, v1.16b, v2.16b, #8
	ext v12.16b, v2.16b, v3.16b, #8
	ext v13.16b, v3.16b, v4.16b, #8
	ext v14.16b, v4.16b, v5.16b, #8
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	ext v17.16b, v7.16b, v8.16b, #8
	ldr q27, [x0, #1152]
	umull v18.2d, v27.2s, v0.2s
	umull v19.2d, v27.2s, v10.2s
	umull v20.2d, v27.2s, v1.2s
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	umull v23.2d, v27.2s, v12.2s
	umull v24.2d, v27.2s, v3.2s
	umull v25.2d, v27.2s, v13.2s
	umull v26.2d, v27.2s, v4.2s
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	umlal2 v21.2d, v27.4s, v10.4s
	umlal2 v22.2d, v27.4s, v1.4s
	umlal2 v23.2d, v27.4s, v11.4s
	umlal2 v24.2d, v27.4s, v2.4s
	umlal2 v25.2d, v27.4s, v12.4s
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	umlal2 v18.2d, v27.4s, v8.4s
	ldr q27, [x0, #1168]
	umlal v20.2d, v27.2s, v0.2s
	umlal v21.2d, v27.2s, v10.2s
	umlal v22.2d, v27.2s, v1.2s
	umlal v23.2d, v27.2s, v11.2s
	umlal v24.2d, v27.2s, v2.2s
	umlal v25.2d, v27.2s, v12.2s
	umlal v26.2d, v27.2s, v3.2s
	umlal2 v21.2d, v27.4s, v9.4s
	umlal2 v22.2d, v27.4s, v0.4s
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	umlal2 v25.2d, v27.4s, v11.4s
	umlal2 v26.2d, v27.4s, v2.4s
	ldr q27, [x0, #1312]
	umlal v18.2d, v27.2s, v8.2s
	umlal v19.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v7.4s
	umlal2 v19.2d, v27.4s, v17.4s
	umlal2 v20.2d, v27.4s, v8.4s
	ldr q27, [x0, #1184]
	umlal v22.2d, v27.2s, v0.2s
	umlal v23.2d, v27.2s, v10.2s
	umlal v24.2d, v27.2s, v1.2s
	umlal v25.2d, v27.2s, v11.2s
	umlal v26.2d, v27.2s, v2.2s
	umlal2 v23.2d, v27.4s, v9.4s
	umlal2 v24.2d, v27.4s, v0.4s
	umlal2 v25.2d, v27.4s, v10.4s
	umlal2 v26.2d, v27.4s, v1.4s
	ldr q27, [x0, #1328]
	umlal v18.2d, v27.2s, v7.2s
	umlal v19.2d, v27.2s, v17.2s
	umlal v20.2d, v27.2s, v8.2s
	umlal v21.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v6.4s
	umlal2 v19.2d, v27.4s, v16.4s
	umlal2 v20.2d, v27.4s, v7.4s
	umlal2 v21.2d, v27.4s, v17.4s
	umlal2 v22.2d, v27.4s, v8.4s
	ldr q27, [x0, #1200]
	umlal v24.2d, v27.2s, v0.2s
	umlal v25.2d, v27.2s, v10.2s
	umlal v26.2d, v27.2s, v1.2s
	umlal2 v25.2d, v27.4s, v9.4s
	umlal2 v26.2d, v27.4s, v0.4s
	ldr q27, [x0, #1344]
	umlal v18.2d, v27.2s, v6.2s
	umlal v19.2d, v27.2s, v16.2s
	umlal v20.2d, v27.2s, v7.2s
	umlal v21.2d, v27.2s, v17.2s
	umlal v22.2d, v27.2s, v8.2s
	umlal v23.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v5.4s
	umlal2 v19.2d, v27.4s, v15.4s
	umlal2 v20.2d, v27.4s, v6.4s
	umlal2 v21.2d, v27.4s, v16.4s
	umlal2 v22.2d, v27.4s, v7.4s
	umlal2 v23.2d, v27.4s, v17.4s
	umlal2 v24.2d, v27.4s, v8.4s
	ldr q27, [x0, #1216]
	umlal v26.2d, v27.2s, v0.2s
	ldr q27, [x0, #1360]
	umlal v18.2d, v27.2s, v5.2s
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	umlal v21.2d, v27.2s, v16.2s
	umlal v22.2d, v27.2s, v7.2s
	umlal v23.2d, v27.2s, v17.2s
	umlal v24.2d, v27.2s, v8.2s
	umlal v25.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v4.4s
	umlal2 v19.2d, v27.4s, v14.4s
	umlal2 v20.2d, v27.4s, v5.4s
	umlal2 v21.2d, v27.4s, v15.4s
	umlal2 v22.2d, v27.4s, v6.4s
	umlal2 v23.2d, v27.4s, v16.4s
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	umlal2 v26.2d, v27.4s, v8.4s
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v4.2s
	umlal v19.2d, v27.2s, v14.2s
	umlal v20.2d, v27.2s, v5.2s
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	umlal v23.2d, v27.2s, v16.2s
	umlal v24.2d, v27.2s, v7.2s
	umlal v25.2d, v27.2s, v17.2s
	umlal v26.2d, v27.2s, v8.2s
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	umlal2 v20.2d, v27.4s, v4.4s
	umlal2 v21.2d, v27.4s, v14.4s
	umlal2 v22.2d, v27.4s, v5.4s
	umlal2 v23.2d, v27.4s, v15.4s
	umlal2 v24.2d, v27.4s, v6.4s
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v3.2s
	umlal v19.2d, v27.2s, v13.2s
	umlal v20.2d, v27.2s, v4.2s
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	umlal v23.2d, v27.2s, v15.2s
	umlal v24.2d, v27.2s, v6.2s
	umlal v25.2d, v27.2s, v16.2s
	umlal v26.2d, v27.2s, v7.2s
	umlal2 v18.2d, v27.4s, v2.4s
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	umlal2 v21.2d, v27.4s, v13.4s
	umlal2 v22.2d, v27.4s, v4.4s
	umlal2 v23.2d, v27.4s, v14.4s
	umlal2 v24.2d, v27.4s, v5.4s
	umlal2 v25.2d, v27.4s, v15.4s
	umlal2 v26.2d, v27.4s, v6.4s
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v2.2s
	umlal v19.2d, v27.2s, v12.2s
	umlal v20.2d, v27.2s, v3.2s
	umlal v21.2d, v27.2s, v13.2s
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	umlal v24.2d, v27.2s, v5.2s
	umlal v25.2d, v27.2s, v15.2s
	umlal v26.2d, v27.2s, v6.2s
	umlal2 v18.2d, v27.4s, v1.4s
	umlal2 v19.2d, v27.4s, v11.4s
	umlal2 v20.2d, v27.4s, v2.4s
	umlal2 v21.2d, v27.4s, v12.4s
	umlal2 v22.2d, v27.4s, v3.4s
	umlal2 v23.2d, v27.4s, v13.4s
	umlal2 v24.2d, v27.4s, v4.4s
	umlal2 v25.2d, v27.4s, v14.4s
	umlal2 v26.2d, v27.4s, v5.4s
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v1.2s
	umlal v19.2d, v27.2s, v11.2s
	umlal v20.2d, v27.2s, v2.2s
	umlal v21.2d, v27.2s, v12.2s
	umlal v22.2d, v27.2s, v3.2s
	umlal v23.2d, v27.2s, v13.2s
	umlal v24.2d, v27.2s, v4.2s
	umlal v25.2d, v27.2s, v14.2s
	umlal v26.2d, v27.2s, v5.2s
	umlal2 v18.2d, v27.4s, v0.4s
	umlal2 v19.2d, v27.4s, v10.4s
	umlal2 v20.2d, v27.4s, v1.4s
	umlal2 v21.2d, v27.4s, v11.4s
	umlal2 v22.2d, v27.4s, v2.4s
	umlal2 v23.2d, v27.4s, v12.4s
	umlal2 v24.2d, v27.4s, v3.4s
	umlal2 v25.2d, v27.4s, v13.4s
	umlal2 v26.2d, v27.4s, v4.4s
	str q18, [x0, #1584]
	str q19, [x0, #1600]
	str q20, [x0, #1616]
	str q21, [x0, #1632]
	str q22, [x0, #1648]
	str q23, [x0, #1664]
	str q24, [x0, #1680]
	str q25, [x0, #1696]
	str q26, [x0, #1712]
	ldr q27, [x0, #1152]
	umull v18.2d, v27.2s, v14.2s
	umull v19.2d, v27.2s, v5.2s
	umull v20.2d, v27.2s, v15.2s
	umull v21.2d, v27.2s, v6.2s
	umull v22.2d, v27.2s, v16.2s
	umull v23.2d, v27.2s, v7.2s
	umull v24.2d, v27.2s, v17.2s
	umull v25.2d, v27.2s, v8.2s
	umull v26.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v13.4s
	umlal2 v19.2d, v27.4s, v4.4s
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	umlal2 v22.2d, v27.4s, v15.4s
	umlal2 v23.2d, v27.4s, v6.4s
	umlal2 v24.2d, v27.4s, v16.4s
	umlal2 v25.2d, v27.4s, v7.4s
	umlal2 v26.2d, v27.4s, v17.4s
	ldr q27, [x0, #1168]
	umlal v18.2d, v27.2s, v13.2s
	umlal v19.2d, v27.2s, v4.2s
	umlal v20.2d, v27.2s, v14.2s
	umlal v21.2d, v27.2s, v5.2s
	umlal v22.2d, v27.2s, v15.2s
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	umlal v25.2d, v27.2s, v7.2s
	umlal v26.2d, v27.2s, v17.2s
	umlal2 v18.2d, v27.4s, v12.4s
	umlal2 v19.2d, v27.4s, v3.4s
	umlal2 v20.2d, v27.4s, v13.4s
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	umlal2 v23.2d, v27.4s, v5.4s
	umlal2 v24.2d, v27.4s, v15.4s
	umlal2 v25.2d, v27.4s, v6.4s
	umlal2 v26.2d, v27.4s, v16.4s
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	umlal v19.2d, v27.2s, v3.2s
	umlal v20.2d, v27.2s, v13.2s
	umlal v21.2d, v27.2s, v4.2s
	umlal v22.2d, v27.2s, v14.2s
	umlal v23.2d, v27.2s, v5.2s
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	umlal v26.2d, v27.2s, v16.2s
	umlal2 v18.2d, v27.4s, v11.4s
	umlal2 v19.2d, v27.4s, v2.4s
	umlal2 v20.2d, v27.4s, v12.4s
	umlal2 v21.2d, v27.4s, v3.4s
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	umlal2 v24.2d, v27.4s, v14.4s
	umlal2 v25.2d, v27.4s, v5.4s
	umlal2 v26.2d, v27.4s, v15.4s
	ldr q27, [x0, #1200]
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	umlal v20.2d, v27.2s, v12.2s
	umlal v21.2d, v27.2s, v3.2s
	umlal v22.2d, v27.2s, v13.2s
	umlal v23.2d, v27.2s, v4.2s
	umlal v24.2d, v27.2s, v14.2s
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	umlal2 v18.2d, v27.4s, v10.4s
	umlal2 v19.2d, v27.4s, v1.4s
	umlal2 v20.2d, v27.4s, v11.4s
	umlal2 v21.2d, v27.4s, v2.4s
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	umlal2 v24.2d, v27.4s, v13.4s
	umlal2 v25.2d, v27.4s, v4.4s
	umlal2 v26.2d, v27.4s, v14.4s
	ldr q27, [x0, #1216]
	umlal v18.2d, v27.2s, v10.2s
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	umlal v21.2d, v27.2s, v2.2s
	umlal v22.2d, v27.2s, v12.2s
	umlal v23.2d, v27.2s, v3.2s
	umlal v24.2d, v27.2s, v13.2s
	umlal v25.2d, v27.2s, v4.2s
	umlal v26.2d, v27.2s, v14.2s
	umlal2 v18.2d, v27.4s, v9.4s
	umlal2 v19.2d, v27.4s, v0.4s
	umlal2 v20.2d, v27.4s, v10.4s
	umlal2 v21.2d, v27.4s, v1.4s
	umlal2 v22.2d, v27.4s, v11.4s
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	umlal2 v25.2d, v27.4s, v3.4s
	umlal2 v26.2d, v27.4s, v13.4s
	ldr q27, [x0, #1232]
	umlal v19.2d, v27.2s, v0.2s
	umlal v20.2d, v27.2s, v10.2s
	umlal v21.2d, v27.2s, v1.2s
	umlal v22.2d, v27.2s, v11.2s
	umlal v23.2d, v27.2s, v2.2s
	umlal v24.2d, v27.2s, v12.2s
	umlal v25.2d, v27.2s, v3.2s
	umlal v26.2d, v27.2s, v13.2s
	umlal2 v20.2d, v27.4s, v9.4s
	umlal2 v21.2d, v27.4s, v0.4s
	umlal2 v22.2d, v27.4s, v10.4s
	umlal2 v23.2d, v27.4s, v1.4s
	umlal2 v24.2d, v27.4s, v11.4s
	umlal2 v25.2d, v27.4s, v2.4s
	umlal2 v26.2d, v27.4s, v12.4s
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v17.4s
	umlal2 v19.2d, v27.4s, v8.4s
	ldr q27, [x0, #1248]
	umlal v21.2d, v27.2s, v0.2s
	umlal v22.2d, v27.2s, v10.2s
	umlal v23.2d, v27.2s, v1.2s
	umlal v24.2d, v27.2s, v11.2s
	umlal v25.2d, v27.2s, v2.2s
	umlal v26.2d, v27.2s, v12.2s
	umlal2 v22.2d, v27.4s, v9.4s
	umlal2 v23.2d, v27.4s, v0.4s
	umlal2 v24.2d, v27.4s, v10.4s
	umlal2 v25.2d, v27.4s, v1.4s
	umlal2 v26.2d, v27.4s, v11.4s
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v17.2s
	umlal v19.2d, v27.2s, v8.2s
	umlal v20.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v16.4s
	umlal2 v19.2d, v27.4s, v7.4s
	umlal2 v20.2d, v27.4s, v17.4s
	umlal2 v21.2d, v27.4s, v8.4s
	ldr q27, [x0, #1264]
	umlal v23.2d, v27.2s, v0.2s
	umlal v24.2d, v27.2s, v10.2s
	umlal v25.2d, v27.2s, v1.2s
	umlal v26.2d, v27.2s, v11.2s
	umlal2 v24.2d, v27.4s, v9.4s
	umlal2 v25.2d, v27.4s, v0.4s
	umlal2 v26.2d, v27.4s, v10.4s
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v16.2s
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	umlal v21.2d, v27.2s, v8.2s
	umlal v22.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v15.4s
	umlal2 v19.2d, v27.4s, v6.4s
	umlal2 v20.2d, v27.4s, v16.4s
	umlal2 v21.2d, v27.4s, v7.4s
	umlal2 v22.2d, v27.4s, v17.4s
	umlal2 v23.2d, v27.4s, v8.4s
	ldr q27, [x0, #1280]
	umlal v25.2d, v27.2s, v0.2s
	umlal v26.2d, v27.2s, v10.2s
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v15.2s
	umlal v19.2d, v27.2s, v6.2s
	umlal v20.2d, v27.2s, v16.2s
	umlal v21.2d, v27.2s, v7.2s
	umlal v22.2d, v27.2s, v17.2s
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v14.4s
	umlal2 v19.2d, v27.4s, v5.4s
	umlal2 v20.2d, v27.4s, v15.4s
	umlal2 v21.2d, v27.4s, v6.4s
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	umlal2 v24.2d, v27.4s, v17.4s
	umlal2 v25.2d, v27.4s, v8.4s
	ldr q0, [x0, #1584]
	ldr q1, [x0, #1600]
	ldr q2, [x0, #1616]
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	ldr q5, [x0, #1664]
	ldr q6, [x0, #1680]
	ldr q7, [x0, #1696]
	ldr q8, [x0, #1712]
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	shl v1.2d, v1.2d, #29
	add v0.2d, v0.2d, v1.2d
	shl v3.2d, v3.2d, #29
	add v2.2d, v2.2d, v3.2d
	shl v5.2d, v5.2d, #29
	add v4.2d, v4.2d, v5.2d
	shl v7.2d, v7.2d, #29
	add v6.2d, v6.2d, v7.2d
	shl v18.2d, v18.2d, #29
	add v8.2d, v8.2d, v18.2d
	shl v20.2d, v20.2d, #29
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	add v21.2d, v21.2d, v22.2d
	shl v24.2d, v24.2d, #29
	add v23.2d, v23.2d, v24.2d
	shl v26.2d, v26.2d, #29
	add v25.2d, v25.2d, v26.2d
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	str q27, [x0, #576]
	str q28, [x0, #720]
	zip1 v27.2d, v4.2d, v6.2d
	zip2 v28.2d, v4.2d, v6.2d
	str q27, [x0, #592]
	str q28, [x0, #736]
	zip1 v27.2d, v8.2d, v19.2d
	zip2 v28.2d, v8.2d, v19.2d
	str q27, [x0, #608]
	str q28, [x0, #752]
	zip1 v27.2d, v21.2d, v23.2d
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #624]
	str q28, [x0, #768]
	zip1 v27.2d, v25.2d, v25.2d
	zip2 v28.2d, v25.2d, v25.2d
	str q27, [x0, #640]
	str q28, [x0, #784]
	ldr q9, [x0, #720]
	ldr q12, [x0, #1728]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #288]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #432]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #304]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #448]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #320]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #464]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #336]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #480]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #352]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #496]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #720]
	ldr q12, [x0, #1728]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #288]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #720]
	ldr q12, [x0, #1728]
	add v10.2d, v10.2d, v12.2d
	ldr q12, [x0, #288]
	sub v10.2d, v10.2d, v12.2d
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #304]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #736]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #304]
	sub v10.2d, v10.2d, v12.2d
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #320]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #752]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #320]
	sub v10.2d, v10.2d, v12.2d
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #336]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #768]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #336]
	sub v10.2d, v10.2d, v12.2d
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #352]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #784]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #352]
	sub v10.2d, v10.2d, v12.2d
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	mul x25, x1, x10
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	umulh x26, x1, x10
	ext v11.16b, v1.16b, v2.16b, #8
	stp x25, x26, [x0, #0]
	ext v12.16b, v2.16b, v3.16b, #8
	mul x16, x2, x11
	ext v13.16b, v3.16b, v4.16b, #8
	umulh x17, x2, x11
	ext v14.16b, v4.16b, v5.16b, #8
	stp x16, x17, [x0, #16]
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	adds x25, x25, x16
	ext v17.16b, v7.16b, v8.16b, #8
	adc x26, x26, x17
	ldr q27, [x0, #1152]
	mul x16, x3, x12
	umull v18.2d, v27.2s, v0.2s
	umulh x17, x3, x12
	umull v19.2d, v27.2s, v10.2s
	stp x16, x17, [x0, #32]
	umull v20.2d, v27.2s, v1.2s
	adds x25, x25, x16
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	adc x26, x26, x17
	umull v23.2d, v27.2s, v12.2s
	mul x16, x4, x13
	umull v24.2d, v27.2s, v3.2s
	umulh x17, x4, x13
	umull v25.2d, v27.2s, v13.2s
	stp x16, x17, [x0, #48]
	umull v26.2d, v27.2s, v4.2s
	adds x25, x25, x16
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	adc x26, x26, x17
	umlal2 v21.2d, v27.4s, v10.4s
	mul x16, x5, x14
	umlal2 v22.2d, v27.4s, v1.4s
	umulh x17, x5, x14
	umlal2 v23.2d, v27.4s, v11.4s
	stp x16, x17, [x0, #64]
	umlal2 v24.2d, v27.4s, v2.4s
	adds x25, x25, x16
	umlal2 v25.2d, v27.4s, v12.4s
	adc x26, x26, x17
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	mul x16, x6, x15
	umlal2 v18.2d, v27.4s, v8.4s
	umulh x17, x6, x15
	ldr q27, [x0, #1168]
	stp x16, x17, [x0, #80]
	umlal v20.2d, v27.2s, v0.2s
	adds x25, x25, x16
	umlal v21.2d, v27.2s, v10.2s
	adc x26, x26, x17
	umlal v22.2d, v27.2s, v1.2s
	mul x16, x7, x19
	umlal v23.2d, v27.2s, v11.2s
	umlal v24.2d, v27.2s, v2.2s
	umulh x17, x7, x19
	umlal v25.2d, v27.2s, v12.2s
	stp x16, x17, [x0, #96]
	umlal v26.2d, v27.2s, v3.2s
	adds x25, x25, x16
	umlal2 v21.2d, v27.4s, v9.4s
	adc x26, x26, x17
	umlal2 v22.2d, v27.4s, v0.4s
	mul x16, x8, x20
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	umulh x17, x8, x20
	umlal2 v25.2d, v27.4s, v11.4s
	stp x16, x17, [x0, #112]
	umlal2 v26.2d, v27.4s, v2.4s
	adds x25, x25, x16
	ldr q27, [x0, #1312]
	adc x26, x26, x17
	umlal v18.2d, v27.2s, v8.2s
	mul x16, x9, x21
	umlal v19.2d, v27.2s, v9.2s
	umulh x17, x9, x21
	umlal2 v18.2d, v27.4s, v7.4s
	umlal2 v19.2d, v27.4s, v17.4s
	stp x16, x17, [x0, #128]
	umlal2 v20.2d, v27.4s, v8.4s
	adds x25, x25, x16
	ldr q27, [x0, #1184]
	adc x26, x26, x17
	umlal v22.2d, v27.2s, v0.2s
	adds x25, x25, x25
	umlal v23.2d, v27.2s, v10.2s
	adc x26, x26, x26
	umlal v24.2d, v27.2s, v1.2s
	ldp x16, x17, [x0, #0]
	umlal v25.2d, v27.2s, v11.2s
	umlal v26.2d, v27.2s, v2.2s
	subs x25, x25, x16
	umlal2 v23.2d, v27.4s, v9.4s
	sbc x26, x26, x17
	umlal2 v24.2d, v27.4s, v0.4s
	stp x25, x26, [x0, #144]
	umlal2 v25.2d, v27.4s, v10.4s
	ldp x16, x17, [x0, #16]
	umlal2 v26.2d, v27.4s, v1.4s
	subs x25, x25, x16
	ldr q27, [x0, #1328]
	umlal v18.2d, v27.2s, v7.2s
	sbc x26, x26, x17
	umlal v19.2d, v27.2s, v17.2s
	stp x25, x26, [x0, #160]
	umlal v20.2d, v27.2s, v8.2s
	ldp x16, x17, [x0, #32]
	umlal v21.2d, v27.2s, v9.2s
	subs x25, x25, x16
	umlal2 v18.2d, v27.4s, v6.4s
	sbc x26, x26, x17
	umlal2 v19.2d, v27.4s, v16.4s
	stp x25, x26, [x0, #176]
	umlal2 v20.2d, v27.4s, v7.4s
	umlal2 v21.2d, v27.4s, v17.4s
	ldp x16, x17, [x0, #48]
	umlal2 v22.2d, v27.4s, v8.4s
	subs x25, x25, x16
	ldr q27, [x0, #1200]
	sbc x26, x26, x17
	umlal v24.2d, v27.2s, v0.2s
	stp x25, x26, [x0, #192]
	umlal v25.2d, v27.2s, v10.2s
	ldp x16, x17, [x0, #64]
	umlal v26.2d, v27.2s, v1.2s
	subs x25, x25, x16
	umlal2 v25.2d, v27.4s, v9.4s
	umlal2 v26.2d, v27.4s, v0.4s
	sbc x26, x26, x17
	ldr q27, [x0, #1344]
	stp x25, x26, [x0, #208]
	umlal v18.2d, v27.2s, v6.2s
	ldp x16, x17, [x0, #80]
	umlal v19.2d, v27.2s, v16.2s
	subs x25, x25, x16
	umlal v20.2d, v27.2s, v7.2s
	sbc x26, x26, x17
	umlal v21.2d, v27.2s, v17.2s
	umlal v22.2d, v27.2s, v8.2s
	stp x25, x26, [x0, #224]
	umlal v23.2d, v27.2s, v9.2s
	ldp x16, x17, [x0, #96]
	umlal2 v18.2d, v27.4s, v5.4s
	subs x25, x25, x16
	umlal2 v19.2d, v27.4s, v15.4s
	sbc x26, x26, x17
	umlal2 v20.2d, v27.4s, v6.4s
	stp x25, x26, [x0, #240]
	umlal2 v21.2d, v27.4s, v16.4s
	ldp x16, x17, [x0, #112]
	umlal2 v22.2d, v27.4s, v7.4s
	umlal2 v23.2d, v27.4s, v17.4s
	subs x25, x25, x16
	umlal2 v24.2d, v27.4s, v8.4s
	sbc x26, x26, x17
	ldr q27, [x0, #1216]
	stp x25, x26, [x0, #256]
	umlal v26.2d, v27.2s, v0.2s
	ldp x16, x17, [x0, #128]
	ldr q27, [x0, #1360]
	subs x25, x25, x16
	umlal v18.2d, v27.2s, v5.2s
	sbc x26, x26, x17
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	stp x25, x26, [x0, #272]
	umlal v21.2d, v27.2s, v16.2s
	ldp x22, x23, [x0, #0]
	umlal v22.2d, v27.2s, v7.2s
	add x16, x2, x9
	umlal v23.2d, v27.2s, v17.2s
	add x17, x11, x21
	umlal v24.2d, v27.2s, v8.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v19.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v20.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v15.4s
	add x16, x3, x8
	umlal2 v22.2d, v27.4s, v6.4s
	add x17, x12, x20
	umlal2 v23.2d, v27.4s, v16.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	umulh x17, x16, x17
	umlal2 v26.2d, v27.4s, v8.4s
	adds x22, x22, x24
	ldr q27, [x0, #1376]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v4.2s
	add x16, x4, x7
	umlal v19.2d, v27.2s, v14.2s
	add x17, x13, x19
	umlal v20.2d, v27.2s, v5.2s
	mul x24, x16, x17
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal v23.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v17.2s
	add x16, x5, x6
	umlal v26.2d, v27.2s, v8.2s
	add x17, x14, x15
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v20.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v21.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v22.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v23.2d, v27.4s, v15.4s
	extr x23, x23, x22, #63
	umlal2 v24.2d, v27.4s, v6.4s
	lsl x22, x22, #1
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	ldp x16, x17, [x0, #144]
	ldr q27, [x0, #1392]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v3.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v13.2s
	and x16, x22, x28
	umlal v20.2d, v27.2s, v4.2s
	extr x25, x23, x22, #58
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	str x16, [x27, #0]
	umlal v23.2d, v27.2s, v15.2s
	lsr x26, x23, #58
	umlal v24.2d, v27.2s, v6.2s
	ldp x22, x23, [x0, #80]
	umlal v25.2d, v27.2s, v16.2s
	extr x23, x23, x22, #63
	umlal v26.2d, v27.2s, v7.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v2.4s
	add x16, x3, x9
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	add x17, x12, x21
	umlal2 v21.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v15.4s
	add x16, x4, x8
	umlal2 v26.2d, v27.4s, v6.4s
	ldr q27, [x0, #1408]
	add x17, x13, x20
	umlal v18.2d, v27.2s, v2.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v12.2s
	umulh x17, x16, x17
	umlal v20.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v13.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	add x16, x5, x7
	umlal v24.2d, v27.2s, v5.2s
	add x17, x14, x19
	umlal v25.2d, v27.2s, v15.2s
	mul x24, x16, x17
	umlal v26.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal2 v18.2d, v27.4s, v1.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v11.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v2.4s
	umlal2 v21.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	umlal2 v22.2d, v27.4s, v3.4s
	lsl x22, x22, #1
	umlal2 v23.2d, v27.4s, v13.4s
	add x16, x1, x2
	umlal2 v24.2d, v27.4s, v4.4s
	add x17, x10, x11
	umlal2 v25.2d, v27.4s, v14.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v5.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v1.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v11.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v2.2s
	ldp x16, x17, [x0, #160]
	umlal v21.2d, v27.2s, v12.2s
	subs x22, x22, x16
	umlal v22.2d, v27.2s, v3.2s
	sbc x23, x23, x17
	umlal v23.2d, v27.2s, v13.2s
	umlal v24.2d, v27.2s, v4.2s
	adds x22, x22, x25
	umlal v25.2d, v27.2s, v14.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v5.2s
	and x16, x22, x28
	umlal2 v18.2d, v27.4s, v0.4s
	extr x25, x23, x22, #58
	umlal2 v19.2d, v27.4s, v10.4s
	str x16, [x27, #8]
	umlal2 v20.2d, v27.4s, v1.4s
	lsr x26, x23, #58
	umlal2 v21.2d, v27.4s, v11.4s
	umlal2 v22.2d, v27.4s, v2.4s
	ldp x22, x23, [x0, #16]
	umlal2 v23.2d, v27.4s, v12.4s
	add x16, x4, x9
	umlal2 v24.2d, v27.4s, v3.4s
	add x17, x13, x21
	umlal2 v25.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	str q18, [x0, #1584]
	adds x22, x22, x24
	str q19, [x0, #1600]
	str q20, [x0, #1616]
	adc x23, x23, x17
	str q21, [x0, #1632]
	add x16, x5, x8
	str q22, [x0, #1648]
	add x17, x14, x20
	str q23, [x0, #1664]
	mul x24, x16, x17
	str q24, [x0, #1680]
	umulh x17, x16, x17
	str q25, [x0, #1696]
	str q26, [x0, #1712]
	adds x22, x22, x24
	ldr q27, [x0, #1152]
	adc x23, x23, x17
	umull v18.2d, v27.2s, v14.2s
	add x16, x6, x7
	umull v19.2d, v27.2s, v5.2s
	add x17, x15, x19
	umull v20.2d, v27.2s, v15.2s
	mul x24, x16, x17
	umull v21.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umull v22.2d, v27.2s, v16.2s
	umull v23.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umull v24.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umull v25.2d, v27.2s, v8.2s
	extr x23, x23, x22, #63
	umull v26.2d, v27.2s, v9.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v13.4s
	add x16, x1, x3
	umlal2 v19.2d, v27.4s, v4.4s
	add x17, x10, x12
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v15.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v6.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v16.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v7.4s
	ldp x16, x17, [x0, #176]
	umlal2 v26.2d, v27.4s, v17.4s
	ldr q27, [x0, #1168]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v13.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v4.2s
	adds x22, x22, x25
	umlal v20.2d, v27.2s, v14.2s
	adc x23, x23, x26
	umlal v21.2d, v27.2s, v5.2s
	and x16, x22, x28
	umlal v22.2d, v27.2s, v15.2s
	extr x25, x23, x22, #58
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	str x16, [x27, #16]
	umlal v25.2d, v27.2s, v7.2s
	lsr x26, x23, #58
	umlal v26.2d, v27.2s, v17.2s
	ldp x22, x23, [x0, #96]
	umlal2 v18.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	umlal2 v19.2d, v27.4s, v3.4s
	lsl x22, x22, #1
	umlal2 v20.2d, v27.4s, v13.4s
	add x16, x5, x9
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	add x17, x14, x21
	umlal2 v23.2d, v27.4s, v5.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v15.4s
	umulh x17, x16, x17
	umlal2 v25.2d, v27.4s, v6.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v16.4s
	adc x23, x23, x17
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	add x16, x6, x8
	umlal v19.2d, v27.2s, v3.2s
	add x17, x15, x20
	umlal v20.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v21.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	umlal v22.2d, v27.2s, v14.2s
	adds x22, x22, x24
	umlal v23.2d, v27.2s, v5.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	extr x23, x23, x22, #63
	umlal v26.2d, v27.2s, v16.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v11.4s
	add x16, x1, x4
	umlal2 v19.2d, v27.4s, v2.4s
	add x17, x10, x13
	umlal2 v20.2d, v27.4s, v12.4s
	mul x24, x16, x17
	umlal2 v21.2d, v27.4s, v3.4s
	umulh x17, x16, x17
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v14.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v5.4s
	add x16, x2, x3
	umlal2 v26.2d, v27.4s, v15.4s
	add x17, x11, x12
	ldr q27, [x0, #1200]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	umulh x17, x16, x17
	umlal v20.2d, v27.2s, v12.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v3.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v13.2s
	ldp x16, x17, [x0, #192]
	umlal v23.2d, v27.2s, v4.2s
	subs x22, x22, x16
	umlal v24.2d, v27.2s, v14.2s
	sbc x23, x23, x17
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	adds x22, x22, x25
	umlal2 v18.2d, v27.4s, v10.4s
	adc x23, x23, x26
	umlal2 v19.2d, v27.4s, v1.4s
	and x16, x22, x28
	umlal2 v20.2d, v27.4s, v11.4s
	extr x25, x23, x22, #58
	umlal2 v21.2d, v27.4s, v2.4s
	str x16, [x27, #24]
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	lsr x26, x23, #58
	umlal2 v24.2d, v27.4s, v13.4s
	ldp x22, x23, [x0, #32]
	umlal2 v25.2d, v27.4s, v4.4s
	add x16, x6, x9
	umlal2 v26.2d, v27.4s, v14.4s
	add x17, x15, x21
	ldr q27, [x0, #1216]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v10.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v2.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v12.2s
	add x16, x7, x8
	umlal v23.2d, v27.2s, v3.2s
	add x17, x19, x20
	umlal v24.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	umlal v26.2d, v27.2s, v14.2s
	umlal2 v18.2d, v27.4s, v9.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v10.4s
	extr x23, x23, x22, #63
	umlal2 v21.2d, v27.4s, v1.4s
	lsl x22, x22, #1
	umlal2 v22.2d, v27.4s, v11.4s
	add x16, x1, x5
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	add x17, x10, x14
	umlal2 v25.2d, v27.4s, v3.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v13.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1232]
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v0.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v10.2s
	add x16, x2, x4
	umlal v21.2d, v27.2s, v1.2s
	umlal v22.2d, v27.2s, v11.2s
	add x17, x11, x13
	umlal v23.2d, v27.2s, v2.2s
	mul x24, x16, x17
	umlal v24.2d, v27.2s, v12.2s
	umulh x17, x16, x17
	umlal v25.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v26.2d, v27.2s, v13.2s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v9.4s
	ldp x16, x17, [x0, #208]
	umlal2 v21.2d, v27.4s, v0.4s
	umlal2 v22.2d, v27.4s, v10.4s
	subs x22, x22, x16
	umlal2 v23.2d, v27.4s, v1.4s
	sbc x23, x23, x17
	umlal2 v24.2d, v27.4s, v11.4s
	adds x22, x22, x25
	umlal2 v25.2d, v27.4s, v2.4s
	adc x23, x23, x26
	umlal2 v26.2d, v27.4s, v12.4s
	and x16, x22, x28
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v9.2s
	extr x25, x23, x22, #58
	umlal2 v18.2d, v27.4s, v17.4s
	str x16, [x27, #32]
	umlal2 v19.2d, v27.4s, v8.4s
	lsr x26, x23, #58
	ldr q27, [x0, #1248]
	ldp x22, x23, [x0, #112]
	umlal v21.2d, v27.2s, v0.2s
	extr x23, x23, x22, #63
	umlal v22.2d, v27.2s, v10.2s
	lsl x22, x22, #1
	umlal v23.2d, v27.2s, v1.2s
	umlal v24.2d, v27.2s, v11.2s
	add x16, x7, x9
	umlal v25.2d, v27.2s, v2.2s
	add x17, x19, x21
	umlal v26.2d, v27.2s, v12.2s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v9.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v0.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v10.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v1.4s
	umlal2 v26.2d, v27.4s, v11.4s
	extr x23, x23, x22, #63
	ldr q27, [x0, #1392]
	lsl x22, x22, #1
	umlal v18.2d, v27.2s, v17.2s
	add x16, x1, x6
	umlal v19.2d, v27.2s, v8.2s
	add x17, x10, x15
	umlal v20.2d, v27.2s, v9.2s
	mul x24, x16, x17
	umlal2 v18.2d, v27.4s, v16.4s
	umlal2 v19.2d, v27.4s, v7.4s
	umulh x17, x16, x17
	umlal2 v20.2d, v27.4s, v17.4s
	adds x22, x22, x24
	umlal2 v21.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #1264]
	add x16, x2, x5
	umlal v23.2d, v27.2s, v0.2s
	add x17, x11, x14
	umlal v24.2d, v27.2s, v10.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v1.2s
	umlal v26.2d, v27.2s, v11.2s
	umulh x17, x16, x17
	umlal2 v24.2d, v27.4s, v9.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v10.4s
	add x16, x3, x4
	ldr q27, [x0, #1408]
	add x17, x12, x13
	umlal v18.2d, v27.2s, v16.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v21.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v15.4s
	ldp x16, x17, [x0, #224]
	umlal2 v19.2d, v27.4s, v6.4s
	subs x22, x22, x16
	umlal2 v20.2d, v27.4s, v16.4s
	umlal2 v21.2d, v27.4s, v7.4s
	sbc x23, x23, x17
	umlal2 v22.2d, v27.4s, v17.4s
	adds x22, x22, x25
	umlal2 v23.2d, v27.4s, v8.4s
	adc x23, x23, x26
	ldr q27, [x0, #1280]
	and x16, x22, x28
	umlal v25.2d, v27.2s, v0.2s
	extr x25, x23, x22, #58
	umlal v26.2d, v27.2s, v10.2s
	str x16, [x27, #40]
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v15.2s
	ldp x22, x23, [x0, #48]
	umlal v19.2d, v27.2s, v6.2s
	add x16, x8, x9
	umlal v20.2d, v27.2s, v16.2s
	add x17, x20, x21
	umlal v21.2d, v27.2s, v7.2s
	mul x24, x16, x17
	umlal v22.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v14.4s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v5.4s
	extr x23, x23, x22, #63
	umlal2 v20.2d, v27.4s, v15.4s
	lsl x22, x22, #1
	umlal2 v21.2d, v27.4s, v6.4s
	add x16, x1, x7
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	add x17, x10, x19
	umlal2 v24.2d, v27.4s, v17.4s
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v8.4s
	umulh x17, x16, x17
	ldr q0, [x0, #1584]
	adds x22, x22, x24
	ldr q1, [x0, #1600]
	adc x23, x23, x17
	ldr q2, [x0, #1616]
	add x16, x2, x6
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	add x17, x11, x15
	ldr q5, [x0, #1664]
	mul x24, x16, x17
	ldr q6, [x0, #1680]
	umulh x17, x16, x17
	ldr q7, [x0, #1696]
	adds x22, x22, x24
	ldr q8, [x0, #1712]
	adc x23, x23, x17
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	add x16, x3, x5
	and v26.16b, v26.16b, v31.16b
	add x17, x12, x14
	usra v26.2d, v25.2d, #29
	mul x24, x16, x17
	and v25.16b, v25.16b, v31.16b
	umulh x17, x16, x17
	usra v25.2d, v24.2d, #29
	adds x22, x22, x24
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	ldp x16, x17, [x0, #240]
	usra v23.2d, v22.2d, #29
	subs x22, x22, x16
	and v22.16b, v22.16b, v31.16b
	sbc x23, x23, x17
	usra v22.2d, v21.2d, #29
	adds x22, x22, x25
	and v21.16b, v21.16b, v31.16b
	adc x23, x23, x26
	usra v21.2d, v20.2d, #29
	and x16, x22, x28
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	extr x25, x23, x22, #58
	and v19.16b, v19.16b, v31.16b
	str x16, [x27, #48]
	usra v19.2d, v18.2d, #29
	lsr x26, x23, #58
	and v18.16b, v18.16b, v31.16b
	ldp x22, x23, [x0, #128]
	usra v18.2d, v8.2d, #29
	extr x23, x23, x22, #63
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	lsl x22, x22, #1
	and v7.16b, v7.16b, v31.16b
	extr x23, x23, x22, #63
	usra v7.2d, v6.2d, #29
	lsl x22, x22, #1
	and v6.16b, v6.16b, v31.16b
	add x16, x1, x8
	usra v6.2d, v5.2d, #29
	add x17, x10, x20
	and v5.16b, v5.16b, v31.16b
	mul x24, x16, x17
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	umulh x17, x16, x17
	usra v4.2d, v3.2d, #29
	adds x22, x22, x24
	and v3.16b, v3.16b, v31.16b
	adc x23, x23, x17
	usra v3.2d, v2.2d, #29
	add x16, x2, x7
	and v2.16b, v2.16b, v31.16b
	add x17, x11, x19
	usra v2.2d, v1.2d, #29
	mul x24, x16, x17
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	umulh x17, x16, x17
	and v0.16b, v0.16b, v31.16b
	adds x22, x22, x24
	add v0.2d, v0.2d, v27.2d
	adc x23, x23, x17
	ushr v27.2d, v26.2d, #29
	add x16, x3, x6
	shl v27.2d, v27.2d, #1
	add x17, x12, x15
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	mul x24, x16, x17
	and v25.16b, v25.16b, v31.16b
	umulh x17, x16, x17
	usra v25.2d, v24.2d, #29
	adds x22, x22, x24
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	add x16, x4, x5
	and v23.16b, v23.16b, v31.16b
	add x17, x13, x14
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	mul x24, x16, x17
	usra v22.2d, v21.2d, #29
	umulh x17, x16, x17
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	usra v21.2d, v20.2d, #29
	adc x23, x23, x17
	and v20.16b, v20.16b, v31.16b
	ldp x16, x17, [x0, #256]
	usra v20.2d, v19.2d, #29
	subs x22, x22, x16
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	sbc x23, x23, x17
	and v18.16b, v18.16b, v31.16b
	adds x22, x22, x25
	usra v18.2d, v8.2d, #29
	adc x23, x23, x26
	and v8.16b, v8.16b, v31.16b
	and x16, x22, x28
	usra v8.2d, v7.2d, #29
	extr x25, x23, x22, #58
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	str x16, [x27, #56]
	and v6.16b, v6.16b, v31.16b
	lsr x26, x23, #58
	usra v6.2d, v5.2d, #29
	ldp x22, x23, [x0, #64]
	and v5.16b, v5.16b, v31.16b
	extr x23, x23, x22, #63
	usra v5.2d, v4.2d, #29
	lsl x22, x22, #1
	and v4.16b, v4.16b, v31.16b
	add x16, x1, x9
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	add x17, x10, x21
	usra v3.2d, v2.2d, #29
	mul x24, x16, x17
	and v2.16b, v2.16b, v31.16b
	umulh x17, x16, x17
	usra v2.2d, v1.2d, #29
	adds x22, x22, x24
	and v1.16b, v1.16b, v31.16b
	adc x23, x23, x17
	usra v1.2d, v0.2d, #29
	add x16, x2, x8
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	add x17, x11, x20
	shl v1.2d, v1.2d, #29
	mul x24, x16, x17
	add v0.2d, v0.2d, v1.2d
	umulh x17, x16, x17
	shl v3.2d, v3.2d, #29
	adds x22, x22, x24
	add v2.2d, v2.2d, v3.2d
	adc x23, x23, x17
	shl v5.2d, v5.2d, #29
	add v4.2d, v4.2d, v5.2d
	add x16, x3, x7
	shl v7.2d, v7.2d, #29
	add x17, x12, x19
	add v6.2d, v6.2d, v7.2d
	mul x24, x16, x17
	shl v18.2d, v18.2d, #29
	umulh x17, x16, x17
	add v8.2d, v8.2d, v18.2d
	adds x22, x22, x24
	shl v20.2d, v20.2d, #29
	adc x23, x23, x17
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	add x16, x4, x6
	add v21.2d, v21.2d, v22.2d
	add x17, x13, x15
	shl v24.2d, v24.2d, #29
	mul x24, x16, x17
	add v23.2d, v23.2d, v24.2d
	umulh x17, x16, x17
	shl v26.2d, v26.2d, #29
	adds x22, x22, x24
	add v25.2d, v25.2d, v26.2d
	adc x23, x23, x17
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	ldp x16, x17, [x0, #272]
	str q27, [x0, #576]
	subs x22, x22, x16
	str q28, [x0, #432]
	sbc x23, x23, x17
	zip1 v27.2d, v4.2d, v6.2d
	adds x22, x22, x25
	zip2 v28.2d, v4.2d, v6.2d
	adc x23, x23, x26
	str q27, [x0, #592]
	str q28, [x0, #448]
	and x16, x22, x28
	zip1 v27.2d, v8.2d, v19.2d
	extr x25, x23, x22, #58
	zip2 v28.2d, v8.2d, v19.2d
	str x16, [x27, #64]
	str q27, [x0, #608]
	lsr x26, x23, #58
	str q28, [x0, #464]
	ldp x16, x17, [x27, #0]
	zip1 v27.2d, v21.2d, v23.2d
	extr x26, x26, x25, #57
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #624]
	lsl x25, x25, #1
	str q28, [x0, #480]
	and x25, x25, x28
	zip1 v27.2d, v25.2d, v25.2d
	add x16, x16, x25
	zip2 v28.2d, v25.2d, v25.2d
	add x17, x17, x26
	str q27, [x0, #640]
	stp x16, x17, [x27, #0]
	str q28, [x0, #496]
	ldr q9, [x0, #720]
	ldr q12, [x0, #1728]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #288]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #288]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #304]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #304]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #320]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #320]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #336]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #336]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #352]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #352]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #576]
	ldr q10, [x0, #576]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #592]
	ldr q10, [x0, #592]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #608]
	ldr q10, [x0, #608]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #624]
	ldr q10, [x0, #624]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #640]
	ldr q10, [x0, #640]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	ext v11.16b, v1.16b, v2.16b, #8
	ext v12.16b, v2.16b, v3.16b, #8
	ext v13.16b, v3.16b, v4.16b, #8
	ext v14.16b, v4.16b, v5.16b, #8
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	ext v17.16b, v7.16b, v8.16b, #8
	ldr q27, [x0, #1152]
	umull v18.2d, v27.2s, v0.2s
	umull v19.2d, v27.2s, v10.2s
	umull v20.2d, v27.2s, v1.2s
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	umull v23.2d, v27.2s, v12.2s
	umull v24.2d, v27.2s, v3.2s
	umull v25.2d, v27.2s, v13.2s
	umull v26.2d, v27.2s, v4.2s
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	umlal2 v21.2d, v27.4s, v10.4s
	umlal2 v22.2d, v27.4s, v1.4s
	umlal2 v23.2d, v27.4s, v11.4s
	umlal2 v24.2d, v27.4s, v2.4s
	umlal2 v25.2d, v27.4s, v12.4s
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	umlal2 v18.2d, v27.4s, v8.4s
	ldr q27, [x0, #1168]
	umlal v20.2d, v27.2s, v0.2s
	umlal v21.2d, v27.2s, v10.2s
	umlal v22.2d, v27.2s, v1.2s
	umlal v23.2d, v27.2s, v11.2s
	umlal v24.2d, v27.2s, v2.2s
	umlal v25.2d, v27.2s, v12.2s
	umlal v26.2d, v27.2s, v3.2s
	umlal2 v21.2d, v27.4s, v9.4s
	umlal2 v22.2d, v27.4s, v0.4s
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	umlal2 v25.2d, v27.4s, v11.4s
	umlal2 v26.2d, v27.4s, v2.4s
	ldr q27, [x0, #1312]
	umlal v18.2d, v27.2s, v8.2s
	umlal v19.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v7.4s
	umlal2 v19.2d, v27.4s, v17.4s
	umlal2 v20.2d, v27.4s, v8.4s
	ldr q27, [x0, #1184]
	umlal v22.2d, v27.2s, v0.2s
	umlal v23.2d, v27.2s, v10.2s
	umlal v24.2d, v27.2s, v1.2s
	umlal v25.2d, v27.2s, v11.2s
	umlal v26.2d, v27.2s, v2.2s
	umlal2 v23.2d, v27.4s, v9.4s
	umlal2 v24.2d, v27.4s, v0.4s
	umlal2 v25.2d, v27.4s, v10.4s
	umlal2 v26.2d, v27.4s, v1.4s
	ldr q27, [x0, #1328]
	umlal v18.2d, v27.2s, v7.2s
	umlal v19.2d, v27.2s, v17.2s
	umlal v20.2d, v27.2s, v8.2s
	umlal v21.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v6.4s
	umlal2 v19.2d, v27.4s, v16.4s
	umlal2 v20.2d, v27.4s, v7.4s
	umlal2 v21.2d, v27.4s, v17.4s
	umlal2 v22.2d, v27.4s, v8.4s
	ldr q27, [x0, #1200]
	umlal v24.2d, v27.2s, v0.2s
	umlal v25.2d, v27.2s, v10.2s
	umlal v26.2d, v27.2s, v1.2s
	umlal2 v25.2d, v27.4s, v9.4s
	umlal2 v26.2d, v27.4s, v0.4s
	ldr q27, [x0, #1344]
	umlal v18.2d, v27.2s, v6.2s
	umlal v19.2d, v27.2s, v16.2s
	umlal v20.2d, v27.2s, v7.2s
	umlal v21.2d, v27.2s, v17.2s
	umlal v22.2d, v27.2s, v8.2s
	umlal v23.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v5.4s
	umlal2 v19.2d, v27.4s, v15.4s
	umlal2 v20.2d, v27.4s, v6.4s
	umlal2 v21.2d, v27.4s, v16.4s
	umlal2 v22.2d, v27.4s, v7.4s
	umlal2 v23.2d, v27.4s, v17.4s
	umlal2 v24.2d, v27.4s, v8.4s
	ldr q27, [x0, #1216]
	umlal v26.2d, v27.2s, v0.2s
	ldr q27, [x0, #1360]
	umlal v18.2d, v27.2s, v5.2s
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	umlal v21.2d, v27.2s, v16.2s
	umlal v22.2d, v27.2s, v7.2s
	umlal v23.2d, v27.2s, v17.2s
	umlal v24.2d, v27.2s, v8.2s
	umlal v25.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v4.4s
	umlal2 v19.2d, v27.4s, v14.4s
	umlal2 v20.2d, v27.4s, v5.4s
	umlal2 v21.2d, v27.4s, v15.4s
	umlal2 v22.2d, v27.4s, v6.4s
	umlal2 v23.2d, v27.4s, v16.4s
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	umlal2 v26.2d, v27.4s, v8.4s
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v4.2s
	umlal v19.2d, v27.2s, v14.2s
	umlal v20.2d, v27.2s, v5.2s
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	umlal v23.2d, v27.2s, v16.2s
	umlal v24.2d, v27.2s, v7.2s
	umlal v25.2d, v27.2s, v17.2s
	umlal v26.2d, v27.2s, v8.2s
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	umlal2 v20.2d, v27.4s, v4.4s
	umlal2 v21.2d, v27.4s, v14.4s
	umlal2 v22.2d, v27.4s, v5.4s
	umlal2 v23.2d, v27.4s, v15.4s
	umlal2 v24.2d, v27.4s, v6.4s
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v3.2s
	umlal v19.2d, v27.2s, v13.2s
	umlal v20.2d, v27.2s, v4.2s
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	umlal v23.2d, v27.2s, v15.2s
	umlal v24.2d, v27.2s, v6.2s
	umlal v25.2d, v27.2s, v16.2s
	umlal v26.2d, v27.2s, v7.2s
	umlal2 v18.2d, v27.4s, v2.4s
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	umlal2 v21.2d, v27.4s, v13.4s
	umlal2 v22.2d, v27.4s, v4.4s
	umlal2 v23.2d, v27.4s, v14.4s
	umlal2 v24.2d, v27.4s, v5.4s
	umlal2 v25.2d, v27.4s, v15.4s
	umlal2 v26.2d, v27.4s, v6.4s
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v2.2s
	umlal v19.2d, v27.2s, v12.2s
	umlal v20.2d, v27.2s, v3.2s
	umlal v21.2d, v27.2s, v13.2s
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	umlal v24.2d, v27.2s, v5.2s
	umlal v25.2d, v27.2s, v15.2s
	umlal v26.2d, v27.2s, v6.2s
	umlal2 v18.2d, v27.4s, v1.4s
	umlal2 v19.2d, v27.4s, v11.4s
	umlal2 v20.2d, v27.4s, v2.4s
	umlal2 v21.2d, v27.4s, v12.4s
	umlal2 v22.2d, v27.4s, v3.4s
	umlal2 v23.2d, v27.4s, v13.4s
	umlal2 v24.2d, v27.4s, v4.4s
	umlal2 v25.2d, v27.4s, v14.4s
	umlal2 v26.2d, v27.4s, v5.4s
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v1.2s
	umlal v19.2d, v27.2s, v11.2s
	umlal v20.2d, v27.2s, v2.2s
	umlal v21.2d, v27.2s, v12.2s
	umlal v22.2d, v27.2s, v3.2s
	umlal v23.2d, v27.2s, v13.2s
	umlal v24.2d, v27.2s, v4.2s
	umlal v25.2d, v27.2s, v14.2s
	umlal v26.2d, v27.2s, v5.2s
	umlal2 v18.2d, v27.4s, v0.4s
	umlal2 v19.2d, v27.4s, v10.4s
	umlal2 v20.2d, v27.4s, v1.4s
	umlal2 v21.2d, v27.4s, v11.4s
	umlal2 v22.2d, v27.4s, v2.4s
	umlal2 v23.2d, v27.4s, v12.4s
	umlal2 v24.2d, v27.4s, v3.4s
	umlal2 v25.2d, v27.4s, v13.4s
	umlal2 v26.2d, v27.4s, v4.4s
	str q18, [x0, #1584]
	str q19, [x0, #1600]
	str q20, [x0, #1616]
	str q21, [x0, #1632]
	str q22, [x0, #1648]
	str q23, [x0, #1664]
	str q24, [x0, #1680]
	str q25, [x0, #1696]
	str q26, [x0, #1712]
	ldr q27, [x0, #1152]
	umull v18.2d, v27.2s, v14.2s
	umull v19.2d, v27.2s, v5.2s
	umull v20.2d, v27.2s, v15.2s
	umull v21.2d, v27.2s, v6.2s
	umull v22.2d, v27.2s, v16.2s
	umull v23.2d, v27.2s, v7.2s
	umull v24.2d, v27.2s, v17.2s
	umull v25.2d, v27.2s, v8.2s
	umull v26.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v13.4s
	umlal2 v19.2d, v27.4s, v4.4s
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	umlal2 v22.2d, v27.4s, v15.4s
	umlal2 v23.2d, v27.4s, v6.4s
	umlal2 v24.2d, v27.4s, v16.4s
	umlal2 v25.2d, v27.4s, v7.4s
	umlal2 v26.2d, v27.4s, v17.4s
	ldr q27, [x0, #1168]
	umlal v18.2d, v27.2s, v13.2s
	umlal v19.2d, v27.2s, v4.2s
	umlal v20.2d, v27.2s, v14.2s
	umlal v21.2d, v27.2s, v5.2s
	umlal v22.2d, v27.2s, v15.2s
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	umlal v25.2d, v27.2s, v7.2s
	umlal v26.2d, v27.2s, v17.2s
	umlal2 v18.2d, v27.4s, v12.4s
	umlal2 v19.2d, v27.4s, v3.4s
	umlal2 v20.2d, v27.4s, v13.4s
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	umlal2 v23.2d, v27.4s, v5.4s
	umlal2 v24.2d, v27.4s, v15.4s
	umlal2 v25.2d, v27.4s, v6.4s
	umlal2 v26.2d, v27.4s, v16.4s
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	umlal v19.2d, v27.2s, v3.2s
	umlal v20.2d, v27.2s, v13.2s
	umlal v21.2d, v27.2s, v4.2s
	umlal v22.2d, v27.2s, v14.2s
	umlal v23.2d, v27.2s, v5.2s
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	umlal v26.2d, v27.2s, v16.2s
	umlal2 v18.2d, v27.4s, v11.4s
	umlal2 v19.2d, v27.4s, v2.4s
	umlal2 v20.2d, v27.4s, v12.4s
	umlal2 v21.2d, v27.4s, v3.4s
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	umlal2 v24.2d, v27.4s, v14.4s
	umlal2 v25.2d, v27.4s, v5.4s
	umlal2 v26.2d, v27.4s, v15.4s
	ldr q27, [x0, #1200]
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	umlal v20.2d, v27.2s, v12.2s
	umlal v21.2d, v27.2s, v3.2s
	umlal v22.2d, v27.2s, v13.2s
	umlal v23.2d, v27.2s, v4.2s
	umlal v24.2d, v27.2s, v14.2s
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	umlal2 v18.2d, v27.4s, v10.4s
	umlal2 v19.2d, v27.4s, v1.4s
	umlal2 v20.2d, v27.4s, v11.4s
	umlal2 v21.2d, v27.4s, v2.4s
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	umlal2 v24.2d, v27.4s, v13.4s
	umlal2 v25.2d, v27.4s, v4.4s
	umlal2 v26.2d, v27.4s, v14.4s
	ldr q27, [x0, #1216]
	umlal v18.2d, v27.2s, v10.2s
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	umlal v21.2d, v27.2s, v2.2s
	umlal v22.2d, v27.2s, v12.2s
	umlal v23.2d, v27.2s, v3.2s
	umlal v24.2d, v27.2s, v13.2s
	umlal v25.2d, v27.2s, v4.2s
	umlal v26.2d, v27.2s, v14.2s
	umlal2 v18.2d, v27.4s, v9.4s
	umlal2 v19.2d, v27.4s, v0.4s
	umlal2 v20.2d, v27.4s, v10.4s
	umlal2 v21.2d, v27.4s, v1.4s
	umlal2 v22.2d, v27.4s, v11.4s
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	umlal2 v25.2d, v27.4s, v3.4s
	umlal2 v26.2d, v27.4s, v13.4s
	ldr q27, [x0, #1232]
	umlal v19.2d, v27.2s, v0.2s
	umlal v20.2d, v27.2s, v10.2s
	umlal v21.2d, v27.2s, v1.2s
	umlal v22.2d, v27.2s, v11.2s
	umlal v23.2d, v27.2s, v2.2s
	umlal v24.2d, v27.2s, v12.2s
	umlal v25.2d, v27.2s, v3.2s
	umlal v26.2d, v27.2s, v13.2s
	umlal2 v20.2d, v27.4s, v9.4s
	umlal2 v21.2d, v27.4s, v0.4s
	umlal2 v22.2d, v27.4s, v10.4s
	umlal2 v23.2d, v27.4s, v1.4s
	umlal2 v24.2d, v27.4s, v11.4s
	umlal2 v25.2d, v27.4s, v2.4s
	umlal2 v26.2d, v27.4s, v12.4s
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v17.4s
	umlal2 v19.2d, v27.4s, v8.4s
	ldr q27, [x0, #1248]
	umlal v21.2d, v27.2s, v0.2s
	umlal v22.2d, v27.2s, v10.2s
	umlal v23.2d, v27.2s, v1.2s
	umlal v24.2d, v27.2s, v11.2s
	umlal v25.2d, v27.2s, v2.2s
	umlal v26.2d, v27.2s, v12.2s
	umlal2 v22.2d, v27.4s, v9.4s
	umlal2 v23.2d, v27.4s, v0.4s
	umlal2 v24.2d, v27.4s, v10.4s
	umlal2 v25.2d, v27.4s, v1.4s
	umlal2 v26.2d, v27.4s, v11.4s
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v17.2s
	umlal v19.2d, v27.2s, v8.2s
	umlal v20.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v16.4s
	umlal2 v19.2d, v27.4s, v7.4s
	umlal2 v20.2d, v27.4s, v17.4s
	umlal2 v21.2d, v27.4s, v8.4s
	ldr q27, [x0, #1264]
	umlal v23.2d, v27.2s, v0.2s
	umlal v24.2d, v27.2s, v10.2s
	umlal v25.2d, v27.2s, v1.2s
	umlal v26.2d, v27.2s, v11.2s
	umlal2 v24.2d, v27.4s, v9.4s
	umlal2 v25.2d, v27.4s, v0.4s
	umlal2 v26.2d, v27.4s, v10.4s
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v16.2s
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	umlal v21.2d, v27.2s, v8.2s
	umlal v22.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v15.4s
	umlal2 v19.2d, v27.4s, v6.4s
	umlal2 v20.2d, v27.4s, v16.4s
	umlal2 v21.2d, v27.4s, v7.4s
	umlal2 v22.2d, v27.4s, v17.4s
	umlal2 v23.2d, v27.4s, v8.4s
	ldr q27, [x0, #1280]
	umlal v25.2d, v27.2s, v0.2s
	umlal v26.2d, v27.2s, v10.2s
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v15.2s
	umlal v19.2d, v27.2s, v6.2s
	umlal v20.2d, v27.2s, v16.2s
	umlal v21.2d, v27.2s, v7.2s
	umlal v22.2d, v27.2s, v17.2s
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v14.4s
	umlal2 v19.2d, v27.4s, v5.4s
	umlal2 v20.2d, v27.4s, v15.4s
	umlal2 v21.2d, v27.4s, v6.4s
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	umlal2 v24.2d, v27.4s, v17.4s
	umlal2 v25.2d, v27.4s, v8.4s
	ldr q0, [x0, #1584]
	ldr q1, [x0, #1600]
	ldr q2, [x0, #1616]
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	ldr q5, [x0, #1664]
	ldr q6, [x0, #1680]
	ldr q7, [x0, #1696]
	ldr q8, [x0, #1712]
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	shl v1.2d, v1.2d, #29
	add v0.2d, v0.2d, v1.2d
	shl v3.2d, v3.2d, #29
	add v2.2d, v2.2d, v3.2d
	shl v5.2d, v5.2d, #29
	add v4.2d, v4.2d, v5.2d
	shl v7.2d, v7.2d, #29
	add v6.2d, v6.2d, v7.2d
	shl v18.2d, v18.2d, #29
	add v8.2d, v8.2d, v18.2d
	shl v20.2d, v20.2d, #29
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	add v21.2d, v21.2d, v22.2d
	shl v24.2d, v24.2d, #29
	add v23.2d, v23.2d, v24.2d
	shl v26.2d, v26.2d, #29
	add v25.2d, v25.2d, v26.2d
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	str q27, [x0, #864]
	str q28, [x0, #576]
	zip1 v27.2d, v4.2d, v6.2d
	zip2 v28.2d, v4.2d, v6.2d
	str q27, [x0, #880]
	str q28, [x0, #592]
	zip1 v27.2d, v8.2d, v19.2d
	zip2 v28.2d, v8.2d, v19.2d
	str q27, [x0, #896]
	str q28, [x0, #608]
	zip1 v27.2d, v21.2d, v23.2d
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #912]
	str q28, [x0, #624]
	zip1 v27.2d, v25.2d, v25.2d
	zip2 v28.2d, v25.2d, v25.2d
	str q27, [x0, #928]
	str q28, [x0, #640]
	ldr q9, [x0, #352]
	ldr q11, [x0, #368]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #352]
	ldr q11, [x0, #368]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #368]
	ldr q11, [x0, #384]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #368]
	ldr q11, [x0, #384]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #384]
	ldr q11, [x0, #400]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #384]
	ldr q11, [x0, #400]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #400]
	ldr q11, [x0, #416]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #400]
	ldr q11, [x0, #416]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #416]
	ldr q11, [x0, #432]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #416]
	ldr q11, [x0, #432]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #864]
	ldr q10, [x0, #864]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #880]
	ldr q10, [x0, #880]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #896]
	ldr q10, [x0, #896]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #912]
	ldr q10, [x0, #912]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #928]
	ldr q10, [x0, #928]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #864
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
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
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x10, x1, x1
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	add x11, x2, x2
	ext v11.16b, v1.16b, v2.16b, #8
	ext v12.16b, v2.16b, v3.16b, #8
	add x12, x3, x3
	ext v13.16b, v3.16b, v4.16b, #8
	ext v14.16b, v4.16b, v5.16b, #8
	add x13, x4, x4
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	add x14, x5, x5
	ext v17.16b, v7.16b, v8.16b, #8
	ldr q27, [x0, #1152]
	add x15, x6, x6
	umull v18.2d, v27.2s, v0.2s
	umull v19.2d, v27.2s, v10.2s
	add x19, x7, x7
	umull v20.2d, v27.2s, v1.2s
	add x20, x8, x8
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	add x21, x9, x9
	umull v23.2d, v27.2s, v12.2s
	umull v24.2d, v27.2s, v3.2s
	mul x22, x11, x21
	umull v25.2d, v27.2s, v13.2s
	umull v26.2d, v27.2s, v4.2s
	umulh x23, x11, x21
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	mul x24, x12, x20
	umlal2 v21.2d, v27.4s, v10.4s
	umlal2 v22.2d, v27.4s, v1.4s
	umulh x17, x12, x20
	umlal2 v23.2d, v27.4s, v11.4s
	umlal2 v24.2d, v27.4s, v2.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v12.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	mul x24, x13, x19
	umlal2 v18.2d, v27.4s, v8.4s
	ldr q27, [x0, #1168]
	umulh x17, x13, x19
	umlal v20.2d, v27.2s, v0.2s
	umlal v21.2d, v27.2s, v10.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v1.2s
	umlal v23.2d, v27.2s, v11.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v2.2s
	umlal v25.2d, v27.2s, v12.2s
	mul x24, x14, x15
	umlal v26.2d, v27.2s, v3.2s
	umulh x17, x14, x15
	umlal2 v21.2d, v27.4s, v9.4s
	umlal2 v22.2d, v27.4s, v0.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v11.4s
	umlal2 v26.2d, v27.4s, v2.4s
	mul x24, x1, x1
	ldr q27, [x0, #1312]
	umlal v18.2d, v27.2s, v8.2s
	umulh x17, x1, x1
	umlal v19.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v17.4s
	umlal2 v20.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #1184]
	ldr x16, [x0, #864]
	umlal v22.2d, v27.2s, v0.2s
	umlal v23.2d, v27.2s, v10.2s
	movz x17, #0, lsl #0
	umlal v24.2d, v27.2s, v1.2s
	umlal v25.2d, v27.2s, v11.2s
	adds x22, x22, x16
	umlal v26.2d, v27.2s, v2.2s
	umlal2 v23.2d, v27.4s, v9.4s
	adc x23, x23, x17
	umlal2 v24.2d, v27.4s, v0.4s
	umlal2 v25.2d, v27.4s, v10.4s
	and x16, x22, x28
	umlal2 v26.2d, v27.4s, v1.4s
	ldr q27, [x0, #1328]
	extr x25, x23, x22, #58
	umlal v18.2d, v27.2s, v7.2s
	umlal v19.2d, v27.2s, v17.2s
	str x16, [x0, #288]
	umlal v20.2d, v27.2s, v8.2s
	lsr x26, x23, #58
	umlal v21.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v6.4s
	mul x22, x10, x2
	umlal2 v19.2d, v27.4s, v16.4s
	umlal2 v20.2d, v27.4s, v7.4s
	umulh x23, x10, x2
	umlal2 v21.2d, v27.4s, v17.4s
	umlal2 v22.2d, v27.4s, v8.4s
	mul x24, x12, x21
	ldr q27, [x0, #1200]
	umlal v24.2d, v27.2s, v0.2s
	umulh x17, x12, x21
	umlal v25.2d, v27.2s, v10.2s
	umlal v26.2d, v27.2s, v1.2s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v9.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v0.4s
	ldr q27, [x0, #1344]
	mul x24, x13, x20
	umlal v18.2d, v27.2s, v6.2s
	umlal v19.2d, v27.2s, v16.2s
	umulh x17, x13, x20
	umlal v20.2d, v27.2s, v7.2s
	umlal v21.2d, v27.2s, v17.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v8.2s
	umlal v23.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v5.4s
	umlal2 v19.2d, v27.4s, v15.4s
	mul x24, x14, x19
	umlal2 v20.2d, v27.4s, v6.4s
	umlal2 v21.2d, v27.4s, v16.4s
	umulh x17, x14, x19
	umlal2 v22.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v17.4s
	umlal2 v24.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #1216]
	umlal v26.2d, v27.2s, v0.2s
	mul x24, x15, x6
	ldr q27, [x0, #1360]
	umlal v18.2d, v27.2s, v5.2s
	umulh x17, x15, x6
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v16.2s
	umlal v22.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v23.2d, v27.2s, v17.2s
	umlal v24.2d, v27.2s, v8.2s
	ldr x16, [x0, #872]
	umlal v25.2d, v27.2s, v9.2s
	movz x17, #0, lsl #0
	umlal2 v18.2d, v27.4s, v4.4s
	umlal2 v19.2d, v27.4s, v14.4s
	adds x22, x22, x16
	umlal2 v20.2d, v27.4s, v5.4s
	umlal2 v21.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v6.4s
	umlal2 v23.2d, v27.4s, v16.4s
	adds x22, x22, x25
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	adc x23, x23, x26
	umlal2 v26.2d, v27.4s, v8.4s
	ldr q27, [x0, #1376]
	and x16, x22, x28
	umlal v18.2d, v27.2s, v4.2s
	extr x25, x23, x22, #58
	umlal v19.2d, v27.2s, v14.2s
	umlal v20.2d, v27.2s, v5.2s
	str x16, [x0, #296]
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	lsr x26, x23, #58
	umlal v23.2d, v27.2s, v16.2s
	umlal v24.2d, v27.2s, v7.2s
	mul x22, x10, x3
	umlal v25.2d, v27.2s, v17.2s
	umlal v26.2d, v27.2s, v8.2s
	umulh x23, x10, x3
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	mul x24, x13, x21
	umlal2 v20.2d, v27.4s, v4.4s
	umlal2 v21.2d, v27.4s, v14.4s
	umulh x17, x13, x21
	umlal2 v22.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v15.4s
	umlal2 v24.2d, v27.4s, v6.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	mul x24, x14, x20
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v3.2s
	umulh x17, x14, x20
	umlal v19.2d, v27.2s, v13.2s
	umlal v20.2d, v27.2s, v4.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	adc x23, x23, x17
	umlal v23.2d, v27.2s, v15.2s
	umlal v24.2d, v27.2s, v6.2s
	mul x24, x15, x19
	umlal v25.2d, v27.2s, v16.2s
	umulh x17, x15, x19
	umlal v26.2d, v27.2s, v7.2s
	umlal2 v18.2d, v27.4s, v2.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v13.4s
	umlal2 v22.2d, v27.4s, v4.4s
	mul x24, x2, x2
	umlal2 v23.2d, v27.4s, v14.4s
	umlal2 v24.2d, v27.4s, v5.4s
	umulh x17, x2, x2
	umlal2 v25.2d, v27.4s, v15.4s
	umlal2 v26.2d, v27.4s, v6.4s
	adds x22, x22, x24
	ldr q27, [x0, #1408]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v2.2s
	umlal v19.2d, v27.2s, v12.2s
	ldr x16, [x0, #880]
	umlal v20.2d, v27.2s, v3.2s
	umlal v21.2d, v27.2s, v13.2s
	movz x17, #0, lsl #0
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	adds x22, x22, x16
	umlal v24.2d, v27.2s, v5.2s
	umlal v25.2d, v27.2s, v15.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v6.2s
	umlal2 v18.2d, v27.4s, v1.4s
	adds x22, x22, x25
	umlal2 v19.2d, v27.4s, v11.4s
	umlal2 v20.2d, v27.4s, v2.4s
	adc x23, x23, x26
	umlal2 v21.2d, v27.4s, v12.4s
	and x16, x22, x28
	umlal2 v22.2d, v27.4s, v3.4s
	umlal2 v23.2d, v27.4s, v13.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v4.4s
	umlal2 v25.2d, v27.4s, v14.4s
	str x16, [x0, #304]
	umlal2 v26.2d, v27.4s, v5.4s
	ldr q27, [x0, #1424]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v1.2s
	umlal v19.2d, v27.2s, v11.2s
	mul x22, x10, x4
	umlal v20.2d, v27.2s, v2.2s
	umlal v21.2d, v27.2s, v12.2s
	umulh x23, x10, x4
	umlal v22.2d, v27.2s, v3.2s
	umlal v23.2d, v27.2s, v13.2s
	mul x24, x11, x3
	umlal v24.2d, v27.2s, v4.2s
	umulh x17, x11, x3
	umlal v25.2d, v27.2s, v14.2s
	umlal v26.2d, v27.2s, v5.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v0.4s
	umlal2 v19.2d, v27.4s, v10.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v1.4s
	umlal2 v21.2d, v27.4s, v11.4s
	mul x24, x14, x21
	umlal2 v22.2d, v27.4s, v2.4s
	umlal2 v23.2d, v27.4s, v12.4s
	umulh x17, x14, x21
	umlal2 v24.2d, v27.4s, v3.4s
	umlal2 v25.2d, v27.4s, v13.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v4.4s
	adc x23, x23, x17
	str q18, [x0, #1584]
	str q19, [x0, #1600]
	mul x24, x15, x20
	str q20, [x0, #1616]
	str q21, [x0, #1632]
	umulh x17, x15, x20
	str q22, [x0, #1648]
	str q23, [x0, #1664]
	adds x22, x22, x24
	str q24, [x0, #1680]
	str q25, [x0, #1696]
	adc x23, x23, x17
	str q26, [x0, #1712]
	ldr q27, [x0, #1152]
	mul x24, x19, x7
	umull v18.2d, v27.2s, v14.2s
	umull v19.2d, v27.2s, v5.2s
	umulh x17, x19, x7
	umull v20.2d, v27.2s, v15.2s
	adds x22, x22, x24
	umull v21.2d, v27.2s, v6.2s
	umull v22.2d, v27.2s, v16.2s
	adc x23, x23, x17
	umull v23.2d, v27.2s, v7.2s
	umull v24.2d, v27.2s, v17.2s
	ldr x16, [x0, #888]
	umull v25.2d, v27.2s, v8.2s
	umull v26.2d, v27.2s, v9.2s
	movz x17, #0, lsl #0
	umlal2 v18.2d, v27.4s, v13.4s
	umlal2 v19.2d, v27.4s, v4.4s
	adds x22, x22, x16
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v15.4s
	umlal2 v23.2d, v27.4s, v6.4s
	adds x22, x22, x25
	umlal2 v24.2d, v27.4s, v16.4s
	adc x23, x23, x26
	umlal2 v25.2d, v27.4s, v7.4s
	umlal2 v26.2d, v27.4s, v17.4s
	and x16, x22, x28
	ldr q27, [x0, #1168]
	umlal v18.2d, v27.2s, v13.2s
	extr x25, x23, x22, #58
	umlal v19.2d, v27.2s, v4.2s
	umlal v20.2d, v27.2s, v14.2s
	str x16, [x0, #312]
	umlal v21.2d, v27.2s, v5.2s
	umlal v22.2d, v27.2s, v15.2s
	lsr x26, x23, #58
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	mul x22, x10, x5
	umlal v25.2d, v27.2s, v7.2s
	umulh x23, x10, x5
	umlal v26.2d, v27.2s, v17.2s
	umlal2 v18.2d, v27.4s, v12.4s
	mul x24, x11, x4
	umlal2 v19.2d, v27.4s, v3.4s
	umlal2 v20.2d, v27.4s, v13.4s
	umulh x17, x11, x4
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v5.4s
	umlal2 v24.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v6.4s
	umlal2 v26.2d, v27.4s, v16.4s
	mul x24, x15, x21
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	umulh x17, x15, x21
	umlal v19.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v13.2s
	umlal v21.2d, v27.2s, v4.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v14.2s
	umlal v23.2d, v27.2s, v5.2s
	mul x24, x19, x20
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	umulh x17, x19, x20
	umlal v26.2d, v27.2s, v16.2s
	umlal2 v18.2d, v27.4s, v11.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v2.4s
	umlal2 v20.2d, v27.4s, v12.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v3.4s
	mul x24, x3, x3
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	umulh x17, x3, x3
	umlal2 v24.2d, v27.4s, v14.4s
	umlal2 v25.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v15.4s
	ldr q27, [x0, #1200]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	ldr x16, [x0, #896]
	umlal v20.2d, v27.2s, v12.2s
	umlal v21.2d, v27.2s, v3.2s
	movz x17, #0, lsl #0
	umlal v22.2d, v27.2s, v13.2s
	umlal v23.2d, v27.2s, v4.2s
	adds x22, x22, x16
	umlal v24.2d, v27.2s, v14.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	adds x22, x22, x25
	umlal2 v18.2d, v27.4s, v10.4s
	umlal2 v19.2d, v27.4s, v1.4s
	adc x23, x23, x26
	umlal2 v20.2d, v27.4s, v11.4s
	umlal2 v21.2d, v27.4s, v2.4s
	and x16, x22, x28
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v13.4s
	umlal2 v25.2d, v27.4s, v4.4s
	str x16, [x0, #320]
	umlal2 v26.2d, v27.4s, v14.4s
	ldr q27, [x0, #1216]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v10.2s
	mul x22, x10, x6
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	umulh x23, x10, x6
	umlal v21.2d, v27.2s, v2.2s
	umlal v22.2d, v27.2s, v12.2s
	mul x24, x11, x5
	umlal v23.2d, v27.2s, v3.2s
	umlal v24.2d, v27.2s, v13.2s
	umulh x17, x11, x5
	umlal v25.2d, v27.2s, v4.2s
	umlal v26.2d, v27.2s, v14.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v9.4s
	umlal2 v19.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v10.4s
	mul x24, x12, x4
	umlal2 v21.2d, v27.4s, v1.4s
	umlal2 v22.2d, v27.4s, v11.4s
	umulh x17, x12, x4
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v3.4s
	umlal2 v26.2d, v27.4s, v13.4s
	adc x23, x23, x17
	ldr q27, [x0, #1232]
	umlal v19.2d, v27.2s, v0.2s
	mul x24, x19, x21
	umlal v20.2d, v27.2s, v10.2s
	umlal v21.2d, v27.2s, v1.2s
	umulh x17, x19, x21
	umlal v22.2d, v27.2s, v11.2s
	umlal v23.2d, v27.2s, v2.2s
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v12.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v3.2s
	umlal v26.2d, v27.2s, v13.2s
	mul x24, x20, x8
	umlal2 v20.2d, v27.4s, v9.4s
	umlal2 v21.2d, v27.4s, v0.4s
	umulh x17, x20, x8
	umlal2 v22.2d, v27.4s, v10.4s
	umlal2 v23.2d, v27.4s, v1.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v11.4s
	umlal2 v25.2d, v27.4s, v2.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v12.4s
	ldr q27, [x0, #1376]
	ldr x16, [x0, #904]
	umlal v18.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v17.4s
	movz x17, #0, lsl #0
	umlal2 v19.2d, v27.4s, v8.4s
	adds x22, x22, x16
	ldr q27, [x0, #1248]
	umlal v21.2d, v27.2s, v0.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v10.2s
	umlal v23.2d, v27.2s, v1.2s
	adds x22, x22, x25
	umlal v24.2d, v27.2s, v11.2s
	umlal v25.2d, v27.2s, v2.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v12.2s
	umlal2 v22.2d, v27.4s, v9.4s
	and x16, x22, x28
	umlal2 v23.2d, v27.4s, v0.4s
	umlal2 v24.2d, v27.4s, v10.4s
	extr x25, x23, x22, #58
	umlal2 v25.2d, v27.4s, v1.4s
	str x16, [x0, #328]
	umlal2 v26.2d, v27.4s, v11.4s
	ldr q27, [x0, #1392]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v17.2s
	umlal v19.2d, v27.2s, v8.2s
	mul x22, x10, x7
	umlal v20.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v16.4s
	umulh x23, x10, x7
	umlal2 v19.2d, v27.4s, v7.4s
	umlal2 v20.2d, v27.4s, v17.4s
	mul x24, x11, x6
	umlal2 v21.2d, v27.4s, v8.4s
	ldr q27, [x0, #1264]
	umulh x17, x11, x6
	umlal v23.2d, v27.2s, v0.2s
	umlal v24.2d, v27.2s, v10.2s
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v1.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v11.2s
	umlal2 v24.2d, v27.4s, v9.4s
	mul x24, x12, x5
	umlal2 v25.2d, v27.4s, v0.4s
	umlal2 v26.2d, v27.4s, v10.4s
	umulh x17, x12, x5
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v8.2s
	umlal v22.2d, v27.2s, v9.2s
	mul x24, x20, x21
	umlal2 v18.2d, v27.4s, v15.4s
	umlal2 v19.2d, v27.4s, v6.4s
	umulh x17, x20, x21
	umlal2 v20.2d, v27.4s, v16.4s
	adds x22, x22, x24
	umlal2 v21.2d, v27.4s, v7.4s
	umlal2 v22.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v23.2d, v27.4s, v8.4s
	ldr q27, [x0, #1280]
	mul x24, x4, x4
	umlal v25.2d, v27.2s, v0.2s
	umlal v26.2d, v27.2s, v10.2s
	umulh x17, x4, x4
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	adds x22, x22, x24
	umlal v18.2d, v27.2s, v15.2s
	umlal v19.2d, v27.2s, v6.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v16.2s
	ldr x16, [x0, #912]
	umlal v21.2d, v27.2s, v7.2s
	umlal v22.2d, v27.2s, v17.2s
	movz x17, #0, lsl #0
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	adds x22, x22, x16
	umlal2 v18.2d, v27.4s, v14.4s
	umlal2 v19.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v15.4s
	umlal2 v21.2d, v27.4s, v6.4s
	adds x22, x22, x25
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	adc x23, x23, x26
	umlal2 v24.2d, v27.4s, v17.4s
	umlal2 v25.2d, v27.4s, v8.4s
	and x16, x22, x28
	ldr q0, [x0, #1584]
	extr x25, x23, x22, #58
	ldr q1, [x0, #1600]
	ldr q2, [x0, #1616]
	str x16, [x0, #336]
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	lsr x26, x23, #58
	ldr q5, [x0, #1664]
	ldr q6, [x0, #1680]
	mul x22, x10, x8
	ldr q7, [x0, #1696]
	ldr q8, [x0, #1712]
	umulh x23, x10, x8
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	mul x24, x11, x7
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	umulh x17, x11, x7
	and v25.16b, v25.16b, v31.16b
	adds x22, x22, x24
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	mul x24, x12, x6
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	umulh x17, x12, x6
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	adc x23, x23, x17
	usra v20.2d, v19.2d, #29
	mul x24, x13, x5
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	umulh x17, x13, x5
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	adds x22, x22, x24
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	adc x23, x23, x17
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	mul x24, x21, x9
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	umulh x17, x21, x9
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	adds x22, x22, x24
	and v4.16b, v4.16b, v31.16b
	adc x23, x23, x17
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	ldr x16, [x0, #920]
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	movz x17, #0, lsl #0
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	adds x22, x22, x16
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	adc x23, x23, x17
	add v0.2d, v0.2d, v27.2d
	ushr v27.2d, v26.2d, #29
	adds x22, x22, x25
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	adc x23, x23, x26
	usra v26.2d, v25.2d, #29
	and x16, x22, x28
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	extr x25, x23, x22, #58
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	str x16, [x0, #344]
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	lsr x26, x23, #58
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	mul x22, x10, x9
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	umulh x23, x10, x9
	and v20.16b, v20.16b, v31.16b
	mul x24, x11, x8
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	umulh x17, x11, x8
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	adds x22, x22, x24
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	adc x23, x23, x17
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	mul x24, x12, x7
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	umulh x17, x12, x7
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	adds x22, x22, x24
	usra v5.2d, v4.2d, #29
	adc x23, x23, x17
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	mul x24, x13, x6
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	umulh x17, x13, x6
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	adds x22, x22, x24
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	adc x23, x23, x17
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	mul x24, x5, x5
	shl v1.2d, v1.2d, #29
	add v0.2d, v0.2d, v1.2d
	umulh x17, x5, x5
	shl v3.2d, v3.2d, #29
	adds x22, x22, x24
	add v2.2d, v2.2d, v3.2d
	shl v5.2d, v5.2d, #29
	adc x23, x23, x17
	add v4.2d, v4.2d, v5.2d
	shl v7.2d, v7.2d, #29
	ldr x16, [x0, #928]
	add v6.2d, v6.2d, v7.2d
	shl v18.2d, v18.2d, #29
	movz x17, #0, lsl #0
	add v8.2d, v8.2d, v18.2d
	shl v20.2d, v20.2d, #29
	adds x22, x22, x16
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	adc x23, x23, x17
	add v21.2d, v21.2d, v22.2d
	adds x22, x22, x25
	shl v24.2d, v24.2d, #29
	add v23.2d, v23.2d, v24.2d
	adc x23, x23, x26
	shl v26.2d, v26.2d, #29
	add v25.2d, v25.2d, v26.2d
	and x16, x22, x28
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	extr x25, x23, x22, #58
	str q27, [x0, #144]
	str q28, [x0, #0]
	str x16, [x0, #352]
	zip1 v27.2d, v4.2d, v6.2d
	zip2 v28.2d, v4.2d, v6.2d
	lsr x26, x23, #58
	str q27, [x0, #160]
	str q28, [x0, #16]
	ldp x16, x17, [x0, #288]
	zip1 v27.2d, v8.2d, v19.2d
	extr x26, x26, x25, #57
	zip2 v28.2d, v8.2d, v19.2d
	str q27, [x0, #176]
	lsl x25, x25, #1
	str q28, [x0, #32]
	zip1 v27.2d, v21.2d, v23.2d
	and x25, x25, x28
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #192]
	add x16, x16, x25
	str q28, [x0, #48]
	zip1 v27.2d, v25.2d, v25.2d
	add x17, x17, x26
	zip2 v28.2d, v25.2d, v25.2d
	str q27, [x0, #208]
	stp x16, x17, [x0, #288]
	str q28, [x0, #64]
	ldr q8, [x0, #1744]
	ldr q9, [x0, #1760]
	ldr q10, [x0, #1776]
	ldr q11, [x0, #1792]
	ldr q12, [x0, #1808]
	ldr q13, [x0, #1824]
	ldr q14, [x0, #1840]
	ldr q15, [x0, #1856]
	add x27, x0, #144
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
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
	add x27, x0, #576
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
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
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
	and x16, x22, x28
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, x28
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ldr x1, [sp, #224]
	subs x1, x1, #1
	str x1, [sp, #224]
	b.ne 1b

	ldp q8, q9, [sp, #0]
	ldp q10, q11, [sp, #32]
	ldp q12, q13, [sp, #64]
	ldp q14, q15, [sp, #96]
	ldp x19, x20, [sp, #128]
	ldp x21, x22, [sp, #144]
	ldp x23, x24, [sp, #160]
	ldp x25, x26, [sp, #176]
	ldp x27, x28, [sp, #192]
	ldp x29, x30, [sp, #208]
	add sp, sp, #256
	ret


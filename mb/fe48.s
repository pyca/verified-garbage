.text
.globl fe48_mul_apart
.p2align 6
fe48_mul_apart:
	fmov d16, x30
	ldr x1, [x0, #64]
	ldr x2, [x0, #72]
	ldr x3, [x0, #80]
	ldr x4, [x0, #88]
	ldr x5, [x0, #96]
	ldr x6, [x0, #104]
	ldr x7, [x0, #112]
	ldr x8, [x0, #120]
	ldr x9, [x0, #128]
	ldr x10, [x0, #136]
	ldr x11, [x0, #144]
	ldr x12, [x0, #152]
	ldr x13, [x0, #160]
	ldr x14, [x0, #168]
	ldr x15, [x0, #176]
	ldr x16, [x0, #184]
	lsl x17, x9, #15
	lsl x19, x10, #15
	lsl x20, x11, #15
	lsl x21, x12, #15
	lsl x22, x13, #15
	lsl x23, x14, #15
	lsl x24, x15, #15
	lsl x25, x16, #15
	mul x26, x1, x9
	umulh x27, x1, x17
	sub x26, x26, x27, lsl #49
	str x26, [x0, #4096]
	mov x30, x27
	mul x26, x1, x10
	umulh x27, x1, x19
	madd x26, x2, x9, x26
	umulh x28, x2, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4104]
	mov x30, x27
	mul x26, x1, x11
	umulh x27, x1, x20
	madd x26, x2, x10, x26
	umulh x28, x2, x19
	add x27, x27, x28
	madd x26, x3, x9, x26
	umulh x28, x3, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4112]
	mov x30, x27
	mul x26, x1, x12
	umulh x27, x1, x21
	madd x26, x2, x11, x26
	umulh x28, x2, x20
	add x27, x27, x28
	madd x26, x3, x10, x26
	umulh x28, x3, x19
	add x27, x27, x28
	madd x26, x4, x9, x26
	umulh x28, x4, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4120]
	mov x30, x27
	mul x26, x1, x13
	umulh x27, x1, x22
	madd x26, x2, x12, x26
	umulh x28, x2, x21
	add x27, x27, x28
	madd x26, x3, x11, x26
	umulh x28, x3, x20
	add x27, x27, x28
	madd x26, x4, x10, x26
	umulh x28, x4, x19
	add x27, x27, x28
	madd x26, x5, x9, x26
	umulh x28, x5, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4128]
	mov x30, x27
	mul x26, x1, x14
	umulh x27, x1, x23
	madd x26, x2, x13, x26
	umulh x28, x2, x22
	add x27, x27, x28
	madd x26, x3, x12, x26
	umulh x28, x3, x21
	add x27, x27, x28
	madd x26, x4, x11, x26
	umulh x28, x4, x20
	add x27, x27, x28
	madd x26, x5, x10, x26
	umulh x28, x5, x19
	add x27, x27, x28
	madd x26, x6, x9, x26
	umulh x28, x6, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4136]
	mov x30, x27
	mul x26, x1, x15
	umulh x27, x1, x24
	madd x26, x2, x14, x26
	umulh x28, x2, x23
	add x27, x27, x28
	madd x26, x3, x13, x26
	umulh x28, x3, x22
	add x27, x27, x28
	madd x26, x4, x12, x26
	umulh x28, x4, x21
	add x27, x27, x28
	madd x26, x5, x11, x26
	umulh x28, x5, x20
	add x27, x27, x28
	madd x26, x6, x10, x26
	umulh x28, x6, x19
	add x27, x27, x28
	madd x26, x7, x9, x26
	umulh x28, x7, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4144]
	mov x30, x27
	mul x26, x1, x16
	umulh x27, x1, x25
	madd x26, x2, x15, x26
	umulh x28, x2, x24
	add x27, x27, x28
	madd x26, x3, x14, x26
	umulh x28, x3, x23
	add x27, x27, x28
	madd x26, x4, x13, x26
	umulh x28, x4, x22
	add x27, x27, x28
	madd x26, x5, x12, x26
	umulh x28, x5, x21
	add x27, x27, x28
	madd x26, x6, x11, x26
	umulh x28, x6, x20
	add x27, x27, x28
	madd x26, x7, x10, x26
	umulh x28, x7, x19
	add x27, x27, x28
	madd x26, x8, x9, x26
	umulh x28, x8, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4152]
	mov x30, x27
	mul x26, x2, x16
	umulh x27, x2, x25
	madd x26, x3, x15, x26
	umulh x28, x3, x24
	add x27, x27, x28
	madd x26, x4, x14, x26
	umulh x28, x4, x23
	add x27, x27, x28
	madd x26, x5, x13, x26
	umulh x28, x5, x22
	add x27, x27, x28
	madd x26, x6, x12, x26
	umulh x28, x6, x21
	add x27, x27, x28
	madd x26, x7, x11, x26
	umulh x28, x7, x20
	add x27, x27, x28
	madd x26, x8, x10, x26
	umulh x28, x8, x19
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4160]
	mov x30, x27
	mul x26, x3, x16
	umulh x27, x3, x25
	madd x26, x4, x15, x26
	umulh x28, x4, x24
	add x27, x27, x28
	madd x26, x5, x14, x26
	umulh x28, x5, x23
	add x27, x27, x28
	madd x26, x6, x13, x26
	umulh x28, x6, x22
	add x27, x27, x28
	madd x26, x7, x12, x26
	umulh x28, x7, x21
	add x27, x27, x28
	madd x26, x8, x11, x26
	umulh x28, x8, x20
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4168]
	mov x30, x27
	mul x26, x4, x16
	umulh x27, x4, x25
	madd x26, x5, x15, x26
	umulh x28, x5, x24
	add x27, x27, x28
	madd x26, x6, x14, x26
	umulh x28, x6, x23
	add x27, x27, x28
	madd x26, x7, x13, x26
	umulh x28, x7, x22
	add x27, x27, x28
	madd x26, x8, x12, x26
	umulh x28, x8, x21
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4176]
	mov x30, x27
	mul x26, x5, x16
	umulh x27, x5, x25
	madd x26, x6, x15, x26
	umulh x28, x6, x24
	add x27, x27, x28
	madd x26, x7, x14, x26
	umulh x28, x7, x23
	add x27, x27, x28
	madd x26, x8, x13, x26
	umulh x28, x8, x22
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4184]
	mov x30, x27
	mul x26, x6, x16
	umulh x27, x6, x25
	madd x26, x7, x15, x26
	umulh x28, x7, x24
	add x27, x27, x28
	madd x26, x8, x14, x26
	umulh x28, x8, x23
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4192]
	mov x30, x27
	mul x26, x7, x16
	umulh x27, x7, x25
	madd x26, x8, x15, x26
	umulh x28, x8, x24
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4200]
	mov x30, x27
	mul x26, x8, x16
	umulh x27, x8, x25
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4208]
	mov x30, x27
	lsl x30, x30, #1
	str x30, [x0, #4216]
	ldr x1, [x0, #4096]
	ldr x2, [x0, #4104]
	ldr x3, [x0, #4112]
	ldr x4, [x0, #4120]
	ldr x5, [x0, #4128]
	ldr x6, [x0, #4136]
	ldr x7, [x0, #4144]
	ldr x8, [x0, #4152]
	ldr x9, [x0, #4160]
	ldr x10, [x0, #4168]
	ldr x11, [x0, #4176]
	ldr x12, [x0, #4184]
	ldr x13, [x0, #4192]
	ldr x14, [x0, #4200]
	ldr x15, [x0, #4208]
	ldr x16, [x0, #4216]
	ubfiz x17, x9, #32, #16
	asr x19, x9, #16
	add x1, x1, x9
	add x3, x3, x9
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x10, #32, #16
	asr x19, x10, #16
	add x2, x2, x10
	add x4, x4, x10
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x11, #32, #16
	asr x19, x11, #16
	add x3, x3, x11
	add x5, x5, x11
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	ubfiz x17, x12, #32, #16
	asr x19, x12, #16
	add x4, x4, x12
	add x6, x6, x12
	sub x4, x4, x17
	sub x5, x5, x19
	add x6, x6, x17
	add x7, x7, x19
	ubfiz x17, x13, #32, #16
	asr x19, x13, #16
	add x5, x5, x13
	add x7, x7, x13
	sub x5, x5, x17
	sub x6, x6, x19
	add x7, x7, x17
	add x8, x8, x19
	ubfiz x17, x14, #32, #16
	asr x19, x14, #16
	add x6, x6, x14
	add x8, x8, x14
	sub x6, x6, x17
	sub x7, x7, x19
	add x8, x8, x17
	mov x20, x19
	ubfiz x17, x15, #32, #16
	asr x19, x15, #16
	add x7, x7, x15
	add x20, x20, x15
	sub x7, x7, x17
	sub x8, x8, x19
	add x20, x20, x17
	mov x21, x19
	ubfiz x17, x16, #32, #16
	asr x19, x16, #16
	add x8, x8, x16
	add x21, x21, x16
	sub x8, x8, x17
	sub x20, x20, x19
	add x21, x21, x17
	mov x22, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	add x20, x20, x8, asr #48
	and x8, x8, #0xffffffffffff
	add x21, x21, x20, asr #48
	and x20, x20, #0xffffffffffff
	add x22, x22, x21, asr #48
	and x21, x21, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x21, #32, #16
	asr x19, x21, #16
	add x2, x2, x21
	add x4, x4, x21
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x22, #32, #16
	asr x19, x22, #16
	add x3, x3, x22
	add x5, x5, x22
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	asr x20, x8, #48
	and x8, x8, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	str x1, [x0, #0]
	str x2, [x0, #8]
	str x3, [x0, #16]
	str x4, [x0, #24]
	str x5, [x0, #32]
	str x6, [x0, #40]
	str x7, [x0, #48]
	str x8, [x0, #56]
	fmov x30, d16
	ret
.globl fe48_mul_chain
.p2align 6
fe48_mul_chain:
	fmov d16, x30
	ldr x1, [x0, #64]
	ldr x2, [x0, #72]
	ldr x3, [x0, #80]
	ldr x4, [x0, #88]
	ldr x5, [x0, #96]
	ldr x6, [x0, #104]
	ldr x7, [x0, #112]
	ldr x8, [x0, #120]
	ldr x9, [x0, #128]
	ldr x10, [x0, #136]
	ldr x11, [x0, #144]
	ldr x12, [x0, #152]
	ldr x13, [x0, #160]
	ldr x14, [x0, #168]
	ldr x15, [x0, #176]
	ldr x16, [x0, #184]
	lsl x17, x9, #15
	lsl x19, x10, #15
	lsl x20, x11, #15
	lsl x21, x12, #15
	lsl x22, x13, #15
	lsl x23, x14, #15
	lsl x24, x15, #15
	lsl x25, x16, #15
	mul x26, x1, x9
	umulh x27, x1, x17
	sub x26, x26, x27, lsl #49
	str x26, [x0, #4096]
	mov x30, x27
	mul x26, x1, x10
	umulh x27, x1, x19
	madd x26, x2, x9, x26
	umulh x28, x2, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4104]
	mov x30, x27
	mul x26, x1, x11
	umulh x27, x1, x20
	madd x26, x2, x10, x26
	umulh x28, x2, x19
	add x27, x27, x28
	madd x26, x3, x9, x26
	umulh x28, x3, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4112]
	mov x30, x27
	mul x26, x1, x12
	umulh x27, x1, x21
	madd x26, x2, x11, x26
	umulh x28, x2, x20
	add x27, x27, x28
	madd x26, x3, x10, x26
	umulh x28, x3, x19
	add x27, x27, x28
	madd x26, x4, x9, x26
	umulh x28, x4, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4120]
	mov x30, x27
	mul x26, x1, x13
	umulh x27, x1, x22
	madd x26, x2, x12, x26
	umulh x28, x2, x21
	add x27, x27, x28
	madd x26, x3, x11, x26
	umulh x28, x3, x20
	add x27, x27, x28
	madd x26, x4, x10, x26
	umulh x28, x4, x19
	add x27, x27, x28
	madd x26, x5, x9, x26
	umulh x28, x5, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4128]
	mov x30, x27
	mul x26, x1, x14
	umulh x27, x1, x23
	madd x26, x2, x13, x26
	umulh x28, x2, x22
	add x27, x27, x28
	madd x26, x3, x12, x26
	umulh x28, x3, x21
	add x27, x27, x28
	madd x26, x4, x11, x26
	umulh x28, x4, x20
	add x27, x27, x28
	madd x26, x5, x10, x26
	umulh x28, x5, x19
	add x27, x27, x28
	madd x26, x6, x9, x26
	umulh x28, x6, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4136]
	mov x30, x27
	mul x26, x1, x15
	umulh x27, x1, x24
	madd x26, x2, x14, x26
	umulh x28, x2, x23
	add x27, x27, x28
	madd x26, x3, x13, x26
	umulh x28, x3, x22
	add x27, x27, x28
	madd x26, x4, x12, x26
	umulh x28, x4, x21
	add x27, x27, x28
	madd x26, x5, x11, x26
	umulh x28, x5, x20
	add x27, x27, x28
	madd x26, x6, x10, x26
	umulh x28, x6, x19
	add x27, x27, x28
	madd x26, x7, x9, x26
	umulh x28, x7, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4144]
	mov x30, x27
	mul x26, x1, x16
	umulh x27, x1, x25
	madd x26, x2, x15, x26
	umulh x28, x2, x24
	add x27, x27, x28
	madd x26, x3, x14, x26
	umulh x28, x3, x23
	add x27, x27, x28
	madd x26, x4, x13, x26
	umulh x28, x4, x22
	add x27, x27, x28
	madd x26, x5, x12, x26
	umulh x28, x5, x21
	add x27, x27, x28
	madd x26, x6, x11, x26
	umulh x28, x6, x20
	add x27, x27, x28
	madd x26, x7, x10, x26
	umulh x28, x7, x19
	add x27, x27, x28
	madd x26, x8, x9, x26
	umulh x28, x8, x17
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4152]
	mov x30, x27
	mul x26, x2, x16
	umulh x27, x2, x25
	madd x26, x3, x15, x26
	umulh x28, x3, x24
	add x27, x27, x28
	madd x26, x4, x14, x26
	umulh x28, x4, x23
	add x27, x27, x28
	madd x26, x5, x13, x26
	umulh x28, x5, x22
	add x27, x27, x28
	madd x26, x6, x12, x26
	umulh x28, x6, x21
	add x27, x27, x28
	madd x26, x7, x11, x26
	umulh x28, x7, x20
	add x27, x27, x28
	madd x26, x8, x10, x26
	umulh x28, x8, x19
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4160]
	mov x30, x27
	mul x26, x3, x16
	umulh x27, x3, x25
	madd x26, x4, x15, x26
	umulh x28, x4, x24
	add x27, x27, x28
	madd x26, x5, x14, x26
	umulh x28, x5, x23
	add x27, x27, x28
	madd x26, x6, x13, x26
	umulh x28, x6, x22
	add x27, x27, x28
	madd x26, x7, x12, x26
	umulh x28, x7, x21
	add x27, x27, x28
	madd x26, x8, x11, x26
	umulh x28, x8, x20
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4168]
	mov x30, x27
	mul x26, x4, x16
	umulh x27, x4, x25
	madd x26, x5, x15, x26
	umulh x28, x5, x24
	add x27, x27, x28
	madd x26, x6, x14, x26
	umulh x28, x6, x23
	add x27, x27, x28
	madd x26, x7, x13, x26
	umulh x28, x7, x22
	add x27, x27, x28
	madd x26, x8, x12, x26
	umulh x28, x8, x21
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4176]
	mov x30, x27
	mul x26, x5, x16
	umulh x27, x5, x25
	madd x26, x6, x15, x26
	umulh x28, x6, x24
	add x27, x27, x28
	madd x26, x7, x14, x26
	umulh x28, x7, x23
	add x27, x27, x28
	madd x26, x8, x13, x26
	umulh x28, x8, x22
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4184]
	mov x30, x27
	mul x26, x6, x16
	umulh x27, x6, x25
	madd x26, x7, x15, x26
	umulh x28, x7, x24
	add x27, x27, x28
	madd x26, x8, x14, x26
	umulh x28, x8, x23
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4192]
	mov x30, x27
	mul x26, x7, x16
	umulh x27, x7, x25
	madd x26, x8, x15, x26
	umulh x28, x8, x24
	add x27, x27, x28
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4200]
	mov x30, x27
	mul x26, x8, x16
	umulh x27, x8, x25
	sub x26, x26, x27, lsl #49
	add x26, x26, x30, lsl #1
	str x26, [x0, #4208]
	mov x30, x27
	lsl x30, x30, #1
	str x30, [x0, #4216]
	ldr x1, [x0, #4096]
	ldr x2, [x0, #4104]
	ldr x3, [x0, #4112]
	ldr x4, [x0, #4120]
	ldr x5, [x0, #4128]
	ldr x6, [x0, #4136]
	ldr x7, [x0, #4144]
	ldr x8, [x0, #4152]
	ldr x9, [x0, #4160]
	ldr x10, [x0, #4168]
	ldr x11, [x0, #4176]
	ldr x12, [x0, #4184]
	ldr x13, [x0, #4192]
	ldr x14, [x0, #4200]
	ldr x15, [x0, #4208]
	ldr x16, [x0, #4216]
	ubfiz x17, x9, #32, #16
	asr x19, x9, #16
	add x1, x1, x9
	add x3, x3, x9
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x10, #32, #16
	asr x19, x10, #16
	add x2, x2, x10
	add x4, x4, x10
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x11, #32, #16
	asr x19, x11, #16
	add x3, x3, x11
	add x5, x5, x11
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	ubfiz x17, x12, #32, #16
	asr x19, x12, #16
	add x4, x4, x12
	add x6, x6, x12
	sub x4, x4, x17
	sub x5, x5, x19
	add x6, x6, x17
	add x7, x7, x19
	ubfiz x17, x13, #32, #16
	asr x19, x13, #16
	add x5, x5, x13
	add x7, x7, x13
	sub x5, x5, x17
	sub x6, x6, x19
	add x7, x7, x17
	add x8, x8, x19
	ubfiz x17, x14, #32, #16
	asr x19, x14, #16
	add x6, x6, x14
	add x8, x8, x14
	sub x6, x6, x17
	sub x7, x7, x19
	add x8, x8, x17
	mov x20, x19
	ubfiz x17, x15, #32, #16
	asr x19, x15, #16
	add x7, x7, x15
	add x20, x20, x15
	sub x7, x7, x17
	sub x8, x8, x19
	add x20, x20, x17
	mov x21, x19
	ubfiz x17, x16, #32, #16
	asr x19, x16, #16
	add x8, x8, x16
	add x21, x21, x16
	sub x8, x8, x17
	sub x20, x20, x19
	add x21, x21, x17
	mov x22, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	add x20, x20, x8, asr #48
	and x8, x8, #0xffffffffffff
	add x21, x21, x20, asr #48
	and x20, x20, #0xffffffffffff
	add x22, x22, x21, asr #48
	and x21, x21, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x21, #32, #16
	asr x19, x21, #16
	add x2, x2, x21
	add x4, x4, x21
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x22, #32, #16
	asr x19, x22, #16
	add x3, x3, x22
	add x5, x5, x22
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	asr x20, x8, #48
	and x8, x8, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	str x1, [x0, #64]
	str x2, [x0, #72]
	str x3, [x0, #80]
	str x4, [x0, #88]
	str x5, [x0, #96]
	str x6, [x0, #104]
	str x7, [x0, #112]
	str x8, [x0, #120]
	fmov x30, d16
	ret
.globl fe48_sqr_apart
.p2align 6
fe48_sqr_apart:
	fmov d16, x30
	ldr x1, [x0, #64]
	ldr x2, [x0, #72]
	ldr x3, [x0, #80]
	ldr x4, [x0, #88]
	ldr x5, [x0, #96]
	ldr x6, [x0, #104]
	ldr x7, [x0, #112]
	ldr x8, [x0, #120]
	lsl x9, x1, #15
	lsl x10, x2, #15
	lsl x11, x3, #15
	lsl x12, x4, #15
	lsl x13, x5, #15
	lsl x14, x6, #15
	lsl x15, x7, #15
	lsl x16, x8, #15
	mul x17, x1, x1
	umulh x19, x1, x9
	sub x17, x17, x19, lsl #49
	str x17, [x0, #4096]
	mov x21, x19
	mul x20, x1, x2
	lsl x17, x20, #1
	umulh x20, x1, x10
	lsl x19, x20, #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4104]
	mov x21, x19
	mul x20, x1, x3
	lsl x17, x20, #1
	umulh x20, x1, x11
	lsl x19, x20, #1
	madd x17, x2, x2, x17
	umulh x20, x2, x10
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4112]
	mov x21, x19
	mul x20, x1, x4
	lsl x17, x20, #1
	umulh x20, x1, x12
	lsl x19, x20, #1
	mul x20, x2, x3
	add x17, x17, x20, lsl #1
	umulh x20, x2, x11
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4120]
	mov x21, x19
	mul x20, x1, x5
	lsl x17, x20, #1
	umulh x20, x1, x13
	lsl x19, x20, #1
	mul x20, x2, x4
	add x17, x17, x20, lsl #1
	umulh x20, x2, x12
	add x19, x19, x20, lsl #1
	madd x17, x3, x3, x17
	umulh x20, x3, x11
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4128]
	mov x21, x19
	mul x20, x1, x6
	lsl x17, x20, #1
	umulh x20, x1, x14
	lsl x19, x20, #1
	mul x20, x2, x5
	add x17, x17, x20, lsl #1
	umulh x20, x2, x13
	add x19, x19, x20, lsl #1
	mul x20, x3, x4
	add x17, x17, x20, lsl #1
	umulh x20, x3, x12
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4136]
	mov x21, x19
	mul x20, x1, x7
	lsl x17, x20, #1
	umulh x20, x1, x15
	lsl x19, x20, #1
	mul x20, x2, x6
	add x17, x17, x20, lsl #1
	umulh x20, x2, x14
	add x19, x19, x20, lsl #1
	mul x20, x3, x5
	add x17, x17, x20, lsl #1
	umulh x20, x3, x13
	add x19, x19, x20, lsl #1
	madd x17, x4, x4, x17
	umulh x20, x4, x12
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4144]
	mov x21, x19
	mul x20, x1, x8
	lsl x17, x20, #1
	umulh x20, x1, x16
	lsl x19, x20, #1
	mul x20, x2, x7
	add x17, x17, x20, lsl #1
	umulh x20, x2, x15
	add x19, x19, x20, lsl #1
	mul x20, x3, x6
	add x17, x17, x20, lsl #1
	umulh x20, x3, x14
	add x19, x19, x20, lsl #1
	mul x20, x4, x5
	add x17, x17, x20, lsl #1
	umulh x20, x4, x13
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4152]
	mov x21, x19
	mul x20, x2, x8
	lsl x17, x20, #1
	umulh x20, x2, x16
	lsl x19, x20, #1
	mul x20, x3, x7
	add x17, x17, x20, lsl #1
	umulh x20, x3, x15
	add x19, x19, x20, lsl #1
	mul x20, x4, x6
	add x17, x17, x20, lsl #1
	umulh x20, x4, x14
	add x19, x19, x20, lsl #1
	madd x17, x5, x5, x17
	umulh x20, x5, x13
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4160]
	mov x21, x19
	mul x20, x3, x8
	lsl x17, x20, #1
	umulh x20, x3, x16
	lsl x19, x20, #1
	mul x20, x4, x7
	add x17, x17, x20, lsl #1
	umulh x20, x4, x15
	add x19, x19, x20, lsl #1
	mul x20, x5, x6
	add x17, x17, x20, lsl #1
	umulh x20, x5, x14
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4168]
	mov x21, x19
	mul x20, x4, x8
	lsl x17, x20, #1
	umulh x20, x4, x16
	lsl x19, x20, #1
	mul x20, x5, x7
	add x17, x17, x20, lsl #1
	umulh x20, x5, x15
	add x19, x19, x20, lsl #1
	madd x17, x6, x6, x17
	umulh x20, x6, x14
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4176]
	mov x21, x19
	mul x20, x5, x8
	lsl x17, x20, #1
	umulh x20, x5, x16
	lsl x19, x20, #1
	mul x20, x6, x7
	add x17, x17, x20, lsl #1
	umulh x20, x6, x15
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4184]
	mov x21, x19
	mul x20, x6, x8
	lsl x17, x20, #1
	umulh x20, x6, x16
	lsl x19, x20, #1
	madd x17, x7, x7, x17
	umulh x20, x7, x15
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4192]
	mov x21, x19
	mul x20, x7, x8
	lsl x17, x20, #1
	umulh x20, x7, x16
	lsl x19, x20, #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4200]
	mov x21, x19
	mul x17, x8, x8
	umulh x19, x8, x16
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4208]
	mov x21, x19
	lsl x21, x21, #1
	str x21, [x0, #4216]
	ldr x1, [x0, #4096]
	ldr x2, [x0, #4104]
	ldr x3, [x0, #4112]
	ldr x4, [x0, #4120]
	ldr x5, [x0, #4128]
	ldr x6, [x0, #4136]
	ldr x7, [x0, #4144]
	ldr x8, [x0, #4152]
	ldr x9, [x0, #4160]
	ldr x10, [x0, #4168]
	ldr x11, [x0, #4176]
	ldr x12, [x0, #4184]
	ldr x13, [x0, #4192]
	ldr x14, [x0, #4200]
	ldr x15, [x0, #4208]
	ldr x16, [x0, #4216]
	ubfiz x17, x9, #32, #16
	asr x19, x9, #16
	add x1, x1, x9
	add x3, x3, x9
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x10, #32, #16
	asr x19, x10, #16
	add x2, x2, x10
	add x4, x4, x10
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x11, #32, #16
	asr x19, x11, #16
	add x3, x3, x11
	add x5, x5, x11
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	ubfiz x17, x12, #32, #16
	asr x19, x12, #16
	add x4, x4, x12
	add x6, x6, x12
	sub x4, x4, x17
	sub x5, x5, x19
	add x6, x6, x17
	add x7, x7, x19
	ubfiz x17, x13, #32, #16
	asr x19, x13, #16
	add x5, x5, x13
	add x7, x7, x13
	sub x5, x5, x17
	sub x6, x6, x19
	add x7, x7, x17
	add x8, x8, x19
	ubfiz x17, x14, #32, #16
	asr x19, x14, #16
	add x6, x6, x14
	add x8, x8, x14
	sub x6, x6, x17
	sub x7, x7, x19
	add x8, x8, x17
	mov x20, x19
	ubfiz x17, x15, #32, #16
	asr x19, x15, #16
	add x7, x7, x15
	add x20, x20, x15
	sub x7, x7, x17
	sub x8, x8, x19
	add x20, x20, x17
	mov x21, x19
	ubfiz x17, x16, #32, #16
	asr x19, x16, #16
	add x8, x8, x16
	add x21, x21, x16
	sub x8, x8, x17
	sub x20, x20, x19
	add x21, x21, x17
	mov x22, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	add x20, x20, x8, asr #48
	and x8, x8, #0xffffffffffff
	add x21, x21, x20, asr #48
	and x20, x20, #0xffffffffffff
	add x22, x22, x21, asr #48
	and x21, x21, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x21, #32, #16
	asr x19, x21, #16
	add x2, x2, x21
	add x4, x4, x21
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x22, #32, #16
	asr x19, x22, #16
	add x3, x3, x22
	add x5, x5, x22
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	asr x20, x8, #48
	and x8, x8, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	str x1, [x0, #0]
	str x2, [x0, #8]
	str x3, [x0, #16]
	str x4, [x0, #24]
	str x5, [x0, #32]
	str x6, [x0, #40]
	str x7, [x0, #48]
	str x8, [x0, #56]
	fmov x30, d16
	ret
.globl fe48_sqr_chain
.p2align 6
fe48_sqr_chain:
	fmov d16, x30
	ldr x1, [x0, #64]
	ldr x2, [x0, #72]
	ldr x3, [x0, #80]
	ldr x4, [x0, #88]
	ldr x5, [x0, #96]
	ldr x6, [x0, #104]
	ldr x7, [x0, #112]
	ldr x8, [x0, #120]
	lsl x9, x1, #15
	lsl x10, x2, #15
	lsl x11, x3, #15
	lsl x12, x4, #15
	lsl x13, x5, #15
	lsl x14, x6, #15
	lsl x15, x7, #15
	lsl x16, x8, #15
	mul x17, x1, x1
	umulh x19, x1, x9
	sub x17, x17, x19, lsl #49
	str x17, [x0, #4096]
	mov x21, x19
	mul x20, x1, x2
	lsl x17, x20, #1
	umulh x20, x1, x10
	lsl x19, x20, #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4104]
	mov x21, x19
	mul x20, x1, x3
	lsl x17, x20, #1
	umulh x20, x1, x11
	lsl x19, x20, #1
	madd x17, x2, x2, x17
	umulh x20, x2, x10
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4112]
	mov x21, x19
	mul x20, x1, x4
	lsl x17, x20, #1
	umulh x20, x1, x12
	lsl x19, x20, #1
	mul x20, x2, x3
	add x17, x17, x20, lsl #1
	umulh x20, x2, x11
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4120]
	mov x21, x19
	mul x20, x1, x5
	lsl x17, x20, #1
	umulh x20, x1, x13
	lsl x19, x20, #1
	mul x20, x2, x4
	add x17, x17, x20, lsl #1
	umulh x20, x2, x12
	add x19, x19, x20, lsl #1
	madd x17, x3, x3, x17
	umulh x20, x3, x11
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4128]
	mov x21, x19
	mul x20, x1, x6
	lsl x17, x20, #1
	umulh x20, x1, x14
	lsl x19, x20, #1
	mul x20, x2, x5
	add x17, x17, x20, lsl #1
	umulh x20, x2, x13
	add x19, x19, x20, lsl #1
	mul x20, x3, x4
	add x17, x17, x20, lsl #1
	umulh x20, x3, x12
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4136]
	mov x21, x19
	mul x20, x1, x7
	lsl x17, x20, #1
	umulh x20, x1, x15
	lsl x19, x20, #1
	mul x20, x2, x6
	add x17, x17, x20, lsl #1
	umulh x20, x2, x14
	add x19, x19, x20, lsl #1
	mul x20, x3, x5
	add x17, x17, x20, lsl #1
	umulh x20, x3, x13
	add x19, x19, x20, lsl #1
	madd x17, x4, x4, x17
	umulh x20, x4, x12
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4144]
	mov x21, x19
	mul x20, x1, x8
	lsl x17, x20, #1
	umulh x20, x1, x16
	lsl x19, x20, #1
	mul x20, x2, x7
	add x17, x17, x20, lsl #1
	umulh x20, x2, x15
	add x19, x19, x20, lsl #1
	mul x20, x3, x6
	add x17, x17, x20, lsl #1
	umulh x20, x3, x14
	add x19, x19, x20, lsl #1
	mul x20, x4, x5
	add x17, x17, x20, lsl #1
	umulh x20, x4, x13
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4152]
	mov x21, x19
	mul x20, x2, x8
	lsl x17, x20, #1
	umulh x20, x2, x16
	lsl x19, x20, #1
	mul x20, x3, x7
	add x17, x17, x20, lsl #1
	umulh x20, x3, x15
	add x19, x19, x20, lsl #1
	mul x20, x4, x6
	add x17, x17, x20, lsl #1
	umulh x20, x4, x14
	add x19, x19, x20, lsl #1
	madd x17, x5, x5, x17
	umulh x20, x5, x13
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4160]
	mov x21, x19
	mul x20, x3, x8
	lsl x17, x20, #1
	umulh x20, x3, x16
	lsl x19, x20, #1
	mul x20, x4, x7
	add x17, x17, x20, lsl #1
	umulh x20, x4, x15
	add x19, x19, x20, lsl #1
	mul x20, x5, x6
	add x17, x17, x20, lsl #1
	umulh x20, x5, x14
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4168]
	mov x21, x19
	mul x20, x4, x8
	lsl x17, x20, #1
	umulh x20, x4, x16
	lsl x19, x20, #1
	mul x20, x5, x7
	add x17, x17, x20, lsl #1
	umulh x20, x5, x15
	add x19, x19, x20, lsl #1
	madd x17, x6, x6, x17
	umulh x20, x6, x14
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4176]
	mov x21, x19
	mul x20, x5, x8
	lsl x17, x20, #1
	umulh x20, x5, x16
	lsl x19, x20, #1
	mul x20, x6, x7
	add x17, x17, x20, lsl #1
	umulh x20, x6, x15
	add x19, x19, x20, lsl #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4184]
	mov x21, x19
	mul x20, x6, x8
	lsl x17, x20, #1
	umulh x20, x6, x16
	lsl x19, x20, #1
	madd x17, x7, x7, x17
	umulh x20, x7, x15
	add x19, x19, x20
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4192]
	mov x21, x19
	mul x20, x7, x8
	lsl x17, x20, #1
	umulh x20, x7, x16
	lsl x19, x20, #1
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4200]
	mov x21, x19
	mul x17, x8, x8
	umulh x19, x8, x16
	sub x17, x17, x19, lsl #49
	add x17, x17, x21, lsl #1
	str x17, [x0, #4208]
	mov x21, x19
	lsl x21, x21, #1
	str x21, [x0, #4216]
	ldr x1, [x0, #4096]
	ldr x2, [x0, #4104]
	ldr x3, [x0, #4112]
	ldr x4, [x0, #4120]
	ldr x5, [x0, #4128]
	ldr x6, [x0, #4136]
	ldr x7, [x0, #4144]
	ldr x8, [x0, #4152]
	ldr x9, [x0, #4160]
	ldr x10, [x0, #4168]
	ldr x11, [x0, #4176]
	ldr x12, [x0, #4184]
	ldr x13, [x0, #4192]
	ldr x14, [x0, #4200]
	ldr x15, [x0, #4208]
	ldr x16, [x0, #4216]
	ubfiz x17, x9, #32, #16
	asr x19, x9, #16
	add x1, x1, x9
	add x3, x3, x9
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x10, #32, #16
	asr x19, x10, #16
	add x2, x2, x10
	add x4, x4, x10
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x11, #32, #16
	asr x19, x11, #16
	add x3, x3, x11
	add x5, x5, x11
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	ubfiz x17, x12, #32, #16
	asr x19, x12, #16
	add x4, x4, x12
	add x6, x6, x12
	sub x4, x4, x17
	sub x5, x5, x19
	add x6, x6, x17
	add x7, x7, x19
	ubfiz x17, x13, #32, #16
	asr x19, x13, #16
	add x5, x5, x13
	add x7, x7, x13
	sub x5, x5, x17
	sub x6, x6, x19
	add x7, x7, x17
	add x8, x8, x19
	ubfiz x17, x14, #32, #16
	asr x19, x14, #16
	add x6, x6, x14
	add x8, x8, x14
	sub x6, x6, x17
	sub x7, x7, x19
	add x8, x8, x17
	mov x20, x19
	ubfiz x17, x15, #32, #16
	asr x19, x15, #16
	add x7, x7, x15
	add x20, x20, x15
	sub x7, x7, x17
	sub x8, x8, x19
	add x20, x20, x17
	mov x21, x19
	ubfiz x17, x16, #32, #16
	asr x19, x16, #16
	add x8, x8, x16
	add x21, x21, x16
	sub x8, x8, x17
	sub x20, x20, x19
	add x21, x21, x17
	mov x22, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	add x20, x20, x8, asr #48
	and x8, x8, #0xffffffffffff
	add x21, x21, x20, asr #48
	and x20, x20, #0xffffffffffff
	add x22, x22, x21, asr #48
	and x21, x21, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	ubfiz x17, x21, #32, #16
	asr x19, x21, #16
	add x2, x2, x21
	add x4, x4, x21
	sub x2, x2, x17
	sub x3, x3, x19
	add x4, x4, x17
	add x5, x5, x19
	ubfiz x17, x22, #32, #16
	asr x19, x22, #16
	add x3, x3, x22
	add x5, x5, x22
	sub x3, x3, x17
	sub x4, x4, x19
	add x5, x5, x17
	add x6, x6, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	add x5, x5, x4, asr #48
	and x4, x4, #0xffffffffffff
	add x6, x6, x5, asr #48
	and x5, x5, #0xffffffffffff
	add x7, x7, x6, asr #48
	and x6, x6, #0xffffffffffff
	add x8, x8, x7, asr #48
	and x7, x7, #0xffffffffffff
	asr x20, x8, #48
	and x8, x8, #0xffffffffffff
	ubfiz x17, x20, #32, #16
	asr x19, x20, #16
	add x1, x1, x20
	add x3, x3, x20
	sub x1, x1, x17
	sub x2, x2, x19
	add x3, x3, x17
	add x4, x4, x19
	add x2, x2, x1, asr #48
	and x1, x1, #0xffffffffffff
	add x3, x3, x2, asr #48
	and x2, x2, #0xffffffffffff
	add x4, x4, x3, asr #48
	and x3, x3, #0xffffffffffff
	str x1, [x0, #64]
	str x2, [x0, #72]
	str x3, [x0, #80]
	str x4, [x0, #88]
	str x5, [x0, #96]
	str x6, [x0, #104]
	str x7, [x0, #112]
	str x8, [x0, #120]
	fmov x30, d16
	ret

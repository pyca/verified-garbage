	.text
	.p2align 6
	.globl vgp512_old_00
vgp512_old_00:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
21:
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #128]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #136]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #144]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #152]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #160]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #168]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #176]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #184]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #192]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #200]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #208]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #216]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #224]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #232]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #240]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #248]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #256]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #264]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #272]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #280]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #288]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #296]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #304]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #312]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #320]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #328]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #336]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #344]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #352]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #360]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #368]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #376]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #384]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #392]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #400]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #408]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #416]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #424]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #432]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #440]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #448]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #456]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #464]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #472]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #480]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #488]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #496]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #504]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #512]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #520]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #528]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #536]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #544]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #552]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #560]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #568]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #576]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #584]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #592]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #600]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #608]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #616]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #624]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #632]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_old_10
vgp512_old_10:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
21:
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #128]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #136]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #144]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #152]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #160]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #168]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #176]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #184]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #192]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #200]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #208]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #216]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #224]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #232]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #240]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #248]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #256]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #264]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #272]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #280]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #288]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #296]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #304]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #312]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #320]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #328]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #336]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #344]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #352]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #360]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #368]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #376]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #384]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #392]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #400]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #408]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #416]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #424]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #432]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #440]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #448]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #456]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #464]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #472]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #480]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #488]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #496]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #504]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #512]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #520]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #528]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #536]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #544]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #552]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #560]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #568]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #576]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #584]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #592]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #600]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #608]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #616]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #624]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #632]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_old_20
vgp512_old_20:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
21:
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #128]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #136]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #144]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #152]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #160]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #168]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #176]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #184]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #192]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #200]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #208]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #216]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #224]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #232]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #240]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #248]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #256]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #264]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #272]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #280]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #288]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #296]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #304]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #312]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #320]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #328]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #336]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #344]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #352]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #360]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #368]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #376]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #384]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #392]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #400]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #408]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #416]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #424]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #432]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #440]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #448]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #456]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #464]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #472]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #480]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #488]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #496]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #504]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #512]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #520]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #528]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #536]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #544]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #552]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #560]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #568]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #576]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #584]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #592]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #600]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #608]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #616]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #624]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #632]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_old_01
vgp512_old_01:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
21:
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #128]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #136]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #144]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #152]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #160]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #168]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #176]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #184]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #192]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #200]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #208]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #216]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #224]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #232]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #240]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #248]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #256]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #264]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #272]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #280]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #288]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #296]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #304]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #312]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #320]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #328]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #336]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #344]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #352]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #360]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #368]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #376]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #384]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #392]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #400]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #408]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #416]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #424]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #432]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #440]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #448]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #456]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #464]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #472]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #480]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #488]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #496]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #504]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #512]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #520]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #528]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #536]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #544]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #552]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #560]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #568]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #576]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #584]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #592]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #600]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #608]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #616]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #624]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #632]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_old_11
vgp512_old_11:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
21:
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #128]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #136]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #144]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #152]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #160]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #168]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #176]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #184]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #192]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #200]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #208]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #216]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #224]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #232]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #240]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #248]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #256]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #264]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #272]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #280]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #288]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #296]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #304]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #312]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #320]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #328]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #336]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #344]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #352]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #360]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #368]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #376]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #384]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #392]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #400]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #408]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #416]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #424]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #432]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #440]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #448]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #456]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #464]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #472]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #480]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #488]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #496]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #504]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #512]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #520]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #528]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #536]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #544]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #552]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #560]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #568]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #576]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #584]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #592]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #600]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #608]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #616]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #624]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #632]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_old_21
vgp512_old_21:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
21:
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #128]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #136]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #144]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #152]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #160]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #168]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #176]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #184]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #192]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #200]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #208]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #216]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #224]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #232]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #240]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #248]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #256]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #264]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #272]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #280]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #288]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #296]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #304]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #312]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #320]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #328]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #336]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #344]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #352]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #360]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #368]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #376]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #384]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #392]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #400]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #408]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #416]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #424]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #432]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #440]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #448]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #456]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #464]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #472]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #480]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #488]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #496]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #504]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #512]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #520]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #528]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #536]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #544]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #552]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #560]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #568]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #576]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #584]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #592]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #600]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #608]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #616]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #624]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #632]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_new_00
vgp512_new_00:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	mov v17.d[1], x3
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
	umov x4, v17.d[1]
	ldr q0, [x3, #128]
	ldr q1, [x3, #144]
	ldr q2, [x3, #160]
	ldr q3, [x3, #176]
	stp q0, q1, [x4, #0]
	stp q2, q3, [x4, #32]
	ldr q0, [x3, #192]
	ldr q1, [x3, #208]
	ldr q2, [x3, #224]
	ldr q3, [x3, #240]
	stp q0, q1, [x4, #64]
	stp q2, q3, [x4, #96]
	ldr q0, [x3, #256]
	ldr q1, [x3, #272]
	ldr q2, [x3, #288]
	ldr q3, [x3, #304]
	stp q0, q1, [x4, #128]
	stp q2, q3, [x4, #160]
	ldr q0, [x3, #320]
	ldr q1, [x3, #336]
	ldr q2, [x3, #352]
	ldr q3, [x3, #368]
	stp q0, q1, [x4, #192]
	stp q2, q3, [x4, #224]
	ldr q0, [x3, #384]
	ldr q1, [x3, #400]
	ldr q2, [x3, #416]
	ldr q3, [x3, #432]
	stp q0, q1, [x4, #256]
	stp q2, q3, [x4, #288]
	ldr q0, [x3, #448]
	ldr q1, [x3, #464]
	ldr q2, [x3, #480]
	ldr q3, [x3, #496]
	stp q0, q1, [x4, #320]
	stp q2, q3, [x4, #352]
	ldr q0, [x3, #512]
	ldr q1, [x3, #528]
	ldr q2, [x3, #544]
	ldr q3, [x3, #560]
	stp q0, q1, [x4, #384]
	stp q2, q3, [x4, #416]
	ldr q0, [x3, #576]
	ldr q1, [x3, #592]
	ldr q2, [x3, #608]
	ldr q3, [x3, #624]
	stp q0, q1, [x4, #448]
	stp q2, q3, [x4, #480]
	add x4, x4, #512
	mov v23.d[0], x4
21:
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	umov x3, v17.d[1]
24:
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	add x11, x11, x0
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x11, x11, x2
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	add x10, x10, x0
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x10, x10, x1
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	add x9, x9, x0
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x9, x9, x2
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	add x8, x8, x0
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x8, x8, x1
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	add x7, x7, x0
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x7, x7, x2
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	add x6, x6, x0
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x6, x6, x1
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	add x5, x5, x0
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x5, x5, x2
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	add x4, x4, x0
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x4, x4, x1
	add x3, x3, #128
	umov x0, v23.d[0]
	sub x0, x0, x3
	cbnz x0, 24b
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_new_11
vgp512_new_11:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	mov v17.d[1], x3
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
	umov x4, v17.d[1]
	ldr q0, [x3, #128]
	ldr q1, [x3, #144]
	ldr q2, [x3, #160]
	ldr q3, [x3, #176]
	stp q0, q1, [x4, #0]
	stp q2, q3, [x4, #32]
	ldr q0, [x3, #192]
	ldr q1, [x3, #208]
	ldr q2, [x3, #224]
	ldr q3, [x3, #240]
	stp q0, q1, [x4, #64]
	stp q2, q3, [x4, #96]
	ldr q0, [x3, #256]
	ldr q1, [x3, #272]
	ldr q2, [x3, #288]
	ldr q3, [x3, #304]
	stp q0, q1, [x4, #128]
	stp q2, q3, [x4, #160]
	ldr q0, [x3, #320]
	ldr q1, [x3, #336]
	ldr q2, [x3, #352]
	ldr q3, [x3, #368]
	stp q0, q1, [x4, #192]
	stp q2, q3, [x4, #224]
	ldr q0, [x3, #384]
	ldr q1, [x3, #400]
	ldr q2, [x3, #416]
	ldr q3, [x3, #432]
	stp q0, q1, [x4, #256]
	stp q2, q3, [x4, #288]
	ldr q0, [x3, #448]
	ldr q1, [x3, #464]
	ldr q2, [x3, #480]
	ldr q3, [x3, #496]
	stp q0, q1, [x4, #320]
	stp q2, q3, [x4, #352]
	ldr q0, [x3, #512]
	ldr q1, [x3, #528]
	ldr q2, [x3, #544]
	ldr q3, [x3, #560]
	stp q0, q1, [x4, #384]
	stp q2, q3, [x4, #416]
	ldr q0, [x3, #576]
	ldr q1, [x3, #592]
	ldr q2, [x3, #608]
	ldr q3, [x3, #624]
	stp q0, q1, [x4, #448]
	stp q2, q3, [x4, #480]
	add x4, x4, #512
	mov v23.d[0], x4
21:
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	umov x3, v17.d[1]
24:
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	eor x0, x9, x10
	and x0, x0, x8
	eor x0, x0, x10
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	eor x0, x8, x9
	and x0, x0, x7
	eor x0, x0, x9
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	eor x0, x7, x8
	and x0, x0, x6
	eor x0, x0, x8
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	eor x0, x6, x7
	and x0, x0, x5
	eor x0, x0, x7
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	eor x0, x5, x6
	and x0, x0, x4
	eor x0, x0, x6
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	eor x0, x4, x5
	and x0, x0, x11
	eor x0, x0, x5
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	eor x0, x11, x4
	and x0, x0, x10
	eor x0, x0, x4
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	eor x0, x10, x11
	and x0, x0, x9
	eor x0, x0, x11
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	add x3, x3, #128
	umov x0, v23.d[0]
	sub x0, x0, x3
	cbnz x0, 24b
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp512_new_21
vgp512_new_21:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	mov v17.d[1], x3
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
	umov x4, v17.d[1]
	ldr q0, [x3, #128]
	ldr q1, [x3, #144]
	ldr q2, [x3, #160]
	ldr q3, [x3, #176]
	stp q0, q1, [x4, #0]
	stp q2, q3, [x4, #32]
	ldr q0, [x3, #192]
	ldr q1, [x3, #208]
	ldr q2, [x3, #224]
	ldr q3, [x3, #240]
	stp q0, q1, [x4, #64]
	stp q2, q3, [x4, #96]
	ldr q0, [x3, #256]
	ldr q1, [x3, #272]
	ldr q2, [x3, #288]
	ldr q3, [x3, #304]
	stp q0, q1, [x4, #128]
	stp q2, q3, [x4, #160]
	ldr q0, [x3, #320]
	ldr q1, [x3, #336]
	ldr q2, [x3, #352]
	ldr q3, [x3, #368]
	stp q0, q1, [x4, #192]
	stp q2, q3, [x4, #224]
	ldr q0, [x3, #384]
	ldr q1, [x3, #400]
	ldr q2, [x3, #416]
	ldr q3, [x3, #432]
	stp q0, q1, [x4, #256]
	stp q2, q3, [x4, #288]
	ldr q0, [x3, #448]
	ldr q1, [x3, #464]
	ldr q2, [x3, #480]
	ldr q3, [x3, #496]
	stp q0, q1, [x4, #320]
	stp q2, q3, [x4, #352]
	ldr q0, [x3, #512]
	ldr q1, [x3, #528]
	ldr q2, [x3, #544]
	ldr q3, [x3, #560]
	stp q0, q1, [x4, #384]
	stp q2, q3, [x4, #416]
	ldr q0, [x3, #576]
	ldr q1, [x3, #592]
	ldr q2, [x3, #608]
	ldr q3, [x3, #624]
	stp q0, q1, [x4, #448]
	stp q2, q3, [x4, #480]
	add x4, x4, #512
	mov v23.d[0], x4
21:
	adrp x3, vgp_k512
	add x3, x3, :lo12:vgp_k512
	umov x0, v16.d[1]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	ldp x21, x22, [x0, #64]
	ldp x23, x24, [x0, #80]
	ldp x25, x26, [x0, #96]
	ldp x27, x28, [x0, #112]
	rev x12, x12
	rev x13, x13
	rev x14, x14
	rev x15, x15
	rev x16, x16
	rev x17, x17
	rev x19, x19
	rev x20, x20
	rev x21, x21
	rev x22, x22
	rev x23, x23
	rev x24, x24
	rev x25, x25
	rev x26, x26
	rev x27, x27
	rev x28, x28
	add x0, x0, #128
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldp x4, x5, [x0, #0]
	ldp x6, x7, [x0, #16]
	ldp x8, x9, [x0, #32]
	ldp x10, x11, [x0, #48]
	eor x2, x5, x6
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	umov x3, v17.d[1]
24:
	lsr x0, x13, #7
	eor x0, x0, x13, ror #1
	eor x0, x0, x13, ror #8
	add x12, x12, x0
	lsr x0, x27, #6
	eor x0, x0, x27, ror #19
	eor x0, x0, x27, ror #61
	add x12, x12, x22
	add x12, x12, x0
	ldr x0, [x3, #0]
	add x11, x11, x12
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x14, #7
	eor x0, x0, x14, ror #1
	eor x0, x0, x14, ror #8
	add x13, x13, x0
	lsr x0, x28, #6
	eor x0, x0, x28, ror #19
	eor x0, x0, x28, ror #61
	add x13, x13, x23
	add x13, x13, x0
	ldr x0, [x3, #8]
	add x10, x10, x13
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x15, #7
	eor x0, x0, x15, ror #1
	eor x0, x0, x15, ror #8
	add x14, x14, x0
	lsr x0, x12, #6
	eor x0, x0, x12, ror #19
	eor x0, x0, x12, ror #61
	add x14, x14, x24
	add x14, x14, x0
	ldr x0, [x3, #16]
	add x9, x9, x14
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x16, #7
	eor x0, x0, x16, ror #1
	eor x0, x0, x16, ror #8
	add x15, x15, x0
	lsr x0, x13, #6
	eor x0, x0, x13, ror #19
	eor x0, x0, x13, ror #61
	add x15, x15, x25
	add x15, x15, x0
	ldr x0, [x3, #24]
	add x8, x8, x15
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x17, #7
	eor x0, x0, x17, ror #1
	eor x0, x0, x17, ror #8
	add x16, x16, x0
	lsr x0, x14, #6
	eor x0, x0, x14, ror #19
	eor x0, x0, x14, ror #61
	add x16, x16, x26
	add x16, x16, x0
	ldr x0, [x3, #32]
	add x7, x7, x16
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x19, #7
	eor x0, x0, x19, ror #1
	eor x0, x0, x19, ror #8
	add x17, x17, x0
	lsr x0, x15, #6
	eor x0, x0, x15, ror #19
	eor x0, x0, x15, ror #61
	add x17, x17, x27
	add x17, x17, x0
	ldr x0, [x3, #40]
	add x6, x6, x17
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x20, #7
	eor x0, x0, x20, ror #1
	eor x0, x0, x20, ror #8
	add x19, x19, x0
	lsr x0, x16, #6
	eor x0, x0, x16, ror #19
	eor x0, x0, x16, ror #61
	add x19, x19, x28
	add x19, x19, x0
	ldr x0, [x3, #48]
	add x5, x5, x19
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x21, #7
	eor x0, x0, x21, ror #1
	eor x0, x0, x21, ror #8
	add x20, x20, x0
	lsr x0, x17, #6
	eor x0, x0, x17, ror #19
	eor x0, x0, x17, ror #61
	add x20, x20, x12
	add x20, x20, x0
	ldr x0, [x3, #56]
	add x4, x4, x20
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	lsr x0, x22, #7
	eor x0, x0, x22, ror #1
	eor x0, x0, x22, ror #8
	add x21, x21, x0
	lsr x0, x19, #6
	eor x0, x0, x19, ror #19
	eor x0, x0, x19, ror #61
	add x21, x21, x13
	add x21, x21, x0
	ldr x0, [x3, #64]
	add x11, x11, x21
	add x11, x11, x0
	and x0, x8, x9
	add x11, x11, x0
	bic x0, x10, x8
	add x11, x11, x0
	ror x0, x8, #14
	eor x0, x0, x8, ror #18
	eor x0, x0, x8, ror #41
	add x11, x11, x0
	add x7, x7, x11
	ror x0, x4, #28
	eor x0, x0, x4, ror #34
	eor x0, x0, x4, ror #39
	eor x1, x4, x5
	and x2, x2, x1
	eor x2, x2, x5
	add x0, x0, x2
	add x11, x11, x0
	lsr x0, x23, #7
	eor x0, x0, x23, ror #1
	eor x0, x0, x23, ror #8
	add x22, x22, x0
	lsr x0, x20, #6
	eor x0, x0, x20, ror #19
	eor x0, x0, x20, ror #61
	add x22, x22, x14
	add x22, x22, x0
	ldr x0, [x3, #72]
	add x10, x10, x22
	add x10, x10, x0
	and x0, x7, x8
	add x10, x10, x0
	bic x0, x9, x7
	add x10, x10, x0
	ror x0, x7, #14
	eor x0, x0, x7, ror #18
	eor x0, x0, x7, ror #41
	add x10, x10, x0
	add x6, x6, x10
	ror x0, x11, #28
	eor x0, x0, x11, ror #34
	eor x0, x0, x11, ror #39
	eor x2, x11, x4
	and x1, x1, x2
	eor x1, x1, x4
	add x0, x0, x1
	add x10, x10, x0
	lsr x0, x24, #7
	eor x0, x0, x24, ror #1
	eor x0, x0, x24, ror #8
	add x23, x23, x0
	lsr x0, x21, #6
	eor x0, x0, x21, ror #19
	eor x0, x0, x21, ror #61
	add x23, x23, x15
	add x23, x23, x0
	ldr x0, [x3, #80]
	add x9, x9, x23
	add x9, x9, x0
	and x0, x6, x7
	add x9, x9, x0
	bic x0, x8, x6
	add x9, x9, x0
	ror x0, x6, #14
	eor x0, x0, x6, ror #18
	eor x0, x0, x6, ror #41
	add x9, x9, x0
	add x5, x5, x9
	ror x0, x10, #28
	eor x0, x0, x10, ror #34
	eor x0, x0, x10, ror #39
	eor x1, x10, x11
	and x2, x2, x1
	eor x2, x2, x11
	add x0, x0, x2
	add x9, x9, x0
	lsr x0, x25, #7
	eor x0, x0, x25, ror #1
	eor x0, x0, x25, ror #8
	add x24, x24, x0
	lsr x0, x22, #6
	eor x0, x0, x22, ror #19
	eor x0, x0, x22, ror #61
	add x24, x24, x16
	add x24, x24, x0
	ldr x0, [x3, #88]
	add x8, x8, x24
	add x8, x8, x0
	and x0, x5, x6
	add x8, x8, x0
	bic x0, x7, x5
	add x8, x8, x0
	ror x0, x5, #14
	eor x0, x0, x5, ror #18
	eor x0, x0, x5, ror #41
	add x8, x8, x0
	add x4, x4, x8
	ror x0, x9, #28
	eor x0, x0, x9, ror #34
	eor x0, x0, x9, ror #39
	eor x2, x9, x10
	and x1, x1, x2
	eor x1, x1, x10
	add x0, x0, x1
	add x8, x8, x0
	lsr x0, x26, #7
	eor x0, x0, x26, ror #1
	eor x0, x0, x26, ror #8
	add x25, x25, x0
	lsr x0, x23, #6
	eor x0, x0, x23, ror #19
	eor x0, x0, x23, ror #61
	add x25, x25, x17
	add x25, x25, x0
	ldr x0, [x3, #96]
	add x7, x7, x25
	add x7, x7, x0
	and x0, x4, x5
	add x7, x7, x0
	bic x0, x6, x4
	add x7, x7, x0
	ror x0, x4, #14
	eor x0, x0, x4, ror #18
	eor x0, x0, x4, ror #41
	add x7, x7, x0
	add x11, x11, x7
	ror x0, x8, #28
	eor x0, x0, x8, ror #34
	eor x0, x0, x8, ror #39
	eor x1, x8, x9
	and x2, x2, x1
	eor x2, x2, x9
	add x0, x0, x2
	add x7, x7, x0
	lsr x0, x27, #7
	eor x0, x0, x27, ror #1
	eor x0, x0, x27, ror #8
	add x26, x26, x0
	lsr x0, x24, #6
	eor x0, x0, x24, ror #19
	eor x0, x0, x24, ror #61
	add x26, x26, x19
	add x26, x26, x0
	ldr x0, [x3, #104]
	add x6, x6, x26
	add x6, x6, x0
	and x0, x11, x4
	add x6, x6, x0
	bic x0, x5, x11
	add x6, x6, x0
	ror x0, x11, #14
	eor x0, x0, x11, ror #18
	eor x0, x0, x11, ror #41
	add x6, x6, x0
	add x10, x10, x6
	ror x0, x7, #28
	eor x0, x0, x7, ror #34
	eor x0, x0, x7, ror #39
	eor x2, x7, x8
	and x1, x1, x2
	eor x1, x1, x8
	add x0, x0, x1
	add x6, x6, x0
	lsr x0, x28, #7
	eor x0, x0, x28, ror #1
	eor x0, x0, x28, ror #8
	add x27, x27, x0
	lsr x0, x25, #6
	eor x0, x0, x25, ror #19
	eor x0, x0, x25, ror #61
	add x27, x27, x20
	add x27, x27, x0
	ldr x0, [x3, #112]
	add x5, x5, x27
	add x5, x5, x0
	and x0, x10, x11
	add x5, x5, x0
	bic x0, x4, x10
	add x5, x5, x0
	ror x0, x10, #14
	eor x0, x0, x10, ror #18
	eor x0, x0, x10, ror #41
	add x5, x5, x0
	add x9, x9, x5
	ror x0, x6, #28
	eor x0, x0, x6, ror #34
	eor x0, x0, x6, ror #39
	eor x1, x6, x7
	and x2, x2, x1
	eor x2, x2, x7
	add x0, x0, x2
	add x5, x5, x0
	lsr x0, x12, #7
	eor x0, x0, x12, ror #1
	eor x0, x0, x12, ror #8
	add x28, x28, x0
	lsr x0, x26, #6
	eor x0, x0, x26, ror #19
	eor x0, x0, x26, ror #61
	add x28, x28, x21
	add x28, x28, x0
	ldr x0, [x3, #120]
	add x4, x4, x28
	add x4, x4, x0
	and x0, x9, x10
	add x4, x4, x0
	bic x0, x11, x9
	add x4, x4, x0
	ror x0, x9, #14
	eor x0, x0, x9, ror #18
	eor x0, x0, x9, ror #41
	add x4, x4, x0
	add x8, x8, x4
	ror x0, x5, #28
	eor x0, x0, x5, ror #34
	eor x0, x0, x5, ror #39
	eor x2, x5, x6
	and x1, x1, x2
	eor x1, x1, x6
	add x0, x0, x1
	add x4, x4, x0
	add x3, x3, #128
	umov x0, v23.d[0]
	sub x0, x0, x3
	cbnz x0, 24b
	umov x0, v16.d[0]
	ldp x12, x13, [x0, #0]
	ldp x14, x15, [x0, #16]
	ldp x16, x17, [x0, #32]
	ldp x19, x20, [x0, #48]
	add x4, x4, x12
	add x5, x5, x13
	add x6, x6, x14
	add x7, x7, x15
	add x8, x8, x16
	add x9, x9, x17
	add x10, x10, x19
	add x11, x11, x20
	stp x4, x5, [x0, #0]
	stp x6, x7, [x0, #16]
	stp x8, x9, [x0, #32]
	stp x10, x11, [x0, #48]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_old_00
vgp256_old_00:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
21:
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #64]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #68]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #72]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #76]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #80]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #84]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #88]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #92]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #96]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #100]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #104]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #108]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #112]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #116]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #120]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #124]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #128]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #132]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #136]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #140]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #144]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #148]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #152]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #156]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #160]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #164]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #168]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #172]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #176]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #180]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #184]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #188]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #192]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #196]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #200]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #204]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #208]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #212]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #216]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #220]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #224]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #228]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #232]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #236]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #240]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #244]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #248]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #252]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_old_10
vgp256_old_10:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
21:
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #64]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #68]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #72]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #76]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #80]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #84]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #88]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #92]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #96]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #100]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #104]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #108]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #112]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #116]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #120]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #124]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #128]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #132]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #136]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #140]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #144]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #148]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #152]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #156]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #160]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #164]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #168]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #172]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #176]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #180]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #184]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #188]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #192]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #196]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #200]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #204]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #208]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #212]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #216]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #220]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #224]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #228]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #232]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #236]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #240]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #244]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #248]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #252]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_old_20
vgp256_old_20:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
21:
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #64]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #68]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #72]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #76]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #80]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #84]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #88]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #92]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #96]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #100]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #104]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #108]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #112]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #116]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #120]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #124]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #128]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #132]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #136]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #140]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #144]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #148]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #152]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #156]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #160]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #164]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #168]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #172]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #176]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #180]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #184]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #188]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #192]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #196]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #200]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #204]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #208]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #212]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #216]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #220]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #224]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #228]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #232]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #236]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #240]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #244]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #248]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #252]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_old_01
vgp256_old_01:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
21:
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #64]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #68]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #72]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #76]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #80]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #84]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #88]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #92]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #96]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #100]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #104]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #108]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #112]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #116]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #120]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #124]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #128]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #132]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #136]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #140]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #144]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #148]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #152]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #156]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #160]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #164]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #168]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #172]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #176]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #180]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #184]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #188]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #192]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #196]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #200]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #204]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #208]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #212]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #216]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #220]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #224]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #228]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #232]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #236]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #240]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #244]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #248]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #252]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_old_11
vgp256_old_11:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
21:
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #64]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #68]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #72]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #76]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #80]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #84]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #88]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #92]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #96]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #100]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #104]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #108]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #112]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #116]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #120]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #124]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #128]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #132]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #136]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #140]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #144]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #148]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #152]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #156]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #160]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #164]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #168]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #172]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #176]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #180]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #184]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #188]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #192]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #196]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #200]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #204]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #208]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #212]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #216]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #220]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #224]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #228]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #232]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #236]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #240]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #244]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #248]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #252]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_old_21
vgp256_old_21:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
21:
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #64]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #68]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #72]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #76]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #80]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #84]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #88]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #92]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #96]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #100]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #104]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #108]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #112]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #116]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #120]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #124]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #128]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #132]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #136]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #140]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #144]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #148]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #152]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #156]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #160]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #164]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #168]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #172]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #176]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #180]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #184]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #188]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #192]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #196]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #200]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #204]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #208]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #212]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #216]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #220]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #224]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #228]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #232]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #236]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #240]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #244]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #248]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #252]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_new_00
vgp256_new_00:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	mov v17.d[1], x3
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
	umov x4, v17.d[1]
	ldr q0, [x3, #64]
	ldr q1, [x3, #80]
	ldr q2, [x3, #96]
	ldr q3, [x3, #112]
	stp q0, q1, [x4, #0]
	stp q2, q3, [x4, #32]
	ldr q0, [x3, #128]
	ldr q1, [x3, #144]
	ldr q2, [x3, #160]
	ldr q3, [x3, #176]
	stp q0, q1, [x4, #64]
	stp q2, q3, [x4, #96]
	ldr q0, [x3, #192]
	ldr q1, [x3, #208]
	ldr q2, [x3, #224]
	ldr q3, [x3, #240]
	stp q0, q1, [x4, #128]
	stp q2, q3, [x4, #160]
	add x4, x4, #192
	mov v23.d[0], x4
21:
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	umov x3, v17.d[1]
24:
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	add w11, w11, w0
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w11, w11, w2
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	add w10, w10, w0
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w10, w10, w1
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	add w9, w9, w0
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w9, w9, w2
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	add w8, w8, w0
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w8, w8, w1
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	add w7, w7, w0
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w7, w7, w2
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	add w6, w6, w0
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w6, w6, w1
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	add w5, w5, w0
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w5, w5, w2
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	add w4, w4, w0
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w4, w4, w1
	add x3, x3, #64
	umov x0, v23.d[0]
	sub x0, x0, x3
	cbnz x0, 24b
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_new_11
vgp256_new_11:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	mov v17.d[1], x3
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
	umov x4, v17.d[1]
	ldr q0, [x3, #64]
	ldr q1, [x3, #80]
	ldr q2, [x3, #96]
	ldr q3, [x3, #112]
	stp q0, q1, [x4, #0]
	stp q2, q3, [x4, #32]
	ldr q0, [x3, #128]
	ldr q1, [x3, #144]
	ldr q2, [x3, #160]
	ldr q3, [x3, #176]
	stp q0, q1, [x4, #64]
	stp q2, q3, [x4, #96]
	ldr q0, [x3, #192]
	ldr q1, [x3, #208]
	ldr q2, [x3, #224]
	ldr q3, [x3, #240]
	stp q0, q1, [x4, #128]
	stp q2, q3, [x4, #160]
	add x4, x4, #192
	mov v23.d[0], x4
21:
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	umov x3, v17.d[1]
24:
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	eor w0, w9, w10
	and w0, w0, w8
	eor w0, w0, w10
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	eor w0, w8, w9
	and w0, w0, w7
	eor w0, w0, w9
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	eor w0, w7, w8
	and w0, w0, w6
	eor w0, w0, w8
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	eor w0, w6, w7
	and w0, w0, w5
	eor w0, w0, w7
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	eor w0, w5, w6
	and w0, w0, w4
	eor w0, w0, w6
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	eor w0, w4, w5
	and w0, w0, w11
	eor w0, w0, w5
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	eor w0, w11, w4
	and w0, w0, w10
	eor w0, w0, w4
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	eor w0, w10, w11
	and w0, w0, w9
	eor w0, w0, w11
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	add x3, x3, #64
	umov x0, v23.d[0]
	sub x0, x0, x3
	cbnz x0, 24b
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.p2align 6
	.globl vgp256_new_21
vgp256_new_21:
	cbz x2, 20f
	mov v18.d[0], x19
	mov v18.d[1], x20
	mov v19.d[0], x21
	mov v19.d[1], x22
	mov v20.d[0], x23
	mov v20.d[1], x24
	mov v21.d[0], x25
	mov v21.d[1], x26
	mov v22.d[0], x27
	mov v22.d[1], x28
	mov v16.d[0], x0
	mov v16.d[1], x1
	mov v17.d[0], x2
	mov v17.d[1], x3
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
	umov x4, v17.d[1]
	ldr q0, [x3, #64]
	ldr q1, [x3, #80]
	ldr q2, [x3, #96]
	ldr q3, [x3, #112]
	stp q0, q1, [x4, #0]
	stp q2, q3, [x4, #32]
	ldr q0, [x3, #128]
	ldr q1, [x3, #144]
	ldr q2, [x3, #160]
	ldr q3, [x3, #176]
	stp q0, q1, [x4, #64]
	stp q2, q3, [x4, #96]
	ldr q0, [x3, #192]
	ldr q1, [x3, #208]
	ldr q2, [x3, #224]
	ldr q3, [x3, #240]
	stp q0, q1, [x4, #128]
	stp q2, q3, [x4, #160]
	add x4, x4, #192
	mov v23.d[0], x4
21:
	adrp x3, vgp_k256
	add x3, x3, :lo12:vgp_k256
	umov x0, v16.d[1]
	ldr x13, [x0, #0]
	rev x13, x13
	lsr x12, x13, #32
	ldr x15, [x0, #8]
	rev x15, x15
	lsr x14, x15, #32
	ldr x17, [x0, #16]
	rev x17, x17
	lsr x16, x17, #32
	ldr x20, [x0, #24]
	rev x20, x20
	lsr x19, x20, #32
	ldr x22, [x0, #32]
	rev x22, x22
	lsr x21, x22, #32
	ldr x24, [x0, #40]
	rev x24, x24
	lsr x23, x24, #32
	ldr x26, [x0, #48]
	rev x26, x26
	lsr x25, x26, #32
	ldr x28, [x0, #56]
	rev x28, x28
	lsr x27, x28, #32
	add x0, x0, #64
	mov v16.d[1], x0
	umov x0, v16.d[0]
	ldr w4, [x0, #0]
	ldr w5, [x0, #4]
	ldr w6, [x0, #8]
	ldr w7, [x0, #12]
	ldr w8, [x0, #16]
	ldr w9, [x0, #20]
	ldr w10, [x0, #24]
	ldr w11, [x0, #28]
	eor w2, w5, w6
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	umov x3, v17.d[1]
24:
	lsr w0, w13, #3
	eor w0, w0, w13, ror #7
	eor w0, w0, w13, ror #18
	add w12, w12, w0
	lsr w0, w27, #10
	eor w0, w0, w27, ror #17
	eor w0, w0, w27, ror #19
	add w12, w12, w22
	add w12, w12, w0
	ldr w0, [x3, #0]
	add w11, w11, w12
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w14, #3
	eor w0, w0, w14, ror #7
	eor w0, w0, w14, ror #18
	add w13, w13, w0
	lsr w0, w28, #10
	eor w0, w0, w28, ror #17
	eor w0, w0, w28, ror #19
	add w13, w13, w23
	add w13, w13, w0
	ldr w0, [x3, #4]
	add w10, w10, w13
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w15, #3
	eor w0, w0, w15, ror #7
	eor w0, w0, w15, ror #18
	add w14, w14, w0
	lsr w0, w12, #10
	eor w0, w0, w12, ror #17
	eor w0, w0, w12, ror #19
	add w14, w14, w24
	add w14, w14, w0
	ldr w0, [x3, #8]
	add w9, w9, w14
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w16, #3
	eor w0, w0, w16, ror #7
	eor w0, w0, w16, ror #18
	add w15, w15, w0
	lsr w0, w13, #10
	eor w0, w0, w13, ror #17
	eor w0, w0, w13, ror #19
	add w15, w15, w25
	add w15, w15, w0
	ldr w0, [x3, #12]
	add w8, w8, w15
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w17, #3
	eor w0, w0, w17, ror #7
	eor w0, w0, w17, ror #18
	add w16, w16, w0
	lsr w0, w14, #10
	eor w0, w0, w14, ror #17
	eor w0, w0, w14, ror #19
	add w16, w16, w26
	add w16, w16, w0
	ldr w0, [x3, #16]
	add w7, w7, w16
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w19, #3
	eor w0, w0, w19, ror #7
	eor w0, w0, w19, ror #18
	add w17, w17, w0
	lsr w0, w15, #10
	eor w0, w0, w15, ror #17
	eor w0, w0, w15, ror #19
	add w17, w17, w27
	add w17, w17, w0
	ldr w0, [x3, #20]
	add w6, w6, w17
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w20, #3
	eor w0, w0, w20, ror #7
	eor w0, w0, w20, ror #18
	add w19, w19, w0
	lsr w0, w16, #10
	eor w0, w0, w16, ror #17
	eor w0, w0, w16, ror #19
	add w19, w19, w28
	add w19, w19, w0
	ldr w0, [x3, #24]
	add w5, w5, w19
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w21, #3
	eor w0, w0, w21, ror #7
	eor w0, w0, w21, ror #18
	add w20, w20, w0
	lsr w0, w17, #10
	eor w0, w0, w17, ror #17
	eor w0, w0, w17, ror #19
	add w20, w20, w12
	add w20, w20, w0
	ldr w0, [x3, #28]
	add w4, w4, w20
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	lsr w0, w22, #3
	eor w0, w0, w22, ror #7
	eor w0, w0, w22, ror #18
	add w21, w21, w0
	lsr w0, w19, #10
	eor w0, w0, w19, ror #17
	eor w0, w0, w19, ror #19
	add w21, w21, w13
	add w21, w21, w0
	ldr w0, [x3, #32]
	add w11, w11, w21
	add w11, w11, w0
	and w0, w8, w9
	add w11, w11, w0
	bic w0, w10, w8
	add w11, w11, w0
	ror w0, w8, #6
	eor w0, w0, w8, ror #11
	eor w0, w0, w8, ror #25
	add w11, w11, w0
	add w7, w7, w11
	ror w0, w4, #2
	eor w0, w0, w4, ror #13
	eor w0, w0, w4, ror #22
	eor w1, w4, w5
	and w2, w2, w1
	eor w2, w2, w5
	add w0, w0, w2
	add w11, w11, w0
	lsr w0, w23, #3
	eor w0, w0, w23, ror #7
	eor w0, w0, w23, ror #18
	add w22, w22, w0
	lsr w0, w20, #10
	eor w0, w0, w20, ror #17
	eor w0, w0, w20, ror #19
	add w22, w22, w14
	add w22, w22, w0
	ldr w0, [x3, #36]
	add w10, w10, w22
	add w10, w10, w0
	and w0, w7, w8
	add w10, w10, w0
	bic w0, w9, w7
	add w10, w10, w0
	ror w0, w7, #6
	eor w0, w0, w7, ror #11
	eor w0, w0, w7, ror #25
	add w10, w10, w0
	add w6, w6, w10
	ror w0, w11, #2
	eor w0, w0, w11, ror #13
	eor w0, w0, w11, ror #22
	eor w2, w11, w4
	and w1, w1, w2
	eor w1, w1, w4
	add w0, w0, w1
	add w10, w10, w0
	lsr w0, w24, #3
	eor w0, w0, w24, ror #7
	eor w0, w0, w24, ror #18
	add w23, w23, w0
	lsr w0, w21, #10
	eor w0, w0, w21, ror #17
	eor w0, w0, w21, ror #19
	add w23, w23, w15
	add w23, w23, w0
	ldr w0, [x3, #40]
	add w9, w9, w23
	add w9, w9, w0
	and w0, w6, w7
	add w9, w9, w0
	bic w0, w8, w6
	add w9, w9, w0
	ror w0, w6, #6
	eor w0, w0, w6, ror #11
	eor w0, w0, w6, ror #25
	add w9, w9, w0
	add w5, w5, w9
	ror w0, w10, #2
	eor w0, w0, w10, ror #13
	eor w0, w0, w10, ror #22
	eor w1, w10, w11
	and w2, w2, w1
	eor w2, w2, w11
	add w0, w0, w2
	add w9, w9, w0
	lsr w0, w25, #3
	eor w0, w0, w25, ror #7
	eor w0, w0, w25, ror #18
	add w24, w24, w0
	lsr w0, w22, #10
	eor w0, w0, w22, ror #17
	eor w0, w0, w22, ror #19
	add w24, w24, w16
	add w24, w24, w0
	ldr w0, [x3, #44]
	add w8, w8, w24
	add w8, w8, w0
	and w0, w5, w6
	add w8, w8, w0
	bic w0, w7, w5
	add w8, w8, w0
	ror w0, w5, #6
	eor w0, w0, w5, ror #11
	eor w0, w0, w5, ror #25
	add w8, w8, w0
	add w4, w4, w8
	ror w0, w9, #2
	eor w0, w0, w9, ror #13
	eor w0, w0, w9, ror #22
	eor w2, w9, w10
	and w1, w1, w2
	eor w1, w1, w10
	add w0, w0, w1
	add w8, w8, w0
	lsr w0, w26, #3
	eor w0, w0, w26, ror #7
	eor w0, w0, w26, ror #18
	add w25, w25, w0
	lsr w0, w23, #10
	eor w0, w0, w23, ror #17
	eor w0, w0, w23, ror #19
	add w25, w25, w17
	add w25, w25, w0
	ldr w0, [x3, #48]
	add w7, w7, w25
	add w7, w7, w0
	and w0, w4, w5
	add w7, w7, w0
	bic w0, w6, w4
	add w7, w7, w0
	ror w0, w4, #6
	eor w0, w0, w4, ror #11
	eor w0, w0, w4, ror #25
	add w7, w7, w0
	add w11, w11, w7
	ror w0, w8, #2
	eor w0, w0, w8, ror #13
	eor w0, w0, w8, ror #22
	eor w1, w8, w9
	and w2, w2, w1
	eor w2, w2, w9
	add w0, w0, w2
	add w7, w7, w0
	lsr w0, w27, #3
	eor w0, w0, w27, ror #7
	eor w0, w0, w27, ror #18
	add w26, w26, w0
	lsr w0, w24, #10
	eor w0, w0, w24, ror #17
	eor w0, w0, w24, ror #19
	add w26, w26, w19
	add w26, w26, w0
	ldr w0, [x3, #52]
	add w6, w6, w26
	add w6, w6, w0
	and w0, w11, w4
	add w6, w6, w0
	bic w0, w5, w11
	add w6, w6, w0
	ror w0, w11, #6
	eor w0, w0, w11, ror #11
	eor w0, w0, w11, ror #25
	add w6, w6, w0
	add w10, w10, w6
	ror w0, w7, #2
	eor w0, w0, w7, ror #13
	eor w0, w0, w7, ror #22
	eor w2, w7, w8
	and w1, w1, w2
	eor w1, w1, w8
	add w0, w0, w1
	add w6, w6, w0
	lsr w0, w28, #3
	eor w0, w0, w28, ror #7
	eor w0, w0, w28, ror #18
	add w27, w27, w0
	lsr w0, w25, #10
	eor w0, w0, w25, ror #17
	eor w0, w0, w25, ror #19
	add w27, w27, w20
	add w27, w27, w0
	ldr w0, [x3, #56]
	add w5, w5, w27
	add w5, w5, w0
	and w0, w10, w11
	add w5, w5, w0
	bic w0, w4, w10
	add w5, w5, w0
	ror w0, w10, #6
	eor w0, w0, w10, ror #11
	eor w0, w0, w10, ror #25
	add w5, w5, w0
	add w9, w9, w5
	ror w0, w6, #2
	eor w0, w0, w6, ror #13
	eor w0, w0, w6, ror #22
	eor w1, w6, w7
	and w2, w2, w1
	eor w2, w2, w7
	add w0, w0, w2
	add w5, w5, w0
	lsr w0, w12, #3
	eor w0, w0, w12, ror #7
	eor w0, w0, w12, ror #18
	add w28, w28, w0
	lsr w0, w26, #10
	eor w0, w0, w26, ror #17
	eor w0, w0, w26, ror #19
	add w28, w28, w21
	add w28, w28, w0
	ldr w0, [x3, #60]
	add w4, w4, w28
	add w4, w4, w0
	and w0, w9, w10
	add w4, w4, w0
	bic w0, w11, w9
	add w4, w4, w0
	ror w0, w9, #6
	eor w0, w0, w9, ror #11
	eor w0, w0, w9, ror #25
	add w4, w4, w0
	add w8, w8, w4
	ror w0, w5, #2
	eor w0, w0, w5, ror #13
	eor w0, w0, w5, ror #22
	eor w2, w5, w6
	and w1, w1, w2
	eor w1, w1, w6
	add w0, w0, w1
	add w4, w4, w0
	add x3, x3, #64
	umov x0, v23.d[0]
	sub x0, x0, x3
	cbnz x0, 24b
	umov x0, v16.d[0]
	ldr w12, [x0, #0]
	ldr w13, [x0, #4]
	ldr w14, [x0, #8]
	ldr w15, [x0, #12]
	ldr w16, [x0, #16]
	ldr w17, [x0, #20]
	ldr w19, [x0, #24]
	ldr w20, [x0, #28]
	add w4, w4, w12
	add w5, w5, w13
	add w6, w6, w14
	add w7, w7, w15
	add w8, w8, w16
	add w9, w9, w17
	add w10, w10, w19
	add w11, w11, w20
	str w4, [x0, #0]
	str w5, [x0, #4]
	str w6, [x0, #8]
	str w7, [x0, #12]
	str w8, [x0, #16]
	str w9, [x0, #20]
	str w10, [x0, #24]
	str w11, [x0, #28]
	umov x0, v17.d[0]
	sub x0, x0, #1
	mov v17.d[0], x0
	cbnz x0, 21b
	umov x19, v18.d[0]
	umov x20, v18.d[1]
	umov x21, v19.d[0]
	umov x22, v19.d[1]
	umov x23, v20.d[0]
	umov x24, v20.d[1]
	umov x25, v21.d[0]
	umov x26, v21.d[1]
	umov x27, v22.d[0]
	umov x28, v22.d[1]
	umov x1, v16.d[1]
20:
	ret
	.section .rodata
	.p2align 6
vgp_k512:
	.quad 0x428a2f98d728ae22
	.quad 0x7137449123ef65cd
	.quad 0xb5c0fbcfec4d3b2f
	.quad 0xe9b5dba58189dbbc
	.quad 0x3956c25bf348b538
	.quad 0x59f111f1b605d019
	.quad 0x923f82a4af194f9b
	.quad 0xab1c5ed5da6d8118
	.quad 0xd807aa98a3030242
	.quad 0x12835b0145706fbe
	.quad 0x243185be4ee4b28c
	.quad 0x550c7dc3d5ffb4e2
	.quad 0x72be5d74f27b896f
	.quad 0x80deb1fe3b1696b1
	.quad 0x9bdc06a725c71235
	.quad 0xc19bf174cf692694
	.quad 0xe49b69c19ef14ad2
	.quad 0xefbe4786384f25e3
	.quad 0xfc19dc68b8cd5b5
	.quad 0x240ca1cc77ac9c65
	.quad 0x2de92c6f592b0275
	.quad 0x4a7484aa6ea6e483
	.quad 0x5cb0a9dcbd41fbd4
	.quad 0x76f988da831153b5
	.quad 0x983e5152ee66dfab
	.quad 0xa831c66d2db43210
	.quad 0xb00327c898fb213f
	.quad 0xbf597fc7beef0ee4
	.quad 0xc6e00bf33da88fc2
	.quad 0xd5a79147930aa725
	.quad 0x6ca6351e003826f
	.quad 0x142929670a0e6e70
	.quad 0x27b70a8546d22ffc
	.quad 0x2e1b21385c26c926
	.quad 0x4d2c6dfc5ac42aed
	.quad 0x53380d139d95b3df
	.quad 0x650a73548baf63de
	.quad 0x766a0abb3c77b2a8
	.quad 0x81c2c92e47edaee6
	.quad 0x92722c851482353b
	.quad 0xa2bfe8a14cf10364
	.quad 0xa81a664bbc423001
	.quad 0xc24b8b70d0f89791
	.quad 0xc76c51a30654be30
	.quad 0xd192e819d6ef5218
	.quad 0xd69906245565a910
	.quad 0xf40e35855771202a
	.quad 0x106aa07032bbd1b8
	.quad 0x19a4c116b8d2d0c8
	.quad 0x1e376c085141ab53
	.quad 0x2748774cdf8eeb99
	.quad 0x34b0bcb5e19b48a8
	.quad 0x391c0cb3c5c95a63
	.quad 0x4ed8aa4ae3418acb
	.quad 0x5b9cca4f7763e373
	.quad 0x682e6ff3d6b2b8a3
	.quad 0x748f82ee5defb2fc
	.quad 0x78a5636f43172f60
	.quad 0x84c87814a1f0ab72
	.quad 0x8cc702081a6439ec
	.quad 0x90befffa23631e28
	.quad 0xa4506cebde82bde9
	.quad 0xbef9a3f7b2c67915
	.quad 0xc67178f2e372532b
	.quad 0xca273eceea26619c
	.quad 0xd186b8c721c0c207
	.quad 0xeada7dd6cde0eb1e
	.quad 0xf57d4f7fee6ed178
	.quad 0x6f067aa72176fba
	.quad 0xa637dc5a2c898a6
	.quad 0x113f9804bef90dae
	.quad 0x1b710b35131c471b
	.quad 0x28db77f523047d84
	.quad 0x32caab7b40c72493
	.quad 0x3c9ebe0a15c9bebc
	.quad 0x431d67c49c100d4c
	.quad 0x4cc5d4becb3e42b6
	.quad 0x597f299cfc657e2a
	.quad 0x5fcb6fab3ad6faec
	.quad 0x6c44198c4a475817
vgp_k256:
	.long 0x428a2f98
	.long 0x71374491
	.long 0xb5c0fbcf
	.long 0xe9b5dba5
	.long 0x3956c25b
	.long 0x59f111f1
	.long 0x923f82a4
	.long 0xab1c5ed5
	.long 0xd807aa98
	.long 0x12835b01
	.long 0x243185be
	.long 0x550c7dc3
	.long 0x72be5d74
	.long 0x80deb1fe
	.long 0x9bdc06a7
	.long 0xc19bf174
	.long 0xe49b69c1
	.long 0xefbe4786
	.long 0xfc19dc6
	.long 0x240ca1cc
	.long 0x2de92c6f
	.long 0x4a7484aa
	.long 0x5cb0a9dc
	.long 0x76f988da
	.long 0x983e5152
	.long 0xa831c66d
	.long 0xb00327c8
	.long 0xbf597fc7
	.long 0xc6e00bf3
	.long 0xd5a79147
	.long 0x6ca6351
	.long 0x14292967
	.long 0x27b70a85
	.long 0x2e1b2138
	.long 0x4d2c6dfc
	.long 0x53380d13
	.long 0x650a7354
	.long 0x766a0abb
	.long 0x81c2c92e
	.long 0x92722c85
	.long 0xa2bfe8a1
	.long 0xa81a664b
	.long 0xc24b8b70
	.long 0xc76c51a3
	.long 0xd192e819
	.long 0xd6990624
	.long 0xf40e3585
	.long 0x106aa070
	.long 0x19a4c116
	.long 0x1e376c08
	.long 0x2748774c
	.long 0x34b0bcb5
	.long 0x391c0cb3
	.long 0x4ed8aa4a
	.long 0x5b9cca4f
	.long 0x682e6ff3
	.long 0x748f82ee
	.long 0x78a5636f
	.long 0x84c87814
	.long 0x8cc70208
	.long 0x90befffa
	.long 0xa4506ceb
	.long 0xbef9a3f7
	.long 0xc67178f2
	.text

	.text
	.globl callw
	.p2align 4
callw:
	stp x29, x30, [sp, #-176]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp d8, d9, [sp, #96]
	stp d10, d11, [sp, #112]
	stp d12, d13, [sp, #128]
	stp d14, d15, [sp, #144]
	str x2, [sp, #160]
	str x0, [sp, #168]
	mov x0, x1
1:	ldr x9, [sp, #168]
	blr x9
	ldr x2, [sp, #160]
	subs x2, x2, #1
	str x2, [sp, #160]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp d8, d9, [sp, #96]
	ldp d10, d11, [sp, #112]
	ldp d12, d13, [sp, #128]
	ldp d14, d15, [sp, #144]
	ldp x29, x30, [sp], #176
	ret
	.globl spin
spin:
1:	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	add x1, x1, #1
	subs x0, x0, #1
	b.ne 1b
	ret

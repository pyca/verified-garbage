// The functions of `src/gcm.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_init:
	stdu %r1, -320(%r1)
	addi %r6, %r1, 32
	std %r18, 128(%r6)
	std %r19, 136(%r6)
	std %r20, 144(%r6)
	std %r21, 152(%r6)
	std %r22, 160(%r6)
	std %r23, 168(%r6)
	std %r24, 176(%r6)
	std %r25, 184(%r6)
	std %r26, 192(%r6)
	std %r27, 200(%r6)
	std %r28, 208(%r6)
	std %r29, 216(%r6)
	std %r30, 224(%r6)
	std %r31, 232(%r6)
	mflr %r0
	std %r0, 240(%r6)
	or %r31, %r6, %r6
	or %r29, %r5, %r5
	rldicl %r28, %r4, 62, 2
	addi %r28, %r28, 6
	bl {vg_aes_expand_key_scratch}
	li %r0, 0
	std %r0, 240(%r29)
	std %r0, 248(%r29)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r31, 96
	addi %r6, %r29, 240
	li %r7, 1
	bl {vg_aes_ctr32}
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_stream_init:
	stdu %r1, -320(%r1)
	addi %r7, %r1, 32
	std %r18, 128(%r7)
	std %r19, 136(%r7)
	std %r20, 144(%r7)
	std %r21, 152(%r7)
	std %r22, 160(%r7)
	std %r23, 168(%r7)
	std %r24, 176(%r7)
	std %r25, 184(%r7)
	std %r26, 192(%r7)
	std %r27, 200(%r7)
	std %r28, 208(%r7)
	std %r29, 216(%r7)
	std %r30, 224(%r7)
	std %r31, 232(%r7)
	mflr %r0
	std %r0, 240(%r7)
	or %r31, %r7, %r7
	or %r30, %r6, %r6
	or %r29, %r3, %r3
	or %r24, %r4, %r4
	or %r25, %r5, %r5
	or %r18, %r5, %r5
	addi %r6, %r25, -12
	cmpldi %cr0, %r6, 0
	beq %cr0, 20f
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 22f
	cmpldi %cr0, %r26, 0
	beq %cr0, 23f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 24f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 25f
	b 26f
25:
	or %r5, %r25, %r25
26:
24:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
27:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 28f
	b 29f
28:
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
29:
23:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 210f
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	bl {vg_ghash}
210:
	cmpldi %cr0, %r25, 0
	beq %cr0, 211f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
212:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 212b
211:
22:
	li %r0, 15
	and %r26, %r18, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 213f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
214:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 214b
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
213:
	li %r24, 0
	or %r26, %r18, %r18
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	b 21f
20:
	lwz %r3, 0(%r24)
	lwz %r4, 4(%r24)
	lwz %r5, 8(%r24)
	lis %r6, 256
	stw %r3, 0(%r30)
	stw %r4, 4(%r30)
	stw %r5, 8(%r30)
	stw %r6, 12(%r30)
21:
	lwz %r3, 0(%r30)
	lwz %r4, 4(%r30)
	lwz %r5, 8(%r30)
	addi %r7, %r30, 12
	li %r8, 0
	lwbrx %r6, %r7, %r8
	addi %r6, %r6, 1
	stw %r3, 48(%r30)
	stw %r4, 52(%r30)
	stw %r5, 56(%r30)
	addi %r7, %r30, 60
	stwbrx %r6, %r7, %r8
	std %r8, 16(%r30)
	std %r8, 24(%r30)
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_stream_aad:
	stdu %r1, -320(%r1)
	addi %r8, %r1, 32
	std %r18, 128(%r8)
	std %r19, 136(%r8)
	std %r20, 144(%r8)
	std %r21, 152(%r8)
	std %r22, 160(%r8)
	std %r23, 168(%r8)
	std %r24, 176(%r8)
	std %r25, 184(%r8)
	std %r26, 192(%r8)
	std %r27, 200(%r8)
	std %r28, 208(%r8)
	std %r29, 216(%r8)
	std %r30, 224(%r8)
	std %r31, 232(%r8)
	mflr %r0
	std %r0, 240(%r8)
	or %r31, %r8, %r8
	or %r30, %r4, %r4
	or %r29, %r3, %r3
	or %r24, %r6, %r6
	or %r25, %r7, %r7
	li %r0, 15
	and %r26, %r5, %r0
	cmpldi %cr0, %r25, 0
	beq %cr0, 20f
	cmpldi %cr0, %r26, 0
	beq %cr0, 21f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 22f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 23f
	b 24f
23:
	or %r5, %r25, %r25
24:
22:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
25:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 25b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 26f
	b 27f
26:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
27:
21:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 28f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
28:
	cmpldi %cr0, %r25, 0
	beq %cr0, 29f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
210:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 210b
29:
20:
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_stream_encrypt:
	stdu %r1, -320(%r1)
	addi %r10, %r1, 32
	std %r18, 128(%r10)
	std %r19, 136(%r10)
	std %r20, 144(%r10)
	std %r21, 152(%r10)
	std %r22, 160(%r10)
	std %r23, 168(%r10)
	std %r24, 176(%r10)
	std %r25, 184(%r10)
	std %r26, 192(%r10)
	std %r27, 200(%r10)
	std %r28, 208(%r10)
	std %r29, 216(%r10)
	std %r30, 224(%r10)
	std %r31, 232(%r10)
	mflr %r0
	std %r0, 240(%r10)
	or %r31, %r10, %r10
	or %r30, %r5, %r5
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	or %r22, %r6, %r6
	or %r23, %r7, %r7
	or %r20, %r8, %r8
	or %r19, %r9, %r9
	or %r24, %r20, %r20
	or %r25, %r19, %r19
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r25, 0
	beq %cr0, 20f
	cmpldi %cr0, %r26, 0
	beq %cr0, 21f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 22f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 23f
	b 24f
23:
	or %r5, %r25, %r25
24:
22:
	addi %r3, %r30, 64
	add %r3, %r3, %r26
	or %r4, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
25:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 25b
21:
	or %r6, %r24, %r24
	rldicl %r7, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r7, 0
	beq %cr0, 26f
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
26:
	cmpldi %cr0, %r25, 0
	beq %cr0, 27f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
28:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 28b
27:
20:
	cmpldi %cr0, %r19, 0
	beq %cr0, 29f
	cmpldi %cr0, %r23, 0
	beq %cr0, 210f
	b 211f
210:
	li %r0, 15
	and %r26, %r22, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 212f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
213:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 213b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
212:
211:
	or %r24, %r20, %r20
	or %r25, %r19, %r19
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r25, 0
	beq %cr0, 214f
	cmpldi %cr0, %r26, 0
	beq %cr0, 215f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 216f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 217f
	b 218f
217:
	or %r5, %r25, %r25
218:
216:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
219:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 219b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 220f
	b 221f
220:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
221:
215:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 222f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
222:
	cmpldi %cr0, %r25, 0
	beq %cr0, 223f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
224:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 224b
223:
214:
29:
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_stream_decrypt:
	stdu %r1, -320(%r1)
	addi %r10, %r1, 32
	std %r18, 128(%r10)
	std %r19, 136(%r10)
	std %r20, 144(%r10)
	std %r21, 152(%r10)
	std %r22, 160(%r10)
	std %r23, 168(%r10)
	std %r24, 176(%r10)
	std %r25, 184(%r10)
	std %r26, 192(%r10)
	std %r27, 200(%r10)
	std %r28, 208(%r10)
	std %r29, 216(%r10)
	std %r30, 224(%r10)
	std %r31, 232(%r10)
	mflr %r0
	std %r0, 240(%r10)
	or %r31, %r10, %r10
	or %r30, %r5, %r5
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	or %r22, %r6, %r6
	or %r23, %r7, %r7
	or %r20, %r8, %r8
	or %r19, %r9, %r9
	cmpldi %cr0, %r19, 0
	beq %cr0, 20f
	cmpldi %cr0, %r23, 0
	beq %cr0, 21f
	b 22f
21:
	li %r0, 15
	and %r26, %r22, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 23f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
24:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 24b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
23:
22:
	or %r24, %r20, %r20
	or %r25, %r19, %r19
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r25, 0
	beq %cr0, 25f
	cmpldi %cr0, %r26, 0
	beq %cr0, 26f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 27f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 28f
	b 29f
28:
	or %r5, %r25, %r25
29:
27:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
210:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 210b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 211f
	b 212f
211:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
212:
26:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 213f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
213:
	cmpldi %cr0, %r25, 0
	beq %cr0, 214f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
215:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 215b
214:
25:
20:
	or %r24, %r20, %r20
	or %r25, %r19, %r19
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r25, 0
	beq %cr0, 216f
	cmpldi %cr0, %r26, 0
	beq %cr0, 217f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 218f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 219f
	b 220f
219:
	or %r5, %r25, %r25
220:
218:
	addi %r3, %r30, 64
	add %r3, %r3, %r26
	or %r4, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
221:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 221b
217:
	or %r6, %r24, %r24
	rldicl %r7, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r7, 0
	beq %cr0, 222f
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
222:
	cmpldi %cr0, %r25, 0
	beq %cr0, 223f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
224:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 224b
223:
216:
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_stream_finish:
	stdu %r1, -320(%r1)
	addi %r9, %r1, 32
	std %r18, 128(%r9)
	std %r19, 136(%r9)
	std %r20, 144(%r9)
	std %r21, 152(%r9)
	std %r22, 160(%r9)
	std %r23, 168(%r9)
	std %r24, 176(%r9)
	std %r25, 184(%r9)
	std %r26, 192(%r9)
	std %r27, 200(%r9)
	std %r28, 208(%r9)
	std %r29, 216(%r9)
	std %r30, 224(%r9)
	std %r31, 232(%r9)
	mflr %r0
	std %r0, 240(%r9)
	or %r31, %r9, %r9
	or %r30, %r5, %r5
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	or %r22, %r6, %r6
	or %r23, %r7, %r7
	or %r20, %r8, %r8
	cmpldi %cr0, %r23, 0
	beq %cr0, 20f
	li %r0, 15
	and %r26, %r23, %r0
	b 21f
20:
	li %r0, 15
	and %r26, %r22, %r0
21:
	cmpldi %cr0, %r26, 0
	beq %cr0, 22f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
23:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 23b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
22:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 0(%r31)
	ld %r3, 24(%r30)
	std %r3, 8(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 0
	li %r7, 1
	bl {vg_aes_ctr32}
	ld %r3, 0(%r31)
	std %r3, 0(%r20)
	ld %r3, 8(%r31)
	std %r3, 8(%r20)
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_stream_verify:
	stdu %r1, -320(%r1)
	addi %r10, %r1, 32
	std %r18, 128(%r10)
	std %r19, 136(%r10)
	std %r20, 144(%r10)
	std %r21, 152(%r10)
	std %r22, 160(%r10)
	std %r23, 168(%r10)
	std %r24, 176(%r10)
	std %r25, 184(%r10)
	std %r26, 192(%r10)
	std %r27, 200(%r10)
	std %r28, 208(%r10)
	std %r29, 216(%r10)
	std %r30, 224(%r10)
	std %r31, 232(%r10)
	mflr %r0
	std %r0, 240(%r10)
	or %r31, %r10, %r10
	or %r30, %r5, %r5
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	or %r22, %r6, %r6
	or %r23, %r7, %r7
	or %r20, %r8, %r8
	or %r19, %r9, %r9
	li %r25, 0
	rldicl %r0, %r19, 62, 2
	cmpldi %cr0, %r0, 0
	beq %cr0, 20f
	rldicl %r0, %r19, 60, 4
	cmpldi %cr0, %r0, 0
	beq %cr0, 21f
	addi %r0, %r19, -16
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	b 24f
23:
	li %r25, 1
24:
	b 22f
21:
	li %r25, 1
22:
20:
	cmpldi %cr0, %r25, 0
	beq %cr0, 25f
	li %r0, 0
	std %r0, 256(%r31)
	std %r0, 264(%r31)
	or %r3, %r20, %r20
	addi %r4, %r31, 256
	or %r5, %r19, %r19
27:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	cmpldi %cr0, %r23, 0
	beq %cr0, 28f
	li %r0, 15
	and %r26, %r23, %r0
	b 29f
28:
	li %r0, 15
	and %r26, %r22, %r0
29:
	cmpldi %cr0, %r26, 0
	beq %cr0, 210f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
211:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 211b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
210:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 0(%r31)
	ld %r3, 24(%r30)
	std %r3, 8(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 0
	li %r7, 1
	bl {vg_aes_ctr32}
	li %r0, 0
	std %r0, 272(%r31)
	std %r0, 280(%r31)
	addi %r3, %r31, 0
	addi %r4, %r31, 272
	or %r5, %r19, %r19
212:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 212b
	ld %r3, 272(%r31)
	ld %r4, 256(%r31)
	xor %r3, %r3, %r4
	ld %r4, 280(%r31)
	ld %r5, 264(%r31)
	xor %r4, %r4, %r5
	or %r3, %r3, %r4
	li %r4, 0
	subf %r4, %r3, %r4
	or %r3, %r3, %r4
	rldicl %r3, %r3, 1, 63
	li %r4, 1
	subf %r3, %r3, %r4
	b 26f
25:
	li %r3, 0
26:
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 320
	li %r0, 0
	stdu %r1, -320(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	std %r0, 272(%r12)
	std %r0, 280(%r12)
	addi %r1, %r1, 320
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_seal:
	stdu %r1, -1264(%r1)
	addi %r12, %r1, 0
	ld %r0, 1360(%r12)
	std %r0, 96(%r12)
	addi %r0, %r12, 112
	std %r0, 104(%r12)
	addi %r12, %r1, 0
	ld %r12, 104(%r12)
	std %r18, 128(%r12)
	std %r19, 136(%r12)
	std %r20, 144(%r12)
	std %r21, 152(%r12)
	std %r22, 160(%r12)
	std %r23, 168(%r12)
	std %r24, 176(%r12)
	std %r25, 184(%r12)
	std %r26, 192(%r12)
	std %r27, 200(%r12)
	std %r28, 208(%r12)
	std %r29, 216(%r12)
	std %r30, 224(%r12)
	std %r31, 232(%r12)
	mflr %r0
	std %r0, 240(%r12)
	or %r31, %r12, %r12
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	addi %r30, %r31, 16
	or %r24, %r5, %r5
	or %r25, %r6, %r6
	or %r18, %r6, %r6
	or %r21, %r7, %r7
	or %r22, %r8, %r8
	or %r27, %r9, %r9
	or %r23, %r10, %r10
	addi %r12, %r1, 0
	ld %r20, 96(%r12)
	addi %r6, %r25, -12
	cmpldi %cr0, %r6, 0
	beq %cr0, 20f
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 22f
	cmpldi %cr0, %r26, 0
	beq %cr0, 23f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 24f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 25f
	b 26f
25:
	or %r5, %r25, %r25
26:
24:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
27:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 28f
	b 29f
28:
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
29:
23:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 210f
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	bl {vg_ghash}
210:
	cmpldi %cr0, %r25, 0
	beq %cr0, 211f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
212:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 212b
211:
22:
	li %r0, 15
	and %r26, %r18, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 213f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
214:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 214b
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
213:
	li %r24, 0
	or %r26, %r18, %r18
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	b 21f
20:
	lwz %r3, 0(%r24)
	lwz %r4, 4(%r24)
	lwz %r5, 8(%r24)
	lis %r6, 256
	stw %r3, 0(%r30)
	stw %r4, 4(%r30)
	stw %r5, 8(%r30)
	stw %r6, 12(%r30)
21:
	lwz %r3, 0(%r30)
	lwz %r4, 4(%r30)
	lwz %r5, 8(%r30)
	addi %r7, %r30, 12
	li %r8, 0
	lwbrx %r6, %r7, %r8
	addi %r6, %r6, 1
	stw %r3, 48(%r30)
	stw %r4, 52(%r30)
	stw %r5, 56(%r30)
	addi %r7, %r30, 60
	stwbrx %r6, %r7, %r8
	std %r8, 16(%r30)
	std %r8, 24(%r30)
	or %r24, %r21, %r21
	or %r25, %r22, %r22
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 215f
	cmpldi %cr0, %r26, 0
	beq %cr0, 216f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 217f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 218f
	b 219f
218:
	or %r5, %r25, %r25
219:
217:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
220:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 220b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 221f
	b 222f
221:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
222:
216:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 223f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
223:
	cmpldi %cr0, %r25, 0
	beq %cr0, 224f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
225:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 225b
224:
215:
	li %r0, 15
	and %r26, %r22, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 226f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
227:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 227b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
226:
	rldicl %r12, %r23, 55, 9
	cmpldi %cr0, %r12, 0
	beq %cr0, 228f
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	addi %r6, %r30, 16
	or %r7, %r27, %r27
	rldicl %r8, %r23, 60, 4
	addi %r9, %r31, 448
	or %r10, %r9, %r9
	or %r9, %r7, %r7
	bl {vg_aes_gcm_encrypt_blocks_buffers}
	li %r0, 15
	and %r25, %r23, %r0
	subf %r12, %r25, %r23
	add %r24, %r27, %r12
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 230f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
231:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 231b
230:
	cmpldi %cr0, %r25, 0
	beq %cr0, 232f
	cmpldi %cr0, %r26, 0
	beq %cr0, 233f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 234f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 235f
	b 236f
235:
	or %r5, %r25, %r25
236:
234:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
237:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 237b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 238f
	b 239f
238:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
239:
233:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 240f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
240:
	cmpldi %cr0, %r25, 0
	beq %cr0, 241f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
242:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 242b
241:
232:
	cmpldi %cr0, %r23, 0
	beq %cr0, 243f
	li %r0, 15
	and %r26, %r23, %r0
	b 244f
243:
	li %r0, 15
	and %r26, %r22, %r0
244:
	cmpldi %cr0, %r26, 0
	beq %cr0, 245f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
246:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 246b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
245:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 0(%r31)
	ld %r3, 24(%r30)
	std %r3, 8(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 0
	li %r7, 1
	bl {vg_aes_ctr32}
	b 229f
228:
	or %r24, %r27, %r27
	or %r25, %r23, %r23
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 247f
	cmpldi %cr0, %r26, 0
	beq %cr0, 248f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 249f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 250f
	b 251f
250:
	or %r5, %r25, %r25
251:
249:
	addi %r3, %r30, 64
	add %r3, %r3, %r26
	or %r4, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
252:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 252b
248:
	or %r6, %r24, %r24
	rldicl %r7, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r7, 0
	beq %cr0, 253f
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
253:
	cmpldi %cr0, %r25, 0
	beq %cr0, 254f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
255:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 255b
254:
247:
	or %r24, %r27, %r27
	or %r25, %r23, %r23
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 256f
	cmpldi %cr0, %r26, 0
	beq %cr0, 257f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 258f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 259f
	b 260f
259:
	or %r5, %r25, %r25
260:
258:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
261:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 261b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 262f
	b 263f
262:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
263:
257:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 264f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
264:
	cmpldi %cr0, %r25, 0
	beq %cr0, 265f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
266:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 266b
265:
256:
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 267f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
268:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 268b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
267:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 0(%r31)
	ld %r3, 24(%r30)
	std %r3, 8(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 0
	li %r7, 1
	bl {vg_aes_ctr32}
229:
	ld %r3, 0(%r31)
	std %r3, 0(%r20)
	ld %r3, 8(%r31)
	std %r3, 8(%r20)
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 1264
	li %r0, 0
	stdu %r1, -1264(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	addi %r1, %r1, 1264
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_open:
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 0
	ld %r0, 1376(%r12)
	std %r0, 96(%r12)
	ld %r0, 1384(%r12)
	std %r0, 104(%r12)
	addi %r0, %r12, 120
	std %r0, 112(%r12)
	addi %r12, %r1, 0
	ld %r12, 112(%r12)
	std %r18, 128(%r12)
	std %r19, 136(%r12)
	std %r20, 144(%r12)
	std %r21, 152(%r12)
	std %r22, 160(%r12)
	std %r23, 168(%r12)
	std %r24, 176(%r12)
	std %r25, 184(%r12)
	std %r26, 192(%r12)
	std %r27, 200(%r12)
	std %r28, 208(%r12)
	std %r29, 216(%r12)
	std %r30, 224(%r12)
	std %r31, 232(%r12)
	mflr %r0
	std %r0, 240(%r12)
	or %r31, %r12, %r12
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	addi %r30, %r31, 16
	or %r24, %r5, %r5
	or %r25, %r6, %r6
	or %r18, %r6, %r6
	or %r21, %r7, %r7
	or %r22, %r8, %r8
	or %r27, %r9, %r9
	or %r23, %r10, %r10
	addi %r12, %r1, 0
	ld %r20, 96(%r12)
	ld %r19, 104(%r12)
	li %r25, 0
	rldicl %r0, %r19, 62, 2
	cmpldi %cr0, %r0, 0
	beq %cr0, 20f
	rldicl %r0, %r19, 60, 4
	cmpldi %cr0, %r0, 0
	beq %cr0, 21f
	addi %r0, %r19, -16
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	b 24f
23:
	li %r25, 1
24:
	b 22f
21:
	li %r25, 1
22:
20:
	cmpldi %cr0, %r25, 0
	beq %cr0, 25f
	or %r25, %r18, %r18
	addi %r6, %r25, -12
	cmpldi %cr0, %r6, 0
	beq %cr0, 27f
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 29f
	cmpldi %cr0, %r26, 0
	beq %cr0, 210f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 211f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 212f
	b 213f
212:
	or %r5, %r25, %r25
213:
211:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
214:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 214b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 215f
	b 216f
215:
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
216:
210:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 217f
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	bl {vg_ghash}
217:
	cmpldi %cr0, %r25, 0
	beq %cr0, 218f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
219:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 219b
218:
29:
	li %r0, 15
	and %r26, %r18, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 220f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
221:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 221b
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
220:
	li %r24, 0
	or %r26, %r18, %r18
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	b 28f
27:
	lwz %r3, 0(%r24)
	lwz %r4, 4(%r24)
	lwz %r5, 8(%r24)
	lis %r6, 256
	stw %r3, 0(%r30)
	stw %r4, 4(%r30)
	stw %r5, 8(%r30)
	stw %r6, 12(%r30)
28:
	lwz %r3, 0(%r30)
	lwz %r4, 4(%r30)
	lwz %r5, 8(%r30)
	addi %r7, %r30, 12
	li %r8, 0
	lwbrx %r6, %r7, %r8
	addi %r6, %r6, 1
	stw %r3, 48(%r30)
	stw %r4, 52(%r30)
	stw %r5, 56(%r30)
	addi %r7, %r30, 60
	stwbrx %r6, %r7, %r8
	std %r8, 16(%r30)
	std %r8, 24(%r30)
	or %r24, %r21, %r21
	or %r25, %r22, %r22
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 222f
	cmpldi %cr0, %r26, 0
	beq %cr0, 223f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 224f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 225f
	b 226f
225:
	or %r5, %r25, %r25
226:
224:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
227:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 227b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 228f
	b 229f
228:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
229:
223:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 230f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
230:
	cmpldi %cr0, %r25, 0
	beq %cr0, 231f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
232:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 232b
231:
222:
	li %r0, 15
	and %r26, %r22, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 233f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
234:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 234b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
233:
	or %r24, %r27, %r27
	or %r25, %r23, %r23
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 235f
	cmpldi %cr0, %r26, 0
	beq %cr0, 236f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 237f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 238f
	b 239f
238:
	or %r5, %r25, %r25
239:
237:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
240:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 240b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 241f
	b 242f
241:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
242:
236:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 243f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
243:
	cmpldi %cr0, %r25, 0
	beq %cr0, 244f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
245:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 245b
244:
235:
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 246f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
247:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 247b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
246:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 112(%r31)
	ld %r3, 24(%r30)
	std %r3, 120(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 112
	li %r7, 1
	bl {vg_aes_ctr32}
	li %r0, 0
	std %r0, 256(%r31)
	std %r0, 264(%r31)
	or %r3, %r20, %r20
	addi %r4, %r31, 256
	or %r5, %r19, %r19
248:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 248b
	li %r0, 0
	std %r0, 272(%r31)
	std %r0, 280(%r31)
	addi %r3, %r31, 112
	addi %r4, %r31, 272
	or %r5, %r19, %r19
249:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 249b
	ld %r3, 272(%r31)
	ld %r4, 256(%r31)
	xor %r3, %r3, %r4
	ld %r4, 280(%r31)
	ld %r5, 264(%r31)
	xor %r4, %r4, %r5
	or %r3, %r3, %r4
	li %r4, 0
	subf %r4, %r3, %r4
	or %r3, %r3, %r4
	rldicl %r3, %r3, 1, 63
	li %r4, 1
	subf %r3, %r3, %r4
	or %r19, %r3, %r3
	cmpldi %cr0, %r19, 0
	beq %cr0, 250f
	or %r24, %r27, %r27
	or %r25, %r23, %r23
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 251f
	cmpldi %cr0, %r26, 0
	beq %cr0, 252f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 253f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 254f
	b 255f
254:
	or %r5, %r25, %r25
255:
253:
	addi %r3, %r30, 64
	add %r3, %r3, %r26
	or %r4, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
256:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 256b
252:
	or %r6, %r24, %r24
	rldicl %r7, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r7, 0
	beq %cr0, 257f
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
257:
	cmpldi %cr0, %r25, 0
	beq %cr0, 258f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
259:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 259b
258:
251:
250:
	or %r3, %r19, %r19
	b 26f
25:
	li %r3, 0
26:
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 1280
	li %r0, 0
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	addi %r1, %r1, 1280
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_seal_contiguous:
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 0
	ld %r0, 1376(%r12)
	std %r0, 96(%r12)
	ld %r0, 1384(%r12)
	std %r0, 104(%r12)
	addi %r0, %r12, 128
	std %r0, 112(%r12)
	addi %r12, %r1, 0
	ld %r12, 112(%r12)
	std %r18, 128(%r12)
	std %r19, 136(%r12)
	std %r20, 144(%r12)
	std %r21, 152(%r12)
	std %r22, 160(%r12)
	std %r23, 168(%r12)
	std %r24, 176(%r12)
	std %r25, 184(%r12)
	std %r26, 192(%r12)
	std %r27, 200(%r12)
	std %r28, 208(%r12)
	std %r29, 216(%r12)
	std %r30, 224(%r12)
	std %r31, 232(%r12)
	mflr %r0
	std %r0, 240(%r12)
	or %r31, %r12, %r12
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	addi %r30, %r31, 16
	or %r24, %r5, %r5
	or %r25, %r6, %r6
	or %r18, %r6, %r6
	or %r21, %r7, %r7
	or %r22, %r8, %r8
	or %r19, %r9, %r9
	or %r27, %r10, %r10
	addi %r12, %r1, 0
	ld %r23, 96(%r12)
	ld %r20, 104(%r12)
	addi %r6, %r25, -12
	cmpldi %cr0, %r6, 0
	beq %cr0, 20f
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 22f
	cmpldi %cr0, %r26, 0
	beq %cr0, 23f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 24f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 25f
	b 26f
25:
	or %r5, %r25, %r25
26:
24:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
27:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 28f
	b 29f
28:
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
29:
23:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 210f
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	bl {vg_ghash}
210:
	cmpldi %cr0, %r25, 0
	beq %cr0, 211f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
212:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 212b
211:
22:
	li %r0, 15
	and %r26, %r18, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 213f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
214:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 214b
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
213:
	li %r24, 0
	or %r26, %r18, %r18
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	lwz %r3, 0(%r30)
	lwz %r4, 4(%r30)
	lwz %r5, 8(%r30)
	addi %r7, %r30, 12
	li %r8, 0
	lwbrx %r6, %r7, %r8
	addi %r6, %r6, 1
	stw %r3, 48(%r30)
	stw %r4, 52(%r30)
	stw %r5, 56(%r30)
	addi %r7, %r30, 60
	stwbrx %r6, %r7, %r8
	std %r8, 16(%r30)
	std %r8, 24(%r30)
	b 21f
20:
	lwz %r3, 0(%r24)
	lwz %r4, 4(%r24)
	lwz %r5, 8(%r24)
	lis %r6, 256
	stw %r3, 0(%r30)
	stw %r4, 4(%r30)
	stw %r5, 8(%r30)
	stw %r6, 12(%r30)
	stw %r3, 48(%r30)
	stw %r4, 52(%r30)
	stw %r5, 56(%r30)
	lis %r6, 512
	stw %r6, 60(%r30)
	li %r8, 0
	std %r8, 16(%r30)
	std %r8, 24(%r30)
21:
	rldicl %r11, %r22, 60, 4
	cmpldi %cr0, %r11, 0
	beq %cr0, 215f
	or %r24, %r21, %r21
	or %r25, %r22, %r22
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 217f
	cmpldi %cr0, %r26, 0
	beq %cr0, 218f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 219f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 220f
	b 221f
220:
	or %r5, %r25, %r25
221:
219:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
222:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 222b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 223f
	b 224f
223:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
224:
218:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 225f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
225:
	cmpldi %cr0, %r25, 0
	beq %cr0, 226f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
227:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 227b
226:
217:
	li %r0, 15
	and %r26, %r22, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 228f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
229:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 229b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
228:
	b 216f
215:
	cmpldi %cr0, %r22, 0
	beq %cr0, 230f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	or %r3, %r21, %r21
	addi %r4, %r31, 96
	or %r5, %r22, %r22
	rldicl %r11, %r5, 61, 3
	cmpldi %cr0, %r11, 0
	beq %cr0, 231f
	ld %r7, 0(%r3)
	std %r7, 0(%r4)
	addi %r3, %r3, 8
	addi %r4, %r4, 8
	addi %r5, %r5, -8
231:
	rldicl %r11, %r5, 62, 2
	cmpldi %cr0, %r11, 0
	beq %cr0, 232f
	lwz %r7, 0(%r3)
	stw %r7, 0(%r4)
	addi %r3, %r3, 4
	addi %r4, %r4, 4
	addi %r5, %r5, -4
232:
	cmpldi %cr0, %r5, 0
	beq %cr0, 233f
234:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 234b
233:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
230:
216:
	rldicl %r12, %r23, 55, 9
	cmpldi %cr0, %r12, 0
	beq %cr0, 235f
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	addi %r6, %r30, 16
	or %r7, %r19, %r19
	rldicl %r8, %r23, 57, 7
	rldicr %r8, %r8, 3, 60
	or %r9, %r27, %r27
	addi %r10, %r31, 448
	bl {vg_aes_gcm_encrypt_blocks_buffers}
	li %r0, 127
	and %r25, %r23, %r0
	subf %r11, %r25, %r23
	add %r24, %r19, %r11
	add %r18, %r27, %r11
	b 236f
235:
	or %r24, %r19, %r19
	or %r18, %r27, %r27
	or %r25, %r23, %r23
236:
	cmpldi %cr0, %r25, 0
	beq %cr0, 237f
	or %r21, %r18, %r18
	or %r19, %r25, %r25
	rldicl %r7, %r25, 60, 4
	cmpldi %cr0, %r7, 0
	beq %cr0, 238f
	or %r6, %r24, %r24
	subf %r26, %r24, %r21
	rldicr %r11, %r7, 4, 59
	add %r21, %r21, %r11
	add %r24, %r24, %r11
	subf %r25, %r11, %r25
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	li %r0, 0
	vxor %v0, %v0, %v0
	lis %r11, 1798
	ori %r11, %r11, 1284
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 770
	ori %r11, %r11, 256
	lis %r12, 3854
	ori %r12, %r12, 3340
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 2826
	ori %r12, %r12, 2312
	mtvsrd 51, %r11
	mtvsrd 33, %r12
	vsldoi %v19, %v0, %v19, 8
	vsldoi %v19, %v19, %v1, 8
	lis %r11, 0
	ori %r11, %r11, 0
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 0
	ori %r11, %r11, 0
	lis %r12, 0
	ori %r12, %r12, 0
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 0
	ori %r12, %r12, 1
	mtvsrd 43, %r11
	mtvsrd 33, %r12
	vsldoi %v11, %v0, %v11, 8
	vsldoi %v11, %v11, %v1, 8
	lxvd2x 42, %r5, %r0
	vperm %v10, %v10, %v10, %v19
	rldicl %r12, %r7, 61, 3
	cmpldi %cr0, %r12, 0
	beq %cr0, 239f
240:
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v1, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v2, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v3, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v4, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v5, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v6, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v7, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	vxor %v1, %v1, %v8
	vxor %v2, %v2, %v8
	vxor %v3, %v3, %v8
	vxor %v4, %v4, %v8
	vxor %v5, %v5, %v8
	vxor %v6, %v6, %v8
	vxor %v7, %v7, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
241:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	vcipher %v1, %v1, %v8
	vcipher %v2, %v2, %v8
	vcipher %v3, %v3, %v8
	vcipher %v4, %v4, %v8
	vcipher %v5, %v5, %v8
	vcipher %v6, %v6, %v8
	vcipher %v7, %v7, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 241b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	vcipherlast %v1, %v1, %v8
	vcipherlast %v2, %v2, %v8
	vcipherlast %v3, %v3, %v8
	vcipherlast %v4, %v4, %v8
	vcipherlast %v5, %v5, %v8
	vcipherlast %v6, %v6, %v8
	vcipherlast %v7, %v7, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v1, %v1, %v1, %v19
	vxor %v1, %v1, %v9
	stxvd2x 33, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v2, %v2, %v2, %v19
	vxor %v2, %v2, %v9
	stxvd2x 34, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v3, %v3, %v3, %v19
	vxor %v3, %v3, %v9
	stxvd2x 35, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v4, %v4, %v4, %v19
	vxor %v4, %v4, %v9
	stxvd2x 36, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v5, %v5, %v5, %v19
	vxor %v5, %v5, %v9
	stxvd2x 37, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v6, %v6, %v6, %v19
	vxor %v6, %v6, %v9
	stxvd2x 38, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v7, %v7, %v7, %v19
	vxor %v7, %v7, %v9
	stxvd2x 39, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -8
	rldicl %r12, %r7, 61, 3
	cmpldi %cr0, %r12, 0
	bne %cr0, 240b
239:
	li %r12, 4
	and %r12, %r7, %r12
	cmpldi %cr0, %r12, 0
	beq %cr0, 242f
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v1, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v2, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v3, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	vxor %v1, %v1, %v8
	vxor %v2, %v2, %v8
	vxor %v3, %v3, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
243:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	vcipher %v1, %v1, %v8
	vcipher %v2, %v2, %v8
	vcipher %v3, %v3, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 243b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	vcipherlast %v1, %v1, %v8
	vcipherlast %v2, %v2, %v8
	vcipherlast %v3, %v3, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v1, %v1, %v1, %v19
	vxor %v1, %v1, %v9
	stxvd2x 33, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v2, %v2, %v2, %v19
	vxor %v2, %v2, %v9
	stxvd2x 34, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v3, %v3, %v3, %v19
	vxor %v3, %v3, %v9
	stxvd2x 35, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -4
242:
	li %r12, 2
	and %r12, %r7, %r12
	cmpldi %cr0, %r12, 0
	beq %cr0, 244f
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v1, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	vxor %v1, %v1, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
245:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	vcipher %v1, %v1, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 245b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	vcipherlast %v1, %v1, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v1, %v1, %v1, %v19
	vxor %v1, %v1, %v9
	stxvd2x 33, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -2
244:
	li %r12, 1
	and %r12, %r7, %r12
	cmpldi %cr0, %r12, 0
	beq %cr0, 246f
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
247:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 247b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -1
246:
	vperm %v10, %v10, %v10, %v19
	stxvd2x 42, %r5, %r0
238:
	or %r26, %r21, %r21
	cmpldi %cr0, %r25, 0
	beq %cr0, 248f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
	or %r7, %r26, %r26
249:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r7)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r7, %r7, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 249b
248:
	or %r24, %r18, %r18
	or %r25, %r19, %r19
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 250f
	cmpldi %cr0, %r26, 0
	beq %cr0, 251f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 252f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 253f
	b 254f
253:
	or %r5, %r25, %r25
254:
252:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
255:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 255b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 256f
	b 257f
256:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
257:
251:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 258f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
258:
	cmpldi %cr0, %r25, 0
	beq %cr0, 259f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
260:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 260b
259:
250:
	li %r0, 15
	and %r26, %r19, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 261f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
262:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 262b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
261:
237:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 0(%r31)
	ld %r3, 24(%r30)
	std %r3, 8(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 0
	li %r7, 1
	bl {vg_aes_ctr32}
	ld %r3, 0(%r31)
	std %r3, 0(%r20)
	ld %r3, 8(%r31)
	std %r3, 8(%r20)
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 1280
	li %r0, 0
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	addi %r1, %r1, 1280
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_seal_gather:
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 0
	ld %r0, 1376(%r12)
	std %r0, 96(%r12)
	ld %r0, 1384(%r12)
	std %r0, 104(%r12)
	ld %r0, 1392(%r12)
	std %r0, 112(%r12)
	addi %r0, %r12, 128
	std %r0, 120(%r12)
	addi %r12, %r1, 0
	ld %r12, 120(%r12)
	std %r18, 128(%r12)
	std %r19, 136(%r12)
	std %r20, 144(%r12)
	std %r21, 152(%r12)
	std %r22, 160(%r12)
	std %r23, 168(%r12)
	std %r24, 176(%r12)
	std %r25, 184(%r12)
	std %r26, 192(%r12)
	std %r27, 200(%r12)
	std %r28, 208(%r12)
	std %r29, 216(%r12)
	std %r30, 224(%r12)
	std %r31, 232(%r12)
	mflr %r0
	std %r0, 240(%r12)
	or %r31, %r12, %r12
	or %r29, %r3, %r3
	or %r28, %r4, %r4
	addi %r30, %r31, 16
	or %r24, %r5, %r5
	or %r25, %r6, %r6
	or %r18, %r6, %r6
	or %r21, %r7, %r7
	or %r22, %r8, %r8
	or %r27, %r9, %r9
	or %r23, %r10, %r10
	addi %r12, %r1, 0
	ld %r20, 96(%r12)
	addi %r6, %r25, -12
	cmpldi %cr0, %r6, 0
	beq %cr0, 20f
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 22f
	cmpldi %cr0, %r26, 0
	beq %cr0, 23f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 24f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 25f
	b 26f
25:
	or %r5, %r25, %r25
26:
24:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
27:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 28f
	b 29f
28:
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
29:
23:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 210f
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	bl {vg_ghash}
210:
	cmpldi %cr0, %r25, 0
	beq %cr0, 211f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
212:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 212b
211:
22:
	li %r0, 15
	and %r26, %r18, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 213f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
214:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 214b
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
213:
	li %r24, 0
	or %r26, %r18, %r18
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 0
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	b 21f
20:
	lwz %r3, 0(%r24)
	lwz %r4, 4(%r24)
	lwz %r5, 8(%r24)
	lis %r6, 256
	stw %r3, 0(%r30)
	stw %r4, 4(%r30)
	stw %r5, 8(%r30)
	stw %r6, 12(%r30)
21:
	lwz %r3, 0(%r30)
	lwz %r4, 4(%r30)
	lwz %r5, 8(%r30)
	addi %r7, %r30, 12
	li %r8, 0
	lwbrx %r6, %r7, %r8
	addi %r6, %r6, 1
	stw %r3, 48(%r30)
	stw %r4, 52(%r30)
	stw %r5, 56(%r30)
	addi %r7, %r30, 60
	stwbrx %r6, %r7, %r8
	std %r8, 16(%r30)
	std %r8, 24(%r30)
	or %r24, %r21, %r21
	or %r25, %r22, %r22
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 215f
	cmpldi %cr0, %r26, 0
	beq %cr0, 216f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 217f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 218f
	b 219f
218:
	or %r5, %r25, %r25
219:
217:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
220:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 220b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 221f
	b 222f
221:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
222:
216:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 223f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
223:
	cmpldi %cr0, %r25, 0
	beq %cr0, 224f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
225:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 225b
224:
215:
	li %r0, 15
	and %r26, %r22, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 226f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
227:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 227b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
226:
	or %r19, %r27, %r27
	or %r18, %r23, %r23
	addi %r12, %r1, 0
	ld %r27, 96(%r12)
	ld %r23, 104(%r12)
	ld %r20, 112(%r12)
	or %r21, %r27, %r27
	li %r0, 0
	std %r0, 112(%r31)
	cmpldi %cr0, %r18, 0
	beq %cr0, 228f
229:
	ld %r24, 0(%r19)
	ld %r25, 8(%r19)
	addi %r19, %r19, 16
	addi %r18, %r18, -1
	subf %r11, %r27, %r21
	cmpldi %cr0, %r11, 0
	beq %cr0, 230f
	b 231f
230:
	rldicl %r12, %r25, 55, 9
	cmpldi %cr0, %r12, 0
	beq %cr0, 232f
	rldicl %r8, %r25, 57, 7
	rldicr %r11, %r8, 7, 56
	rldicr %r8, %r8, 3, 60
	or %r10, %r8, %r8
	or %r7, %r24, %r24
	or %r9, %r21, %r21
	add %r24, %r24, %r11
	add %r21, %r21, %r11
	subf %r25, %r11, %r25
	std %r11, 112(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	addi %r6, %r30, 16
	addi %r0, %r31, 448
	addi %r12, %r1, 0
	std %r0, 96(%r12)
	or %r10, %r0, %r0
	bl {vg_aes_gcm_encrypt_blocks_buffers}
232:
231:
	cmpldi %cr0, %r25, 0
	beq %cr0, 233f
	subf %r26, %r27, %r21
	li %r0, 15
	and %r26, %r26, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 234f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 235f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 236f
	b 237f
236:
	or %r5, %r25, %r25
237:
235:
	addi %r3, %r30, 64
	add %r3, %r3, %r26
	or %r4, %r24, %r24
	or %r7, %r21, %r21
	add %r21, %r21, %r5
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
238:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r7)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r7, %r7, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 238b
234:
	rldicl %r7, %r25, 60, 4
	cmpldi %cr0, %r7, 0
	beq %cr0, 239f
	or %r6, %r24, %r24
	subf %r26, %r24, %r21
	rldicr %r11, %r7, 4, 59
	add %r21, %r21, %r11
	add %r24, %r24, %r11
	subf %r25, %r11, %r25
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	li %r0, 0
	vxor %v0, %v0, %v0
	lis %r11, 1798
	ori %r11, %r11, 1284
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 770
	ori %r11, %r11, 256
	lis %r12, 3854
	ori %r12, %r12, 3340
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 2826
	ori %r12, %r12, 2312
	mtvsrd 51, %r11
	mtvsrd 33, %r12
	vsldoi %v19, %v0, %v19, 8
	vsldoi %v19, %v19, %v1, 8
	lis %r11, 0
	ori %r11, %r11, 0
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 0
	ori %r11, %r11, 0
	lis %r12, 0
	ori %r12, %r12, 0
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 0
	ori %r12, %r12, 1
	mtvsrd 43, %r11
	mtvsrd 33, %r12
	vsldoi %v11, %v0, %v11, 8
	vsldoi %v11, %v11, %v1, 8
	lxvd2x 42, %r5, %r0
	vperm %v10, %v10, %v10, %v19
	rldicl %r12, %r7, 61, 3
	cmpldi %cr0, %r12, 0
	beq %cr0, 240f
241:
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v1, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v2, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v3, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v4, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v5, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v6, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v7, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	vxor %v1, %v1, %v8
	vxor %v2, %v2, %v8
	vxor %v3, %v3, %v8
	vxor %v4, %v4, %v8
	vxor %v5, %v5, %v8
	vxor %v6, %v6, %v8
	vxor %v7, %v7, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
242:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	vcipher %v1, %v1, %v8
	vcipher %v2, %v2, %v8
	vcipher %v3, %v3, %v8
	vcipher %v4, %v4, %v8
	vcipher %v5, %v5, %v8
	vcipher %v6, %v6, %v8
	vcipher %v7, %v7, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 242b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	vcipherlast %v1, %v1, %v8
	vcipherlast %v2, %v2, %v8
	vcipherlast %v3, %v3, %v8
	vcipherlast %v4, %v4, %v8
	vcipherlast %v5, %v5, %v8
	vcipherlast %v6, %v6, %v8
	vcipherlast %v7, %v7, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v1, %v1, %v1, %v19
	vxor %v1, %v1, %v9
	stxvd2x 33, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v2, %v2, %v2, %v19
	vxor %v2, %v2, %v9
	stxvd2x 34, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v3, %v3, %v3, %v19
	vxor %v3, %v3, %v9
	stxvd2x 35, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v4, %v4, %v4, %v19
	vxor %v4, %v4, %v9
	stxvd2x 36, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v5, %v5, %v5, %v19
	vxor %v5, %v5, %v9
	stxvd2x 37, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v6, %v6, %v6, %v19
	vxor %v6, %v6, %v9
	stxvd2x 38, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v7, %v7, %v7, %v19
	vxor %v7, %v7, %v9
	stxvd2x 39, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -8
	rldicl %r12, %r7, 61, 3
	cmpldi %cr0, %r12, 0
	bne %cr0, 241b
240:
	li %r12, 4
	and %r12, %r7, %r12
	cmpldi %cr0, %r12, 0
	beq %cr0, 243f
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v1, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v2, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v3, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	vxor %v1, %v1, %v8
	vxor %v2, %v2, %v8
	vxor %v3, %v3, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
244:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	vcipher %v1, %v1, %v8
	vcipher %v2, %v2, %v8
	vcipher %v3, %v3, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 244b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	vcipherlast %v1, %v1, %v8
	vcipherlast %v2, %v2, %v8
	vcipherlast %v3, %v3, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v1, %v1, %v1, %v19
	vxor %v1, %v1, %v9
	stxvd2x 33, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v2, %v2, %v2, %v19
	vxor %v2, %v2, %v9
	stxvd2x 34, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v3, %v3, %v3, %v19
	vxor %v3, %v3, %v9
	stxvd2x 35, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -4
243:
	li %r12, 2
	and %r12, %r7, %r12
	cmpldi %cr0, %r12, 0
	beq %cr0, 245f
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	vor %v1, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	vxor %v1, %v1, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
246:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	vcipher %v1, %v1, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 246b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	vcipherlast %v1, %v1, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	lxvd2x 41, %r6, %r0
	vperm %v1, %v1, %v1, %v19
	vxor %v1, %v1, %v9
	stxvd2x 33, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -2
245:
	li %r12, 1
	and %r12, %r7, %r12
	cmpldi %cr0, %r12, 0
	beq %cr0, 247f
	vor %v0, %v10, %v10
	vadduwm %v10, %v10, %v11
	or %r9, %r3, %r3
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vxor %v0, %v0, %v8
	addi %r9, %r9, 16
	addi %r10, %r4, -1
248:
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipher %v0, %v0, %v8
	addi %r9, %r9, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 248b
	lxvd2x 40, %r9, %r0
	vperm %v8, %v8, %v8, %v19
	vcipherlast %v0, %v0, %v8
	lxvd2x 41, %r6, %r0
	vperm %v0, %v0, %v0, %v19
	vxor %v0, %v0, %v9
	stxvd2x 32, %r6, %r26
	addi %r6, %r6, 16
	addi %r7, %r7, -1
247:
	vperm %v10, %v10, %v10, %v19
	stxvd2x 42, %r5, %r0
239:
	or %r26, %r21, %r21
	add %r21, %r21, %r25
	cmpldi %cr0, %r25, 0
	beq %cr0, 249f
	li %r0, 0
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	addi %r6, %r30, 64
	li %r7, 1
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	addi %r5, %r30, 48
	bl {vg_aes_ctr32}
	addi %r3, %r30, 64
	or %r4, %r24, %r24
	or %r5, %r25, %r25
	or %r7, %r26, %r26
250:
	lbz %r0, 0(%r4)
	lbz %r6, 0(%r3)
	xor %r0, %r0, %r6
	stb %r0, 0(%r7)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r7, %r7, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 250b
249:
233:
	cmpldi %cr0, %r18, 0
	bne %cr0, 229b
228:
	ld %r11, 112(%r31)
	add %r24, %r27, %r11
	subf %r25, %r11, %r23
	li %r26, 0
	cmpldi %cr0, %r25, 0
	beq %cr0, 251f
	cmpldi %cr0, %r26, 0
	beq %cr0, 252f
	li %r5, 16
	subf %r5, %r26, %r5
	rldicl %r6, %r25, 60, 4
	cmpldi %cr0, %r6, 0
	bne %cr0, 253f
	subf %r6, %r5, %r25
	rldicl %r6, %r6, 1, 63
	cmpldi %cr0, %r6, 0
	bne %cr0, 254f
	b 255f
254:
	or %r5, %r25, %r25
255:
253:
	addi %r4, %r30, 32
	add %r4, %r4, %r26
	or %r3, %r24, %r24
	add %r24, %r24, %r5
	subf %r25, %r5, %r25
	add %r26, %r26, %r5
256:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 256b
	addi %r6, %r26, -16
	cmpldi %cr0, %r6, 0
	beq %cr0, 257f
	b 258f
257:
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r30, 32
	li %r6, 1
	bl {vg_ghash}
258:
252:
	or %r5, %r24, %r24
	rldicl %r6, %r25, 60, 4
	li %r0, 15
	and %r8, %r25, %r0
	subf %r9, %r8, %r25
	add %r24, %r24, %r9
	or %r25, %r8, %r8
	cmpldi %cr0, %r6, 0
	beq %cr0, 259f
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	bl {vg_ghash}
259:
	cmpldi %cr0, %r25, 0
	beq %cr0, 260f
	or %r3, %r24, %r24
	addi %r4, %r30, 32
	or %r5, %r25, %r25
261:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 261b
260:
251:
	li %r0, 15
	and %r26, %r23, %r0
	cmpldi %cr0, %r26, 0
	beq %cr0, 262f
	li %r0, 0
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	addi %r3, %r30, 32
	addi %r4, %r31, 96
	or %r5, %r26, %r26
263:
	lbz %r0, 0(%r3)
	stb %r0, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 263b
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
262:
	or %r24, %r22, %r22
	or %r26, %r23, %r23
	rldicr %r3, %r24, 3, 60
	rldicr %r4, %r26, 3, 60
	addi %r5, %r31, 96
	li %r6, 0
	stdbrx %r3, %r5, %r6
	li %r6, 8
	stdbrx %r4, %r5, %r6
	addi %r3, %r29, 240
	addi %r4, %r30, 16
	addi %r5, %r31, 96
	li %r6, 1
	bl {vg_ghash}
	ld %r3, 16(%r30)
	std %r3, 0(%r31)
	ld %r3, 24(%r30)
	std %r3, 8(%r31)
	or %r3, %r29, %r29
	or %r4, %r28, %r28
	or %r5, %r30, %r30
	addi %r6, %r31, 0
	li %r7, 1
	bl {vg_aes_ctr32}
	ld %r3, 0(%r31)
	std %r3, 0(%r20)
	ld %r3, 8(%r31)
	std %r3, 8(%r20)
	or %r12, %r31, %r31
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r18, 128(%r12)
	ld %r19, 136(%r12)
	ld %r20, 144(%r12)
	ld %r21, 152(%r12)
	ld %r22, 160(%r12)
	ld %r23, 168(%r12)
	ld %r24, 176(%r12)
	ld %r25, 184(%r12)
	ld %r26, 192(%r12)
	ld %r27, 200(%r12)
	ld %r28, 208(%r12)
	ld %r29, 216(%r12)
	ld %r30, 224(%r12)
	ld %r31, 232(%r12)
	addi %r1, %r1, 1280
	li %r0, 0
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	addi %r1, %r1, 1280
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

vg_aes_gcm_open_to:
	stdu %r1, -1312(%r1)
	addi %r12, %r1, 0
	mflr %r0
	std %r0, 152(%r12)
	ld %r0, 1424(%r12)
	std %r0, 96(%r12)
	ld %r0, 1432(%r12)
	std %r0, 104(%r12)
	addi %r0, %r12, 160
	std %r0, 112(%r12)
	ld %r0, 1408(%r12)
	std %r0, 120(%r12)
	bl {vg_aes_gcm_open_split}
	cmplwi %cr0, %r3, 0
	beq %cr0, 20f
	b 21f
20:
	addi %r12, %r1, 0
	ld %r9, 1408(%r12)
	ld %r10, 1416(%r12)
	li %r11, 0
	cmpldi %cr0, %r10, 0
	beq %cr0, 22f
23:
	stb %r11, 0(%r9)
	addi %r9, %r9, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 23b
22:
21:
	addi %r12, %r1, 0
	ld %r0, 152(%r12)
	mtlr %r0
	addi %r1, %r1, 1312
	li %r0, 0
	stdu %r1, -1312(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r1, %r1, 1312
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

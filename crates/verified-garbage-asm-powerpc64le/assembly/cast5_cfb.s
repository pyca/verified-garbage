// The functions of `src/cast5_cfb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_cfb64_encrypt:
	stdu %r1, -208(%r1)
	addi %r8, %r1, 32
	or %r10, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	addi %r10, %r10, -12
	cmpldi %cr0, %r10, 0
	beq %cr0, 20f
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 16
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
	b 21f
20:
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 24f
25:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 12
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 25b
24:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
21:
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r1, %r1, 208
	li %r0, 0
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
	blr
	.p2align 6

vg_cast5_cfb64_decrypt:
	stdu %r1, -208(%r1)
	addi %r8, %r1, 32
	or %r10, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	addi %r10, %r10, -12
	cmpldi %cr0, %r10, 0
	beq %cr0, 20f
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 16
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
	b 21f
20:
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 24f
25:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 12
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 25b
24:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
21:
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r1, %r1, 208
	li %r0, 0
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
	blr
	.p2align 6

vg_cast5_cfb64_encrypt_final:
	stdu %r1, -208(%r1)
	addi %r8, %r1, 32
	or %r10, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	addi %r10, %r10, -12
	cmpldi %cr0, %r10, 0
	beq %cr0, 20f
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 16
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 24f
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 25f
24:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
26:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 26b
25:
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
	b 21f
20:
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 27f
28:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 12
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 29f
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 210f
29:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
211:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 211b
210:
	cmpldi %cr0, %r30, 0
	bne %cr0, 28b
27:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
21:
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r1, %r1, 208
	li %r0, 0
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
	blr
	.p2align 6

vg_cast5_cfb64_decrypt_final:
	stdu %r1, -208(%r1)
	addi %r8, %r1, 32
	or %r10, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	addi %r10, %r10, -12
	cmpldi %cr0, %r10, 0
	beq %cr0, 20f
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 16
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 24f
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 25f
24:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
26:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 26b
25:
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
	b 21f
20:
	mflr %r0
	std %r0, 152(%r7)
	std %r29, 128(%r7)
	std %r30, 136(%r7)
	std %r31, 144(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 27f
28:
	lwz %r8, 160(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r5)
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	std %r14, 8(%r5)
	std %r15, 16(%r5)
	std %r16, 24(%r5)
	std %r17, 32(%r5)
	std %r18, 40(%r5)
	std %r19, 48(%r5)
	std %r20, 56(%r5)
	std %r21, 64(%r5)
	std %r22, 72(%r5)
	std %r23, 80(%r5)
	std %r24, 88(%r5)
	std %r25, 96(%r5)
	std %r26, 104(%r5)
	std %r27, 112(%r5)
	std %r28, 120(%r5)
	bcl 20, 31, 2f
2:
	mflr %r27
	addis %r27, %r27, ({VG_CAST5_S1234}
	addi %r27, %r27, ({VG_CAST5_S1234}
	li %r26, 255
	li %r0, 0
	li %r4, 12
	bl {vg_cast5_encrypt_block}
	ld %r14, 8(%r5)
	ld %r15, 16(%r5)
	ld %r16, 24(%r5)
	ld %r17, 32(%r5)
	ld %r18, 40(%r5)
	ld %r19, 48(%r5)
	ld %r20, 56(%r5)
	ld %r21, 64(%r5)
	ld %r22, 72(%r5)
	ld %r23, 80(%r5)
	ld %r24, 88(%r5)
	ld %r25, 96(%r5)
	ld %r26, 104(%r5)
	ld %r27, 112(%r5)
	ld %r28, 120(%r5)
	or %r29, %r6, %r6
	or %r30, %r7, %r7
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 29f
	lwz %r8, 0(%r31)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 164(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 210f
29:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
211:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 211b
210:
	cmpldi %cr0, %r30, 0
	bne %cr0, 28b
27:
	or %r31, %r29, %r29
	lwz %r8, 160(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 164(%r5)
	stw %r8, 4(%r31)
	ld %r29, 128(%r5)
	ld %r30, 136(%r5)
	ld %r31, 144(%r5)
	ld %r0, 152(%r5)
	mtlr %r0
21:
	addi %r12, %r1, 32
	li %r0, 0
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
	addi %r1, %r1, 208
	li %r0, 0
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
	blr
	.p2align 6

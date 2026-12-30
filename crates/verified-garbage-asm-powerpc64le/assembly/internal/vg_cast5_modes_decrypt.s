// The functions of `src/internal/vg_cast5_modes_decrypt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_modes_decrypt:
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
	or %r27, %r8, %r8
	li %r26, 255
	li %r0, 0
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	rldicr %r24, %r4, 2, 61
	add %r10, %r3, %r24
	addi %r10, %r10, -4
	or %r11, %r4, %r4
	rldicl %r24, %r4, 62, 2
	addi %r12, %r24, -3
20:
	cmpldi %cr0, %r12, 0
	beq %cr0, 21f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 23f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 24f
23:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
24:
	b 22f
21:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
22:
	lwz %r29, 64(%r10)
	rldicr %r30, %r29, 63, 0
	rldicl %r30, %r30, 1, 63
	addi %r30, %r30, -1
	rlwinm %r24, %r28, 1, 0, 31
	xor %r25, %r28, %r24
	and %r25, %r25, %r30
	xor %r28, %r24, %r25
	rldicr %r30, %r29, 62, 1
	rldicl %r30, %r30, 1, 63
	addi %r30, %r30, -1
	rlwinm %r24, %r28, 2, 0, 31
	xor %r25, %r28, %r24
	and %r25, %r25, %r30
	xor %r28, %r24, %r25
	rldicr %r30, %r29, 61, 2
	rldicl %r30, %r30, 1, 63
	addi %r30, %r30, -1
	rlwinm %r24, %r28, 4, 0, 31
	xor %r25, %r28, %r24
	and %r25, %r25, %r30
	xor %r28, %r24, %r25
	rldicr %r30, %r29, 60, 3
	rldicl %r30, %r30, 1, 63
	addi %r30, %r30, -1
	rlwinm %r24, %r28, 8, 0, 31
	xor %r25, %r28, %r24
	and %r25, %r25, %r30
	xor %r28, %r24, %r25
	rldicr %r30, %r29, 59, 4
	rldicl %r30, %r30, 1, 63
	addi %r30, %r30, -1
	rlwinm %r24, %r28, 16, 0, 31
	xor %r25, %r28, %r24
	and %r25, %r25, %r30
	xor %r28, %r24, %r25
	and %r14, %r28, %r26
	rlwinm %r15, %r28, 24, 8, 31
	and %r15, %r15, %r26
	rlwinm %r16, %r28, 16, 16, 31
	and %r16, %r16, %r26
	rlwinm %r17, %r28, 8, 24, 31
	li %r25, 7
	and %r18, %r14, %r25
	rldicr %r24, %r18, 8, 55
	or %r18, %r18, %r24
	rldicr %r24, %r18, 16, 47
	or %r18, %r18, %r24
	and %r19, %r15, %r25
	rldicr %r24, %r19, 8, 55
	or %r19, %r19, %r24
	rldicr %r24, %r19, 16, 47
	or %r19, %r19, %r24
	rldicr %r19, %r19, 32, 31
	or %r18, %r18, %r19
	and %r20, %r16, %r25
	rldicr %r24, %r20, 8, 55
	or %r20, %r20, %r24
	rldicr %r24, %r20, 16, 47
	or %r20, %r20, %r24
	and %r21, %r17, %r25
	rldicr %r24, %r21, 8, 55
	or %r21, %r21, %r24
	rldicr %r24, %r21, 16, 47
	or %r21, %r21, %r24
	rldicr %r21, %r21, 32, 31
	or %r20, %r20, %r21
	mtvsrd 46, %r18
	mtvsrd 47, %r20
	vsldoi %v14, %v14, %v14, 8
	vsldoi %v1, %v14, %v15, 8
	rldicl %r18, %r14, 61, 3
	rldicr %r24, %r18, 8, 55
	or %r18, %r18, %r24
	rldicr %r24, %r18, 16, 47
	or %r18, %r18, %r24
	rldicl %r19, %r15, 61, 3
	rldicr %r24, %r19, 8, 55
	or %r19, %r19, %r24
	rldicr %r24, %r19, 16, 47
	or %r19, %r19, %r24
	rldicr %r19, %r19, 32, 31
	or %r18, %r18, %r19
	rldicl %r20, %r16, 61, 3
	rldicr %r24, %r20, 8, 55
	or %r20, %r20, %r24
	rldicr %r24, %r20, 16, 47
	or %r20, %r20, %r24
	rldicl %r21, %r17, 61, 3
	rldicr %r24, %r21, 8, 55
	or %r21, %r21, %r24
	rldicr %r24, %r21, 16, 47
	or %r21, %r21, %r24
	rldicr %r21, %r21, 32, 31
	or %r20, %r20, %r21
	mtvsrd 46, %r18
	mtvsrd 47, %r20
	vsldoi %v14, %v14, %v14, 8
	vsldoi %v2, %v14, %v15, 8
	lis %r24, -1
	ori %r24, %r24, 65535
	rldicl %r24, %r24, 32, 32
	mtvsrd 48, %r24
	vperm %v5, %v16, %v16, %v1
	rldicr %r25, %r24, 16, 47
	xor %r24, %r24, %r25
	mtvsrd 48, %r24
	vperm %v4, %v16, %v16, %v1
	rldicr %r25, %r24, 8, 55
	xor %r24, %r24, %r25
	mtvsrd 48, %r24
	vperm %v3, %v16, %v16, %v1
	vxor %v0, %v0, %v0
	li %r24, 255
	rldicr %r24, %r24, 56, 7
	mtvsrd 48, %r24
	vsldoi %v6, %v0, %v16, 8
	vsldoi %v6, %v6, %v0, 8
	vxor %v7, %v7, %v7
	or %r23, %r27, %r27
	li %r22, 16
	li %r19, 32
	li %r21, 48
25:
	vperm %v8, %v6, %v7, %v2
	vsldoi %v7, %v6, %v7, 15
	vsldoi %v6, %v0, %v6, 15
	lxvd2x 41, %r23, %r0
	lxvd2x 42, %r23, %r22
	vsel %v9, %v9, %v10, %v3
	lxvd2x 42, %r23, %r19
	lxvd2x 43, %r23, %r21
	vsel %v10, %v10, %v11, %v3
	vsel %v9, %v9, %v10, %v4
	addi %r23, %r23, 64
	lxvd2x 42, %r23, %r0
	lxvd2x 43, %r23, %r22
	vsel %v10, %v10, %v11, %v3
	lxvd2x 43, %r23, %r19
	lxvd2x 44, %r23, %r21
	vsel %v11, %v11, %v12, %v3
	vsel %v10, %v10, %v11, %v4
	vsel %v9, %v9, %v10, %v5
	vsel %v13, %v13, %v9, %v8
	addi %r23, %r23, 64
	subf %r24, %r27, %r23
	addi %r24, %r24, -4096
	cmpldi %cr0, %r24, 0
	bne %cr0, 25b
	mfvsrd %r18, 45
	rldicl %r19, %r18, 32, 32
	rldicr %r18, %r18, 32, 31
	rldicl %r18, %r18, 32, 32
	vsldoi %v16, %v13, %v13, 8
	mfvsrd %r20, 48
	rldicl %r21, %r20, 32, 32
	rldicr %r20, %r20, 32, 31
	rldicl %r20, %r20, 32, 32
	cmpldi %cr0, %r12, 0
	beq %cr0, 26f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 28f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 29f
28:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
29:
	b 27f
26:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
27:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, -4
	cmpldi %cr0, %r12, 0
	beq %cr0, 210f
	addi %r12, %r12, -1
	b 211f
210:
	li %r12, 2
211:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
	stwbrx %r9, %r5, %r0
	addi %r24, %r5, 4
	stwbrx %r8, %r24, %r0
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
	blr

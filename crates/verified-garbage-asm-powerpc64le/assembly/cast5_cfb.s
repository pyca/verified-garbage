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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
24:
	cmpldi %cr0, %r12, 0
	beq %cr0, 25f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 27f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 28f
27:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
28:
	b 26f
25:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
26:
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
29:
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
	bne %cr0, 29b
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
	beq %cr0, 210f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 212f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 213f
212:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
213:
	b 211f
210:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
211:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 214f
	addi %r12, %r12, 1
	b 215f
214:
	li %r12, 0
215:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 24b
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
	beq %cr0, 216f
217:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
218:
	cmpldi %cr0, %r12, 0
	beq %cr0, 219f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 221f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 222f
221:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
222:
	b 220f
219:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
220:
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
223:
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
	bne %cr0, 223b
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
	beq %cr0, 224f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 226f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 227f
226:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
227:
	b 225f
224:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
225:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 228f
	addi %r12, %r12, 1
	b 229f
228:
	li %r12, 0
229:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 218b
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
	bne %cr0, 217b
216:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
24:
	cmpldi %cr0, %r12, 0
	beq %cr0, 25f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 27f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 28f
27:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
28:
	b 26f
25:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
26:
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
29:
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
	bne %cr0, 29b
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
	beq %cr0, 210f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 212f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 213f
212:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
213:
	b 211f
210:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
211:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 214f
	addi %r12, %r12, 1
	b 215f
214:
	li %r12, 0
215:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 24b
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
	beq %cr0, 216f
217:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
218:
	cmpldi %cr0, %r12, 0
	beq %cr0, 219f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 221f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 222f
221:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
222:
	b 220f
219:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
220:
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
223:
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
	bne %cr0, 223b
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
	beq %cr0, 224f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 226f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 227f
226:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
227:
	b 225f
224:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
225:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 228f
	addi %r12, %r12, 1
	b 229f
228:
	li %r12, 0
229:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 218b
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
	bne %cr0, 217b
216:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
24:
	cmpldi %cr0, %r12, 0
	beq %cr0, 25f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 27f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 28f
27:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
28:
	b 26f
25:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
26:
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
29:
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
	bne %cr0, 29b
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
	beq %cr0, 210f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 212f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 213f
212:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
213:
	b 211f
210:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
211:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 214f
	addi %r12, %r12, 1
	b 215f
214:
	li %r12, 0
215:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 24b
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
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 216f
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
	b 217f
216:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
218:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 218b
217:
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
	beq %cr0, 219f
220:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
221:
	cmpldi %cr0, %r12, 0
	beq %cr0, 222f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 224f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 225f
224:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
225:
	b 223f
222:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
223:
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
226:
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
	bne %cr0, 226b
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
	beq %cr0, 227f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 229f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 230f
229:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
230:
	b 228f
227:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
228:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 231f
	addi %r12, %r12, 1
	b 232f
231:
	li %r12, 0
232:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 221b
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
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 233f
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
	b 234f
233:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
235:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 235b
234:
	cmpldi %cr0, %r30, 0
	bne %cr0, 220b
219:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
24:
	cmpldi %cr0, %r12, 0
	beq %cr0, 25f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 27f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 28f
27:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
28:
	b 26f
25:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
26:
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
29:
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
	bne %cr0, 29b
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
	beq %cr0, 210f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 212f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 213f
212:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
213:
	b 211f
210:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
211:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 214f
	addi %r12, %r12, 1
	b 215f
214:
	li %r12, 0
215:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 24b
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
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 216f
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
	b 217f
216:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
218:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 218b
217:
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
	beq %cr0, 219f
220:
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
	lwbrx %r8, %r5, %r0
	addi %r24, %r5, 4
	lwbrx %r9, %r24, %r0
	or %r10, %r3, %r3
	or %r11, %r4, %r4
	li %r12, 1
221:
	cmpldi %cr0, %r12, 0
	beq %cr0, 222f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 224f
	lwz %r28, 0(%r10)
	xor %r28, %r28, %r9
	b 225f
224:
	lwz %r28, 0(%r10)
	add %r28, %r28, %r9
225:
	b 223f
222:
	lwz %r28, 0(%r10)
	subf %r28, %r9, %r28
223:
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
226:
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
	bne %cr0, 226b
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
	beq %cr0, 227f
	addi %r24, %r12, -1
	cmpldi %cr0, %r24, 0
	beq %cr0, 229f
	subf %r28, %r20, %r21
	add %r28, %r28, %r19
	xor %r28, %r28, %r18
	b 230f
229:
	xor %r28, %r21, %r20
	subf %r28, %r19, %r28
	add %r28, %r28, %r18
230:
	b 228f
227:
	add %r28, %r21, %r20
	xor %r28, %r28, %r19
	subf %r28, %r18, %r28
228:
	xor %r28, %r28, %r8
	or %r8, %r9, %r9
	or %r9, %r28, %r28
	addi %r10, %r10, 4
	addi %r24, %r12, -2
	cmpldi %cr0, %r24, 0
	beq %cr0, 231f
	addi %r12, %r12, 1
	b 232f
231:
	li %r12, 0
232:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 221b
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
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 233f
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
	b 234f
233:
	lwz %r8, 0(%r5)
	stw %r8, 160(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 164(%r5)
	addi %r8, %r5, 0
235:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 235b
234:
	cmpldi %cr0, %r30, 0
	bne %cr0, 220b
219:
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

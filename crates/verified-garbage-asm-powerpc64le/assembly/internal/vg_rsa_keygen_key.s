// The functions of `src/internal/vg_rsa_keygen_key.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_key:
	addi %r11, %r1, 160
	ld %r11, 0(%r11)
	std %r14, 0(%r11)
	std %r15, 8(%r11)
	std %r16, 16(%r11)
	std %r17, 24(%r11)
	std %r18, 32(%r11)
	std %r19, 40(%r11)
	std %r20, 48(%r11)
	std %r21, 56(%r11)
	std %r22, 64(%r11)
	std %r23, 72(%r11)
	std %r24, 80(%r11)
	std %r29, 88(%r11)
	std %r30, 96(%r11)
	std %r31, 104(%r11)
	addi %r31, %r11, 0
	addi %r14, %r3, 0
	addi %r15, %r5, 0
	addi %r16, %r7, 0
	addi %r17, %r9, 0
	addi %r22, %r8, 0
	addi %r24, %r4, 0
	addi %r18, %r1, 96
	ld %r18, 0(%r18)
	addi %r19, %r1, 112
	ld %r19, 0(%r19)
	addi %r20, %r1, 128
	ld %r20, 0(%r20)
	addi %r21, %r1, 144
	ld %r21, 0(%r21)
	addi %r23, %r1, 152
	ld %r23, 0(%r23)
	rldicl %r29, %r22, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r8, 62
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
20:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 20b
	addi %r6, %r16, 0
	addi %r8, %r22, 0
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
21:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 21b
	addi %r6, %r17, 0
	addi %r8, %r22, 0
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
22:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	addi %r6, %r21, 0
	addi %r8, %r23, 0
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
23:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
	li %r6, 0
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 1
	stw %r0, 0(%r5)
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 2
	stw %r0, 0(%r5)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 3
	stw %r0, 0(%r5)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 1
	stw %r0, 0(%r5)
	addi %r6, %r22, 0
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 1
	stw %r0, 0(%r5)
	li %r6, 4
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 2
	stw %r0, 0(%r5)
	li %r9, 1
	mflr %r10
	li %r5, 18
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 22
	li %r7, 23
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	mflr %r10
	li %r5, 24
	li %r6, 22
	li %r7, 23
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 25
	li %r6, 23
	li %r7, 22
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 24
	li %r7, 15
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	mflr %r10
	li %r5, 26
	li %r6, 28
	li %r7, 10
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 25
	li %r7, 15
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	mflr %r10
	li %r5, 27
	li %r6, 28
	li %r7, 10
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 56
	li %r6, 26
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 27
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicr %r11, %r22, 3, 60
24:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	mflr %r10
	li %r5, 58
	li %r6, 10
	li %r7, 56
	lwz %r9, 124(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	mflr %r10
	li %r5, 57
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 24b
	mflr %r7
	li %r5, 32
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 30
	li %r6, 26
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 31
	li %r6, 27
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicr %r11, %r22, 3, 60
25:
	li %r5, 30
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	li %r5, 31
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 116(%r31)
	lwz %r0, 116(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 116(%r31)
	lwz %r0, 112(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 116(%r31)
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	mflr %r7
	li %r5, 28
	li %r6, 30
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r9, 0
	mflr %r10
	li %r5, 28
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 30
	li %r6, 30
	li %r7, 28
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 28
	li %r6, 31
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r9, 0
	mflr %r10
	li %r5, 28
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 31
	li %r6, 31
	li %r7, 28
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 28
	li %r6, 32
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r9, 0
	mflr %r10
	li %r5, 28
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 32
	li %r6, 32
	li %r7, 28
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 25b
	li %r5, 31
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	lwz %r0, 112(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 112(%r31)
	mflr %r10
	li %r5, 33
	li %r6, 30
	li %r7, 31
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 34
	li %r6, 31
	li %r7, 30
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 34
	li %r7, 16
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 116(%r31)
	mflr %r10
	li %r5, 29
	li %r6, 34
	li %r7, 17
	lwz %r9, 116(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 8
	li %r6, 29
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 33
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicl %r11, %r22, 62, 2
	mflr %r0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	addi %r10, %r11, 0
	bl {vg_rsa_inv_batch}
	bl {vg_rsa_inv_batch_scale}
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r10
	li %r5, 35
	li %r6, 1
	li %r7, 15
	lwz %r9, 116(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 60
	li %r6, 32
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 60
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 35
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 60
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 136(%r31)
	mflr %r5
	li %r6, 21
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 140(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 21
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 144(%r31)
	lwz %r0, 144(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	mflr %r10
	li %r5, 40
	li %r6, 17
	li %r7, 21
	lwz %r9, 112(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 41
	li %r6, 60
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 40
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 41
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 42
	li %r6, 37
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 8
	li %r6, 40
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 42
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r11, 2
	mflr %r0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	addi %r10, %r11, 0
	bl {vg_rsa_inv_batch}
	bl {vg_rsa_inv_batch_scale}
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r5
	li %r6, 1
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 116(%r31)
	mflr %r10
	li %r5, 43
	li %r6, 40
	li %r7, 3
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 56
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 43
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r11, 64
26:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	mflr %r10
	li %r5, 58
	li %r6, 10
	li %r7, 56
	lwz %r9, 124(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	mflr %r10
	li %r5, 57
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 26b
	mflr %r7
	li %r5, 44
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 56
	li %r6, 42
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 43
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r11, 64
27:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	mflr %r10
	li %r5, 58
	li %r6, 10
	li %r7, 56
	lwz %r9, 124(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	mflr %r10
	li %r5, 57
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 27b
	mflr %r7
	li %r5, 45
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r10
	li %r5, 46
	li %r6, 10
	li %r7, 15
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 45
	li %r6, 45
	li %r7, 46
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 36
	li %r6, 45
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 40
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 45
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 47
	li %r6, 44
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r10
	li %r5, 46
	li %r6, 10
	li %r7, 45
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 47
	li %r6, 47
	li %r7, 46
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 60
	li %r7, 16
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 120(%r31)
	lwz %r0, 120(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 116(%r31)
	and %r0, %r0, %r3
	stw %r0, 148(%r31)
	mflr %r5
	li %r6, 60
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 112(%r31)
	lwz %r0, 112(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 152(%r31)
	lwz %r0, 148(%r31)
	lwz %r3, 152(%r31)
	xor %r3, %r3, %r0
	lwz %r9, 140(%r31)
	and %r3, %r3, %r9
	xor %r0, %r0, %r3
	stw %r0, 148(%r31)
	mflr %r10
	li %r5, 29
	li %r6, 47
	li %r7, 15
	lwz %r9, 140(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	li %r5, 60
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 60
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 116(%r31)
	lwz %r0, 116(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	mflr %r10
	li %r5, 48
	li %r6, 17
	li %r7, 60
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 8
	li %r6, 48
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 21
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	addi %r11, %r29, 0
	mflr %r0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	addi %r10, %r11, 0
	bl {vg_rsa_inv_batch}
	bl {vg_rsa_inv_batch_scale}
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r5
	li %r6, 1
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 112(%r31)
	lwz %r0, 120(%r31)
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 116(%r31)
	lwz %r0, 116(%r31)
	lwz %r3, 148(%r31)
	xor %r3, %r3, %r0
	lwz %r9, 136(%r31)
	and %r3, %r3, %r9
	xor %r0, %r0, %r3
	stw %r0, 148(%r31)
	mflr %r10
	li %r5, 49
	li %r6, 3
	li %r7, 29
	lwz %r9, 136(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 49
	li %r7, 19
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	lwz %r0, 112(%r31)
	lwz %r3, 148(%r31)
	and %r0, %r0, %r3
	stw %r0, 152(%r31)
	li %r5, 24
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 24
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 116(%r31)
	lwz %r0, 116(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	mflr %r10
	li %r5, 54
	li %r6, 17
	li %r7, 24
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 8
	li %r6, 54
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 25
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicl %r11, %r22, 62, 2
	mflr %r0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	addi %r10, %r11, 0
	bl {vg_rsa_inv_batch}
	bl {vg_rsa_inv_batch_scale}
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r5
	li %r6, 1
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 116(%r31)
	mflr %r7
	li %r5, 52
	li %r6, 3
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r5
	li %r6, 26
	li %r7, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 120(%r31)
	mflr %r10
	li %r5, 29
	li %r6, 26
	li %r7, 15
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 41
	li %r6, 49
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 29
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 41
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 50
	li %r6, 37
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r5
	li %r6, 27
	li %r7, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 120(%r31)
	mflr %r10
	li %r5, 29
	li %r6, 27
	li %r7, 15
	lwz %r9, 120(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 41
	li %r6, 49
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 29
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 41
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 51
	li %r6, 37
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 56
	li %r6, 24
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 25
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicr %r11, %r22, 3, 60
28:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	mflr %r10
	li %r5, 58
	li %r6, 10
	li %r7, 56
	lwz %r9, 124(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	mflr %r10
	li %r5, 57
	addi %r3, %r11, 0
	bl {vg_rsa_key_half}
	mtlr %r10
	addi %r11, %r3, 0
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 28b
	mflr %r7
	li %r5, 53
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r10
	li %r5, 28
	li %r6, 53
	li %r7, 18
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 120(%r31)
	lwz %r0, 120(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 148(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 116(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	li %r5, 25
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 120(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 21
	li %r7, 20
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 120(%r31)
	lwz %r0, 144(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 120(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 140(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 152(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 156(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	addi %r5, %r14, 0
	addi %r8, %r24, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 53
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
29:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 29b
	addi %r5, %r15, 0
	addi %r8, %r24, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 49
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
210:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 210b
	addi %r5, %r16, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
211:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 211b
	addi %r5, %r17, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 25
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
212:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 212b
	addi %r5, %r18, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 50
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
213:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 213b
	addi %r5, %r19, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 51
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
214:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 214b
	addi %r5, %r20, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 52
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
215:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 215b
	lwz %r3, 152(%r31)
	rldicr %r3, %r3, 1, 62
	lwz %r0, 156(%r31)
	add %r3, %r3, %r0
	ld %r14, 0(%r31)
	ld %r15, 8(%r31)
	ld %r16, 16(%r31)
	ld %r17, 24(%r31)
	ld %r18, 32(%r31)
	ld %r19, 40(%r31)
	ld %r20, 48(%r31)
	ld %r21, 56(%r31)
	ld %r22, 64(%r31)
	ld %r23, 72(%r31)
	ld %r24, 80(%r31)
	ld %r29, 88(%r31)
	ld %r30, 96(%r31)
	ld %r31, 104(%r31)
	blr

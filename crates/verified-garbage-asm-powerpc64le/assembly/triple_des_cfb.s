// The functions of `src/triple_des_cfb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_cfb64_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -608(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 544(%r7)
	std %r29, 520(%r7)
	std %r30, 528(%r7)
	std %r31, 536(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 556(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 552(%r5)
	stw %r8, 512(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 516(%r5)
	addi %r4, %r5, 512
	li %r6, 0
	bl {vg_triple_des_block}
	lwz %r8, 0(%r31)
	lwz %r9, 512(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 516(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 556(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 552(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 556(%r5)
	stw %r8, 4(%r31)
	ld %r29, 520(%r5)
	ld %r30, 528(%r5)
	ld %r31, 536(%r5)
	ld %r0, 544(%r5)
	mtlr %r0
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
	addi %r1, %r1, 608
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
	addi %r1, %r1, 32
	blr

vg_triple_des_cfb64_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -1632(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 1560(%r7)
	std %r29, 1536(%r7)
	std %r30, 1544(%r7)
	std %r31, 1552(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 1568(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1572(%r5)
	or %r31, %r6, %r6
	rldicl %r8, %r30, 62, 2
	cmpldi %cr0, %r8, 0
	beq %cr0, 20f
21:
	rldicl %r8, %r30, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	li %r9, 64
	b 23f
22:
	or %r9, %r30, %r30
23:
	ld %r7, 1568(%r5)
	or %r4, %r31, %r31
	addi %r6, %r5, 1024
24:
	std %r7, 0(%r6)
	ld %r7, 0(%r4)
	addi %r4, %r4, 8
	addi %r6, %r6, 8
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 24b
	std %r7, 1568(%r5)
	or %r6, %r5, %r5
	addi %r4, %r5, 1024
	bl {vg_triple_des_ecb64_encrypt}
	or %r5, %r10, %r10
	or %r3, %r7, %r7
	rldicl %r8, %r30, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 25f
	li %r9, 64
	b 26f
25:
	or %r9, %r30, %r30
26:
	subf %r30, %r9, %r30
	ld %r7, 1568(%r5)
	or %r4, %r31, %r31
	addi %r6, %r5, 1024
27:
	ld %r8, 0(%r4)
	ld %r10, 0(%r6)
	xor %r8, %r8, %r10
	std %r8, 0(%r4)
	addi %r4, %r4, 8
	addi %r6, %r6, 8
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 27b
	std %r7, 1568(%r5)
	or %r31, %r4, %r4
	rldicl %r8, %r30, 62, 2
	cmpldi %cr0, %r8, 0
	bne %cr0, 21b
20:
	cmpldi %cr0, %r30, 0
	beq %cr0, 28f
29:
	lwz %r8, 1568(%r5)
	stw %r8, 1024(%r5)
	lwz %r8, 1572(%r5)
	stw %r8, 1028(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 1568(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 1572(%r5)
	addi %r4, %r5, 1024
	li %r6, 0
	bl {vg_triple_des_block}
	lwz %r8, 0(%r31)
	lwz %r9, 1024(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 1028(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 29b
28:
	or %r31, %r29, %r29
	lwz %r8, 1568(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 1572(%r5)
	stw %r8, 4(%r31)
	ld %r29, 1536(%r5)
	ld %r30, 1544(%r5)
	ld %r31, 1552(%r5)
	ld %r0, 1560(%r5)
	mtlr %r0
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
	addi %r1, %r1, 1632
	li %r0, 0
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
	addi %r1, %r1, 32
	blr

vg_triple_des_cfb64_encrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -608(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 544(%r7)
	std %r29, 520(%r7)
	std %r30, 528(%r7)
	std %r31, 536(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 556(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 552(%r5)
	stw %r8, 512(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 516(%r5)
	addi %r4, %r5, 512
	li %r6, 0
	bl {vg_triple_des_block}
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	lwz %r9, 512(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 516(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 556(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 23f
22:
	lwz %r8, 512(%r5)
	stw %r8, 552(%r5)
	lwz %r8, 516(%r5)
	stw %r8, 556(%r5)
	addi %r8, %r5, 512
24:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 24b
23:
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 552(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 556(%r5)
	stw %r8, 4(%r31)
	ld %r29, 520(%r5)
	ld %r30, 528(%r5)
	ld %r31, 536(%r5)
	ld %r0, 544(%r5)
	mtlr %r0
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
	addi %r1, %r1, 608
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
	addi %r1, %r1, 32
	blr

vg_triple_des_cfb64_decrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -608(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 544(%r7)
	std %r29, 520(%r7)
	std %r30, 528(%r7)
	std %r31, 536(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 556(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 552(%r5)
	stw %r8, 512(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 516(%r5)
	addi %r4, %r5, 512
	li %r6, 0
	bl {vg_triple_des_block}
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 512(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 516(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 23f
22:
	lwz %r8, 512(%r5)
	stw %r8, 552(%r5)
	lwz %r8, 516(%r5)
	stw %r8, 556(%r5)
	addi %r8, %r5, 512
24:
	lbz %r9, 0(%r31)
	lbz %r10, 0(%r8)
	xor %r9, %r9, %r10
	stb %r9, 0(%r31)
	addi %r8, %r8, 1
	addi %r31, %r31, 1
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 24b
23:
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 552(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 556(%r5)
	stw %r8, 4(%r31)
	ld %r29, 520(%r5)
	ld %r30, 528(%r5)
	ld %r31, 536(%r5)
	ld %r0, 544(%r5)
	mtlr %r0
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
	addi %r1, %r1, 608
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
	addi %r1, %r1, 32
	blr

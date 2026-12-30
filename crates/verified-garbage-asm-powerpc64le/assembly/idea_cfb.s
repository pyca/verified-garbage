// The functions of `src/idea_cfb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_cfb64_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -96(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 32(%r7)
	std %r29, 8(%r7)
	std %r30, 16(%r7)
	std %r31, 24(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 40(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r5)
	or %r4, %r5, %r5
	bl {vg_idea_crypt_block}
	or %r5, %r4, %r4
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 40(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r31)
	ld %r29, 8(%r5)
	ld %r30, 16(%r5)
	ld %r31, 24(%r5)
	ld %r0, 32(%r5)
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
	addi %r1, %r1, 96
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

vg_idea_cfb64_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -96(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 32(%r7)
	std %r29, 8(%r7)
	std %r30, 16(%r7)
	std %r31, 24(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 40(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r5)
	or %r4, %r5, %r5
	bl {vg_idea_crypt_block}
	or %r5, %r4, %r4
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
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
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 40(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r31)
	ld %r29, 8(%r5)
	ld %r30, 16(%r5)
	ld %r31, 24(%r5)
	ld %r0, 32(%r5)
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
	addi %r1, %r1, 96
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

vg_idea_cfb64_encrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -96(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 32(%r7)
	std %r29, 8(%r7)
	std %r30, 16(%r7)
	std %r31, 24(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 40(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r5)
	or %r4, %r5, %r5
	bl {vg_idea_crypt_block}
	or %r5, %r4, %r4
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	lwz %r9, 0(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 4(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
	addi %r31, %r31, 8
	addi %r30, %r30, -8
	b 23f
22:
	lwz %r8, 0(%r5)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 44(%r5)
	addi %r8, %r5, 0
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
	lwz %r8, 40(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r31)
	ld %r29, 8(%r5)
	ld %r30, 16(%r5)
	ld %r31, 24(%r5)
	ld %r0, 32(%r5)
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
	addi %r1, %r1, 96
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

vg_idea_cfb64_decrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -96(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 32(%r7)
	std %r29, 8(%r7)
	std %r30, 16(%r7)
	std %r31, 24(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 40(%r5)
	stw %r8, 0(%r5)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r5)
	or %r4, %r5, %r5
	bl {vg_idea_crypt_block}
	or %r5, %r4, %r4
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 44(%r5)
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
	b 23f
22:
	lwz %r8, 0(%r5)
	stw %r8, 40(%r5)
	lwz %r8, 4(%r5)
	stw %r8, 44(%r5)
	addi %r8, %r5, 0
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
	lwz %r8, 40(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 44(%r5)
	stw %r8, 4(%r31)
	ld %r29, 8(%r5)
	ld %r30, 16(%r5)
	ld %r31, 24(%r5)
	ld %r0, 32(%r5)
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
	addi %r1, %r1, 96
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

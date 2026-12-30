// The functions of `src/idea.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_expand_key:
	lis %r7, 255
	ori %r7, %r7, 255
	rldicr %r7, %r7, 32, 31
	oris %r7, %r7, 255
	ori %r7, %r7, 255
	lis %r8, 0
	ori %r8, %r8, 65535
	rldicr %r8, %r8, 32, 31
	oris %r8, %r8, 0
	ori %r8, %r8, 65535
	lis %r9, 511
	ori %r9, %r9, 65535
	ld %r5, 0(%r3)
	ld %r6, 8(%r3)
	rldicl %r11, %r5, 56, 0
	rldicl %r12, %r5, 8, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r7
	xor %r5, %r12, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r5, %r12, %r11
	rldicl %r11, %r6, 56, 0
	rldicl %r12, %r6, 8, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r7
	xor %r6, %r12, %r11
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r6, %r12, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 0(%r4)
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 8(%r4)
	rldicl %r5, %r5, 25, 0
	rldicl %r6, %r6, 25, 0
	xor %r11, %r5, %r6
	and %r11, %r11, %r9
	xor %r5, %r5, %r11
	xor %r6, %r6, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 16(%r4)
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 24(%r4)
	rldicl %r5, %r5, 25, 0
	rldicl %r6, %r6, 25, 0
	xor %r11, %r5, %r6
	and %r11, %r11, %r9
	xor %r5, %r5, %r11
	xor %r6, %r6, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 32(%r4)
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 40(%r4)
	rldicl %r5, %r5, 25, 0
	rldicl %r6, %r6, 25, 0
	xor %r11, %r5, %r6
	and %r11, %r11, %r9
	xor %r5, %r5, %r11
	xor %r6, %r6, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 48(%r4)
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 56(%r4)
	rldicl %r5, %r5, 25, 0
	rldicl %r6, %r6, 25, 0
	xor %r11, %r5, %r6
	and %r11, %r11, %r9
	xor %r5, %r5, %r11
	xor %r6, %r6, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 64(%r4)
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 72(%r4)
	rldicl %r5, %r5, 25, 0
	rldicl %r6, %r6, 25, 0
	xor %r11, %r5, %r6
	and %r11, %r11, %r9
	xor %r5, %r5, %r11
	xor %r6, %r6, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 80(%r4)
	rldicl %r11, %r6, 16, 0
	rldicl %r12, %r6, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 88(%r4)
	rldicl %r5, %r5, 25, 0
	rldicl %r6, %r6, 25, 0
	xor %r11, %r5, %r6
	and %r11, %r11, %r9
	xor %r5, %r5, %r11
	xor %r6, %r6, %r11
	rldicl %r11, %r5, 16, 0
	rldicl %r12, %r5, 48, 0
	xor %r11, %r11, %r12
	and %r11, %r11, %r8
	xor %r10, %r12, %r11
	std %r10, 96(%r4)
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	blr

vg_idea_invert_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r10
	li %r0, 0
	ori %r0, %r0, 65535
	lwz %r6, 96(%r3)
	bl {vg_idea_inverse}
	or %r8, %r12, %r12
	lwz %r9, 98(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r9, 100(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r6, 100(%r3)
	rldicl %r6, %r6, 48, 16
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 0(%r4)
	lwz %r12, 92(%r3)
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r12, 94(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r6, 84(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r9, 88(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 8(%r4)
	lwz %r9, 86(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r6, 90(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r12, 80(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r12, 82(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 16(%r4)
	lwz %r6, 72(%r3)
	bl {vg_idea_inverse}
	or %r8, %r12, %r12
	lwz %r9, 76(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r9, 74(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r6, 78(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 24(%r4)
	lwz %r12, 68(%r3)
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r12, 70(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r6, 60(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r9, 64(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 32(%r4)
	lwz %r9, 62(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r6, 66(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r12, 56(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r12, 58(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 40(%r4)
	lwz %r6, 48(%r3)
	bl {vg_idea_inverse}
	or %r8, %r12, %r12
	lwz %r9, 52(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r9, 50(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r6, 54(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 48(%r4)
	lwz %r12, 44(%r3)
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r12, 46(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r6, 36(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r9, 40(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 56(%r4)
	lwz %r9, 38(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r6, 42(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r12, 32(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r12, 34(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 64(%r4)
	lwz %r6, 24(%r3)
	bl {vg_idea_inverse}
	or %r8, %r12, %r12
	lwz %r9, 28(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r9, 26(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r6, 30(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 72(%r4)
	lwz %r12, 20(%r3)
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r12, 22(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r6, 12(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r9, 16(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 80(%r4)
	lwz %r9, 14(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	or %r8, %r12, %r12
	lwz %r6, 18(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r12, 8(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r12, 10(%r3)
	and %r12, %r12, %r0
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 88(%r4)
	lwz %r6, 0(%r3)
	bl {vg_idea_inverse}
	or %r8, %r12, %r12
	lwz %r9, 2(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 16, 47
	or %r8, %r8, %r12
	lwz %r9, 4(%r3)
	li %r12, 0
	subf %r12, %r9, %r12
	and %r12, %r12, %r0
	rldicr %r12, %r12, 32, 31
	or %r8, %r8, %r12
	lwz %r6, 6(%r3)
	bl {vg_idea_inverse}
	rldicr %r12, %r12, 48, 15
	or %r8, %r8, %r12
	std %r8, 96(%r4)
	mtlr %r10
	li %r0, 0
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

vg_idea_ecb:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	cmpldi %cr0, %r5, 0
	beq %cr0, 20f
	stdu %r1, -48(%r1)
	std %r30, 32(%r1)
	stdu %r1, -48(%r1)
	std %r31, 32(%r1)
	mflr %r30
	or %r31, %r5, %r5
21:
	bl {vg_idea_crypt_block}
	addi %r4, %r4, 8
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	mtlr %r30
	ld %r31, 32(%r1)
	addi %r1, %r1, 48
	ld %r30, 32(%r1)
	addi %r1, %r1, 48
20:
	li %r0, 0
	stdu %r1, -96(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	addi %r1, %r1, 96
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

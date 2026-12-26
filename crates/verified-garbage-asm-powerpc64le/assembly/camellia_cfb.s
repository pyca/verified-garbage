// The functions of `src/camellia_cfb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_cfb128_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -3408(%r1)
	addi %r8, %r1, 32
	std %r28, 3360(%r8)
	or %r28, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	mflr %r0
	std %r0, 3336(%r7)
	std %r29, 3312(%r7)
	std %r30, 3320(%r7)
	std %r31, 3328(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 3344(%r5)
	stw %r8, 3088(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3092(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3096(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3100(%r5)
	bl {vg_camellia_serial_crypt}
	lwz %r8, 0(%r31)
	lwz %r9, 3088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 3092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 3096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 3100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 3344(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 3348(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 3352(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 3356(%r5)
	stw %r8, 12(%r31)
	ld %r29, 3312(%r5)
	ld %r30, 3320(%r5)
	ld %r31, 3328(%r5)
	ld %r0, 3336(%r5)
	mtlr %r0
	ld %r28, 3360(%r5)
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
	addi %r1, %r1, 3408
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
	addi %r1, %r1, 32
	blr

vg_camellia_cfb128_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -3408(%r1)
	addi %r8, %r1, 32
	std %r28, 3360(%r8)
	or %r28, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	rldicl %r8, %r6, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 20f
	mflr %r0
	std %r0, 3336(%r7)
	std %r29, 3312(%r7)
	std %r30, 3320(%r7)
	std %r31, 3328(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	or %r31, %r6, %r6
	or %r6, %r5, %r5
	li %r5, 0
	bl {vg_camellia_modes_prepare}
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
23:
	lwz %r8, 3344(%r5)
	stw %r8, 3088(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3092(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3096(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3100(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3104(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3108(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3112(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3116(%r5)
	lwz %r8, 16(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 20(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 24(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 28(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3120(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3124(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3128(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3132(%r5)
	lwz %r8, 32(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 36(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 40(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 44(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3136(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3140(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3144(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3148(%r5)
	lwz %r8, 48(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 52(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 56(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 60(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3152(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3156(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3160(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3164(%r5)
	lwz %r8, 64(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 68(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 72(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 76(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3168(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3172(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3176(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3180(%r5)
	lwz %r8, 80(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 84(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 88(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 92(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3184(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3188(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3192(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3196(%r5)
	lwz %r8, 96(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 100(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 104(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 108(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 3344(%r5)
	stw %r8, 3200(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3204(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3208(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3212(%r5)
	lwz %r8, 112(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 116(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 120(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 124(%r31)
	stw %r8, 3356(%r5)
	or %r10, %r3, %r3
	or %r6, %r5, %r5
	or %r3, %r28, %r28
	or %r4, %r5, %r5
	li %r5, 414
	bl {vg_camellia_crypt_prepared}
	or %r5, %r6, %r6
	or %r3, %r10, %r10
	lwz %r8, 0(%r31)
	lwz %r9, 3088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 3092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 3096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 3100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 16(%r31)
	lwz %r9, 3104(%r5)
	xor %r8, %r8, %r9
	stw %r8, 16(%r31)
	lwz %r8, 20(%r31)
	lwz %r9, 3108(%r5)
	xor %r8, %r8, %r9
	stw %r8, 20(%r31)
	lwz %r8, 24(%r31)
	lwz %r9, 3112(%r5)
	xor %r8, %r8, %r9
	stw %r8, 24(%r31)
	lwz %r8, 28(%r31)
	lwz %r9, 3116(%r5)
	xor %r8, %r8, %r9
	stw %r8, 28(%r31)
	lwz %r8, 32(%r31)
	lwz %r9, 3120(%r5)
	xor %r8, %r8, %r9
	stw %r8, 32(%r31)
	lwz %r8, 36(%r31)
	lwz %r9, 3124(%r5)
	xor %r8, %r8, %r9
	stw %r8, 36(%r31)
	lwz %r8, 40(%r31)
	lwz %r9, 3128(%r5)
	xor %r8, %r8, %r9
	stw %r8, 40(%r31)
	lwz %r8, 44(%r31)
	lwz %r9, 3132(%r5)
	xor %r8, %r8, %r9
	stw %r8, 44(%r31)
	lwz %r8, 48(%r31)
	lwz %r9, 3136(%r5)
	xor %r8, %r8, %r9
	stw %r8, 48(%r31)
	lwz %r8, 52(%r31)
	lwz %r9, 3140(%r5)
	xor %r8, %r8, %r9
	stw %r8, 52(%r31)
	lwz %r8, 56(%r31)
	lwz %r9, 3144(%r5)
	xor %r8, %r8, %r9
	stw %r8, 56(%r31)
	lwz %r8, 60(%r31)
	lwz %r9, 3148(%r5)
	xor %r8, %r8, %r9
	stw %r8, 60(%r31)
	lwz %r8, 64(%r31)
	lwz %r9, 3152(%r5)
	xor %r8, %r8, %r9
	stw %r8, 64(%r31)
	lwz %r8, 68(%r31)
	lwz %r9, 3156(%r5)
	xor %r8, %r8, %r9
	stw %r8, 68(%r31)
	lwz %r8, 72(%r31)
	lwz %r9, 3160(%r5)
	xor %r8, %r8, %r9
	stw %r8, 72(%r31)
	lwz %r8, 76(%r31)
	lwz %r9, 3164(%r5)
	xor %r8, %r8, %r9
	stw %r8, 76(%r31)
	lwz %r8, 80(%r31)
	lwz %r9, 3168(%r5)
	xor %r8, %r8, %r9
	stw %r8, 80(%r31)
	lwz %r8, 84(%r31)
	lwz %r9, 3172(%r5)
	xor %r8, %r8, %r9
	stw %r8, 84(%r31)
	lwz %r8, 88(%r31)
	lwz %r9, 3176(%r5)
	xor %r8, %r8, %r9
	stw %r8, 88(%r31)
	lwz %r8, 92(%r31)
	lwz %r9, 3180(%r5)
	xor %r8, %r8, %r9
	stw %r8, 92(%r31)
	lwz %r8, 96(%r31)
	lwz %r9, 3184(%r5)
	xor %r8, %r8, %r9
	stw %r8, 96(%r31)
	lwz %r8, 100(%r31)
	lwz %r9, 3188(%r5)
	xor %r8, %r8, %r9
	stw %r8, 100(%r31)
	lwz %r8, 104(%r31)
	lwz %r9, 3192(%r5)
	xor %r8, %r8, %r9
	stw %r8, 104(%r31)
	lwz %r8, 108(%r31)
	lwz %r9, 3196(%r5)
	xor %r8, %r8, %r9
	stw %r8, 108(%r31)
	lwz %r8, 112(%r31)
	lwz %r9, 3200(%r5)
	xor %r8, %r8, %r9
	stw %r8, 112(%r31)
	lwz %r8, 116(%r31)
	lwz %r9, 3204(%r5)
	xor %r8, %r8, %r9
	stw %r8, 116(%r31)
	lwz %r8, 120(%r31)
	lwz %r9, 3208(%r5)
	xor %r8, %r8, %r9
	stw %r8, 120(%r31)
	lwz %r8, 124(%r31)
	lwz %r9, 3212(%r5)
	xor %r8, %r8, %r9
	stw %r8, 124(%r31)
	addi %r31, %r31, 128
	addi %r30, %r30, -8
	rldicl %r8, %r30, 61, 3
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
22:
	cmpldi %cr0, %r30, 0
	beq %cr0, 24f
25:
	lwz %r8, 3344(%r5)
	stw %r8, 3088(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3092(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3096(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3100(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	or %r10, %r3, %r3
	or %r6, %r5, %r5
	or %r3, %r28, %r28
	or %r4, %r5, %r5
	li %r5, 414
	bl {vg_camellia_crypt_prepared}
	or %r5, %r6, %r6
	or %r3, %r10, %r10
	lwz %r8, 0(%r31)
	lwz %r9, 3088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 3092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 3096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 3100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 25b
24:
	or %r31, %r29, %r29
	lwz %r8, 3344(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 3348(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 3352(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 3356(%r5)
	stw %r8, 12(%r31)
	ld %r29, 3312(%r5)
	ld %r30, 3320(%r5)
	ld %r31, 3328(%r5)
	ld %r0, 3336(%r5)
	mtlr %r0
	b 21f
20:
	mflr %r0
	std %r0, 3336(%r7)
	std %r29, 3312(%r7)
	std %r30, 3320(%r7)
	std %r31, 3328(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 26f
27:
	lwz %r8, 3344(%r5)
	stw %r8, 3088(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3092(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3096(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3100(%r5)
	bl {vg_camellia_serial_crypt}
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 3088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 3092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 3096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 3100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 27b
26:
	or %r31, %r29, %r29
	lwz %r8, 3344(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 3348(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 3352(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 3356(%r5)
	stw %r8, 12(%r31)
	ld %r29, 3312(%r5)
	ld %r30, 3320(%r5)
	ld %r31, 3328(%r5)
	ld %r0, 3336(%r5)
	mtlr %r0
21:
	ld %r28, 3360(%r5)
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
	addi %r1, %r1, 3408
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
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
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
	addi %r1, %r1, 32
	blr

vg_camellia_cfb128_encrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -3408(%r1)
	addi %r8, %r1, 32
	std %r28, 3360(%r8)
	or %r28, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	mflr %r0
	std %r0, 3336(%r7)
	std %r29, 3312(%r7)
	std %r30, 3320(%r7)
	std %r31, 3328(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 3344(%r5)
	stw %r8, 3088(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3092(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3096(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3100(%r5)
	bl {vg_camellia_serial_crypt}
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	lwz %r9, 3088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 3092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 3096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 3100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	addi %r31, %r31, 16
	addi %r30, %r30, -16
	b 23f
22:
	lwz %r8, 3088(%r5)
	stw %r8, 3344(%r5)
	lwz %r8, 3092(%r5)
	stw %r8, 3348(%r5)
	lwz %r8, 3096(%r5)
	stw %r8, 3352(%r5)
	lwz %r8, 3100(%r5)
	stw %r8, 3356(%r5)
	addi %r8, %r5, 3088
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
	lwz %r8, 3344(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 3348(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 3352(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 3356(%r5)
	stw %r8, 12(%r31)
	ld %r29, 3312(%r5)
	ld %r30, 3320(%r5)
	ld %r31, 3328(%r5)
	ld %r0, 3336(%r5)
	mtlr %r0
	ld %r28, 3360(%r5)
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
	addi %r1, %r1, 3408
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
	addi %r1, %r1, 32
	blr

vg_camellia_cfb128_decrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -3408(%r1)
	addi %r8, %r1, 32
	std %r28, 3360(%r8)
	or %r28, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r6, %r6
	or %r6, %r7, %r7
	or %r7, %r8, %r8
	mflr %r0
	std %r0, 3336(%r7)
	std %r29, 3312(%r7)
	std %r30, 3320(%r7)
	std %r31, 3328(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 3344(%r5)
	stw %r8, 3088(%r5)
	lwz %r8, 3348(%r5)
	stw %r8, 3092(%r5)
	lwz %r8, 3352(%r5)
	stw %r8, 3096(%r5)
	lwz %r8, 3356(%r5)
	stw %r8, 3100(%r5)
	bl {vg_camellia_serial_crypt}
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	stw %r8, 3344(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 3348(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 3352(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 3356(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 3088(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 3092(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 3096(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 3100(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -16
	b 23f
22:
	lwz %r8, 3088(%r5)
	stw %r8, 3344(%r5)
	lwz %r8, 3092(%r5)
	stw %r8, 3348(%r5)
	lwz %r8, 3096(%r5)
	stw %r8, 3352(%r5)
	lwz %r8, 3100(%r5)
	stw %r8, 3356(%r5)
	addi %r8, %r5, 3088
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
	lwz %r8, 3344(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 3348(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 3352(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 3356(%r5)
	stw %r8, 12(%r31)
	ld %r29, 3312(%r5)
	ld %r30, 3320(%r5)
	ld %r31, 3328(%r5)
	ld %r0, 3336(%r5)
	mtlr %r0
	ld %r28, 3360(%r5)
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
	addi %r1, %r1, 3408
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
	addi %r1, %r1, 32
	blr

// The functions of `src/sm4.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -432(%r1)
	addi %r5, %r1, 32
	mflr %r0
	std %r0, 384(%r5)
	bl {vg_sm4_expand_key_core}
	ld %r0, 384(%r5)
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
	std %r0, 288(%r12)
	std %r0, 296(%r12)
	std %r0, 304(%r12)
	std %r0, 312(%r12)
	std %r0, 320(%r12)
	std %r0, 328(%r12)
	std %r0, 336(%r12)
	std %r0, 344(%r12)
	std %r0, 352(%r12)
	std %r0, 360(%r12)
	std %r0, 368(%r12)
	std %r0, 376(%r12)
	std %r0, 384(%r12)
	std %r0, 392(%r12)
	addi %r1, %r1, 432
	li %r0, 0
	li %r4, 0
	li %r5, 0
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
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	addi %r1, %r1, 32
	blr

vg_sm4_ecb_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -448(%r1)
	addi %r6, %r1, 32
	mflr %r0
	std %r0, 400(%r6)
	std %r30, 384(%r6)
	std %r31, 392(%r6)
	or %r7, %r6, %r6
	or %r31, %r4, %r4
	or %r30, %r5, %r5
	li %r4, 0
	or %r5, %r7, %r7
	li %r6, 48
	bl {vg_sm4_prepare_keys}
	or %r5, %r30, %r30
	or %r8, %r7, %r7
	cmpldi %cr0, %r5, 0
	beq %cr0, 20f
21:
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 22f
	or %r12, %r5, %r5
	b 23f
22:
	li %r12, 16
23:
	or %r6, %r31, %r31
	addi %r10, %r8, 0
	or %r3, %r12, %r12
24:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 24b
	or %r3, %r7, %r7
	li %r4, 48
	bl {vg_sm4_crypt_prepared}
	or %r8, %r7, %r7
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 25f
	or %r12, %r5, %r5
	b 26f
25:
	li %r12, 16
26:
	addi %r6, %r8, 0
	or %r10, %r31, %r31
	or %r3, %r12, %r12
27:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 27b
	subf %r5, %r12, %r5
	addi %r31, %r31, 256
	cmpldi %cr0, %r5, 0
	bne %cr0, 21b
20:
	ld %r30, 384(%r7)
	ld %r0, 400(%r7)
	mtlr %r0
	ld %r31, 392(%r7)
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
	std %r0, 288(%r12)
	std %r0, 296(%r12)
	std %r0, 304(%r12)
	std %r0, 312(%r12)
	std %r0, 320(%r12)
	std %r0, 328(%r12)
	std %r0, 336(%r12)
	std %r0, 344(%r12)
	std %r0, 352(%r12)
	std %r0, 360(%r12)
	std %r0, 368(%r12)
	std %r0, 376(%r12)
	std %r0, 384(%r12)
	std %r0, 392(%r12)
	std %r0, 400(%r12)
	std %r0, 408(%r12)
	addi %r1, %r1, 448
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
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	addi %r1, %r1, 32
	blr

vg_sm4_ecb_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -448(%r1)
	addi %r6, %r1, 32
	mflr %r0
	std %r0, 400(%r6)
	std %r30, 384(%r6)
	std %r31, 392(%r6)
	or %r7, %r6, %r6
	or %r31, %r4, %r4
	or %r30, %r5, %r5
	li %r4, 1
	or %r5, %r7, %r7
	li %r6, 48
	bl {vg_sm4_prepare_keys}
	or %r5, %r30, %r30
	or %r8, %r7, %r7
	cmpldi %cr0, %r5, 0
	beq %cr0, 20f
21:
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 22f
	or %r12, %r5, %r5
	b 23f
22:
	li %r12, 16
23:
	or %r6, %r31, %r31
	addi %r10, %r8, 0
	or %r3, %r12, %r12
24:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 24b
	or %r3, %r7, %r7
	li %r4, 48
	bl {vg_sm4_crypt_prepared}
	or %r8, %r7, %r7
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 25f
	or %r12, %r5, %r5
	b 26f
25:
	li %r12, 16
26:
	addi %r6, %r8, 0
	or %r10, %r31, %r31
	or %r3, %r12, %r12
27:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 27b
	subf %r5, %r12, %r5
	addi %r31, %r31, 256
	cmpldi %cr0, %r5, 0
	bne %cr0, 21b
20:
	ld %r30, 384(%r7)
	ld %r0, 400(%r7)
	mtlr %r0
	ld %r31, 392(%r7)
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
	std %r0, 288(%r12)
	std %r0, 296(%r12)
	std %r0, 304(%r12)
	std %r0, 312(%r12)
	std %r0, 320(%r12)
	std %r0, 328(%r12)
	std %r0, 336(%r12)
	std %r0, 344(%r12)
	std %r0, 352(%r12)
	std %r0, 360(%r12)
	std %r0, 368(%r12)
	std %r0, 376(%r12)
	std %r0, 384(%r12)
	std %r0, 392(%r12)
	std %r0, 400(%r12)
	std %r0, 408(%r12)
	addi %r1, %r1, 448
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
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	addi %r1, %r1, 32
	blr

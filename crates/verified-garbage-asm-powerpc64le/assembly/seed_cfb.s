// The functions of `src/seed_cfb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_cfb128_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -352(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 296(%r7)
	std %r29, 272(%r7)
	std %r30, 280(%r7)
	std %r31, 288(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 304(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 308(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 312(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 316(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 304(%r5)
	stw %r8, 256(%r5)
	lwz %r8, 308(%r5)
	stw %r8, 260(%r5)
	lwz %r8, 312(%r5)
	stw %r8, 264(%r5)
	lwz %r8, 316(%r5)
	stw %r8, 268(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	lwz %r8, 0(%r31)
	lwz %r9, 256(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 260(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 264(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 268(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 304(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 308(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 312(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 316(%r5)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
20:
	or %r31, %r29, %r29
	lwz %r8, 304(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 308(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 312(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 316(%r5)
	stw %r8, 12(%r31)
	ld %r29, 272(%r5)
	ld %r30, 280(%r5)
	ld %r31, 288(%r5)
	ld %r0, 296(%r5)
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
	addi %r1, %r1, 352
	li %r0, 0
	li %r3, 0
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
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	addi %r1, %r1, 32
	blr

vg_seed_cfb128_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -592(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 536(%r7)
	std %r29, 512(%r7)
	std %r30, 520(%r7)
	std %r31, 528(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 556(%r5)
	or %r31, %r6, %r6
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 20f
21:
	lwz %r8, 544(%r5)
	stw %r8, 256(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 260(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 264(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 268(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 272(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 276(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 280(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 284(%r5)
	lwz %r8, 16(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 20(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 24(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 28(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 288(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 292(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 296(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 300(%r5)
	lwz %r8, 32(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 36(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 40(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 44(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 304(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 308(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 312(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 316(%r5)
	lwz %r8, 48(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 52(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 56(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 60(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 320(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 324(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 328(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 332(%r5)
	lwz %r8, 64(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 68(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 72(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 76(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 336(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 340(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 344(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 348(%r5)
	lwz %r8, 80(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 84(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 88(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 92(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 352(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 356(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 360(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 364(%r5)
	lwz %r8, 96(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 100(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 104(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 108(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 368(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 372(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 376(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 380(%r5)
	lwz %r8, 112(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 116(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 120(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 124(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 384(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 388(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 392(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 396(%r5)
	lwz %r8, 128(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 132(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 136(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 140(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 400(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 404(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 408(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 412(%r5)
	lwz %r8, 144(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 148(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 152(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 156(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 416(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 420(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 424(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 428(%r5)
	lwz %r8, 160(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 164(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 168(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 172(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 432(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 436(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 440(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 444(%r5)
	lwz %r8, 176(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 180(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 184(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 188(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 448(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 452(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 456(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 460(%r5)
	lwz %r8, 192(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 196(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 200(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 204(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 464(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 468(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 472(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 476(%r5)
	lwz %r8, 208(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 212(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 216(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 220(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 480(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 484(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 488(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 492(%r5)
	lwz %r8, 224(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 228(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 232(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 236(%r31)
	stw %r8, 556(%r5)
	lwz %r8, 544(%r5)
	stw %r8, 496(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 500(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 504(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 508(%r5)
	lwz %r8, 240(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 244(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 248(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 252(%r31)
	stw %r8, 556(%r5)
	addi %r4, %r5, 256
	or %r6, %r5, %r5
	li %r5, 16
	li %r7, 0
	bl {vg_seed_blocks}
	or %r5, %r8, %r8
	addi %r3, %r3, -0
	lwz %r8, 0(%r31)
	lwz %r9, 256(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 260(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 264(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 268(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 16(%r31)
	lwz %r9, 272(%r5)
	xor %r8, %r8, %r9
	stw %r8, 16(%r31)
	lwz %r8, 20(%r31)
	lwz %r9, 276(%r5)
	xor %r8, %r8, %r9
	stw %r8, 20(%r31)
	lwz %r8, 24(%r31)
	lwz %r9, 280(%r5)
	xor %r8, %r8, %r9
	stw %r8, 24(%r31)
	lwz %r8, 28(%r31)
	lwz %r9, 284(%r5)
	xor %r8, %r8, %r9
	stw %r8, 28(%r31)
	lwz %r8, 32(%r31)
	lwz %r9, 288(%r5)
	xor %r8, %r8, %r9
	stw %r8, 32(%r31)
	lwz %r8, 36(%r31)
	lwz %r9, 292(%r5)
	xor %r8, %r8, %r9
	stw %r8, 36(%r31)
	lwz %r8, 40(%r31)
	lwz %r9, 296(%r5)
	xor %r8, %r8, %r9
	stw %r8, 40(%r31)
	lwz %r8, 44(%r31)
	lwz %r9, 300(%r5)
	xor %r8, %r8, %r9
	stw %r8, 44(%r31)
	lwz %r8, 48(%r31)
	lwz %r9, 304(%r5)
	xor %r8, %r8, %r9
	stw %r8, 48(%r31)
	lwz %r8, 52(%r31)
	lwz %r9, 308(%r5)
	xor %r8, %r8, %r9
	stw %r8, 52(%r31)
	lwz %r8, 56(%r31)
	lwz %r9, 312(%r5)
	xor %r8, %r8, %r9
	stw %r8, 56(%r31)
	lwz %r8, 60(%r31)
	lwz %r9, 316(%r5)
	xor %r8, %r8, %r9
	stw %r8, 60(%r31)
	lwz %r8, 64(%r31)
	lwz %r9, 320(%r5)
	xor %r8, %r8, %r9
	stw %r8, 64(%r31)
	lwz %r8, 68(%r31)
	lwz %r9, 324(%r5)
	xor %r8, %r8, %r9
	stw %r8, 68(%r31)
	lwz %r8, 72(%r31)
	lwz %r9, 328(%r5)
	xor %r8, %r8, %r9
	stw %r8, 72(%r31)
	lwz %r8, 76(%r31)
	lwz %r9, 332(%r5)
	xor %r8, %r8, %r9
	stw %r8, 76(%r31)
	lwz %r8, 80(%r31)
	lwz %r9, 336(%r5)
	xor %r8, %r8, %r9
	stw %r8, 80(%r31)
	lwz %r8, 84(%r31)
	lwz %r9, 340(%r5)
	xor %r8, %r8, %r9
	stw %r8, 84(%r31)
	lwz %r8, 88(%r31)
	lwz %r9, 344(%r5)
	xor %r8, %r8, %r9
	stw %r8, 88(%r31)
	lwz %r8, 92(%r31)
	lwz %r9, 348(%r5)
	xor %r8, %r8, %r9
	stw %r8, 92(%r31)
	lwz %r8, 96(%r31)
	lwz %r9, 352(%r5)
	xor %r8, %r8, %r9
	stw %r8, 96(%r31)
	lwz %r8, 100(%r31)
	lwz %r9, 356(%r5)
	xor %r8, %r8, %r9
	stw %r8, 100(%r31)
	lwz %r8, 104(%r31)
	lwz %r9, 360(%r5)
	xor %r8, %r8, %r9
	stw %r8, 104(%r31)
	lwz %r8, 108(%r31)
	lwz %r9, 364(%r5)
	xor %r8, %r8, %r9
	stw %r8, 108(%r31)
	lwz %r8, 112(%r31)
	lwz %r9, 368(%r5)
	xor %r8, %r8, %r9
	stw %r8, 112(%r31)
	lwz %r8, 116(%r31)
	lwz %r9, 372(%r5)
	xor %r8, %r8, %r9
	stw %r8, 116(%r31)
	lwz %r8, 120(%r31)
	lwz %r9, 376(%r5)
	xor %r8, %r8, %r9
	stw %r8, 120(%r31)
	lwz %r8, 124(%r31)
	lwz %r9, 380(%r5)
	xor %r8, %r8, %r9
	stw %r8, 124(%r31)
	lwz %r8, 128(%r31)
	lwz %r9, 384(%r5)
	xor %r8, %r8, %r9
	stw %r8, 128(%r31)
	lwz %r8, 132(%r31)
	lwz %r9, 388(%r5)
	xor %r8, %r8, %r9
	stw %r8, 132(%r31)
	lwz %r8, 136(%r31)
	lwz %r9, 392(%r5)
	xor %r8, %r8, %r9
	stw %r8, 136(%r31)
	lwz %r8, 140(%r31)
	lwz %r9, 396(%r5)
	xor %r8, %r8, %r9
	stw %r8, 140(%r31)
	lwz %r8, 144(%r31)
	lwz %r9, 400(%r5)
	xor %r8, %r8, %r9
	stw %r8, 144(%r31)
	lwz %r8, 148(%r31)
	lwz %r9, 404(%r5)
	xor %r8, %r8, %r9
	stw %r8, 148(%r31)
	lwz %r8, 152(%r31)
	lwz %r9, 408(%r5)
	xor %r8, %r8, %r9
	stw %r8, 152(%r31)
	lwz %r8, 156(%r31)
	lwz %r9, 412(%r5)
	xor %r8, %r8, %r9
	stw %r8, 156(%r31)
	lwz %r8, 160(%r31)
	lwz %r9, 416(%r5)
	xor %r8, %r8, %r9
	stw %r8, 160(%r31)
	lwz %r8, 164(%r31)
	lwz %r9, 420(%r5)
	xor %r8, %r8, %r9
	stw %r8, 164(%r31)
	lwz %r8, 168(%r31)
	lwz %r9, 424(%r5)
	xor %r8, %r8, %r9
	stw %r8, 168(%r31)
	lwz %r8, 172(%r31)
	lwz %r9, 428(%r5)
	xor %r8, %r8, %r9
	stw %r8, 172(%r31)
	lwz %r8, 176(%r31)
	lwz %r9, 432(%r5)
	xor %r8, %r8, %r9
	stw %r8, 176(%r31)
	lwz %r8, 180(%r31)
	lwz %r9, 436(%r5)
	xor %r8, %r8, %r9
	stw %r8, 180(%r31)
	lwz %r8, 184(%r31)
	lwz %r9, 440(%r5)
	xor %r8, %r8, %r9
	stw %r8, 184(%r31)
	lwz %r8, 188(%r31)
	lwz %r9, 444(%r5)
	xor %r8, %r8, %r9
	stw %r8, 188(%r31)
	lwz %r8, 192(%r31)
	lwz %r9, 448(%r5)
	xor %r8, %r8, %r9
	stw %r8, 192(%r31)
	lwz %r8, 196(%r31)
	lwz %r9, 452(%r5)
	xor %r8, %r8, %r9
	stw %r8, 196(%r31)
	lwz %r8, 200(%r31)
	lwz %r9, 456(%r5)
	xor %r8, %r8, %r9
	stw %r8, 200(%r31)
	lwz %r8, 204(%r31)
	lwz %r9, 460(%r5)
	xor %r8, %r8, %r9
	stw %r8, 204(%r31)
	lwz %r8, 208(%r31)
	lwz %r9, 464(%r5)
	xor %r8, %r8, %r9
	stw %r8, 208(%r31)
	lwz %r8, 212(%r31)
	lwz %r9, 468(%r5)
	xor %r8, %r8, %r9
	stw %r8, 212(%r31)
	lwz %r8, 216(%r31)
	lwz %r9, 472(%r5)
	xor %r8, %r8, %r9
	stw %r8, 216(%r31)
	lwz %r8, 220(%r31)
	lwz %r9, 476(%r5)
	xor %r8, %r8, %r9
	stw %r8, 220(%r31)
	lwz %r8, 224(%r31)
	lwz %r9, 480(%r5)
	xor %r8, %r8, %r9
	stw %r8, 224(%r31)
	lwz %r8, 228(%r31)
	lwz %r9, 484(%r5)
	xor %r8, %r8, %r9
	stw %r8, 228(%r31)
	lwz %r8, 232(%r31)
	lwz %r9, 488(%r5)
	xor %r8, %r8, %r9
	stw %r8, 232(%r31)
	lwz %r8, 236(%r31)
	lwz %r9, 492(%r5)
	xor %r8, %r8, %r9
	stw %r8, 236(%r31)
	lwz %r8, 240(%r31)
	lwz %r9, 496(%r5)
	xor %r8, %r8, %r9
	stw %r8, 240(%r31)
	lwz %r8, 244(%r31)
	lwz %r9, 500(%r5)
	xor %r8, %r8, %r9
	stw %r8, 244(%r31)
	lwz %r8, 248(%r31)
	lwz %r9, 504(%r5)
	xor %r8, %r8, %r9
	stw %r8, 248(%r31)
	lwz %r8, 252(%r31)
	lwz %r9, 508(%r5)
	xor %r8, %r8, %r9
	stw %r8, 252(%r31)
	addi %r31, %r31, 256
	addi %r30, %r30, -16
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	bne %cr0, 21b
20:
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	lwz %r8, 544(%r5)
	stw %r8, 256(%r5)
	lwz %r8, 548(%r5)
	stw %r8, 260(%r5)
	lwz %r8, 552(%r5)
	stw %r8, 264(%r5)
	lwz %r8, 556(%r5)
	stw %r8, 268(%r5)
	lwz %r8, 0(%r31)
	stw %r8, 544(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 548(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 552(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 556(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	lwz %r8, 0(%r31)
	lwz %r9, 256(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 260(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 264(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 268(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	or %r31, %r29, %r29
	lwz %r8, 544(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 548(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 552(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 556(%r5)
	stw %r8, 12(%r31)
	ld %r29, 512(%r5)
	ld %r30, 520(%r5)
	ld %r31, 528(%r5)
	ld %r0, 536(%r5)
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
	addi %r1, %r1, 592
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

vg_seed_cfb128_encrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -352(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 296(%r7)
	std %r29, 272(%r7)
	std %r30, 280(%r7)
	std %r31, 288(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 304(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 308(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 312(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 316(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 304(%r5)
	stw %r8, 256(%r5)
	lwz %r8, 308(%r5)
	stw %r8, 260(%r5)
	lwz %r8, 312(%r5)
	stw %r8, 264(%r5)
	lwz %r8, 316(%r5)
	stw %r8, 268(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	lwz %r9, 256(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 260(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 264(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 268(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	lwz %r8, 0(%r31)
	stw %r8, 304(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 308(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 312(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 316(%r5)
	addi %r31, %r31, 16
	addi %r30, %r30, -16
	b 23f
22:
	lwz %r8, 256(%r5)
	stw %r8, 304(%r5)
	lwz %r8, 260(%r5)
	stw %r8, 308(%r5)
	lwz %r8, 264(%r5)
	stw %r8, 312(%r5)
	lwz %r8, 268(%r5)
	stw %r8, 316(%r5)
	addi %r8, %r5, 256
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
	lwz %r8, 304(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 308(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 312(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 316(%r5)
	stw %r8, 12(%r31)
	ld %r29, 272(%r5)
	ld %r30, 280(%r5)
	ld %r31, 288(%r5)
	ld %r0, 296(%r5)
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
	addi %r1, %r1, 352
	li %r0, 0
	li %r3, 0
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
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	addi %r1, %r1, 32
	blr

vg_seed_cfb128_decrypt_final:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -352(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 296(%r7)
	std %r29, 272(%r7)
	std %r30, 280(%r7)
	std %r31, 288(%r7)
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r4, %r4
	or %r6, %r5, %r5
	or %r5, %r7, %r7
	lwz %r8, 0(%r31)
	stw %r8, 304(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 308(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 312(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 316(%r5)
	or %r31, %r6, %r6
	cmpldi %cr0, %r30, 0
	beq %cr0, 20f
21:
	lwz %r8, 304(%r5)
	stw %r8, 256(%r5)
	lwz %r8, 308(%r5)
	stw %r8, 260(%r5)
	lwz %r8, 312(%r5)
	stw %r8, 264(%r5)
	lwz %r8, 316(%r5)
	stw %r8, 268(%r5)
	li %r9, 8
	bl {vg_seed_serial}
	rldicl %r8, %r30, 60, 4
	cmpldi %cr0, %r8, 0
	beq %cr0, 22f
	lwz %r8, 0(%r31)
	stw %r8, 304(%r5)
	lwz %r8, 4(%r31)
	stw %r8, 308(%r5)
	lwz %r8, 8(%r31)
	stw %r8, 312(%r5)
	lwz %r8, 12(%r31)
	stw %r8, 316(%r5)
	lwz %r8, 0(%r31)
	lwz %r9, 256(%r5)
	xor %r8, %r8, %r9
	stw %r8, 0(%r31)
	lwz %r8, 4(%r31)
	lwz %r9, 260(%r5)
	xor %r8, %r8, %r9
	stw %r8, 4(%r31)
	lwz %r8, 8(%r31)
	lwz %r9, 264(%r5)
	xor %r8, %r8, %r9
	stw %r8, 8(%r31)
	lwz %r8, 12(%r31)
	lwz %r9, 268(%r5)
	xor %r8, %r8, %r9
	stw %r8, 12(%r31)
	addi %r31, %r31, 16
	addi %r30, %r30, -16
	b 23f
22:
	lwz %r8, 256(%r5)
	stw %r8, 304(%r5)
	lwz %r8, 260(%r5)
	stw %r8, 308(%r5)
	lwz %r8, 264(%r5)
	stw %r8, 312(%r5)
	lwz %r8, 268(%r5)
	stw %r8, 316(%r5)
	addi %r8, %r5, 256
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
	lwz %r8, 304(%r5)
	stw %r8, 0(%r31)
	lwz %r8, 308(%r5)
	stw %r8, 4(%r31)
	lwz %r8, 312(%r5)
	stw %r8, 8(%r31)
	lwz %r8, 316(%r5)
	stw %r8, 12(%r31)
	ld %r29, 272(%r5)
	ld %r30, 280(%r5)
	ld %r31, 288(%r5)
	ld %r0, 296(%r5)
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
	addi %r1, %r1, 352
	li %r0, 0
	li %r3, 0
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
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	addi %r1, %r1, 32
	blr

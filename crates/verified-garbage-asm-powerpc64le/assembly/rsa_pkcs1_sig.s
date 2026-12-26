// The functions of `src/rsa_pkcs1_sig.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_verify_precomputed:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -144(%r1)
	addi %r12, %r1, 0
	ld %r11, 272(%r12)
	std %r11, 96(%r12)
	ld %r11, 280(%r12)
	std %r11, 104(%r12)
	ld %r11, 288(%r12)
	std %r11, 112(%r12)
	ld %r11, 296(%r12)
	std %r11, 120(%r12)
	ld %r11, 304(%r12)
	std %r11, 128(%r12)
	addi %r12, %r1, 0
	ld %r11, 96(%r12)
	subf %r11, %r4, %r11
	cmpldi %cr0, %r11, 0
	bne %cr0, 20f
	stdu %r1, -2224(%r1)
	addi %r12, %r1, 0
	std %r28, 112(%r12)
	std %r29, 120(%r12)
	std %r30, 128(%r12)
	std %r31, 136(%r12)
	mflr %r0
	std %r0, 144(%r12)
	or %r28, %r4, %r4
	rlwinm %r29, %r7, 0, 0, 31
	or %r30, %r8, %r8
	or %r31, %r9, %r9
	or %r9, %r10, %r10
	or %r10, %r4, %r4
	or %r7, %r5, %r5
	or %r8, %r6, %r6
	ld %r0, 2328(%r12)
	std %r0, 96(%r12)
	ld %r0, 2336(%r12)
	std %r0, 104(%r12)
	ld %r5, 2344(%r12)
	ld %r6, 2352(%r12)
	addi %r3, %r12, 168
	bl {vg_rsa_public_precomputed_checked}
	addi %r12, %r1, 0
	std %r3, 152(%r12)
	addi %r4, %r12, 1192
	or %r5, %r28, %r28
	or %r6, %r29, %r29
	or %r7, %r30, %r30
	or %r8, %r31, %r31
	bl {vg_rsa_pkcs1_encode}
	cmpldi %cr0, %r3, 0
	beq %cr0, 22f
	addi %r12, %r1, 0
	addi %r4, %r12, 168
	addi %r5, %r12, 1192
	or %r6, %r28, %r28
	li %r7, 0
24:
	lbz %r8, 0(%r4)
	lbz %r9, 0(%r5)
	xor %r8, %r8, %r9
	or %r7, %r7, %r8
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 24b
	addi %r3, %r7, -1
	rldicl %r3, %r3, 1, 63
	b 23f
22:
	li %r3, 0
23:
	addi %r12, %r1, 0
	ld %r4, 152(%r12)
	and %r3, %r3, %r4
	addi %r12, %r1, 0
	ld %r0, 144(%r12)
	mtlr %r0
	ld %r28, 112(%r12)
	ld %r29, 120(%r12)
	ld %r30, 128(%r12)
	ld %r31, 136(%r12)
	addi %r1, %r1, 2224
	b 21f
20:
	li %r3, 0
21:
	li %r0, 0
	stdu %r1, -2224(%r1)
	addi %r12, %r1, 32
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
	addi %r1, %r1, 2224
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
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
	addi %r1, %r1, 144
	addi %r1, %r1, 32
	blr

vg_rsa_pkcs1_recover_precomputed:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -144(%r1)
	addi %r12, %r1, 0
	ld %r11, 272(%r12)
	std %r11, 96(%r12)
	ld %r11, 280(%r12)
	std %r11, 104(%r12)
	ld %r11, 288(%r12)
	std %r11, 112(%r12)
	ld %r11, 296(%r12)
	std %r11, 120(%r12)
	ld %r11, 304(%r12)
	std %r11, 128(%r12)
	addi %r12, %r1, 0
	ld %r11, 96(%r12)
	subf %r11, %r6, %r11
	cmpldi %cr0, %r11, 0
	bne %cr0, 20f
	stdu %r1, -2224(%r1)
	addi %r12, %r1, 0
	std %r28, 112(%r12)
	std %r29, 120(%r12)
	std %r30, 128(%r12)
	std %r31, 136(%r12)
	mflr %r0
	std %r0, 144(%r12)
	or %r28, %r3, %r3
	or %r29, %r4, %r4
	or %r30, %r6, %r6
	rlwinm %r31, %r9, 0, 0, 31
	or %r9, %r10, %r10
	or %r10, %r6, %r6
	or %r4, %r6, %r6
	ld %r0, 2328(%r12)
	std %r0, 96(%r12)
	ld %r0, 2336(%r12)
	std %r0, 104(%r12)
	ld %r5, 2344(%r12)
	ld %r6, 2352(%r12)
	addi %r3, %r12, 168
	bl {vg_rsa_public_precomputed_checked}
	addi %r12, %r1, 0
	std %r3, 152(%r12)
	addi %r4, %r12, 1192
	or %r5, %r30, %r30
	or %r6, %r31, %r31
	or %r8, %r29, %r29
	addi %r7, %r12, 168
	add %r7, %r7, %r30
	subf %r7, %r29, %r7
	bl {vg_rsa_pkcs1_encode}
	cmpldi %cr0, %r3, 0
	beq %cr0, 22f
	addi %r12, %r1, 0
	addi %r4, %r12, 168
	addi %r5, %r12, 1192
	or %r6, %r30, %r30
	li %r7, 0
24:
	lbz %r8, 0(%r4)
	lbz %r9, 0(%r5)
	xor %r8, %r8, %r9
	or %r7, %r7, %r8
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 24b
	addi %r8, %r7, -1
	rldicl %r8, %r8, 1, 63
	addi %r12, %r1, 0
	ld %r9, 152(%r12)
	rldicr %r9, %r9, 32, 31
	rldicl %r9, %r9, 32, 32
	li %r10, 0
	subf %r9, %r9, %r10
	rldicl %r9, %r9, 1, 63
	and %r8, %r8, %r9
	subf %r8, %r8, %r10
	std %r8, 160(%r12)
	or %r4, %r28, %r28
	or %r8, %r29, %r29
	addi %r7, %r12, 168
	add %r7, %r7, %r30
	subf %r7, %r29, %r7
25:
	lbz %r0, 0(%r7)
	stb %r0, 0(%r4)
	addi %r7, %r7, 1
	addi %r4, %r4, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 25b
	addi %r12, %r1, 0
	ld %r9, 160(%r12)
	or %r11, %r28, %r28
	or %r8, %r29, %r29
26:
	lbz %r10, 0(%r11)
	and %r10, %r10, %r9
	stb %r10, 0(%r11)
	addi %r11, %r11, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 26b
	li %r3, 1
	and %r3, %r3, %r9
	b 23f
22:
	or %r4, %r28, %r28
	or %r11, %r29, %r29
	li %r0, 0
27:
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 27b
	li %r3, 0
23:
	addi %r12, %r1, 0
	ld %r0, 144(%r12)
	mtlr %r0
	ld %r28, 112(%r12)
	ld %r29, 120(%r12)
	ld %r30, 128(%r12)
	ld %r31, 136(%r12)
	addi %r1, %r1, 2224
	b 21f
20:
	or %r11, %r4, %r4
	or %r4, %r3, %r3
	li %r0, 0
28:
	stb %r0, 0(%r4)
	addi %r4, %r4, 1
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 28b
	li %r3, 0
21:
	li %r0, 0
	stdu %r1, -2224(%r1)
	addi %r12, %r1, 32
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
	addi %r1, %r1, 2224
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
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
	addi %r1, %r1, 144
	addi %r1, %r1, 32
	blr

vg_rsa_pkcs1_sign_precomputed:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -224(%r1)
	addi %r12, %r1, 0
	ld %r11, 352(%r12)
	std %r11, 96(%r12)
	ld %r11, 360(%r12)
	std %r11, 104(%r12)
	ld %r11, 368(%r12)
	std %r11, 112(%r12)
	ld %r11, 376(%r12)
	std %r11, 120(%r12)
	ld %r11, 384(%r12)
	std %r11, 128(%r12)
	ld %r11, 392(%r12)
	std %r11, 136(%r12)
	ld %r11, 400(%r12)
	std %r11, 144(%r12)
	ld %r11, 408(%r12)
	std %r11, 152(%r12)
	ld %r11, 416(%r12)
	std %r11, 160(%r12)
	ld %r11, 424(%r12)
	std %r11, 168(%r12)
	ld %r11, 432(%r12)
	std %r11, 176(%r12)
	ld %r11, 440(%r12)
	std %r11, 184(%r12)
	ld %r11, 448(%r12)
	std %r11, 192(%r12)
	ld %r11, 456(%r12)
	std %r11, 200(%r12)
	ld %r11, 464(%r12)
	std %r11, 208(%r12)
	stdu %r1, -1280(%r1)
	addi %r12, %r1, 0
	std %r26, 208(%r12)
	std %r27, 216(%r12)
	std %r28, 224(%r12)
	std %r29, 232(%r12)
	std %r30, 240(%r12)
	mflr %r0
	std %r0, 248(%r12)
	or %r26, %r3, %r3
	or %r27, %r5, %r5
	or %r28, %r6, %r6
	or %r29, %r7, %r7
	or %r30, %r8, %r8
	addi %r4, %r12, 256
	or %r5, %r28, %r28
	rlwinm %r6, %r9, 0, 0, 31
	or %r7, %r10, %r10
	ld %r8, 1376(%r12)
	bl {vg_rsa_pkcs1_encode}
	cmpldi %cr0, %r3, 0
	beq %cr0, 20f
	addi %r12, %r1, 0
	ld %r0, 1384(%r12)
	std %r0, 96(%r12)
	ld %r0, 1392(%r12)
	std %r0, 104(%r12)
	ld %r0, 1400(%r12)
	std %r0, 112(%r12)
	ld %r0, 1408(%r12)
	std %r0, 120(%r12)
	ld %r0, 1416(%r12)
	std %r0, 128(%r12)
	ld %r0, 1424(%r12)
	std %r0, 136(%r12)
	ld %r0, 1432(%r12)
	std %r0, 144(%r12)
	ld %r0, 1440(%r12)
	std %r0, 152(%r12)
	ld %r0, 1448(%r12)
	std %r0, 160(%r12)
	ld %r0, 1456(%r12)
	std %r0, 168(%r12)
	ld %r0, 1464(%r12)
	std %r0, 176(%r12)
	ld %r0, 1472(%r12)
	std %r0, 184(%r12)
	ld %r0, 1480(%r12)
	std %r0, 192(%r12)
	ld %r0, 1488(%r12)
	std %r0, 200(%r12)
	or %r3, %r26, %r26
	or %r4, %r28, %r28
	or %r5, %r27, %r27
	or %r6, %r28, %r28
	or %r7, %r29, %r29
	or %r8, %r30, %r30
	addi %r9, %r12, 256
	or %r10, %r28, %r28
	bl {vg_rsa_private_checked_precomputed}
	addi %r12, %r1, 0
	addi %r7, %r12, 256
	or %r8, %r28, %r28
	li %r0, 0
22:
	stb %r0, 0(%r7)
	addi %r7, %r7, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	b 21f
20:
	or %r7, %r26, %r26
	or %r8, %r28, %r28
	li %r0, 0
23:
	stb %r0, 0(%r7)
	addi %r7, %r7, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
21:
	addi %r12, %r1, 0
	ld %r0, 248(%r12)
	mtlr %r0
	ld %r26, 208(%r12)
	ld %r27, 216(%r12)
	ld %r28, 224(%r12)
	ld %r29, 232(%r12)
	ld %r30, 240(%r12)
	addi %r1, %r1, 1280
	li %r0, 0
	stdu %r1, -4064(%r1)
	addi %r12, %r1, 32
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
	addi %r1, %r1, 4064
	stdu %r1, -4032(%r1)
	stdu %r1, -576(%r1)
	addi %r12, %r1, 32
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
	addi %r1, %r1, 576
	addi %r1, %r1, 4032
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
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
	addi %r1, %r1, 224
	addi %r1, %r1, 32
	blr

// The functions of `src/internal/vg_rsa_private_crt_precomputed.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_private_crt_precomputed:
	addi %r11, %r1, 160
	ld %r11, 0(%r11)
	std %r14, 112(%r11)
	std %r15, 120(%r11)
	std %r16, 128(%r11)
	std %r17, 136(%r11)
	std %r18, 144(%r11)
	std %r19, 152(%r11)
	std %r20, 160(%r11)
	std %r21, 168(%r11)
	std %r22, 176(%r11)
	std %r24, 184(%r11)
	std %r25, 192(%r11)
	std %r26, 200(%r11)
	std %r27, 208(%r11)
	std %r28, 216(%r11)
	std %r29, 224(%r11)
	std %r30, 232(%r11)
	std %r31, 240(%r11)
	std %r23, 248(%r11)
	addi %r23, %r11, 0
	std %r3, 0(%r23)
	std %r5, 8(%r23)
	std %r6, 16(%r23)
	std %r7, 24(%r23)
	std %r9, 32(%r23)
	std %r10, 40(%r23)
	addi %r11, %r1, 96
	ld %r0, 0(%r11)
	std %r0, 48(%r23)
	ld %r0, 8(%r11)
	std %r0, 56(%r23)
	ld %r0, 16(%r11)
	std %r0, 64(%r23)
	ld %r0, 32(%r11)
	std %r0, 72(%r23)
	ld %r0, 48(%r11)
	std %r0, 80(%r23)
	std %r31, 88(%r23)
	addi %r4, %r6, 7
	rldicl %r4, %r4, 61, 3
	rldicr %r4, %r4, 1, 62
	addi %r10, %r23, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	addi %r27, %r10, 0
	addi %r28, %r29, 0
	rldicr %r5, %r29, 3, 60
	add %r5, %r10, %r5
	std %r5, 96(%r23)
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	rldicr %r3, %r4, 3, 60
	addi %r3, %r3, 16
	rldicr %r3, %r3, 3, 60
	add %r0, %r3, %r3
	add %r3, %r3, %r0
	addi %r3, %r3, 256
	add %r5, %r5, %r3
	std %r5, 104(%r23)
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
	li %r3, 1
	subf %r0, %r3, %r0
20:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	ld %r12, 8(%r23)
	ld %r6, 16(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 32(%r23)
	ld %r6, 40(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 48(%r23)
	ld %r6, 56(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 24(%r23)
	ld %r6, 16(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 80(%r23)
	ld %r6, 40(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 8(%r23)
	ld %r6, 16(%r23)
	add %r15, %r12, %r6
	addi %r15, %r15, -1
	lbz %r0, 0(%r15)
	li %r18, 1
	and %r0, %r0, %r18
	xor %r0, %r0, %r18
	lbz %r15, 0(%r12)
	cmpldi %cr0, %r15, 0
	beq %cr0, 21f
	b 22f
21:
	li %r0, 1
22:
	addi %r16, %r6, -64
	cmpldi %cr0, %r16, 0
	beq %cr0, 23f
	b 24f
23:
	rldicl %r15, %r15, 57, 7
	xor %r15, %r15, %r18
	or %r0, %r0, %r15
24:
	rldicl %r3, %r0, 63, 1
	li %r4, 1
	and %r4, %r0, %r4
	or %r3, %r3, %r4
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	li %r4, 0
	subf %r26, %r3, %r4
	li %r8, 6
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
25:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	and %r26, %r26, %r20
	li %r8, 7
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
26:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 26b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	and %r26, %r26, %r20
	li %r12, 1
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 4
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	li %r8, 6
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
27:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 27b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	addi %r24, %r20, 0
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
28:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 28b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	or %r0, %r24, %r20
	li %r3, 0
	addi %r3, %r3, -1
	xor %r0, %r0, %r3
	and %r26, %r26, %r0
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
29:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 29b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	ld %r0, 0(%r14)
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 3
	and %r3, %r3, %r4
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
210:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 210b
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	ld %r0, 0(%r14)
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 3
	and %r3, %r3, %r4
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
211:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 211b
	ld %r12, 24(%r23)
	ld %r6, 16(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 96(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	ld %r25, 16(%r23)
	addi %r14, %r10, 0
	addi %r15, %r27, 0
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	ld %r30, 88(%r23)
	rldicl %r17, %r11, 63, 1
212:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 212b
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 1
	and %r3, %r3, %r4
	rldicl %r17, %r11, 63, 1
213:
	ld %r0, 0(%r30)
	and %r0, %r0, %r26
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	li %r3, 0
	addi %r14, %r14, 8
	addi %r30, %r30, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 213b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
214:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 214b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	ld %r3, 0(%r14)
	addi %r3, %r3, -1
	std %r3, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 8
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
215:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 215b
	addi %r30, %r27, 0
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	addi %r31, %r25, 7
	rldicl %r31, %r31, 61, 3
216:
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r30, 0
	rldicl %r17, %r11, 63, 1
217:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 217b
	addi %r30, %r15, 0
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 7
	li %r6, 6
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 5
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
218:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 218b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
219:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 219b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
220:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 220b
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	addi %r3, %r31, -1
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	cmpldi %cr0, %r3, 0
	bne %cr0, 216b
	ld %r30, 64(%r23)
	ld %r31, 40(%r23)
	mflr %r25
	bl {vg_bignum_pow_win}
	mtlr %r25
	ld %r3, 56(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 104(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	ld %r25, 16(%r23)
	addi %r14, %r10, 0
	addi %r15, %r27, 0
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r30, 88(%r23)
	rldicr %r4, %r4, 3, 60
	add %r30, %r30, %r4
	rldicl %r17, %r11, 63, 1
221:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 221b
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 1
	and %r3, %r3, %r4
	rldicl %r17, %r11, 63, 1
222:
	ld %r0, 0(%r30)
	and %r0, %r0, %r26
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	li %r3, 0
	addi %r14, %r14, 8
	addi %r30, %r30, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 222b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
223:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 223b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	ld %r3, 0(%r14)
	addi %r3, %r3, -1
	std %r3, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 8
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
224:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 224b
	addi %r30, %r27, 0
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	addi %r31, %r25, 7
	rldicl %r31, %r31, 61, 3
225:
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r30, 0
	rldicl %r17, %r11, 63, 1
226:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 226b
	addi %r30, %r15, 0
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 7
	li %r6, 6
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 5
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
227:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 227b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
228:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 228b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
229:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 229b
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	addi %r3, %r31, -1
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	cmpldi %cr0, %r3, 0
	bne %cr0, 225b
	ld %r30, 72(%r23)
	ld %r31, 56(%r23)
	mflr %r25
	bl {vg_bignum_pow_win}
	mtlr %r25
	ld %r3, 56(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 104(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r22, %r11, 0
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	addi %r11, %r28, 0
	addi %r11, %r11, -16
	rldicl %r11, %r11, 62, 2
	rldicl %r17, %r11, 63, 1
	li %r0, 0
230:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 230b
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	addi %r11, %r22, 0
	rldicl %r17, %r11, 63, 1
231:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 231b
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 96(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	ld %r25, 16(%r23)
	ld %r30, 88(%r23)
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 1
	and %r3, %r3, %r4
	rldicl %r17, %r11, 63, 1
232:
	ld %r0, 0(%r30)
	and %r0, %r0, %r26
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	li %r3, 0
	addi %r14, %r14, 8
	addi %r30, %r30, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 232b
	li %r14, 9
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
233:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 233b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
234:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 234b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	ld %r3, 0(%r14)
	addi %r3, %r3, -1
	std %r3, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 8
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
235:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 235b
	addi %r30, %r27, 0
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	add %r30, %r30, %r28
	addi %r31, %r25, 7
	rldicl %r31, %r31, 61, 3
236:
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r30, 0
	rldicl %r17, %r11, 63, 1
237:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 237b
	addi %r30, %r15, 0
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 7
	li %r6, 6
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 5
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
238:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 238b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
239:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 239b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
240:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 240b
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	addi %r3, %r31, -1
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	cmpldi %cr0, %r3, 0
	bne %cr0, 236b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
241:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 241b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
242:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 242b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 9
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
243:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 243b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
244:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 244b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
245:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 245b
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r27, 0
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	rldicl %r17, %r11, 63, 1
246:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 246b
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 3
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 96(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r22, %r11, 0
	rldicr %r11, %r4, 1, 62
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	addi %r11, %r28, 0
	addi %r11, %r11, -16
	rldicl %r11, %r11, 62, 2
	rldicl %r17, %r11, 63, 1
	li %r0, 0
247:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 247b
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	addi %r11, %r22, 0
	rldicl %r17, %r11, 63, 1
248:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 248b
	ld %r3, 56(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 104(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r22, %r11, 0
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	addi %r11, %r28, 0
	addi %r11, %r11, -16
	rldicl %r11, %r11, 62, 2
	rldicl %r17, %r11, 63, 1
	li %r0, 0
249:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 249b
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	addi %r11, %r22, 0
	rldicl %r17, %r11, 63, 1
250:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 250b
	addi %r10, %r27, 0
	addi %r21, %r27, 0
	addi %r29, %r28, 0
	addi %r11, %r28, 0
	addi %r11, %r11, -16
	rldicl %r11, %r11, 62, 2
	li %r12, 1
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r15, %r27, 0
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	addi %r16, %r27, 0
	add %r16, %r16, %r28
	add %r16, %r16, %r28
	add %r16, %r16, %r28
	add %r16, %r16, %r28
	add %r16, %r16, %r28
	add %r16, %r16, %r28
	li %r20, 0
	addi %r20, %r20, -1
	addi %r17, %r11, 0
	li %r24, 0
251:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 251b
	addi %r10, %r27, 0
	addi %r29, %r28, 0
	ld %r27, 0(%r23)
	ld %r28, 16(%r23)
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r28
	addi %r15, %r15, -1
	addi %r16, %r27, 0
	addi %r17, %r28, 0
252:
	lbz %r0, 0(%r15)
	and %r0, %r0, %r26
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 252b
	li %r3, 1
	and %r3, %r3, %r26
	ld %r14, 112(%r23)
	ld %r15, 120(%r23)
	ld %r16, 128(%r23)
	ld %r17, 136(%r23)
	ld %r18, 144(%r23)
	ld %r19, 152(%r23)
	ld %r20, 160(%r23)
	ld %r21, 168(%r23)
	ld %r22, 176(%r23)
	ld %r24, 184(%r23)
	ld %r25, 192(%r23)
	ld %r26, 200(%r23)
	ld %r27, 208(%r23)
	ld %r28, 216(%r23)
	ld %r29, 224(%r23)
	ld %r30, 232(%r23)
	ld %r31, 240(%r23)
	ld %r23, 248(%r23)
	blr

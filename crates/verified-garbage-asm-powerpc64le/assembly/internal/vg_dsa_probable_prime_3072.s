// The functions of `src/internal/vg_dsa_probable_prime_3072.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_3072:
	mflr %r0
	std %r0, 384(%r3)
	std %r14, 392(%r3)
	std %r15, 400(%r3)
	std %r16, 408(%r3)
	std %r17, 416(%r3)
	std %r18, 424(%r3)
	std %r19, 432(%r3)
	std %r20, 440(%r3)
	std %r21, 448(%r3)
	std %r22, 456(%r3)
	std %r23, 464(%r3)
	std %r24, 472(%r3)
	std %r25, 480(%r3)
	std %r26, 488(%r3)
	std %r27, 496(%r3)
	std %r28, 504(%r3)
	std %r29, 512(%r3)
	std %r30, 520(%r3)
	std %r31, 528(%r3)
	std %r7, 536(%r3)
	std %r2, 544(%r3)
	addi %r31, %r3, 552
	li %r14, 1432
	li %r15, 0
	li %r16, 48
	li %r29, 400
	addi %r22, %r31, 256
	addi %r23, %r31, 656
	addi %r24, %r31, 1056
	addi %r25, %r31, 1456
	addi %r26, %r31, 1856
	addi %r27, %r31, 2256
	addi %r28, %r31, 2656
	addi %r30, %r31, 3056
	li %r17, 384
	li %r18, 0
	addi %r18, %r18, -1
	rldicl %r18, %r18, 0, 0
	li %r19, 376
	li %r20, 128
	li %r21, 1024
	addi %r10, %r31, 256
	li %r11, 96
	std %r14, 0(%r31)
	std %r21, 40(%r31)
	std %r16, 48(%r31)
	std %r22, 64(%r31)
	std %r23, 72(%r31)
	std %r24, 80(%r31)
	std %r25, 88(%r31)
	std %r26, 96(%r31)
	std %r27, 104(%r31)
	std %r28, 112(%r31)
	std %r30, 120(%r31)
	std %r19, 128(%r31)
	std %r5, 136(%r31)
	std %r6, 144(%r31)
	std %r15, 152(%r31)
	std %r20, 168(%r31)
	std %r18, 192(%r31)
	std %r17, 216(%r31)
	std %r29, 224(%r31)
	addi %r12, %r3, 0
	li %r6, 384
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
20:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
21:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
	bcl 20, 31, 2f
2:
	mflr %r23
	addis %r23, %r23, ({VG_RSA_KEYGEN_TRIAL32}
	addi %r23, %r23, ({VG_RSA_KEYGEN_TRIAL32}
	ld %r24, 40(%r31)
22:
	ld %r8, 0(%r23)
	rldicl %r9, %r8, 32, 32
	rldicr %r8, %r8, 32, 31
	rldicl %r8, %r8, 32, 32
	li %r3, 0
	addi %r5, %r10, 0
	addi %r4, %r11, 0
23:
	lwz %r0, 0(%r5)
	add %r0, %r0, %r3
	mulld %r6, %r0, %r9
	rldicr %r6, %r6, 32, 31
	rldicl %r6, %r6, 32, 32
	mulld %r6, %r6, %r8
	add %r6, %r6, %r0
	rldicl %r3, %r6, 32, 32
	addi %r5, %r5, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 23b
	addi %r6, %r3, -1
	rldicl %r6, %r6, 1, 63
	xor %r7, %r3, %r8
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	or %r22, %r6, %r7
	addi %r23, %r23, 8
	addi %r24, %r24, -1
	addi %r6, %r22, -1
	and %r24, %r24, %r6
	cmpldi %cr0, %r24, 0
	bne %cr0, 22b
	cmpldi %cr0, %r22, 0
	beq %cr0, 24f
	li %r3, 2
	std %r3, 160(%r31)
	b 25f
24:
	mflr %r21
	bl {vg_miller_rabin_mont_prep}
	mtlr %r21
	li %r3, 0
	std %r3, 176(%r31)
	std %r3, 32(%r31)
	li %r3, 4
	std %r3, 160(%r31)
26:
	ld %r3, 144(%r31)
	ld %r4, 152(%r31)
	subf %r3, %r4, %r3
	ld %r4, 216(%r31)
	subf %r5, %r4, %r3
	rldicl %r5, %r5, 1, 63
	li %r0, 1
	xor %r5, %r5, %r0
	rldicl %r0, %r3, 1, 63
	or %r5, %r5, %r0
	cmpldi %cr0, %r5, 0
	beq %cr0, 27f
	ld %r12, 136(%r31)
	ld %r3, 152(%r31)
	add %r12, %r12, %r3
	ld %r6, 216(%r31)
	add %r3, %r3, %r6
	std %r3, 152(%r31)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
29:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 29b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
210:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 210b
	addi %r10, %r31, 256
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	ld %r6, 128(%r31)
	add %r5, %r5, %r6
	ld %r4, 192(%r31)
	ld %r6, 0(%r5)
	and %r6, %r6, %r4
	std %r6, 0(%r5)
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	ld %r24, 0(%r5)
	rldicl %r24, %r24, 63, 1
	addi %r5, %r5, 8
	rldicl %r6, %r11, 63, 1
	addi %r6, %r6, -1
211:
	ld %r3, 0(%r5)
	or %r24, %r24, %r3
	addi %r5, %r5, 8
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 211b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
212:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 212b
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	ld %r3, 0(%r5)
	li %r4, 1
	or %r3, %r3, %r4
	std %r3, 0(%r5)
	rldicr %r6, %r11, 2, 61
	add %r5, %r5, %r6
	li %r0, 0
	std %r0, 0(%r5)
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
213:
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
	bne %cr0, 213b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	cmpldi %cr0, %r24, 0
	beq %cr0, 214f
	cmpldi %cr0, %r20, 0
	beq %cr0, 216f
	ld %r3, 32(%r31)
	addi %r3, %r3, 1
	std %r3, 32(%r31)
	b 217f
216:
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	ld %r3, 0(%r5)
	li %r4, 2
	or %r3, %r3, %r4
	std %r3, 0(%r5)
	ld %r6, 128(%r31)
	add %r5, %r5, %r6
	ld %r4, 192(%r31)
	rldicl %r4, %r4, 63, 1
	ld %r3, 0(%r5)
	and %r3, %r3, %r4
	std %r3, 0(%r5)
217:
	b 215f
214:
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	ld %r3, 0(%r5)
	li %r4, 2
	or %r3, %r3, %r4
	std %r3, 0(%r5)
	ld %r6, 128(%r31)
	add %r5, %r5, %r6
	ld %r4, 192(%r31)
	rldicl %r4, %r4, 63, 1
	ld %r3, 0(%r5)
	and %r3, %r3, %r4
	std %r3, 0(%r5)
215:
	ld %r12, 56(%r31)
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r3, %r31, 0
	ld %r4, 0(%r31)
	bl {vg_miller_rabin_round}
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	addi %r10, %r31, 256
	ld %r11, 48(%r31)
	rldicr %r11, %r11, 1, 62
	ld %r29, 224(%r31)
	ld %r12, 56(%r31)
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	cmpldi %cr0, %r3, 0
	beq %cr0, 218f
	ld %r3, 176(%r31)
	addi %r3, %r3, 1
	std %r3, 176(%r31)
	li %r4, 16
	subf %r5, %r4, %r3
	rldicl %r5, %r5, 1, 63
	li %r0, 1
	xor %r5, %r5, %r0
	rldicl %r0, %r3, 1, 63
	or %r5, %r5, %r0
	addi %r7, %r5, 0
	ld %r3, 32(%r31)
	ld %r4, 168(%r31)
	subf %r5, %r4, %r3
	rldicl %r5, %r5, 1, 63
	li %r0, 1
	xor %r5, %r5, %r0
	rldicl %r0, %r3, 1, 63
	or %r5, %r5, %r0
	and %r5, %r5, %r7
	li %r4, 3
	mulld %r5, %r5, %r4
	li %r4, 4
	subf %r5, %r5, %r4
	std %r5, 160(%r31)
	b 219f
218:
	li %r3, 2
	std %r3, 160(%r31)
219:
	b 28f
27:
	li %r3, 0
	std %r3, 160(%r31)
28:
	ld %r3, 160(%r31)
	addi %r3, %r3, -4
	cmpldi %cr0, %r3, 0
	beq %cr0, 26b
25:
	ld %r3, 160(%r31)
	ld %r5, 152(%r31)
	addi %r9, %r31, -552
	ld %r0, 384(%r9)
	mtlr %r0
	ld %r14, 392(%r9)
	ld %r15, 400(%r9)
	ld %r16, 408(%r9)
	ld %r17, 416(%r9)
	ld %r18, 424(%r9)
	ld %r19, 432(%r9)
	ld %r20, 440(%r9)
	ld %r21, 448(%r9)
	ld %r22, 456(%r9)
	ld %r23, 464(%r9)
	ld %r24, 472(%r9)
	ld %r25, 480(%r9)
	ld %r26, 488(%r9)
	ld %r27, 496(%r9)
	ld %r28, 504(%r9)
	ld %r29, 512(%r9)
	ld %r30, 520(%r9)
	ld %r31, 528(%r9)
	ld %r7, 536(%r9)
	ld %r2, 544(%r9)
	cmpldi %cr0, %r3, 0
	beq %cr0, 220f
	std %r5, 0(%r7)
220:
	blr

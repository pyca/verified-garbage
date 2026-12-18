// The functions of `src/internal/vg_slhdsa_shake_levels_n32.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_levels_n32:
	mflr %r0
	std %r0, 1480(%r3)
	std %r19, 1408(%r3)
	std %r20, 1416(%r3)
	std %r21, 1424(%r3)
	std %r22, 1432(%r3)
	std %r23, 1440(%r3)
	std %r24, 1448(%r3)
	std %r25, 1456(%r3)
	std %r26, 1464(%r3)
	std %r27, 1472(%r3)
	addi %r19, %r3, 0
	addi %r20, %r4, 0
	addi %r23, %r5, 0
	addi %r22, %r6, 0
	addi %r21, %r7, 0
	addi %r25, %r8, 0
	ld %r26, 1496(%r19)
	ld %r27, 1504(%r19)
	rldicl %r27, %r27, 63, 1
	cmpldi %cr0, %r22, 0
	beq %cr0, 20f
	addi %r9, %r22, 0
21:
	rldicl %r25, %r25, 63, 1
	rldicl %r26, %r26, 63, 1
	rldicl %r27, %r27, 63, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
20:
22:
	xori %r8, %r25, 1
	li %r24, 0
	addi %r10, %r20, 0
23:
	add %r11, %r26, %r24
	xor %r11, %r11, %r8
	addi %r11, %r11, -1
	rldicl %r11, %r11, 1, 63
	li %r12, 0
	subf %r11, %r11, %r12
	ld %r12, 0(%r10)
	and %r12, %r12, %r11
	ld %r7, 0(%r21)
	xor %r7, %r7, %r12
	std %r7, 0(%r21)
	ld %r12, 8(%r10)
	and %r12, %r12, %r11
	ld %r7, 8(%r21)
	xor %r7, %r7, %r12
	std %r7, 8(%r21)
	ld %r12, 16(%r10)
	and %r12, %r12, %r11
	ld %r7, 16(%r21)
	xor %r7, %r7, %r12
	std %r7, 16(%r21)
	ld %r12, 24(%r10)
	and %r12, %r12, %r11
	ld %r7, 24(%r21)
	xor %r7, %r7, %r12
	std %r7, 24(%r21)
	addi %r10, %r10, 32
	addi %r24, %r24, 1
	subf %r9, %r23, %r24
	cmpldi %cr0, %r9, 0
	bne %cr0, 23b
	rldicl %r23, %r23, 63, 1
	li %r24, 0
24:
	addi %r10, %r22, 1
	add %r11, %r27, %r24
	addi %r12, %r24, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r12
	add %r12, %r12, %r20
	lwz %r8, 1512(%r19)
	li %r9, 3264
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3268
	stwbrx %r8, %r19, %r9
	li %r9, 3272
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 0
	li %r9, 3276
	stwbrx %r8, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
	ld %r7, 16(%r12)
	std %r7, 3296(%r19)
	ld %r7, 24(%r12)
	std %r7, 3304(%r19)
	ld %r7, 32(%r12)
	std %r7, 3312(%r19)
	ld %r7, 40(%r12)
	std %r7, 3320(%r19)
	ld %r7, 48(%r12)
	std %r7, 3328(%r19)
	ld %r7, 56(%r12)
	std %r7, 3336(%r19)
	lwz %r8, 1512(%r19)
	li %r9, 3392
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3396
	stwbrx %r8, %r19, %r9
	li %r9, 3400
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 1
	li %r9, 3404
	stwbrx %r8, %r19, %r9
	ld %r7, 64(%r12)
	std %r7, 3408(%r19)
	ld %r7, 72(%r12)
	std %r7, 3416(%r19)
	ld %r7, 80(%r12)
	std %r7, 3424(%r19)
	ld %r7, 88(%r12)
	std %r7, 3432(%r19)
	ld %r7, 96(%r12)
	std %r7, 3440(%r19)
	ld %r7, 104(%r12)
	std %r7, 3448(%r19)
	ld %r7, 112(%r12)
	std %r7, 3456(%r19)
	ld %r7, 120(%r12)
	std %r7, 3464(%r19)
	lwz %r8, 1512(%r19)
	li %r9, 3520
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3524
	stwbrx %r8, %r19, %r9
	li %r9, 3528
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 2
	li %r9, 3532
	stwbrx %r8, %r19, %r9
	ld %r7, 128(%r12)
	std %r7, 3536(%r19)
	ld %r7, 136(%r12)
	std %r7, 3544(%r19)
	ld %r7, 144(%r12)
	std %r7, 3552(%r19)
	ld %r7, 152(%r12)
	std %r7, 3560(%r19)
	ld %r7, 160(%r12)
	std %r7, 3568(%r19)
	ld %r7, 168(%r12)
	std %r7, 3576(%r19)
	ld %r7, 176(%r12)
	std %r7, 3584(%r19)
	ld %r7, 184(%r12)
	std %r7, 3592(%r19)
	lwz %r8, 1512(%r19)
	li %r9, 3648
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3652
	stwbrx %r8, %r19, %r9
	li %r9, 3656
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 3
	li %r9, 3660
	stwbrx %r8, %r19, %r9
	ld %r7, 192(%r12)
	std %r7, 3664(%r19)
	ld %r7, 200(%r12)
	std %r7, 3672(%r19)
	ld %r7, 208(%r12)
	std %r7, 3680(%r19)
	ld %r7, 216(%r12)
	std %r7, 3688(%r19)
	ld %r7, 224(%r12)
	std %r7, 3696(%r19)
	ld %r7, 232(%r12)
	std %r7, 3704(%r19)
	ld %r7, 240(%r12)
	std %r7, 3712(%r19)
	ld %r7, 248(%r12)
	std %r7, 3720(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 128
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	addi %r10, %r24, 0
	rldicr %r10, %r10, 5, 58
	add %r10, %r10, %r20
	ld %r7, 3280(%r19)
	std %r7, 0(%r10)
	ld %r7, 3288(%r19)
	std %r7, 8(%r10)
	ld %r7, 3296(%r19)
	std %r7, 16(%r10)
	ld %r7, 3304(%r19)
	std %r7, 24(%r10)
	ld %r7, 3408(%r19)
	std %r7, 32(%r10)
	ld %r7, 3416(%r19)
	std %r7, 40(%r10)
	ld %r7, 3424(%r19)
	std %r7, 48(%r10)
	ld %r7, 3432(%r19)
	std %r7, 56(%r10)
	ld %r7, 3536(%r19)
	std %r7, 64(%r10)
	ld %r7, 3544(%r19)
	std %r7, 72(%r10)
	ld %r7, 3552(%r19)
	std %r7, 80(%r10)
	ld %r7, 3560(%r19)
	std %r7, 88(%r10)
	ld %r7, 3664(%r19)
	std %r7, 96(%r10)
	ld %r7, 3672(%r19)
	std %r7, 104(%r10)
	ld %r7, 3680(%r19)
	std %r7, 112(%r10)
	ld %r7, 3688(%r19)
	std %r7, 120(%r10)
	addi %r24, %r24, 4
	subf %r9, %r23, %r24
	rldicl %r9, %r9, 1, 63
	cmpldi %cr0, %r9, 0
	bne %cr0, 24b
	addi %r21, %r21, 32
	addi %r22, %r22, 1
	rldicl %r25, %r25, 63, 1
	rldicl %r26, %r26, 63, 1
	rldicl %r27, %r27, 63, 1
	addi %r9, %r23, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
	ld %r0, 1480(%r19)
	mtlr %r0
	ld %r20, 1416(%r19)
	ld %r21, 1424(%r19)
	ld %r22, 1432(%r19)
	ld %r23, 1440(%r19)
	ld %r24, 1448(%r19)
	ld %r25, 1456(%r19)
	ld %r26, 1464(%r19)
	ld %r27, 1472(%r19)
	ld %r19, 1408(%r19)
	blr

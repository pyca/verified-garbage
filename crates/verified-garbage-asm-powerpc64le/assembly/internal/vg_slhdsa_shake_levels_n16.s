// The functions of `src/internal/vg_slhdsa_shake_levels_n16.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_levels_n16:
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
	addi %r10, %r10, 16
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
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r12
	add %r12, %r12, %r20
	lwz %r8, 1512(%r19)
	li %r9, 3248
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3252
	stwbrx %r8, %r19, %r9
	li %r9, 3256
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 0
	li %r9, 3260
	stwbrx %r8, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3264(%r19)
	ld %r7, 8(%r12)
	std %r7, 3272(%r19)
	ld %r7, 16(%r12)
	std %r7, 3280(%r19)
	ld %r7, 24(%r12)
	std %r7, 3288(%r19)
	lwz %r8, 1512(%r19)
	li %r9, 3376
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3380
	stwbrx %r8, %r19, %r9
	li %r9, 3384
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 1
	li %r9, 3388
	stwbrx %r8, %r19, %r9
	ld %r7, 32(%r12)
	std %r7, 3392(%r19)
	ld %r7, 40(%r12)
	std %r7, 3400(%r19)
	ld %r7, 48(%r12)
	std %r7, 3408(%r19)
	ld %r7, 56(%r12)
	std %r7, 3416(%r19)
	lwz %r8, 1512(%r19)
	li %r9, 3504
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3508
	stwbrx %r8, %r19, %r9
	li %r9, 3512
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 2
	li %r9, 3516
	stwbrx %r8, %r19, %r9
	ld %r7, 64(%r12)
	std %r7, 3520(%r19)
	ld %r7, 72(%r12)
	std %r7, 3528(%r19)
	ld %r7, 80(%r12)
	std %r7, 3536(%r19)
	ld %r7, 88(%r12)
	std %r7, 3544(%r19)
	lwz %r8, 1512(%r19)
	li %r9, 3632
	stwbrx %r8, %r19, %r9
	lwz %r8, 1520(%r19)
	li %r9, 3636
	stwbrx %r8, %r19, %r9
	li %r9, 3640
	stwbrx %r10, %r19, %r9
	addi %r8, %r11, 3
	li %r9, 3644
	stwbrx %r8, %r19, %r9
	ld %r7, 96(%r12)
	std %r7, 3648(%r19)
	ld %r7, 104(%r12)
	std %r7, 3656(%r19)
	ld %r7, 112(%r12)
	std %r7, 3664(%r19)
	ld %r7, 120(%r12)
	std %r7, 3672(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 80
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r10, %r24, 0
	rldicr %r10, %r10, 4, 59
	add %r10, %r10, %r20
	ld %r7, 3264(%r19)
	std %r7, 0(%r10)
	ld %r7, 3272(%r19)
	std %r7, 8(%r10)
	ld %r7, 3392(%r19)
	std %r7, 16(%r10)
	ld %r7, 3400(%r19)
	std %r7, 24(%r10)
	ld %r7, 3520(%r19)
	std %r7, 32(%r10)
	ld %r7, 3528(%r19)
	std %r7, 40(%r10)
	ld %r7, 3648(%r19)
	std %r7, 48(%r10)
	ld %r7, 3656(%r19)
	std %r7, 56(%r10)
	addi %r24, %r24, 4
	subf %r9, %r23, %r24
	rldicl %r9, %r9, 1, 63
	cmpldi %cr0, %r9, 0
	bne %cr0, 24b
	addi %r21, %r21, 16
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

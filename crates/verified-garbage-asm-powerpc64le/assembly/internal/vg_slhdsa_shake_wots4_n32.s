// The functions of `src/internal/vg_slhdsa_shake_wots4_n32.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_wots4_n32:
	mflr %r0
	std %r0, 1072(%r3)
	std %r19, 1024(%r3)
	std %r20, 1032(%r3)
	std %r21, 1040(%r3)
	std %r22, 1048(%r3)
	std %r23, 1056(%r3)
	std %r24, 1064(%r3)
	addi %r19, %r3, 0
	addi %r20, %r4, 0
	addi %r23, %r5, 0
	addi %r24, %r6, 0
	addi %r10, %r20, 0
	li %r9, 3268
	stwbrx %r10, %r19, %r9
	li %r9, 3780
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 3776(%r19)
	li %r9, 0
	stw %r9, 3784(%r19)
	li %r9, 0
	stw %r9, 3788(%r19)
	addi %r10, %r20, 1
	li %r9, 3396
	stwbrx %r10, %r19, %r9
	li %r9, 5988
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 5984(%r19)
	li %r9, 0
	stw %r9, 5992(%r19)
	li %r9, 0
	stw %r9, 5996(%r19)
	addi %r10, %r20, 2
	li %r9, 3524
	stwbrx %r10, %r19, %r9
	li %r9, 8196
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 8192(%r19)
	li %r9, 0
	stw %r9, 8200(%r19)
	li %r9, 0
	stw %r9, 8204(%r19)
	addi %r10, %r20, 3
	li %r9, 3652
	stwbrx %r10, %r19, %r9
	li %r9, 10404
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 10400(%r19)
	li %r9, 0
	stw %r9, 10408(%r19)
	li %r9, 0
	stw %r9, 10412(%r19)
	li %r21, 0
20:
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3264(%r19)
	li %r9, 3272
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3276(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3280(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3288(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3296(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3304(%r19)
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3392(%r19)
	li %r9, 3400
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3404(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3408(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3416(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3424(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3432(%r19)
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3520(%r19)
	li %r9, 3528
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3532(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3536(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3544(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3552(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3560(%r19)
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3648(%r19)
	li %r9, 3656
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3660(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3664(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3672(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3680(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3688(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 96
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	li %r9, 0
	stw %r9, 3264(%r19)
	li %r9, 0
	stw %r9, 3392(%r19)
	li %r9, 0
	stw %r9, 3520(%r19)
	li %r9, 0
	stw %r9, 3648(%r19)
	li %r22, 0
21:
	add %r9, %r19, %r21
	lbz %r9, 1856(%r9)
	xor %r10, %r22, %r9
	addi %r11, %r21, 0
	rldicr %r11, %r11, 5, 58
	add %r11, %r11, %r24
	addi %r12, %r20, 0
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3280(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3288(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3296(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3304(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r12, %r20, 1
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3408(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3416(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3424(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3432(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r12, %r20, 2
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3536(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3544(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3552(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3560(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r12, %r20, 3
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3664(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3672(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3680(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3688(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	li %r9, 3276
	stwbrx %r22, %r19, %r9
	li %r9, 3404
	stwbrx %r22, %r19, %r9
	li %r9, 3532
	stwbrx %r22, %r19, %r9
	li %r9, 3660
	stwbrx %r22, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 96
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	addi %r22, %r22, 1
	addi %r9, %r22, -15
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	add %r9, %r19, %r21
	lbz %r9, 1856(%r9)
	xor %r10, %r22, %r9
	addi %r11, %r21, 0
	rldicr %r11, %r11, 5, 58
	add %r11, %r11, %r24
	addi %r12, %r20, 0
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3280(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3288(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3296(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3304(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r12, %r20, 1
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3408(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3416(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3424(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3432(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r12, %r20, 2
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3536(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3544(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3552(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3560(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r12, %r20, 3
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3664(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3672(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	ld %r8, 16(%r11)
	ld %r7, 3680(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 16(%r11)
	ld %r8, 24(%r11)
	ld %r7, 3688(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 24(%r11)
	addi %r10, %r21, 0
	rldicr %r10, %r10, 5, 58
	add %r10, %r10, %r19
	ld %r7, 3280(%r19)
	std %r7, 3792(%r10)
	ld %r7, 3288(%r19)
	std %r7, 3800(%r10)
	ld %r7, 3296(%r19)
	std %r7, 3808(%r10)
	ld %r7, 3304(%r19)
	std %r7, 3816(%r10)
	ld %r7, 3408(%r19)
	std %r7, 6000(%r10)
	ld %r7, 3416(%r19)
	std %r7, 6008(%r10)
	ld %r7, 3424(%r19)
	std %r7, 6016(%r10)
	ld %r7, 3432(%r19)
	std %r7, 6024(%r10)
	ld %r7, 3536(%r19)
	std %r7, 8208(%r10)
	ld %r7, 3544(%r19)
	std %r7, 8216(%r10)
	ld %r7, 3552(%r19)
	std %r7, 8224(%r10)
	ld %r7, 3560(%r19)
	std %r7, 8232(%r10)
	ld %r7, 3664(%r19)
	std %r7, 10416(%r10)
	ld %r7, 3672(%r19)
	std %r7, 10424(%r10)
	ld %r7, 3680(%r19)
	std %r7, 10432(%r10)
	ld %r7, 3688(%r19)
	std %r7, 10440(%r10)
	addi %r21, %r21, 1
	addi %r9, %r21, -67
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	addi %r3, %r19, 3728
	li %r4, 2208
	li %r5, 2208
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	addi %r10, %r20, 0
	rldicr %r10, %r10, 5, 58
	add %r10, %r10, %r19
	ld %r7, 3792(%r19)
	std %r7, 12560(%r10)
	ld %r7, 3800(%r19)
	std %r7, 12568(%r10)
	ld %r7, 3808(%r19)
	std %r7, 12576(%r10)
	ld %r7, 3816(%r19)
	std %r7, 12584(%r10)
	ld %r7, 6000(%r19)
	std %r7, 12592(%r10)
	ld %r7, 6008(%r19)
	std %r7, 12600(%r10)
	ld %r7, 6016(%r19)
	std %r7, 12608(%r10)
	ld %r7, 6024(%r19)
	std %r7, 12616(%r10)
	ld %r7, 8208(%r19)
	std %r7, 12624(%r10)
	ld %r7, 8216(%r19)
	std %r7, 12632(%r10)
	ld %r7, 8224(%r19)
	std %r7, 12640(%r10)
	ld %r7, 8232(%r19)
	std %r7, 12648(%r10)
	ld %r7, 10416(%r19)
	std %r7, 12656(%r10)
	ld %r7, 10424(%r19)
	std %r7, 12664(%r10)
	ld %r7, 10432(%r19)
	std %r7, 12672(%r10)
	ld %r7, 10440(%r19)
	std %r7, 12680(%r10)
	ld %r0, 1072(%r19)
	mtlr %r0
	ld %r20, 1032(%r19)
	ld %r21, 1040(%r19)
	ld %r22, 1048(%r19)
	ld %r23, 1056(%r19)
	ld %r24, 1064(%r19)
	ld %r19, 1024(%r19)
	blr

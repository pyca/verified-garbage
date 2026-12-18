// The functions of `src/internal/vg_slhdsa_shake_xmsspk_n32.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_n32:
	mflr %r0
	std %r0, 1224(%r3)
	std %r19, 1152(%r3)
	std %r20, 1160(%r3)
	std %r21, 1168(%r3)
	std %r22, 1176(%r3)
	std %r23, 1184(%r3)
	std %r24, 1192(%r3)
	std %r25, 1200(%r3)
	std %r26, 1208(%r3)
	std %r27, 1216(%r3)
	addi %r19, %r3, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	addi %r27, %r6, 0
	li %r12, 0
	li %r11, 15
	li %r8, 0
20:
	add %r7, %r19, %r8
	lbz %r9, 1984(%r7)
	add %r7, %r7, %r8
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1856(%r7)
	stb %r9, 1857(%r7)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	addi %r8, %r8, 1
	addi %r10, %r8, -32
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	li %r8, 960
	subf %r8, %r12, %r8
	rldicl %r10, %r8, 56, 8
	and %r10, %r10, %r11
	stb %r10, 1920(%r19)
	rldicl %r10, %r8, 60, 4
	and %r10, %r10, %r11
	stb %r10, 1921(%r19)
	and %r10, %r8, %r11
	stb %r10, 1922(%r19)
	li %r22, 0
	li %r10, 0
	std %r10, 1360(%r19)
	std %r10, 1368(%r19)
21:
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	add %r8, %r19, %r11
	lbz %r7, 1360(%r8)
	addi %r7, %r7, 1
	stb %r7, 1360(%r8)
	addi %r10, %r10, 1
	addi %r9, %r10, -67
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	li %r10, 0
	li %r12, 0
22:
	add %r8, %r19, %r10
	lbz %r7, 1360(%r8)
	stb %r12, 1360(%r8)
	add %r12, %r12, %r7
	addi %r10, %r10, 1
	addi %r9, %r10, -16
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
	li %r10, 0
23:
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	add %r8, %r19, %r11
	lbz %r7, 1360(%r8)
	add %r12, %r19, %r7
	stb %r10, 1280(%r12)
	addi %r7, %r7, 1
	stb %r7, 1360(%r8)
	addi %r10, %r10, 1
	addi %r9, %r10, -67
	cmpldi %cr0, %r9, 0
	bne %cr0, 23b
	lbz %r11, 1346(%r19)
	stb %r11, 1347(%r19)
24:
	li %r24, 15
	add %r10, %r19, %r22
	lbz %r10, 1280(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3264(%r19)
	li %r9, 3268
	stwbrx %r20, %r19, %r9
	li %r9, 3272
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
	ld %r7, 16(%r12)
	std %r7, 3296(%r19)
	ld %r7, 24(%r12)
	std %r7, 3304(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	add %r10, %r19, %r22
	lbz %r10, 1281(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3392(%r19)
	li %r9, 3396
	stwbrx %r20, %r19, %r9
	li %r9, 3400
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3408(%r19)
	ld %r7, 8(%r12)
	std %r7, 3416(%r19)
	ld %r7, 16(%r12)
	std %r7, 3424(%r19)
	ld %r7, 24(%r12)
	std %r7, 3432(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	add %r10, %r19, %r22
	lbz %r10, 1282(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3520(%r19)
	li %r9, 3524
	stwbrx %r20, %r19, %r9
	li %r9, 3528
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3536(%r19)
	ld %r7, 8(%r12)
	std %r7, 3544(%r19)
	ld %r7, 16(%r12)
	std %r7, 3552(%r19)
	ld %r7, 24(%r12)
	std %r7, 3560(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	add %r10, %r19, %r22
	lbz %r10, 1283(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3648(%r19)
	li %r9, 3652
	stwbrx %r20, %r19, %r9
	li %r9, 3656
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3664(%r19)
	ld %r7, 8(%r12)
	std %r7, 3672(%r19)
	ld %r7, 16(%r12)
	std %r7, 3680(%r19)
	ld %r7, 24(%r12)
	std %r7, 3688(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	addi %r23, %r24, 0
	addi %r9, %r24, -15
	cmpldi %cr0, %r9, 0
	beq %cr0, 25f
26:
	li %r9, 3276
	stwbrx %r23, %r19, %r9
	li %r9, 3404
	stwbrx %r23, %r19, %r9
	li %r9, 3532
	stwbrx %r23, %r19, %r9
	li %r9, 3660
	stwbrx %r23, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 96
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	add %r10, %r19, %r22
	lbz %r10, 1280(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 27f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
	ld %r7, 16(%r12)
	std %r7, 3296(%r19)
	ld %r7, 24(%r12)
	std %r7, 3304(%r19)
27:
	add %r10, %r19, %r22
	lbz %r10, 1281(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 28f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3408(%r19)
	ld %r7, 8(%r12)
	std %r7, 3416(%r19)
	ld %r7, 16(%r12)
	std %r7, 3424(%r19)
	ld %r7, 24(%r12)
	std %r7, 3432(%r19)
28:
	add %r10, %r19, %r22
	lbz %r10, 1282(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 29f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3536(%r19)
	ld %r7, 8(%r12)
	std %r7, 3544(%r19)
	ld %r7, 16(%r12)
	std %r7, 3552(%r19)
	ld %r7, 24(%r12)
	std %r7, 3560(%r19)
29:
	add %r10, %r19, %r22
	lbz %r10, 1283(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 210f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3664(%r19)
	ld %r7, 8(%r12)
	std %r7, 3672(%r19)
	ld %r7, 16(%r12)
	std %r7, 3680(%r19)
	ld %r7, 24(%r12)
	std %r7, 3688(%r19)
210:
	addi %r23, %r23, 1
	addi %r9, %r23, -15
	cmpldi %cr0, %r9, 0
	bne %cr0, 26b
25:
	add %r10, %r19, %r22
	lbz %r10, 1280(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r19
	ld %r7, 3280(%r19)
	std %r7, 3792(%r12)
	ld %r7, 3288(%r19)
	std %r7, 3800(%r12)
	ld %r7, 3296(%r19)
	std %r7, 3808(%r12)
	ld %r7, 3304(%r19)
	std %r7, 3816(%r12)
	add %r10, %r19, %r22
	lbz %r10, 1281(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r19
	ld %r7, 3408(%r19)
	std %r7, 3792(%r12)
	ld %r7, 3416(%r19)
	std %r7, 3800(%r12)
	ld %r7, 3424(%r19)
	std %r7, 3808(%r12)
	ld %r7, 3432(%r19)
	std %r7, 3816(%r12)
	add %r10, %r19, %r22
	lbz %r10, 1282(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r19
	ld %r7, 3536(%r19)
	std %r7, 3792(%r12)
	ld %r7, 3544(%r19)
	std %r7, 3800(%r12)
	ld %r7, 3552(%r19)
	std %r7, 3808(%r12)
	ld %r7, 3560(%r19)
	std %r7, 3816(%r12)
	add %r10, %r19, %r22
	lbz %r10, 1283(%r10)
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r19
	ld %r7, 3664(%r19)
	std %r7, 3792(%r12)
	ld %r7, 3672(%r19)
	std %r7, 3800(%r12)
	ld %r7, 3680(%r19)
	std %r7, 3808(%r12)
	ld %r7, 3688(%r19)
	std %r7, 3816(%r12)
	addi %r22, %r22, 4
	addi %r9, %r22, -67
	rldicl %r9, %r9, 1, 63
	cmpldi %cr0, %r9, 0
	bne %cr0, 24b
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 3776(%r19)
	li %r9, 3780
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3784(%r19)
	li %r9, 0
	stw %r9, 3788(%r19)
	addi %r3, %r19, 3728
	li %r4, 2208
	li %r5, 2208
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash2_n32}
	ld %r7, 3792(%r19)
	std %r7, 3280(%r19)
	ld %r7, 3800(%r19)
	std %r7, 3288(%r19)
	ld %r7, 3808(%r19)
	std %r7, 3296(%r19)
	ld %r7, 3816(%r19)
	std %r7, 3304(%r19)
	li %r25, 0
	addi %r26, %r20, 0
211:
	addi %r12, %r25, 0
	rldicr %r12, %r12, 5, 58
	add %r12, %r12, %r21
	addi %r12, %r12, 2144
	li %r9, 1
	and %r9, %r26, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 212f
	ld %r7, 3280(%r19)
	std %r7, 3312(%r19)
	ld %r7, 3288(%r19)
	std %r7, 3320(%r19)
	ld %r7, 3296(%r19)
	std %r7, 3328(%r19)
	ld %r7, 3304(%r19)
	std %r7, 3336(%r19)
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
	ld %r7, 16(%r12)
	std %r7, 3296(%r19)
	ld %r7, 24(%r12)
	std %r7, 3304(%r19)
	b 213f
212:
	ld %r7, 0(%r12)
	std %r7, 3312(%r19)
	ld %r7, 8(%r12)
	std %r7, 3320(%r19)
	ld %r7, 16(%r12)
	std %r7, 3328(%r19)
	ld %r7, 24(%r12)
	std %r7, 3336(%r19)
213:
	lis %r9, 512
	ori %r9, %r9, 0
	stw %r9, 3264(%r19)
	li %r9, 0
	stw %r9, 3268(%r19)
	addi %r10, %r25, 1
	li %r9, 3272
	stwbrx %r10, %r19, %r9
	rldicl %r26, %r26, 63, 1
	li %r9, 3276
	stwbrx %r26, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 128
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash2_n32}
	addi %r25, %r25, 1
	subf %r9, %r27, %r25
	cmpldi %cr0, %r9, 0
	bne %cr0, 211b
	ld %r7, 3280(%r19)
	std %r7, 1984(%r19)
	ld %r7, 3288(%r19)
	std %r7, 1992(%r19)
	ld %r7, 3296(%r19)
	std %r7, 2000(%r19)
	ld %r7, 3304(%r19)
	std %r7, 2008(%r19)
	ld %r0, 1224(%r19)
	mtlr %r0
	ld %r20, 1160(%r19)
	ld %r21, 1168(%r19)
	ld %r22, 1176(%r19)
	ld %r23, 1184(%r19)
	ld %r24, 1192(%r19)
	ld %r25, 1200(%r19)
	ld %r26, 1208(%r19)
	ld %r27, 1216(%r19)
	ld %r19, 1152(%r19)
	blr

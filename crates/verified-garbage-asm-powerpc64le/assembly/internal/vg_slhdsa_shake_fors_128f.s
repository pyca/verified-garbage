// The functions of `src/internal/vg_slhdsa_shake_fors_128f.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_128f:
	mflr %r0
	std %r0, 1344(%r3)
	std %r19, 1280(%r3)
	std %r20, 1288(%r3)
	std %r21, 1296(%r3)
	std %r23, 1304(%r3)
	std %r24, 1312(%r3)
	std %r25, 1320(%r3)
	std %r26, 1328(%r3)
	std %r27, 1336(%r3)
	addi %r19, %r3, 0
	addi %r24, %r4, 0
	addi %r20, %r5, 0
	addi %r7, %r19, 0
	addi %r11, %r19, 0
	li %r8, 8
	li %r12, 63
20:
	li %r10, 1792
	ldbrx %r9, %r7, %r10
	rldicl %r9, %r9, 6, 58
	and %r9, %r9, %r12
	std %r9, 2048(%r11)
	li %r10, 1792
	ldbrx %r9, %r7, %r10
	rldicl %r9, %r9, 12, 52
	and %r9, %r9, %r12
	std %r9, 2056(%r11)
	li %r10, 1793
	ldbrx %r9, %r7, %r10
	rldicl %r9, %r9, 10, 54
	and %r9, %r9, %r12
	std %r9, 2064(%r11)
	li %r10, 1794
	ldbrx %r9, %r7, %r10
	rldicl %r9, %r9, 8, 56
	and %r9, %r9, %r12
	std %r9, 2072(%r11)
	addi %r7, %r7, 3
	addi %r11, %r11, 32
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 20b
	li %r10, 1792
	ldbrx %r9, %r7, %r10
	rldicl %r9, %r9, 6, 58
	and %r9, %r9, %r12
	std %r9, 2048(%r11)
	li %r23, 0
	li %r27, 0
21:
	rldicr %r9, %r23, 3, 60
	add %r9, %r9, %r19
	ld %r21, 2048(%r9)
	li %r7, 0
	std %r7, 0(%r24)
	std %r7, 8(%r24)
	std %r7, 16(%r24)
	std %r7, 24(%r24)
	std %r7, 32(%r24)
	std %r7, 40(%r24)
	std %r7, 48(%r24)
	std %r7, 56(%r24)
	std %r7, 64(%r24)
	std %r7, 72(%r24)
	std %r7, 80(%r24)
	std %r7, 88(%r24)
	std %r7, 96(%r24)
	std %r7, 104(%r24)
	li %r25, 0
22:
	li %r26, 0
23:
	add %r10, %r27, %r25
	add %r10, %r10, %r26
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3248(%r19)
	li %r9, 3252
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3256(%r19)
	addi %r11, %r10, 0
	li %r9, 3260
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3264(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3272(%r19)
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3376(%r19)
	li %r9, 3380
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3384(%r19)
	addi %r11, %r10, 1
	li %r9, 3388
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3392(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3400(%r19)
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3504(%r19)
	li %r9, 3508
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3512(%r19)
	addi %r11, %r10, 2
	li %r9, 3516
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3520(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3528(%r19)
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3632(%r19)
	li %r9, 3636
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3640(%r19)
	addi %r11, %r10, 3
	li %r9, 3644
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3648(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3656(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 64
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	add %r11, %r25, %r26
	addi %r12, %r11, 0
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3264(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3272(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	addi %r12, %r11, 1
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3392(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3400(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	addi %r12, %r11, 2
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3520(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3528(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	addi %r12, %r11, 3
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3648(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3656(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3248(%r19)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3376(%r19)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3504(%r19)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3632(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 64
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r10, %r26, 0
	rldicr %r10, %r10, 4, 59
	add %r10, %r10, %r19
	ld %r7, 3264(%r19)
	std %r7, 12560(%r10)
	ld %r7, 3272(%r19)
	std %r7, 12568(%r10)
	ld %r7, 3392(%r19)
	std %r7, 12576(%r10)
	ld %r7, 3400(%r19)
	std %r7, 12584(%r10)
	ld %r7, 3520(%r19)
	std %r7, 12592(%r10)
	ld %r7, 3528(%r19)
	std %r7, 12600(%r10)
	ld %r7, 3648(%r19)
	std %r7, 12608(%r10)
	ld %r7, 3656(%r19)
	std %r7, 12616(%r10)
	addi %r26, %r26, 4
	addi %r9, %r26, -64
	cmpldi %cr0, %r9, 0
	bne %cr0, 23b
	addi %r10, %r24, 16
	add %r11, %r27, %r25
	addi %r9, %r25, 0
	std %r9, 1496(%r19)
	addi %r9, %r11, 0
	std %r9, 1504(%r19)
	li %r9, 3
	std %r9, 1512(%r19)
	addi %r9, %r20, 0
	std %r9, 1520(%r19)
	addi %r3, %r19, 0
	addi %r4, %r19, 12560
	li %r5, 64
	li %r6, 0
	addi %r7, %r10, 0
	addi %r8, %r21, 0
	bl {vg_slhdsa_shake_levels_n16}
	rldicl %r10, %r25, 58, 6
	rldicr %r10, %r10, 4, 59
	add %r10, %r10, %r19
	ld %r7, 12560(%r19)
	std %r7, 29200(%r10)
	ld %r7, 12568(%r19)
	std %r7, 29208(%r10)
	addi %r25, %r25, 64
	li %r10, 64
	subf %r9, %r10, %r25
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
	addi %r10, %r23, 0
	rldicr %r10, %r10, 4, 59
	add %r10, %r10, %r19
	ld %r7, 29200(%r19)
	std %r7, 3776(%r10)
	ld %r7, 29208(%r19)
	std %r7, 3784(%r10)
	addi %r24, %r24, 112
	li %r10, 64
	add %r27, %r27, %r10
	addi %r23, %r23, 1
	addi %r9, %r23, -33
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	lis %r9, 1024
	ori %r9, %r9, 0
	stw %r9, 3760(%r19)
	li %r9, 3764
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3768(%r19)
	li %r9, 0
	stw %r9, 3772(%r19)
	addi %r3, %r19, 3728
	li %r4, 2208
	li %r5, 576
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	ld %r7, 3776(%r19)
	std %r7, 1984(%r19)
	ld %r7, 3784(%r19)
	std %r7, 1992(%r19)
	ld %r0, 1344(%r19)
	mtlr %r0
	ld %r20, 1288(%r19)
	ld %r21, 1296(%r19)
	ld %r23, 1304(%r19)
	ld %r24, 1312(%r19)
	ld %r25, 1320(%r19)
	ld %r26, 1328(%r19)
	ld %r27, 1336(%r19)
	ld %r19, 1280(%r19)
	blr

// The functions of `src/internal/vg_slhdsa_shake_wots4_n16.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_wots4_n16:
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
	li %r9, 3252
	stwbrx %r10, %r19, %r9
	li %r9, 3764
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 3760(%r19)
	li %r9, 0
	stw %r9, 3768(%r19)
	li %r9, 0
	stw %r9, 3772(%r19)
	addi %r10, %r20, 1
	li %r9, 3380
	stwbrx %r10, %r19, %r9
	li %r9, 5972
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 5968(%r19)
	li %r9, 0
	stw %r9, 5976(%r19)
	li %r9, 0
	stw %r9, 5980(%r19)
	addi %r10, %r20, 2
	li %r9, 3508
	stwbrx %r10, %r19, %r9
	li %r9, 8180
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 8176(%r19)
	li %r9, 0
	stw %r9, 8184(%r19)
	li %r9, 0
	stw %r9, 8188(%r19)
	addi %r10, %r20, 3
	li %r9, 3636
	stwbrx %r10, %r19, %r9
	li %r9, 10388
	stwbrx %r10, %r19, %r9
	lis %r9, 256
	ori %r9, %r9, 0
	stw %r9, 10384(%r19)
	li %r9, 0
	stw %r9, 10392(%r19)
	li %r9, 0
	stw %r9, 10396(%r19)
	li %r21, 0
20:
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3248(%r19)
	li %r9, 3256
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3260(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3264(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3272(%r19)
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3376(%r19)
	li %r9, 3384
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3388(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3392(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3400(%r19)
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3504(%r19)
	li %r9, 3512
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3516(%r19)
	ld %r7, 1664(%r19)
	std %r7, 3520(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3528(%r19)
	lis %r9, 1280
	ori %r9, %r9, 0
	stw %r9, 3632(%r19)
	li %r9, 3640
	stwbrx %r21, %r19, %r9
	li %r9, 0
	stw %r9, 3644(%r19)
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
	li %r9, 0
	stw %r9, 3248(%r19)
	li %r9, 0
	stw %r9, 3376(%r19)
	li %r9, 0
	stw %r9, 3504(%r19)
	li %r9, 0
	stw %r9, 3632(%r19)
	li %r22, 0
21:
	add %r9, %r19, %r21
	lbz %r9, 1856(%r9)
	xor %r10, %r22, %r9
	addi %r11, %r21, 0
	rldicr %r11, %r11, 4, 59
	add %r11, %r11, %r24
	addi %r12, %r20, 0
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3264(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3272(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r12, %r20, 1
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3392(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3400(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r12, %r20, 2
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3520(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3528(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r12, %r20, 3
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3648(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3656(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	li %r9, 3260
	stwbrx %r22, %r19, %r9
	li %r9, 3388
	stwbrx %r22, %r19, %r9
	li %r9, 3516
	stwbrx %r22, %r19, %r9
	li %r9, 3644
	stwbrx %r22, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 64
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r22, %r22, 1
	addi %r9, %r22, -15
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	add %r9, %r19, %r21
	lbz %r9, 1856(%r9)
	xor %r10, %r22, %r9
	addi %r11, %r21, 0
	rldicr %r11, %r11, 4, 59
	add %r11, %r11, %r24
	addi %r12, %r20, 0
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3264(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3272(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r12, %r20, 1
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3392(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3400(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r12, %r20, 2
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3520(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3528(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r12, %r20, 3
	xor %r12, %r12, %r23
	or %r12, %r12, %r10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 0(%r11)
	ld %r7, 3648(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 0(%r11)
	ld %r8, 8(%r11)
	ld %r7, 3656(%r19)
	xor %r7, %r7, %r8
	and %r7, %r7, %r12
	xor %r8, %r8, %r7
	std %r8, 8(%r11)
	addi %r10, %r21, 0
	rldicr %r10, %r10, 4, 59
	add %r10, %r10, %r19
	ld %r7, 3264(%r19)
	std %r7, 3776(%r10)
	ld %r7, 3272(%r19)
	std %r7, 3784(%r10)
	ld %r7, 3392(%r19)
	std %r7, 5984(%r10)
	ld %r7, 3400(%r19)
	std %r7, 5992(%r10)
	ld %r7, 3520(%r19)
	std %r7, 8192(%r10)
	ld %r7, 3528(%r19)
	std %r7, 8200(%r10)
	ld %r7, 3648(%r19)
	std %r7, 10400(%r10)
	ld %r7, 3656(%r19)
	std %r7, 10408(%r10)
	addi %r21, %r21, 1
	addi %r9, %r21, -35
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	addi %r3, %r19, 3728
	li %r4, 2208
	li %r5, 608
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r10, %r20, 0
	rldicr %r10, %r10, 4, 59
	add %r10, %r10, %r19
	ld %r7, 3776(%r19)
	std %r7, 12560(%r10)
	ld %r7, 3784(%r19)
	std %r7, 12568(%r10)
	ld %r7, 5984(%r19)
	std %r7, 12576(%r10)
	ld %r7, 5992(%r19)
	std %r7, 12584(%r10)
	ld %r7, 8192(%r19)
	std %r7, 12592(%r10)
	ld %r7, 8200(%r19)
	std %r7, 12600(%r10)
	ld %r7, 10400(%r19)
	std %r7, 12608(%r10)
	ld %r7, 10408(%r19)
	std %r7, 12616(%r10)
	ld %r0, 1072(%r19)
	mtlr %r0
	ld %r20, 1032(%r19)
	ld %r21, 1040(%r19)
	ld %r22, 1048(%r19)
	ld %r23, 1056(%r19)
	ld %r24, 1064(%r19)
	ld %r19, 1024(%r19)
	blr

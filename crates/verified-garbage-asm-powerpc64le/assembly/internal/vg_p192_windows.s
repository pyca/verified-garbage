// The functions of `src/internal/vg_p192_windows.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_windows:
	std %r31, 1144(%r3)
	mflr %r0
	std %r0, 1152(%r3)
	ld %r4, 208(%r3)
	std %r4, 3648(%r3)
	ld %r4, 216(%r3)
	std %r4, 3656(%r3)
	ld %r4, 224(%r3)
	std %r4, 3664(%r3)
	ld %r4, 232(%r3)
	std %r4, 3672(%r3)
	ld %r4, 240(%r3)
	std %r4, 3680(%r3)
	ld %r4, 248(%r3)
	std %r4, 3688(%r3)
	std %r30, 1160(%r3)
	ld %r4, 136(%r3)
	std %r4, 4672(%r3)
	ld %r4, 144(%r3)
	std %r4, 4680(%r3)
	ld %r4, 152(%r3)
	std %r4, 4688(%r3)
	ld %r4, 184(%r3)
	std %r4, 4696(%r3)
	ld %r4, 192(%r3)
	std %r4, 4704(%r3)
	ld %r4, 200(%r3)
	std %r4, 4712(%r3)
	ld %r4, 136(%r3)
	std %r4, 4720(%r3)
	ld %r4, 144(%r3)
	std %r4, 4728(%r3)
	ld %r4, 152(%r3)
	std %r4, 4736(%r3)
	ld %r4, 3576(%r3)
	std %r4, 4744(%r3)
	ld %r4, 3584(%r3)
	std %r4, 4752(%r3)
	ld %r4, 3592(%r3)
	std %r4, 4760(%r3)
	ld %r4, 3600(%r3)
	std %r4, 4768(%r3)
	ld %r4, 3608(%r3)
	std %r4, 4776(%r3)
	ld %r4, 3616(%r3)
	std %r4, 4784(%r3)
	ld %r4, 3624(%r3)
	std %r4, 4792(%r3)
	ld %r4, 3632(%r3)
	std %r4, 4800(%r3)
	ld %r4, 3640(%r3)
	std %r4, 4808(%r3)
	ld %r4, 3576(%r3)
	std %r4, 3504(%r3)
	ld %r4, 3584(%r3)
	std %r4, 3512(%r3)
	ld %r4, 3592(%r3)
	std %r4, 3520(%r3)
	ld %r4, 3600(%r3)
	std %r4, 3528(%r3)
	ld %r4, 3608(%r3)
	std %r4, 3536(%r3)
	ld %r4, 3616(%r3)
	std %r4, 3544(%r3)
	ld %r4, 3624(%r3)
	std %r4, 3552(%r3)
	ld %r4, 3632(%r3)
	std %r4, 3560(%r3)
	ld %r4, 3640(%r3)
	std %r4, 3568(%r3)
	li %r31, 14
20:
	addi %r31, %r31, -1
	bl {vg_p192_point_add}
	li %r6, 72
	mulld %r6, %r6, %r31
	addi %r5, %r3, 5752
	subf %r5, %r6, %r5
	ld %r4, 3432(%r3)
	std %r4, 0(%r5)
	ld %r4, 3440(%r3)
	std %r4, 8(%r5)
	ld %r4, 3448(%r3)
	std %r4, 16(%r5)
	ld %r4, 3456(%r3)
	std %r4, 24(%r5)
	ld %r4, 3464(%r3)
	std %r4, 32(%r5)
	ld %r4, 3472(%r3)
	std %r4, 40(%r5)
	ld %r4, 3480(%r3)
	std %r4, 48(%r5)
	ld %r4, 3488(%r3)
	std %r4, 56(%r5)
	ld %r4, 3496(%r3)
	std %r4, 64(%r5)
	ld %r4, 3432(%r3)
	std %r4, 3504(%r3)
	ld %r4, 3440(%r3)
	std %r4, 3512(%r3)
	ld %r4, 3448(%r3)
	std %r4, 3520(%r3)
	ld %r4, 3456(%r3)
	std %r4, 3528(%r3)
	ld %r4, 3464(%r3)
	std %r4, 3536(%r3)
	ld %r4, 3472(%r3)
	std %r4, 3544(%r3)
	ld %r4, 3480(%r3)
	std %r4, 3552(%r3)
	ld %r4, 3488(%r3)
	std %r4, 3560(%r3)
	ld %r4, 3496(%r3)
	std %r4, 3568(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 136(%r3)
	std %r4, 3432(%r3)
	ld %r4, 144(%r3)
	std %r4, 3440(%r3)
	ld %r4, 152(%r3)
	std %r4, 3448(%r3)
	ld %r4, 184(%r3)
	std %r4, 3456(%r3)
	ld %r4, 192(%r3)
	std %r4, 3464(%r3)
	ld %r4, 200(%r3)
	std %r4, 3472(%r3)
	ld %r4, 136(%r3)
	std %r4, 3480(%r3)
	ld %r4, 144(%r3)
	std %r4, 3488(%r3)
	ld %r4, 152(%r3)
	std %r4, 3496(%r3)
	li %r31, 48
21:
	addi %r31, %r31, -1
	ld %r4, 3432(%r3)
	std %r4, 3504(%r3)
	ld %r4, 3440(%r3)
	std %r4, 3512(%r3)
	ld %r4, 3448(%r3)
	std %r4, 3520(%r3)
	ld %r4, 3456(%r3)
	std %r4, 3528(%r3)
	ld %r4, 3464(%r3)
	std %r4, 3536(%r3)
	ld %r4, 3472(%r3)
	std %r4, 3544(%r3)
	ld %r4, 3480(%r3)
	std %r4, 3552(%r3)
	ld %r4, 3488(%r3)
	std %r4, 3560(%r3)
	ld %r4, 3496(%r3)
	std %r4, 3568(%r3)
	li %r30, 4
22:
	addi %r30, %r30, -1
	bl {vg_p192_point_double}
	ld %r4, 3432(%r3)
	std %r4, 3504(%r3)
	ld %r4, 3440(%r3)
	std %r4, 3512(%r3)
	ld %r4, 3448(%r3)
	std %r4, 3520(%r3)
	ld %r4, 3456(%r3)
	std %r4, 3528(%r3)
	ld %r4, 3464(%r3)
	std %r4, 3536(%r3)
	ld %r4, 3472(%r3)
	std %r4, 3544(%r3)
	ld %r4, 3480(%r3)
	std %r4, 3552(%r3)
	ld %r4, 3488(%r3)
	std %r4, 3560(%r3)
	ld %r4, 3496(%r3)
	std %r4, 3568(%r3)
	cmpldi %cr0, %r30, 0
	bne %cr0, 22b
	rldicr %r4, %r31, 2, 61
	add %r4, %r3, %r4
	lbz %r9, 4099(%r4)
	add %r9, %r9, %r9
	lbz %r5, 4098(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 4097(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 4096(%r4)
	add %r9, %r9, %r5
	li %r8, 16
23:
	addi %r8, %r8, -1
	xor %r10, %r9, %r8
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	li %r6, 72
	mulld %r6, %r6, %r8
	addi %r5, %r3, 4672
	add %r5, %r5, %r6
	ld %r4, 3576(%r3)
	ld %r6, 0(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3576(%r3)
	ld %r4, 3584(%r3)
	ld %r6, 8(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3584(%r3)
	ld %r4, 3592(%r3)
	ld %r6, 16(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3592(%r3)
	ld %r4, 3600(%r3)
	ld %r6, 24(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3600(%r3)
	ld %r4, 3608(%r3)
	ld %r6, 32(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3608(%r3)
	ld %r4, 3616(%r3)
	ld %r6, 40(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3616(%r3)
	ld %r4, 3624(%r3)
	ld %r6, 48(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3624(%r3)
	ld %r4, 3632(%r3)
	ld %r6, 56(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3632(%r3)
	ld %r4, 3640(%r3)
	ld %r6, 64(%r5)
	xor %r6, %r6, %r4
	and %r6, %r6, %r10
	xor %r4, %r4, %r6
	std %r4, 3640(%r3)
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
	bl {vg_p192_point_add}
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	ld %r4, 3432(%r3)
	std %r4, 400(%r3)
	ld %r4, 3440(%r3)
	std %r4, 408(%r3)
	ld %r4, 3448(%r3)
	std %r4, 416(%r3)
	ld %r4, 3456(%r3)
	std %r4, 424(%r3)
	ld %r4, 3464(%r3)
	std %r4, 432(%r3)
	ld %r4, 3472(%r3)
	std %r4, 440(%r3)
	ld %r4, 3480(%r3)
	std %r4, 448(%r3)
	ld %r4, 3488(%r3)
	std %r4, 456(%r3)
	ld %r4, 3496(%r3)
	std %r4, 464(%r3)
	ld %r30, 1160(%r3)
	ld %r0, 1152(%r3)
	mtlr %r0
	ld %r31, 1144(%r3)
	blr
	.p2align 6

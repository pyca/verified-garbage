// The functions of `src/internal/vg_ec4_inv.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec4_inv:
	mflr %r0
	std %r0, 3928(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 4088(%r3)
	li %r31, 40
	ld %r4, 3888(%r3)
	std %r4, 608(%r3)
	ld %r4, 3896(%r3)
	std %r4, 616(%r3)
	ld %r4, 3904(%r3)
	std %r4, 624(%r3)
	ld %r4, 3912(%r3)
	std %r4, 632(%r3)
	li %r4, 0
	std %r4, 640(%r3)
	li %r4, 0
	std %r4, 680(%r3)
	li %r4, 0
	std %r4, 688(%r3)
	li %r4, 0
	std %r4, 696(%r3)
	li %r4, 0
	std %r4, 704(%r3)
	li %r4, 0
	std %r4, 712(%r3)
	li %r4, 0
	std %r4, 720(%r3)
	li %r4, 0
	std %r4, 728(%r3)
	li %r4, 0
	std %r4, 736(%r3)
	li %r4, 0
	std %r4, 744(%r3)
	li %r4, 0
	std %r4, 752(%r3)
	li %r4, 0
	std %r4, 760(%r3)
	li %r4, 1
	std %r4, 728(%r3)
20:
	ld %r4, 608(%r3)
	std %r4, 4040(%r3)
	ld %r4, 648(%r3)
	std %r4, 4048(%r3)
	bl {vg_ec_inv_divsteps}
	addi %r9, %r3, 0
	addi %r10, %r3, 0
	bl {vg_ec4_inv_lin}
	ld %r4, 3840(%r3)
	ld %r0, 3848(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 768(%r3)
	ld %r4, 3848(%r3)
	ld %r0, 3856(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 776(%r3)
	ld %r4, 3856(%r3)
	ld %r0, 3864(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 784(%r3)
	ld %r4, 3864(%r3)
	ld %r0, 3872(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 792(%r3)
	ld %r4, 3872(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 800(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 0
	bl {vg_ec4_inv_lin}
	ld %r4, 3840(%r3)
	ld %r0, 3848(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 808(%r3)
	ld %r4, 3848(%r3)
	ld %r0, 3856(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 816(%r3)
	ld %r4, 3856(%r3)
	ld %r0, 3864(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 824(%r3)
	ld %r4, 3864(%r3)
	ld %r0, 3872(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 832(%r3)
	ld %r4, 3872(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 840(%r3)
	ld %r4, 768(%r3)
	std %r4, 608(%r3)
	ld %r4, 776(%r3)
	std %r4, 616(%r3)
	ld %r4, 784(%r3)
	std %r4, 624(%r3)
	ld %r4, 792(%r3)
	std %r4, 632(%r3)
	ld %r4, 800(%r3)
	std %r4, 640(%r3)
	ld %r4, 808(%r3)
	std %r4, 648(%r3)
	ld %r4, 816(%r3)
	std %r4, 656(%r3)
	ld %r4, 824(%r3)
	std %r4, 664(%r3)
	ld %r4, 832(%r3)
	std %r4, 672(%r3)
	ld %r4, 840(%r3)
	std %r4, 680(%r3)
	addi %r9, %r3, 0
	addi %r10, %r3, 80
	bl {vg_ec4_inv_lin}
	bl {vg_ec4_inv_mred}
	ld %r4, 3848(%r3)
	std %r4, 768(%r3)
	ld %r4, 3856(%r3)
	std %r4, 776(%r3)
	ld %r4, 3864(%r3)
	std %r4, 784(%r3)
	ld %r4, 3872(%r3)
	std %r4, 792(%r3)
	ld %r4, 3880(%r3)
	std %r4, 800(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 80
	bl {vg_ec4_inv_lin}
	bl {vg_ec4_inv_mred}
	ld %r4, 3848(%r3)
	std %r4, 728(%r3)
	ld %r4, 3856(%r3)
	std %r4, 736(%r3)
	ld %r4, 3864(%r3)
	std %r4, 744(%r3)
	ld %r4, 3872(%r3)
	std %r4, 752(%r3)
	ld %r4, 3880(%r3)
	std %r4, 760(%r3)
	ld %r4, 768(%r3)
	std %r4, 688(%r3)
	ld %r4, 776(%r3)
	std %r4, 696(%r3)
	ld %r4, 784(%r3)
	std %r4, 704(%r3)
	ld %r4, 792(%r3)
	std %r4, 712(%r3)
	ld %r4, 800(%r3)
	std %r4, 720(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 720(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3888(%r3)
	and %r4, %r4, %r8
	ld %r5, 688(%r3)
	addc %r5, %r5, %r4
	std %r5, 688(%r3)
	ld %r4, 3896(%r3)
	and %r4, %r4, %r8
	ld %r5, 696(%r3)
	adde %r5, %r5, %r4
	std %r5, 696(%r3)
	ld %r4, 3904(%r3)
	and %r4, %r4, %r8
	ld %r5, 704(%r3)
	adde %r5, %r5, %r4
	std %r5, 704(%r3)
	ld %r4, 3912(%r3)
	and %r4, %r4, %r8
	ld %r5, 712(%r3)
	adde %r5, %r5, %r4
	std %r5, 712(%r3)
	ld %r5, 720(%r3)
	addze %r5, %r5
	std %r5, 720(%r3)
	li %r12, 0
	ld %r4, 3888(%r3)
	ld %r5, 688(%r3)
	subfc %r5, %r4, %r5
	std %r5, 688(%r3)
	ld %r4, 3896(%r3)
	ld %r5, 696(%r3)
	subfe %r5, %r4, %r5
	std %r5, 696(%r3)
	ld %r4, 3904(%r3)
	ld %r5, 704(%r3)
	subfe %r5, %r4, %r5
	std %r5, 704(%r3)
	ld %r4, 3912(%r3)
	ld %r5, 712(%r3)
	subfe %r5, %r4, %r5
	std %r5, 712(%r3)
	ld %r5, 720(%r3)
	subfe %r5, %r12, %r5
	std %r5, 720(%r3)
	ld %r4, 720(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3888(%r3)
	and %r4, %r4, %r8
	ld %r5, 688(%r3)
	addc %r5, %r5, %r4
	std %r5, 688(%r3)
	ld %r4, 3896(%r3)
	and %r4, %r4, %r8
	ld %r5, 696(%r3)
	adde %r5, %r5, %r4
	std %r5, 696(%r3)
	ld %r4, 3904(%r3)
	and %r4, %r4, %r8
	ld %r5, 704(%r3)
	adde %r5, %r5, %r4
	std %r5, 704(%r3)
	ld %r4, 3912(%r3)
	and %r4, %r4, %r8
	ld %r5, 712(%r3)
	adde %r5, %r5, %r4
	std %r5, 712(%r3)
	ld %r5, 720(%r3)
	addze %r5, %r5
	std %r5, 720(%r3)
	ld %r4, 640(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	ld %r4, 688(%r3)
	ld %r5, 3888(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfc %r4, %r4, %r5
	std %r4, 688(%r3)
	ld %r4, 696(%r3)
	ld %r5, 3896(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 696(%r3)
	ld %r4, 704(%r3)
	ld %r5, 3904(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 704(%r3)
	ld %r4, 712(%r3)
	ld %r5, 3912(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 712(%r3)
	ld %r0, 3928(%r3)
	mtlr %r0
	blr

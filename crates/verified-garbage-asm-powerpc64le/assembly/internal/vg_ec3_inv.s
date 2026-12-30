// The functions of `src/internal/vg_ec3_inv.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec3_inv:
	mflr %r0
	std %r0, 3976(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 4088(%r3)
	li %r31, 40
	ld %r4, 3944(%r3)
	std %r4, 472(%r3)
	ld %r4, 3952(%r3)
	std %r4, 480(%r3)
	ld %r4, 3960(%r3)
	std %r4, 488(%r3)
	li %r4, 0
	std %r4, 496(%r3)
	li %r4, 0
	std %r4, 528(%r3)
	li %r4, 0
	std %r4, 536(%r3)
	li %r4, 0
	std %r4, 544(%r3)
	li %r4, 0
	std %r4, 552(%r3)
	li %r4, 0
	std %r4, 560(%r3)
	li %r4, 0
	std %r4, 568(%r3)
	li %r4, 0
	std %r4, 576(%r3)
	li %r4, 0
	std %r4, 584(%r3)
	li %r4, 0
	std %r4, 592(%r3)
	li %r4, 1
	std %r4, 568(%r3)
20:
	ld %r4, 472(%r3)
	std %r4, 4040(%r3)
	ld %r4, 504(%r3)
	std %r4, 4048(%r3)
	bl {vg_ec_inv_divsteps}
	addi %r9, %r3, 0
	addi %r10, %r3, 0
	bl {vg_ec3_inv_lin}
	ld %r4, 3904(%r3)
	ld %r0, 3912(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 600(%r3)
	ld %r4, 3912(%r3)
	ld %r0, 3920(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 608(%r3)
	ld %r4, 3920(%r3)
	ld %r0, 3928(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 616(%r3)
	ld %r4, 3928(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 624(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 0
	bl {vg_ec3_inv_lin}
	ld %r4, 3904(%r3)
	ld %r0, 3912(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 632(%r3)
	ld %r4, 3912(%r3)
	ld %r0, 3920(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 640(%r3)
	ld %r4, 3920(%r3)
	ld %r0, 3928(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 648(%r3)
	ld %r4, 3928(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 656(%r3)
	ld %r4, 600(%r3)
	std %r4, 472(%r3)
	ld %r4, 608(%r3)
	std %r4, 480(%r3)
	ld %r4, 616(%r3)
	std %r4, 488(%r3)
	ld %r4, 624(%r3)
	std %r4, 496(%r3)
	ld %r4, 632(%r3)
	std %r4, 504(%r3)
	ld %r4, 640(%r3)
	std %r4, 512(%r3)
	ld %r4, 648(%r3)
	std %r4, 520(%r3)
	ld %r4, 656(%r3)
	std %r4, 528(%r3)
	addi %r9, %r3, 0
	addi %r10, %r3, 64
	bl {vg_ec3_inv_lin}
	bl {vg_ec3_inv_mred}
	ld %r4, 3912(%r3)
	std %r4, 600(%r3)
	ld %r4, 3920(%r3)
	std %r4, 608(%r3)
	ld %r4, 3928(%r3)
	std %r4, 616(%r3)
	ld %r4, 3936(%r3)
	std %r4, 624(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 64
	bl {vg_ec3_inv_lin}
	bl {vg_ec3_inv_mred}
	ld %r4, 3912(%r3)
	std %r4, 568(%r3)
	ld %r4, 3920(%r3)
	std %r4, 576(%r3)
	ld %r4, 3928(%r3)
	std %r4, 584(%r3)
	ld %r4, 3936(%r3)
	std %r4, 592(%r3)
	ld %r4, 600(%r3)
	std %r4, 536(%r3)
	ld %r4, 608(%r3)
	std %r4, 544(%r3)
	ld %r4, 616(%r3)
	std %r4, 552(%r3)
	ld %r4, 624(%r3)
	std %r4, 560(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 560(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3944(%r3)
	and %r4, %r4, %r8
	ld %r5, 536(%r3)
	addc %r5, %r5, %r4
	std %r5, 536(%r3)
	ld %r4, 3952(%r3)
	and %r4, %r4, %r8
	ld %r5, 544(%r3)
	adde %r5, %r5, %r4
	std %r5, 544(%r3)
	ld %r4, 3960(%r3)
	and %r4, %r4, %r8
	ld %r5, 552(%r3)
	adde %r5, %r5, %r4
	std %r5, 552(%r3)
	ld %r5, 560(%r3)
	addze %r5, %r5
	std %r5, 560(%r3)
	li %r12, 0
	ld %r4, 3944(%r3)
	ld %r5, 536(%r3)
	subfc %r5, %r4, %r5
	std %r5, 536(%r3)
	ld %r4, 3952(%r3)
	ld %r5, 544(%r3)
	subfe %r5, %r4, %r5
	std %r5, 544(%r3)
	ld %r4, 3960(%r3)
	ld %r5, 552(%r3)
	subfe %r5, %r4, %r5
	std %r5, 552(%r3)
	ld %r5, 560(%r3)
	subfe %r5, %r12, %r5
	std %r5, 560(%r3)
	ld %r4, 560(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3944(%r3)
	and %r4, %r4, %r8
	ld %r5, 536(%r3)
	addc %r5, %r5, %r4
	std %r5, 536(%r3)
	ld %r4, 3952(%r3)
	and %r4, %r4, %r8
	ld %r5, 544(%r3)
	adde %r5, %r5, %r4
	std %r5, 544(%r3)
	ld %r4, 3960(%r3)
	and %r4, %r4, %r8
	ld %r5, 552(%r3)
	adde %r5, %r5, %r4
	std %r5, 552(%r3)
	ld %r5, 560(%r3)
	addze %r5, %r5
	std %r5, 560(%r3)
	ld %r4, 496(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	ld %r4, 536(%r3)
	ld %r5, 3944(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfc %r4, %r4, %r5
	std %r4, 536(%r3)
	ld %r4, 544(%r3)
	ld %r5, 3952(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 544(%r3)
	ld %r4, 552(%r3)
	ld %r5, 3960(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 552(%r3)
	ld %r0, 3976(%r3)
	mtlr %r0
	blr

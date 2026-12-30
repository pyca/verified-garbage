// The functions of `src/internal/vg_ec5_inv.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec5_inv:
	mflr %r0
	std %r0, 3880(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 4088(%r3)
	li %r31, 52
	ld %r4, 3832(%r3)
	std %r4, 744(%r3)
	ld %r4, 3840(%r3)
	std %r4, 752(%r3)
	ld %r4, 3848(%r3)
	std %r4, 760(%r3)
	ld %r4, 3856(%r3)
	std %r4, 768(%r3)
	ld %r4, 3864(%r3)
	std %r4, 776(%r3)
	li %r4, 0
	std %r4, 784(%r3)
	li %r4, 0
	std %r4, 832(%r3)
	li %r4, 0
	std %r4, 840(%r3)
	li %r4, 0
	std %r4, 848(%r3)
	li %r4, 0
	std %r4, 856(%r3)
	li %r4, 0
	std %r4, 864(%r3)
	li %r4, 0
	std %r4, 872(%r3)
	li %r4, 0
	std %r4, 880(%r3)
	li %r4, 0
	std %r4, 888(%r3)
	li %r4, 0
	std %r4, 896(%r3)
	li %r4, 0
	std %r4, 904(%r3)
	li %r4, 0
	std %r4, 912(%r3)
	li %r4, 0
	std %r4, 920(%r3)
	li %r4, 0
	std %r4, 928(%r3)
	li %r4, 1
	std %r4, 888(%r3)
20:
	ld %r4, 744(%r3)
	std %r4, 4040(%r3)
	ld %r4, 792(%r3)
	std %r4, 4048(%r3)
	bl {vg_ec_inv_divsteps}
	addi %r9, %r3, 0
	addi %r10, %r3, 0
	bl {vg_ec5_inv_lin}
	ld %r4, 3776(%r3)
	ld %r0, 3784(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 936(%r3)
	ld %r4, 3784(%r3)
	ld %r0, 3792(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 944(%r3)
	ld %r4, 3792(%r3)
	ld %r0, 3800(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 952(%r3)
	ld %r4, 3800(%r3)
	ld %r0, 3808(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 960(%r3)
	ld %r4, 3808(%r3)
	ld %r0, 3816(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 968(%r3)
	ld %r4, 3816(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 976(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 0
	bl {vg_ec5_inv_lin}
	ld %r4, 3776(%r3)
	ld %r0, 3784(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 984(%r3)
	ld %r4, 3784(%r3)
	ld %r0, 3792(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 992(%r3)
	ld %r4, 3792(%r3)
	ld %r0, 3800(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1000(%r3)
	ld %r4, 3800(%r3)
	ld %r0, 3808(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1008(%r3)
	ld %r4, 3808(%r3)
	ld %r0, 3816(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1016(%r3)
	ld %r4, 3816(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1024(%r3)
	ld %r4, 936(%r3)
	std %r4, 744(%r3)
	ld %r4, 944(%r3)
	std %r4, 752(%r3)
	ld %r4, 952(%r3)
	std %r4, 760(%r3)
	ld %r4, 960(%r3)
	std %r4, 768(%r3)
	ld %r4, 968(%r3)
	std %r4, 776(%r3)
	ld %r4, 976(%r3)
	std %r4, 784(%r3)
	ld %r4, 984(%r3)
	std %r4, 792(%r3)
	ld %r4, 992(%r3)
	std %r4, 800(%r3)
	ld %r4, 1000(%r3)
	std %r4, 808(%r3)
	ld %r4, 1008(%r3)
	std %r4, 816(%r3)
	ld %r4, 1016(%r3)
	std %r4, 824(%r3)
	ld %r4, 1024(%r3)
	std %r4, 832(%r3)
	addi %r9, %r3, 0
	addi %r10, %r3, 96
	bl {vg_ec5_inv_lin}
	bl {vg_ec5_inv_mred}
	ld %r4, 3784(%r3)
	std %r4, 936(%r3)
	ld %r4, 3792(%r3)
	std %r4, 944(%r3)
	ld %r4, 3800(%r3)
	std %r4, 952(%r3)
	ld %r4, 3808(%r3)
	std %r4, 960(%r3)
	ld %r4, 3816(%r3)
	std %r4, 968(%r3)
	ld %r4, 3824(%r3)
	std %r4, 976(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 96
	bl {vg_ec5_inv_lin}
	bl {vg_ec5_inv_mred}
	ld %r4, 3784(%r3)
	std %r4, 888(%r3)
	ld %r4, 3792(%r3)
	std %r4, 896(%r3)
	ld %r4, 3800(%r3)
	std %r4, 904(%r3)
	ld %r4, 3808(%r3)
	std %r4, 912(%r3)
	ld %r4, 3816(%r3)
	std %r4, 920(%r3)
	ld %r4, 3824(%r3)
	std %r4, 928(%r3)
	ld %r4, 936(%r3)
	std %r4, 840(%r3)
	ld %r4, 944(%r3)
	std %r4, 848(%r3)
	ld %r4, 952(%r3)
	std %r4, 856(%r3)
	ld %r4, 960(%r3)
	std %r4, 864(%r3)
	ld %r4, 968(%r3)
	std %r4, 872(%r3)
	ld %r4, 976(%r3)
	std %r4, 880(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 880(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3832(%r3)
	and %r4, %r4, %r8
	ld %r5, 840(%r3)
	addc %r5, %r5, %r4
	std %r5, 840(%r3)
	ld %r4, 3840(%r3)
	and %r4, %r4, %r8
	ld %r5, 848(%r3)
	adde %r5, %r5, %r4
	std %r5, 848(%r3)
	ld %r4, 3848(%r3)
	and %r4, %r4, %r8
	ld %r5, 856(%r3)
	adde %r5, %r5, %r4
	std %r5, 856(%r3)
	ld %r4, 3856(%r3)
	and %r4, %r4, %r8
	ld %r5, 864(%r3)
	adde %r5, %r5, %r4
	std %r5, 864(%r3)
	ld %r4, 3864(%r3)
	and %r4, %r4, %r8
	ld %r5, 872(%r3)
	adde %r5, %r5, %r4
	std %r5, 872(%r3)
	ld %r5, 880(%r3)
	addze %r5, %r5
	std %r5, 880(%r3)
	li %r12, 0
	ld %r4, 3832(%r3)
	ld %r5, 840(%r3)
	subfc %r5, %r4, %r5
	std %r5, 840(%r3)
	ld %r4, 3840(%r3)
	ld %r5, 848(%r3)
	subfe %r5, %r4, %r5
	std %r5, 848(%r3)
	ld %r4, 3848(%r3)
	ld %r5, 856(%r3)
	subfe %r5, %r4, %r5
	std %r5, 856(%r3)
	ld %r4, 3856(%r3)
	ld %r5, 864(%r3)
	subfe %r5, %r4, %r5
	std %r5, 864(%r3)
	ld %r4, 3864(%r3)
	ld %r5, 872(%r3)
	subfe %r5, %r4, %r5
	std %r5, 872(%r3)
	ld %r5, 880(%r3)
	subfe %r5, %r12, %r5
	std %r5, 880(%r3)
	ld %r4, 880(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3832(%r3)
	and %r4, %r4, %r8
	ld %r5, 840(%r3)
	addc %r5, %r5, %r4
	std %r5, 840(%r3)
	ld %r4, 3840(%r3)
	and %r4, %r4, %r8
	ld %r5, 848(%r3)
	adde %r5, %r5, %r4
	std %r5, 848(%r3)
	ld %r4, 3848(%r3)
	and %r4, %r4, %r8
	ld %r5, 856(%r3)
	adde %r5, %r5, %r4
	std %r5, 856(%r3)
	ld %r4, 3856(%r3)
	and %r4, %r4, %r8
	ld %r5, 864(%r3)
	adde %r5, %r5, %r4
	std %r5, 864(%r3)
	ld %r4, 3864(%r3)
	and %r4, %r4, %r8
	ld %r5, 872(%r3)
	adde %r5, %r5, %r4
	std %r5, 872(%r3)
	ld %r5, 880(%r3)
	addze %r5, %r5
	std %r5, 880(%r3)
	ld %r4, 784(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	ld %r4, 840(%r3)
	ld %r5, 3832(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfc %r4, %r4, %r5
	std %r4, 840(%r3)
	ld %r4, 848(%r3)
	ld %r5, 3840(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 848(%r3)
	ld %r4, 856(%r3)
	ld %r5, 3848(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 856(%r3)
	ld %r4, 864(%r3)
	ld %r5, 3856(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 864(%r3)
	ld %r4, 872(%r3)
	ld %r5, 3864(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 872(%r3)
	ld %r0, 3880(%r3)
	mtlr %r0
	blr

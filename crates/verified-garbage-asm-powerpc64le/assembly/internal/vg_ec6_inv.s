// The functions of `src/internal/vg_ec6_inv.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec6_inv:
	mflr %r0
	std %r0, 3832(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 4088(%r3)
	li %r31, 60
	ld %r4, 3776(%r3)
	std %r4, 880(%r3)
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
	li %r4, 0
	std %r4, 928(%r3)
	li %r4, 0
	std %r4, 984(%r3)
	li %r4, 0
	std %r4, 992(%r3)
	li %r4, 0
	std %r4, 1000(%r3)
	li %r4, 0
	std %r4, 1008(%r3)
	li %r4, 0
	std %r4, 1016(%r3)
	li %r4, 0
	std %r4, 1024(%r3)
	li %r4, 0
	std %r4, 1032(%r3)
	li %r4, 0
	std %r4, 1040(%r3)
	li %r4, 0
	std %r4, 1048(%r3)
	li %r4, 0
	std %r4, 1056(%r3)
	li %r4, 0
	std %r4, 1064(%r3)
	li %r4, 0
	std %r4, 1072(%r3)
	li %r4, 0
	std %r4, 1080(%r3)
	li %r4, 0
	std %r4, 1088(%r3)
	li %r4, 0
	std %r4, 1096(%r3)
	li %r4, 1
	std %r4, 1048(%r3)
20:
	ld %r4, 880(%r3)
	std %r4, 4040(%r3)
	ld %r4, 936(%r3)
	std %r4, 4048(%r3)
	bl {vg_ec_inv_divsteps}
	addi %r9, %r3, 0
	addi %r10, %r3, 0
	bl {vg_ec6_inv_lin}
	ld %r4, 3712(%r3)
	ld %r0, 3720(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1104(%r3)
	ld %r4, 3720(%r3)
	ld %r0, 3728(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1112(%r3)
	ld %r4, 3728(%r3)
	ld %r0, 3736(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1120(%r3)
	ld %r4, 3736(%r3)
	ld %r0, 3744(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1128(%r3)
	ld %r4, 3744(%r3)
	ld %r0, 3752(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1136(%r3)
	ld %r4, 3752(%r3)
	ld %r0, 3760(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1144(%r3)
	ld %r4, 3760(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1152(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 0
	bl {vg_ec6_inv_lin}
	ld %r4, 3712(%r3)
	ld %r0, 3720(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1160(%r3)
	ld %r4, 3720(%r3)
	ld %r0, 3728(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1168(%r3)
	ld %r4, 3728(%r3)
	ld %r0, 3736(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1176(%r3)
	ld %r4, 3736(%r3)
	ld %r0, 3744(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1184(%r3)
	ld %r4, 3744(%r3)
	ld %r0, 3752(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1192(%r3)
	ld %r4, 3752(%r3)
	ld %r0, 3760(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1200(%r3)
	ld %r4, 3760(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1208(%r3)
	ld %r4, 1104(%r3)
	std %r4, 880(%r3)
	ld %r4, 1112(%r3)
	std %r4, 888(%r3)
	ld %r4, 1120(%r3)
	std %r4, 896(%r3)
	ld %r4, 1128(%r3)
	std %r4, 904(%r3)
	ld %r4, 1136(%r3)
	std %r4, 912(%r3)
	ld %r4, 1144(%r3)
	std %r4, 920(%r3)
	ld %r4, 1152(%r3)
	std %r4, 928(%r3)
	ld %r4, 1160(%r3)
	std %r4, 936(%r3)
	ld %r4, 1168(%r3)
	std %r4, 944(%r3)
	ld %r4, 1176(%r3)
	std %r4, 952(%r3)
	ld %r4, 1184(%r3)
	std %r4, 960(%r3)
	ld %r4, 1192(%r3)
	std %r4, 968(%r3)
	ld %r4, 1200(%r3)
	std %r4, 976(%r3)
	ld %r4, 1208(%r3)
	std %r4, 984(%r3)
	addi %r9, %r3, 0
	addi %r10, %r3, 112
	bl {vg_ec6_inv_lin}
	bl {vg_ec6_inv_mred}
	ld %r4, 3720(%r3)
	std %r4, 1104(%r3)
	ld %r4, 3728(%r3)
	std %r4, 1112(%r3)
	ld %r4, 3736(%r3)
	std %r4, 1120(%r3)
	ld %r4, 3744(%r3)
	std %r4, 1128(%r3)
	ld %r4, 3752(%r3)
	std %r4, 1136(%r3)
	ld %r4, 3760(%r3)
	std %r4, 1144(%r3)
	ld %r4, 3768(%r3)
	std %r4, 1152(%r3)
	addi %r9, %r3, 16
	addi %r10, %r3, 112
	bl {vg_ec6_inv_lin}
	bl {vg_ec6_inv_mred}
	ld %r4, 3720(%r3)
	std %r4, 1048(%r3)
	ld %r4, 3728(%r3)
	std %r4, 1056(%r3)
	ld %r4, 3736(%r3)
	std %r4, 1064(%r3)
	ld %r4, 3744(%r3)
	std %r4, 1072(%r3)
	ld %r4, 3752(%r3)
	std %r4, 1080(%r3)
	ld %r4, 3760(%r3)
	std %r4, 1088(%r3)
	ld %r4, 3768(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	std %r4, 992(%r3)
	ld %r4, 1112(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1016(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1024(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1032(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1040(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 1040(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3776(%r3)
	and %r4, %r4, %r8
	ld %r5, 992(%r3)
	addc %r5, %r5, %r4
	std %r5, 992(%r3)
	ld %r4, 3784(%r3)
	and %r4, %r4, %r8
	ld %r5, 1000(%r3)
	adde %r5, %r5, %r4
	std %r5, 1000(%r3)
	ld %r4, 3792(%r3)
	and %r4, %r4, %r8
	ld %r5, 1008(%r3)
	adde %r5, %r5, %r4
	std %r5, 1008(%r3)
	ld %r4, 3800(%r3)
	and %r4, %r4, %r8
	ld %r5, 1016(%r3)
	adde %r5, %r5, %r4
	std %r5, 1016(%r3)
	ld %r4, 3808(%r3)
	and %r4, %r4, %r8
	ld %r5, 1024(%r3)
	adde %r5, %r5, %r4
	std %r5, 1024(%r3)
	ld %r4, 3816(%r3)
	and %r4, %r4, %r8
	ld %r5, 1032(%r3)
	adde %r5, %r5, %r4
	std %r5, 1032(%r3)
	ld %r5, 1040(%r3)
	addze %r5, %r5
	std %r5, 1040(%r3)
	li %r12, 0
	ld %r4, 3776(%r3)
	ld %r5, 992(%r3)
	subfc %r5, %r4, %r5
	std %r5, 992(%r3)
	ld %r4, 3784(%r3)
	ld %r5, 1000(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1000(%r3)
	ld %r4, 3792(%r3)
	ld %r5, 1008(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1008(%r3)
	ld %r4, 3800(%r3)
	ld %r5, 1016(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1016(%r3)
	ld %r4, 3808(%r3)
	ld %r5, 1024(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1024(%r3)
	ld %r4, 3816(%r3)
	ld %r5, 1032(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1032(%r3)
	ld %r5, 1040(%r3)
	subfe %r5, %r12, %r5
	std %r5, 1040(%r3)
	ld %r4, 1040(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 3776(%r3)
	and %r4, %r4, %r8
	ld %r5, 992(%r3)
	addc %r5, %r5, %r4
	std %r5, 992(%r3)
	ld %r4, 3784(%r3)
	and %r4, %r4, %r8
	ld %r5, 1000(%r3)
	adde %r5, %r5, %r4
	std %r5, 1000(%r3)
	ld %r4, 3792(%r3)
	and %r4, %r4, %r8
	ld %r5, 1008(%r3)
	adde %r5, %r5, %r4
	std %r5, 1008(%r3)
	ld %r4, 3800(%r3)
	and %r4, %r4, %r8
	ld %r5, 1016(%r3)
	adde %r5, %r5, %r4
	std %r5, 1016(%r3)
	ld %r4, 3808(%r3)
	and %r4, %r4, %r8
	ld %r5, 1024(%r3)
	adde %r5, %r5, %r4
	std %r5, 1024(%r3)
	ld %r4, 3816(%r3)
	and %r4, %r4, %r8
	ld %r5, 1032(%r3)
	adde %r5, %r5, %r4
	std %r5, 1032(%r3)
	ld %r5, 1040(%r3)
	addze %r5, %r5
	std %r5, 1040(%r3)
	ld %r4, 928(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	ld %r4, 992(%r3)
	ld %r5, 3776(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfc %r4, %r4, %r5
	std %r4, 992(%r3)
	ld %r4, 1000(%r3)
	ld %r5, 3784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1000(%r3)
	ld %r4, 1008(%r3)
	ld %r5, 3792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1008(%r3)
	ld %r4, 1016(%r3)
	ld %r5, 3800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1016(%r3)
	ld %r4, 1024(%r3)
	ld %r5, 3808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1024(%r3)
	ld %r4, 1032(%r3)
	ld %r5, 3816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r5, %r5, %r4
	and %r4, %r4, %r6
	subfe %r4, %r4, %r5
	std %r4, 1032(%r3)
	ld %r0, 3832(%r3)
	mtlr %r0
	blr

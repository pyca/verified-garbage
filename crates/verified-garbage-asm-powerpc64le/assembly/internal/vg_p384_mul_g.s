// The functions of `src/internal/vg_p384_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	ld %r4, 1696(%r3)
	std %r4, 880(%r3)
	ld %r4, 1704(%r3)
	std %r4, 888(%r3)
	ld %r4, 1712(%r3)
	std %r4, 896(%r3)
	ld %r4, 1720(%r3)
	std %r4, 904(%r3)
	ld %r4, 1728(%r3)
	std %r4, 912(%r3)
	ld %r4, 1736(%r3)
	std %r4, 920(%r3)
	li %r11, 0
	std %r11, 928(%r3)
	addi %r4, %r3, 1504
	addi %r7, %r3, 112
	ld %r11, 880(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 160(%r3)
	ld %r11, 888(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 168(%r3)
	ld %r11, 896(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 176(%r3)
	ld %r11, 904(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 184(%r3)
	ld %r11, 912(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 192(%r3)
	ld %r11, 920(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 200(%r3)
	ld %r11, 928(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 880(%r3)
	ld %r12, 160(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 888(%r3)
	ld %r12, 168(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 896(%r3)
	ld %r12, 176(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 904(%r3)
	ld %r12, 184(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 912(%r3)
	ld %r12, 192(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 920(%r3)
	ld %r12, 200(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	lis %r11, -26211
	ori %r11, %r11, 27462
	stw %r11, 880(%r3)
	lis %r11, -30327
	ori %r11, %r11, 62282
	stw %r11, 884(%r3)
	lis %r11, -9305
	ori %r11, %r11, 44098
	stw %r11, 888(%r3)
	lis %r11, 21490
	ori %r11, %r11, 63782
	stw %r11, 892(%r3)
	lis %r11, 1508
	ori %r11, %r11, 26896
	stw %r11, 896(%r3)
	lis %r11, 7246
	ori %r11, %r11, 22847
	stw %r11, 900(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 904(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 908(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 912(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 916(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 920(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 924(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 928(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 932(%r3)
	ld %r11, 1504(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1512(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1520(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1528(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1536(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1544(%r3)
	ld %r12, 920(%r3)
	adde %r11, %r11, %r12
	std %r11, 1496(%r3)
	ld %r11, 928(%r3)
	addze %r11, %r11
	std %r11, 1504(%r3)
	li %r31, 56
20:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1456(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 5632(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 5633(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 5634(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 5635(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 5636(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 5637(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 5638(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 5639(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r31, 31
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 5641(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5639(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5637(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5635(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5633(%r4)
	add %r9, %r9, %r5
	lbz %r10, 5643(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 3072
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
21:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 21b
	li %r4, 1024
	stxvd2x 32, %r3, %r4
	li %r4, 1040
	stxvd2x 33, %r3, %r4
	li %r4, 1056
	stxvd2x 34, %r3, %r4
	li %r4, 1072
	stxvd2x 35, %r3, %r4
	li %r4, 1088
	stxvd2x 36, %r3, %r4
	li %r4, 1104
	stxvd2x 37, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1120(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1124(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1132(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1156(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1160(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1164(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1072(%r3)
	ld %r5, 1120(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 1128(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 1136(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 1144(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	ld %r4, 1120(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1120(%r3)
	ld %r4, 1128(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1128(%r3)
	ld %r4, 1136(%r3)
	ld %r5, 224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1136(%r3)
	ld %r4, 1144(%r3)
	ld %r5, 232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	ld %r4, 1152(%r3)
	ld %r5, 240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1152(%r3)
	ld %r4, 1160(%r3)
	ld %r5, 248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1160(%r3)
	li %r4, 880
	li %r5, 208
	li %r6, 1072
	bl {vg_p384_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 5643(%r4)
	addi %r10, %r4, -1
	ld %r4, 1072(%r3)
	ld %r5, 880(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 888(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 896(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 904(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 912(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 920(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	ld %r4, 1024(%r3)
	std %r4, 736(%r3)
	ld %r4, 1032(%r3)
	std %r4, 744(%r3)
	ld %r4, 1040(%r3)
	std %r4, 752(%r3)
	ld %r4, 1048(%r3)
	std %r4, 760(%r3)
	ld %r4, 1056(%r3)
	std %r4, 768(%r3)
	ld %r4, 1064(%r3)
	std %r4, 776(%r3)
	ld %r4, 1072(%r3)
	std %r4, 784(%r3)
	ld %r4, 1080(%r3)
	std %r4, 792(%r3)
	ld %r4, 1088(%r3)
	std %r4, 800(%r3)
	ld %r4, 1096(%r3)
	std %r4, 808(%r3)
	ld %r4, 1104(%r3)
	std %r4, 816(%r3)
	ld %r4, 1112(%r3)
	std %r4, 824(%r3)
	ld %r4, 1120(%r3)
	std %r4, 832(%r3)
	ld %r4, 1128(%r3)
	std %r4, 840(%r3)
	ld %r4, 1136(%r3)
	std %r4, 848(%r3)
	ld %r4, 1144(%r3)
	std %r4, 856(%r3)
	ld %r4, 1152(%r3)
	std %r4, 864(%r3)
	ld %r4, 1160(%r3)
	std %r4, 872(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1440(%r3)
	ld %r4, 1160(%r3)
	std %r4, 1448(%r3)
22:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 5641(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5639(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5637(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5635(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5633(%r4)
	add %r9, %r9, %r5
	lbz %r10, 5643(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 3072
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
23:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 1024
	stxvd2x 32, %r3, %r4
	li %r4, 1040
	stxvd2x 33, %r3, %r4
	li %r4, 1056
	stxvd2x 34, %r3, %r4
	li %r4, 1072
	stxvd2x 35, %r3, %r4
	li %r4, 1088
	stxvd2x 36, %r3, %r4
	li %r4, 1104
	stxvd2x 37, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1120(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1124(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1132(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1156(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1160(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1164(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1072(%r3)
	ld %r5, 1120(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 1128(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 1136(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 1144(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	ld %r4, 1120(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1120(%r3)
	ld %r4, 1128(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1128(%r3)
	ld %r4, 1136(%r3)
	ld %r5, 224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1136(%r3)
	ld %r4, 1144(%r3)
	ld %r5, 232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	ld %r4, 1152(%r3)
	ld %r5, 240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1152(%r3)
	ld %r4, 1160(%r3)
	ld %r5, 248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1160(%r3)
	li %r4, 880
	li %r5, 208
	li %r6, 1072
	bl {vg_p384_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 5643(%r4)
	addi %r10, %r4, -1
	ld %r4, 1072(%r3)
	ld %r5, 880(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 888(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 896(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 904(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 912(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 920(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	li %r4, 1168
	li %r5, 1024
	li %r6, 832
	bl {vg_p384_mul_mod_p}
	li %r4, 1216
	li %r5, 1072
	li %r6, 1408
	bl {vg_p384_mul_mod_p}
	li %r4, 1168
	li %r5, 1168
	li %r6, 736
	bl {vg_p384_sub_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 784
	bl {vg_p384_sub_mod_p}
	li %r4, 1264
	li %r5, 1168
	li %r6, 1168
	bl {vg_p384_mul_mod_p}
	li %r4, 1312
	li %r5, 1168
	li %r6, 1264
	bl {vg_p384_mul_mod_p}
	li %r4, 1360
	li %r5, 736
	li %r6, 1264
	bl {vg_p384_mul_mod_p}
	li %r4, 976
	li %r5, 832
	li %r6, 1264
	bl {vg_p384_mul_mod_p}
	li %r4, 1120
	li %r5, 1408
	li %r6, 1312
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 1216
	li %r6, 1216
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_p384_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1360
	bl {vg_p384_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1360
	bl {vg_p384_sub_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 880
	bl {vg_p384_sub_mod_p}
	li %r4, 1360
	li %r5, 1216
	li %r6, 1360
	bl {vg_p384_mul_mod_p}
	li %r4, 1312
	li %r5, 784
	li %r6, 1312
	bl {vg_p384_mul_mod_p}
	li %r4, 928
	li %r5, 1360
	li %r6, 1312
	bl {vg_p384_sub_mod_p}
	ld %r4, 880(%r3)
	std %r4, 736(%r3)
	ld %r4, 888(%r3)
	std %r4, 744(%r3)
	ld %r4, 896(%r3)
	std %r4, 752(%r3)
	ld %r4, 904(%r3)
	std %r4, 760(%r3)
	ld %r4, 912(%r3)
	std %r4, 768(%r3)
	ld %r4, 920(%r3)
	std %r4, 776(%r3)
	ld %r4, 928(%r3)
	std %r4, 784(%r3)
	ld %r4, 936(%r3)
	std %r4, 792(%r3)
	ld %r4, 944(%r3)
	std %r4, 800(%r3)
	ld %r4, 952(%r3)
	std %r4, 808(%r3)
	ld %r4, 960(%r3)
	std %r4, 816(%r3)
	ld %r4, 968(%r3)
	std %r4, 824(%r3)
	ld %r4, 976(%r3)
	std %r4, 832(%r3)
	ld %r4, 984(%r3)
	std %r4, 840(%r3)
	ld %r4, 992(%r3)
	std %r4, 848(%r3)
	ld %r4, 1000(%r3)
	std %r4, 856(%r3)
	ld %r4, 1008(%r3)
	std %r4, 864(%r3)
	ld %r4, 1016(%r3)
	std %r4, 872(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1440(%r3)
	ld %r4, 1160(%r3)
	std %r4, 1448(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r4, 1168
	li %r5, 784
	li %r6, 784
	bl {vg_p384_add_mod_p}
	li %r4, 1216
	li %r5, 1168
	li %r6, 1168
	bl {vg_p384_mul_mod_p}
	li %r4, 1264
	li %r5, 1168
	li %r6, 1216
	bl {vg_p384_mul_mod_p}
	li %r4, 1312
	li %r5, 736
	li %r6, 1216
	bl {vg_p384_mul_mod_p}
	li %r4, 1360
	li %r5, 736
	li %r6, 832
	bl {vg_p384_sub_mod_p}
	li %r4, 880
	li %r5, 736
	li %r6, 832
	bl {vg_p384_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 880
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 1360
	li %r6, 1360
	bl {vg_p384_add_mod_p}
	li %r4, 1360
	li %r5, 880
	li %r6, 1360
	bl {vg_p384_add_mod_p}
	li %r4, 976
	li %r5, 1216
	li %r6, 832
	bl {vg_p384_mul_mod_p}
	li %r4, 1120
	li %r5, 1264
	li %r6, 1408
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 1360
	li %r6, 1360
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_p384_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_p384_sub_mod_p}
	li %r4, 1312
	li %r5, 1312
	li %r6, 880
	bl {vg_p384_sub_mod_p}
	li %r4, 1312
	li %r5, 1360
	li %r6, 1312
	bl {vg_p384_mul_mod_p}
	li %r4, 1264
	li %r5, 1264
	li %r6, 784
	bl {vg_p384_mul_mod_p}
	li %r4, 928
	li %r5, 1312
	li %r6, 1264
	bl {vg_p384_sub_mod_p}
	ld %r4, 880(%r3)
	std %r4, 736(%r3)
	ld %r4, 888(%r3)
	std %r4, 744(%r3)
	ld %r4, 896(%r3)
	std %r4, 752(%r3)
	ld %r4, 904(%r3)
	std %r4, 760(%r3)
	ld %r4, 912(%r3)
	std %r4, 768(%r3)
	ld %r4, 920(%r3)
	std %r4, 776(%r3)
	ld %r4, 928(%r3)
	std %r4, 784(%r3)
	ld %r4, 936(%r3)
	std %r4, 792(%r3)
	ld %r4, 944(%r3)
	std %r4, 800(%r3)
	ld %r4, 952(%r3)
	std %r4, 808(%r3)
	ld %r4, 960(%r3)
	std %r4, 816(%r3)
	ld %r4, 968(%r3)
	std %r4, 824(%r3)
	ld %r4, 976(%r3)
	std %r4, 832(%r3)
	ld %r4, 984(%r3)
	std %r4, 840(%r3)
	ld %r4, 992(%r3)
	std %r4, 848(%r3)
	ld %r4, 1000(%r3)
	std %r4, 856(%r3)
	ld %r4, 1008(%r3)
	std %r4, 864(%r3)
	ld %r4, 1016(%r3)
	std %r4, 872(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1440(%r3)
	ld %r4, 1160(%r3)
	std %r4, 1448(%r3)
	li %r31, 32
24:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 5640(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5638(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5636(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5634(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 5632(%r4)
	add %r9, %r9, %r5
	lbz %r10, 5642(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 3072
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
25:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 25b
	li %r4, 1024
	stxvd2x 32, %r3, %r4
	li %r4, 1040
	stxvd2x 33, %r3, %r4
	li %r4, 1056
	stxvd2x 34, %r3, %r4
	li %r4, 1072
	stxvd2x 35, %r3, %r4
	li %r4, 1088
	stxvd2x 36, %r3, %r4
	li %r4, 1104
	stxvd2x 37, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1120(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1124(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1132(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1156(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1160(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1164(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1072(%r3)
	ld %r5, 1120(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 1128(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 1136(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 1144(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	ld %r4, 1120(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1120(%r3)
	ld %r4, 1128(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1128(%r3)
	ld %r4, 1136(%r3)
	ld %r5, 224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1136(%r3)
	ld %r4, 1144(%r3)
	ld %r5, 232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	ld %r4, 1152(%r3)
	ld %r5, 240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1152(%r3)
	ld %r4, 1160(%r3)
	ld %r5, 248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1160(%r3)
	li %r4, 880
	li %r5, 208
	li %r6, 1072
	bl {vg_p384_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 5642(%r4)
	addi %r10, %r4, -1
	ld %r4, 1072(%r3)
	ld %r5, 880(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 888(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 896(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 904(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 912(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 920(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	li %r4, 1168
	li %r5, 1024
	li %r6, 832
	bl {vg_p384_mul_mod_p}
	li %r4, 1216
	li %r5, 1072
	li %r6, 1408
	bl {vg_p384_mul_mod_p}
	li %r4, 1168
	li %r5, 1168
	li %r6, 736
	bl {vg_p384_sub_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 784
	bl {vg_p384_sub_mod_p}
	li %r4, 1264
	li %r5, 1168
	li %r6, 1168
	bl {vg_p384_mul_mod_p}
	li %r4, 1312
	li %r5, 1168
	li %r6, 1264
	bl {vg_p384_mul_mod_p}
	li %r4, 1360
	li %r5, 736
	li %r6, 1264
	bl {vg_p384_mul_mod_p}
	li %r4, 976
	li %r5, 832
	li %r6, 1264
	bl {vg_p384_mul_mod_p}
	li %r4, 1120
	li %r5, 1408
	li %r6, 1312
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 1216
	li %r6, 1216
	bl {vg_p384_mul_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1312
	bl {vg_p384_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1360
	bl {vg_p384_sub_mod_p}
	li %r4, 880
	li %r5, 880
	li %r6, 1360
	bl {vg_p384_sub_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 880
	bl {vg_p384_sub_mod_p}
	li %r4, 1360
	li %r5, 1216
	li %r6, 1360
	bl {vg_p384_mul_mod_p}
	li %r4, 1312
	li %r5, 784
	li %r6, 1312
	bl {vg_p384_mul_mod_p}
	li %r4, 928
	li %r5, 1360
	li %r6, 1312
	bl {vg_p384_sub_mod_p}
	ld %r4, 880(%r3)
	std %r4, 736(%r3)
	ld %r4, 888(%r3)
	std %r4, 744(%r3)
	ld %r4, 896(%r3)
	std %r4, 752(%r3)
	ld %r4, 904(%r3)
	std %r4, 760(%r3)
	ld %r4, 912(%r3)
	std %r4, 768(%r3)
	ld %r4, 920(%r3)
	std %r4, 776(%r3)
	ld %r4, 928(%r3)
	std %r4, 784(%r3)
	ld %r4, 936(%r3)
	std %r4, 792(%r3)
	ld %r4, 944(%r3)
	std %r4, 800(%r3)
	ld %r4, 952(%r3)
	std %r4, 808(%r3)
	ld %r4, 960(%r3)
	std %r4, 816(%r3)
	ld %r4, 968(%r3)
	std %r4, 824(%r3)
	ld %r4, 976(%r3)
	std %r4, 832(%r3)
	ld %r4, 984(%r3)
	std %r4, 840(%r3)
	ld %r4, 992(%r3)
	std %r4, 848(%r3)
	ld %r4, 1000(%r3)
	std %r4, 856(%r3)
	ld %r4, 1008(%r3)
	std %r4, 864(%r3)
	ld %r4, 1016(%r3)
	std %r4, 872(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1440(%r3)
	ld %r4, 1160(%r3)
	std %r4, 1448(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	li %r4, 736
	li %r5, 736
	li %r6, 1408
	bl {vg_p384_mul_mod_p}
	li %r4, 784
	li %r5, 784
	li %r6, 832
	bl {vg_p384_mul_mod_p}
	li %r4, 832
	li %r5, 832
	li %r6, 1408
	bl {vg_p384_mul_mod_p}
	ld %r5, 832(%r3)
	ld %r4, 840(%r3)
	or %r5, %r5, %r4
	ld %r4, 848(%r3)
	or %r5, %r5, %r4
	ld %r4, 856(%r3)
	or %r5, %r5, %r4
	ld %r4, 864(%r3)
	or %r5, %r5, %r4
	ld %r4, 872(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 304(%r3)
	ld %r5, 784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 312(%r3)
	ld %r5, 792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 320(%r3)
	ld %r5, 800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 328(%r3)
	ld %r5, 808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 336(%r3)
	ld %r5, 816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 344(%r3)
	ld %r5, 824(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	lis %r11, -1
	ori %r11, %r11, 64819
	stw %r11, 880(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 884(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 888(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 892(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 896(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 900(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 904(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 908(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 912(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 916(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 920(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 924(%r3)
	ld %r11, 1696(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1704(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1712(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1720(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1728(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1736(%r3)
	ld %r12, 920(%r3)
	adde %r11, %r11, %r12
	std %r11, 1496(%r3)
	ld %r5, 1456(%r3)
	ld %r4, 1464(%r3)
	or %r5, %r5, %r4
	ld %r4, 1472(%r3)
	or %r5, %r5, %r4
	ld %r4, 1480(%r3)
	or %r5, %r5, %r4
	ld %r4, 1488(%r3)
	or %r5, %r5, %r4
	ld %r4, 1496(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	lis %r11, 14358
	ori %r11, %r11, 17073
	stw %r11, 1024(%r3)
	lis %r11, -23727
	ori %r11, %r11, 44084
	stw %r11, 1028(%r3)
	lis %r11, 17728
	ori %r11, %r11, 45753
	stw %r11, 1032(%r3)
	lis %r11, -31885
	ori %r11, %r11, 26058
	stw %r11, 1036(%r3)
	lis %r11, -15468
	ori %r11, %r11, 19985
	stw %r11, 1040(%r3)
	lis %r11, 30576
	ori %r11, %r11, 65513
	stw %r11, 1044(%r3)
	lis %r11, -8737
	ori %r11, %r11, 37100
	stw %r11, 1048(%r3)
	lis %r11, -18862
	ori %r11, %r11, 8762
	stw %r11, 1052(%r3)
	lis %r11, -747
	ori %r11, %r11, 14905
	stw %r11, 1056(%r3)
	lis %r11, -13357
	ori %r11, %r11, 53062
	stw %r11, 1060(%r3)
	lis %r11, 27493
	ori %r11, %r11, 22990
	stw %r11, 1064(%r3)
	lis %r11, -8764
	ori %r11, %r11, 25063
	stw %r11, 1068(%r3)
	lis %r11, -3643
	ori %r11, %r11, 20143
	stw %r11, 1072(%r3)
	lis %r11, -5485
	ori %r11, %r11, 19386
	stw %r11, 1076(%r3)
	lis %r11, 22439
	ori %r11, %r11, 61396
	stw %r11, 1080(%r3)
	lis %r11, -3505
	ori %r11, %r11, 58625
	stw %r11, 1084(%r3)
	lis %r11, -32189
	ori %r11, %r11, 15937
	stw %r11, 1088(%r3)
	lis %r11, 4569
	ori %r11, %r11, 26519
	stw %r11, 1092(%r3)
	lis %r11, 16635
	ori %r11, %r11, 662
	stw %r11, 1096(%r3)
	lis %r11, 16803
	ori %r11, %r11, 10930
	stw %r11, 1100(%r3)
	lis %r11, -32735
	ori %r11, %r11, 19076
	stw %r11, 1104(%r3)
	lis %r11, 16540
	ori %r11, %r11, 62402
	stw %r11, 1108(%r3)
	lis %r11, 21136
	ori %r11, %r11, 38859
	stw %r11, 1112(%r3)
	lis %r11, 602
	ori %r11, %r11, 38576
	stw %r11, 1116(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1120(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1124(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1132(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1156(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1160(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1164(%r3)
	ld %r4, 1024(%r3)
	ld %r5, 736(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 736(%r3)
	ld %r4, 1032(%r3)
	ld %r5, 744(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 744(%r3)
	ld %r4, 1040(%r3)
	ld %r5, 752(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 752(%r3)
	ld %r4, 1048(%r3)
	ld %r5, 760(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 760(%r3)
	ld %r4, 1056(%r3)
	ld %r5, 768(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 768(%r3)
	ld %r4, 1064(%r3)
	ld %r5, 776(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 776(%r3)
	ld %r4, 1072(%r3)
	ld %r5, 784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 824(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	ld %r4, 1120(%r3)
	ld %r5, 832(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 832(%r3)
	ld %r4, 1128(%r3)
	ld %r5, 840(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 840(%r3)
	ld %r4, 1136(%r3)
	ld %r5, 848(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 848(%r3)
	ld %r4, 1144(%r3)
	ld %r5, 856(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 856(%r3)
	ld %r4, 1152(%r3)
	ld %r5, 864(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 864(%r3)
	ld %r4, 1160(%r3)
	ld %r5, 872(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 872(%r3)
	lis %r11, 13114
	ori %r11, %r11, 54208
	stw %r11, 880(%r3)
	lis %r11, 4883
	ori %r11, %r11, 59029
	stw %r11, 884(%r3)
	lis %r11, -18609
	ori %r11, %r11, 22661
	stw %r11, 888(%r3)
	lis %r11, -22555
	ori %r11, %r11, 62029
	stw %r11, 892(%r3)
	lis %r11, 3016
	ori %r11, %r11, 53792
	stw %r11, 896(%r3)
	lis %r11, 14492
	ori %r11, %r11, 45694
	stw %r11, 900(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 904(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 908(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 912(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 916(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 920(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 924(%r3)
	ld %r11, 1696(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1704(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1712(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1720(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1728(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1736(%r3)
	ld %r12, 920(%r3)
	adde %r11, %r11, %r12
	std %r11, 1496(%r3)
	ld %r5, 1456(%r3)
	ld %r4, 1464(%r3)
	or %r5, %r5, %r4
	ld %r4, 1472(%r3)
	or %r5, %r5, %r4
	ld %r4, 1480(%r3)
	or %r5, %r5, %r4
	ld %r4, 1488(%r3)
	or %r5, %r5, %r4
	ld %r4, 1496(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	lis %r11, 14358
	ori %r11, %r11, 17073
	stw %r11, 1024(%r3)
	lis %r11, -23727
	ori %r11, %r11, 44084
	stw %r11, 1028(%r3)
	lis %r11, 17728
	ori %r11, %r11, 45753
	stw %r11, 1032(%r3)
	lis %r11, -31885
	ori %r11, %r11, 26058
	stw %r11, 1036(%r3)
	lis %r11, -15468
	ori %r11, %r11, 19985
	stw %r11, 1040(%r3)
	lis %r11, 30576
	ori %r11, %r11, 65513
	stw %r11, 1044(%r3)
	lis %r11, -8737
	ori %r11, %r11, 37100
	stw %r11, 1048(%r3)
	lis %r11, -18862
	ori %r11, %r11, 8762
	stw %r11, 1052(%r3)
	lis %r11, -747
	ori %r11, %r11, 14905
	stw %r11, 1056(%r3)
	lis %r11, -13357
	ori %r11, %r11, 53062
	stw %r11, 1060(%r3)
	lis %r11, 27493
	ori %r11, %r11, 22990
	stw %r11, 1064(%r3)
	lis %r11, -8764
	ori %r11, %r11, 25063
	stw %r11, 1068(%r3)
	lis %r11, -3643
	ori %r11, %r11, 20143
	stw %r11, 1072(%r3)
	lis %r11, -5485
	ori %r11, %r11, 19386
	stw %r11, 1076(%r3)
	lis %r11, 22439
	ori %r11, %r11, 61396
	stw %r11, 1080(%r3)
	lis %r11, -3505
	ori %r11, %r11, 58625
	stw %r11, 1084(%r3)
	lis %r11, -32189
	ori %r11, %r11, 15937
	stw %r11, 1088(%r3)
	lis %r11, 4569
	ori %r11, %r11, 26519
	stw %r11, 1092(%r3)
	lis %r11, 16635
	ori %r11, %r11, 662
	stw %r11, 1096(%r3)
	lis %r11, 16803
	ori %r11, %r11, 10930
	stw %r11, 1100(%r3)
	lis %r11, -32735
	ori %r11, %r11, 19076
	stw %r11, 1104(%r3)
	lis %r11, 16540
	ori %r11, %r11, 62402
	stw %r11, 1108(%r3)
	lis %r11, 21136
	ori %r11, %r11, 38859
	stw %r11, 1112(%r3)
	lis %r11, 602
	ori %r11, %r11, 38576
	stw %r11, 1116(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1120(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1124(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1132(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1156(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1160(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1164(%r3)
	ld %r4, 1024(%r3)
	ld %r5, 736(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 736(%r3)
	ld %r4, 1032(%r3)
	ld %r5, 744(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 744(%r3)
	ld %r4, 1040(%r3)
	ld %r5, 752(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 752(%r3)
	ld %r4, 1048(%r3)
	ld %r5, 760(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 760(%r3)
	ld %r4, 1056(%r3)
	ld %r5, 768(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 768(%r3)
	ld %r4, 1064(%r3)
	ld %r5, 776(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 776(%r3)
	ld %r4, 1072(%r3)
	ld %r5, 784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 824(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	ld %r4, 1120(%r3)
	ld %r5, 832(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 832(%r3)
	ld %r4, 1128(%r3)
	ld %r5, 840(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 840(%r3)
	ld %r4, 1136(%r3)
	ld %r5, 848(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 848(%r3)
	ld %r4, 1144(%r3)
	ld %r5, 856(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 856(%r3)
	ld %r4, 1152(%r3)
	ld %r5, 864(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 864(%r3)
	ld %r4, 1160(%r3)
	ld %r5, 872(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 872(%r3)
	lis %r11, 13114
	ori %r11, %r11, 55642
	stw %r11, 880(%r3)
	lis %r11, 4883
	ori %r11, %r11, 59029
	stw %r11, 884(%r3)
	lis %r11, -18609
	ori %r11, %r11, 22661
	stw %r11, 888(%r3)
	lis %r11, -22555
	ori %r11, %r11, 62029
	stw %r11, 892(%r3)
	lis %r11, 3016
	ori %r11, %r11, 53792
	stw %r11, 896(%r3)
	lis %r11, 14492
	ori %r11, %r11, 45694
	stw %r11, 900(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 904(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 908(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 912(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 916(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 920(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 924(%r3)
	ld %r11, 1696(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1704(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1712(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1720(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1728(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1736(%r3)
	ld %r12, 920(%r3)
	adde %r11, %r11, %r12
	std %r11, 1496(%r3)
	ld %r5, 1456(%r3)
	ld %r4, 1464(%r3)
	or %r5, %r5, %r4
	ld %r4, 1472(%r3)
	or %r5, %r5, %r4
	ld %r4, 1480(%r3)
	or %r5, %r5, %r4
	ld %r4, 1488(%r3)
	or %r5, %r5, %r4
	ld %r4, 1496(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	lis %r11, 14358
	ori %r11, %r11, 17073
	stw %r11, 1024(%r3)
	lis %r11, -23727
	ori %r11, %r11, 44084
	stw %r11, 1028(%r3)
	lis %r11, 17728
	ori %r11, %r11, 45753
	stw %r11, 1032(%r3)
	lis %r11, -31885
	ori %r11, %r11, 26058
	stw %r11, 1036(%r3)
	lis %r11, -15468
	ori %r11, %r11, 19985
	stw %r11, 1040(%r3)
	lis %r11, 30576
	ori %r11, %r11, 65513
	stw %r11, 1044(%r3)
	lis %r11, -8737
	ori %r11, %r11, 37100
	stw %r11, 1048(%r3)
	lis %r11, -18862
	ori %r11, %r11, 8762
	stw %r11, 1052(%r3)
	lis %r11, -747
	ori %r11, %r11, 14905
	stw %r11, 1056(%r3)
	lis %r11, -13357
	ori %r11, %r11, 53062
	stw %r11, 1060(%r3)
	lis %r11, 27493
	ori %r11, %r11, 22990
	stw %r11, 1064(%r3)
	lis %r11, -8764
	ori %r11, %r11, 25063
	stw %r11, 1068(%r3)
	lis %r11, 3642
	ori %r11, %r11, 45392
	stw %r11, 1072(%r3)
	lis %r11, 5484
	ori %r11, %r11, 46150
	stw %r11, 1076(%r3)
	lis %r11, -22440
	ori %r11, %r11, 4139
	stw %r11, 1080(%r3)
	lis %r11, 3504
	ori %r11, %r11, 6909
	stw %r11, 1084(%r3)
	lis %r11, 32188
	ori %r11, %r11, 49597
	stw %r11, 1088(%r3)
	lis %r11, -4570
	ori %r11, %r11, 39016
	stw %r11, 1092(%r3)
	lis %r11, -16636
	ori %r11, %r11, 64873
	stw %r11, 1096(%r3)
	lis %r11, -16804
	ori %r11, %r11, 54605
	stw %r11, 1100(%r3)
	lis %r11, 32734
	ori %r11, %r11, 46459
	stw %r11, 1104(%r3)
	lis %r11, -16541
	ori %r11, %r11, 3133
	stw %r11, 1108(%r3)
	lis %r11, -21137
	ori %r11, %r11, 26676
	stw %r11, 1112(%r3)
	lis %r11, -603
	ori %r11, %r11, 26959
	stw %r11, 1116(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1120(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1124(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1132(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 1136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1156(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1160(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1164(%r3)
	ld %r4, 1024(%r3)
	ld %r5, 736(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 736(%r3)
	ld %r4, 1032(%r3)
	ld %r5, 744(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 744(%r3)
	ld %r4, 1040(%r3)
	ld %r5, 752(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 752(%r3)
	ld %r4, 1048(%r3)
	ld %r5, 760(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 760(%r3)
	ld %r4, 1056(%r3)
	ld %r5, 768(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 768(%r3)
	ld %r4, 1064(%r3)
	ld %r5, 776(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 776(%r3)
	ld %r4, 1072(%r3)
	ld %r5, 784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 1080(%r3)
	ld %r5, 792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 1096(%r3)
	ld %r5, 808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 1104(%r3)
	ld %r5, 816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 1112(%r3)
	ld %r5, 824(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	ld %r4, 1120(%r3)
	ld %r5, 832(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 832(%r3)
	ld %r4, 1128(%r3)
	ld %r5, 840(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 840(%r3)
	ld %r4, 1136(%r3)
	ld %r5, 848(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 848(%r3)
	ld %r4, 1144(%r3)
	ld %r5, 856(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 856(%r3)
	ld %r4, 1152(%r3)
	ld %r5, 864(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 864(%r3)
	ld %r4, 1160(%r3)
	ld %r5, 872(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 872(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr
	.p2align 6

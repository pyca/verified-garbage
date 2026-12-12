// The functions of `src/internal/vg_ecdsa_p384_sign_k.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_sign_k:
	std %r14, 0(%r7)
	std %r31, 8(%r7)
	mflr %r0
	std %r0, 16(%r7)
	or %r14, %r3, %r3
	or %r3, %r7, %r7
	li %r9, 40
	ldbrx %r8, %r6, %r9
	std %r8, 1552(%r3)
	li %r9, 32
	ldbrx %r8, %r6, %r9
	std %r8, 1560(%r3)
	li %r9, 24
	ldbrx %r8, %r6, %r9
	std %r8, 1568(%r3)
	li %r9, 16
	ldbrx %r8, %r6, %r9
	std %r8, 1576(%r3)
	li %r9, 8
	ldbrx %r8, %r6, %r9
	std %r8, 1584(%r3)
	li %r9, 0
	ldbrx %r8, %r6, %r9
	std %r8, 1592(%r3)
	li %r9, 40
	ldbrx %r8, %r4, %r9
	std %r8, 1600(%r3)
	li %r9, 32
	ldbrx %r8, %r4, %r9
	std %r8, 1608(%r3)
	li %r9, 24
	ldbrx %r8, %r4, %r9
	std %r8, 1616(%r3)
	li %r9, 16
	ldbrx %r8, %r4, %r9
	std %r8, 1624(%r3)
	li %r9, 8
	ldbrx %r8, %r4, %r9
	std %r8, 1632(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	std %r8, 1640(%r3)
	li %r9, 40
	ldbrx %r8, %r5, %r9
	std %r8, 1648(%r3)
	li %r9, 32
	ldbrx %r8, %r5, %r9
	std %r8, 1656(%r3)
	li %r9, 24
	ldbrx %r8, %r5, %r9
	std %r8, 1664(%r3)
	li %r9, 16
	ldbrx %r8, %r5, %r9
	std %r8, 1672(%r3)
	li %r9, 8
	ldbrx %r8, %r5, %r9
	std %r8, 1680(%r3)
	li %r9, 0
	ldbrx %r8, %r5, %r9
	std %r8, 1688(%r3)
	mflr %r11
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_P384_FRAME_CONSTS}
	addi %r4, %r4, ({VG_P384_FRAME_CONSTS}
	mtlr %r11
	li %r31, 17
	addi %r9, %r3, 0
20:
	addi %r31, %r31, -1
	ld %r11, 0(%r4)
	std %r11, 64(%r9)
	ld %r11, 8(%r4)
	std %r11, 72(%r9)
	ld %r11, 16(%r4)
	std %r11, 80(%r9)
	ld %r11, 24(%r4)
	std %r11, 88(%r9)
	ld %r11, 32(%r4)
	std %r11, 96(%r9)
	ld %r11, 40(%r4)
	std %r11, 104(%r9)
	addi %r4, %r4, 48
	addi %r9, %r9, 48
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 0
	addi %r4, %r4, -1
	std %r4, 2176(%r3)
	li %r31, 48
21:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1552(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4096(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4097(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4098(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4099(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4100(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4101(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4102(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4103(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	li %r31, 48
22:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 640(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4480(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4481(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4482(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4483(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4484(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4485(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4486(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4487(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r31, 48
23:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 688(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4864(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4865(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4866(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4867(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4868(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4869(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4870(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4871(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	ld %r4, 1552(%r3)
	std %r4, 880(%r3)
	ld %r4, 1560(%r3)
	std %r4, 888(%r3)
	ld %r4, 1568(%r3)
	std %r4, 896(%r3)
	ld %r4, 1576(%r3)
	std %r4, 904(%r3)
	ld %r4, 1584(%r3)
	std %r4, 912(%r3)
	ld %r4, 1592(%r3)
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
24:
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
	bne %cr0, 24b
	bl {vg_p384_mul_g}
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
	ld %r11, 1552(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1560(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1568(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1576(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1584(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1592(%r3)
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
	ld %r11, 1552(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1560(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1568(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1576(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1584(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1592(%r3)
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
	ld %r11, 1552(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1560(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1568(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1576(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1584(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1592(%r3)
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
	bl {vg_p384_inv_mod_p}
	li %r4, 1696
	li %r5, 736
	li %r6, 1456
	bl {vg_p384_mul_mod_p}
	li %r4, 1744
	li %r5, 1696
	li %r6, 256
	bl {vg_p384_mul_mod_p}
	li %r4, 1792
	li %r5, 1744
	li %r6, 208
	bl {vg_p384_add_mod_n}
	li %r4, 1840
	li %r5, 1552
	li %r6, 544
	bl {vg_p384_mul_mod_n}
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 1600(%r3)
	lwz %r8, 112(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1604(%r3)
	lwz %r8, 116(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1608(%r3)
	lwz %r8, 120(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1612(%r3)
	lwz %r8, 124(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1616(%r3)
	lwz %r8, 128(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1620(%r3)
	lwz %r8, 132(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1624(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1628(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1632(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1636(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1640(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1644(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 1600(%r3)
	ld %r4, 1608(%r3)
	or %r5, %r5, %r4
	ld %r4, 1616(%r3)
	or %r5, %r5, %r4
	ld %r4, 1624(%r3)
	or %r5, %r5, %r4
	ld %r4, 1632(%r3)
	or %r5, %r5, %r4
	ld %r4, 1640(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 2176(%r3)
	and %r4, %r4, %r5
	std %r4, 2176(%r3)
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 1552(%r3)
	lwz %r8, 112(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1556(%r3)
	lwz %r8, 116(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1560(%r3)
	lwz %r8, 120(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1564(%r3)
	lwz %r8, 124(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1568(%r3)
	lwz %r8, 128(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1572(%r3)
	lwz %r8, 132(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1576(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1580(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1584(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1588(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1592(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1596(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 1552(%r3)
	ld %r4, 1560(%r3)
	or %r5, %r5, %r4
	ld %r4, 1568(%r3)
	or %r5, %r5, %r4
	ld %r4, 1576(%r3)
	or %r5, %r5, %r4
	ld %r4, 1584(%r3)
	or %r5, %r5, %r4
	ld %r4, 1592(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 2176(%r3)
	and %r4, %r4, %r5
	std %r4, 2176(%r3)
	ld %r5, 1792(%r3)
	ld %r4, 1800(%r3)
	or %r5, %r5, %r4
	ld %r4, 1808(%r3)
	or %r5, %r5, %r4
	ld %r4, 1816(%r3)
	or %r5, %r5, %r4
	ld %r4, 1824(%r3)
	or %r5, %r5, %r4
	ld %r4, 1832(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 2176(%r3)
	and %r4, %r4, %r5
	std %r4, 2176(%r3)
	bl {vg_p384_inv_mod_n}
	li %r4, 1888
	li %r5, 1792
	li %r6, 544
	bl {vg_p384_mul_mod_n}
	li %r4, 1936
	li %r5, 1600
	li %r6, 544
	bl {vg_p384_mul_mod_n}
	li %r4, 1984
	li %r5, 1648
	li %r6, 544
	bl {vg_p384_mul_mod_n}
	li %r4, 2032
	li %r5, 1888
	li %r6, 1936
	bl {vg_p384_mul_mod_n}
	li %r4, 2032
	li %r5, 2032
	li %r6, 1984
	bl {vg_p384_add_mod_n}
	li %r4, 2080
	li %r5, 1456
	li %r6, 2032
	bl {vg_p384_mul_mod_n}
	li %r4, 2128
	li %r5, 2080
	li %r6, 256
	bl {vg_p384_mul_mod_n}
	ld %r5, 2128(%r3)
	ld %r4, 2136(%r3)
	or %r5, %r5, %r4
	ld %r4, 2144(%r3)
	or %r5, %r5, %r4
	ld %r4, 2152(%r3)
	or %r5, %r5, %r4
	ld %r4, 2160(%r3)
	or %r5, %r5, %r4
	ld %r4, 2168(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 2176(%r3)
	and %r4, %r4, %r5
	std %r4, 2176(%r3)
	ld %r10, 2176(%r3)
	ld %r4, 1792(%r3)
	and %r4, %r4, %r10
	li %r6, 40
	stdbrx %r4, %r14, %r6
	ld %r4, 1800(%r3)
	and %r4, %r4, %r10
	li %r6, 32
	stdbrx %r4, %r14, %r6
	ld %r4, 1808(%r3)
	and %r4, %r4, %r10
	li %r6, 24
	stdbrx %r4, %r14, %r6
	ld %r4, 1816(%r3)
	and %r4, %r4, %r10
	li %r6, 16
	stdbrx %r4, %r14, %r6
	ld %r4, 1824(%r3)
	and %r4, %r4, %r10
	li %r6, 8
	stdbrx %r4, %r14, %r6
	ld %r4, 1832(%r3)
	and %r4, %r4, %r10
	li %r6, 0
	stdbrx %r4, %r14, %r6
	ld %r4, 2128(%r3)
	and %r4, %r4, %r10
	li %r6, 88
	stdbrx %r4, %r14, %r6
	ld %r4, 2136(%r3)
	and %r4, %r4, %r10
	li %r6, 80
	stdbrx %r4, %r14, %r6
	ld %r4, 2144(%r3)
	and %r4, %r4, %r10
	li %r6, 72
	stdbrx %r4, %r14, %r6
	ld %r4, 2152(%r3)
	and %r4, %r4, %r10
	li %r6, 64
	stdbrx %r4, %r14, %r6
	ld %r4, 2160(%r3)
	and %r4, %r4, %r10
	li %r6, 56
	stdbrx %r4, %r14, %r6
	ld %r4, 2168(%r3)
	and %r4, %r4, %r10
	li %r6, 48
	stdbrx %r4, %r14, %r6
	li %r4, 1
	and %r4, %r10, %r4
	ld %r0, 16(%r3)
	mtlr %r0
	ld %r14, 0(%r3)
	ld %r31, 8(%r3)
	or %r3, %r4, %r4
	blr

// The functions of `src/internal/vg_brainpoolp512r1_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	li %r11, 0
	std %r11, 1216(%r3)
	addi %r4, %r3, 1984
	addi %r7, %r3, 128
	ld %r11, 1152(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 192(%r3)
	ld %r11, 1160(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 200(%r3)
	ld %r11, 1168(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1176(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1184(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1192(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1200(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1208(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1216(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1152(%r3)
	ld %r12, 192(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1160(%r3)
	ld %r12, 200(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1168(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1176(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1184(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1192(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1200(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1208(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	lis %r11, -20053
	ori %r11, %r11, 32715
	stw %r11, 1152(%r3)
	lis %r11, 9532
	ori %r11, %r11, 13502
	stw %r11, 1156(%r3)
	lis %r11, 31697
	ori %r11, %r11, 4753
	stw %r11, 1160(%r3)
	lis %r11, 28967
	ori %r11, %r11, 5695
	stw %r11, 1164(%r3)
	lis %r11, 16425
	ori %r11, %r11, 63452
	stw %r11, 1168(%r3)
	lis %r11, 24380
	ori %r11, %r11, 53107
	stw %r11, 1172(%r3)
	lis %r11, 22955
	ori %r11, %r11, 27891
	stw %r11, 1176(%r3)
	lis %r11, -10912
	ori %r11, %r11, 53727
	stw %r11, 1180(%r3)
	lis %r11, -14362
	ori %r11, %r11, 31687
	stw %r11, 1184(%r3)
	lis %r11, -27442
	ori %r11, %r11, 12698
	stw %r11, 1188(%r3)
	lis %r11, 9755
	ori %r11, %r11, 5880
	stw %r11, 1192(%r3)
	lis %r11, 6759
	ori %r11, %r11, 47398
	stw %r11, 1196(%r3)
	lis %r11, -6629
	ori %r11, %r11, 508
	stw %r11, 1200(%r3)
	lis %r11, 24597
	ori %r11, %r11, 36008
	stw %r11, 1204(%r3)
	lis %r11, -28149
	ori %r11, %r11, 7610
	stw %r11, 1208(%r3)
	lis %r11, 10897
	ori %r11, %r11, 12579
	stw %r11, 1212(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1216(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1220(%r3)
	ld %r11, 1984(%r3)
	ld %r12, 1152(%r3)
	addc %r11, %r11, %r12
	std %r11, 1920(%r3)
	ld %r11, 1992(%r3)
	ld %r12, 1160(%r3)
	adde %r11, %r11, %r12
	std %r11, 1928(%r3)
	ld %r11, 2000(%r3)
	ld %r12, 1168(%r3)
	adde %r11, %r11, %r12
	std %r11, 1936(%r3)
	ld %r11, 2008(%r3)
	ld %r12, 1176(%r3)
	adde %r11, %r11, %r12
	std %r11, 1944(%r3)
	ld %r11, 2016(%r3)
	ld %r12, 1184(%r3)
	adde %r11, %r11, %r12
	std %r11, 1952(%r3)
	ld %r11, 2024(%r3)
	ld %r12, 1192(%r3)
	adde %r11, %r11, %r12
	std %r11, 1960(%r3)
	ld %r11, 2032(%r3)
	ld %r12, 1200(%r3)
	adde %r11, %r11, %r12
	std %r11, 1968(%r3)
	ld %r11, 2040(%r3)
	ld %r12, 1208(%r3)
	adde %r11, %r11, %r12
	std %r11, 1976(%r3)
	ld %r11, 1216(%r3)
	addze %r11, %r11
	std %r11, 1984(%r3)
	li %r31, 72
20:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1920(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 6144(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 6145(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 6146(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 6147(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 6148(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 6149(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 6150(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 6151(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r31, 0
	li %r12, 168
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6653(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6651(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6649(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6655(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 3, 61
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 1024
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -9
	cmpldi %cr0, %r6, 0
	bne %cr0, 21b
	li %r4, 1344
	stxvd2x 32, %r3, %r4
	li %r4, 1360
	stxvd2x 33, %r3, %r4
	li %r4, 1376
	stxvd2x 34, %r3, %r4
	li %r4, 1392
	stxvd2x 35, %r3, %r4
	li %r4, 1408
	stxvd2x 36, %r3, %r4
	li %r4, 1424
	stxvd2x 37, %r3, %r4
	li %r4, 1440
	stxvd2x 38, %r3, %r4
	li %r4, 1456
	stxvd2x 39, %r3, %r4
	lis %r11, -22587
	ori %r11, %r11, 46861
	stw %r11, 1472(%r3)
	lis %r11, -10411
	ori %r11, %r11, 40873
	stw %r11, 1476(%r3)
	lis %r11, -11651
	ori %r11, %r11, 14714
	stw %r11, 1480(%r3)
	lis %r11, -10370
	ori %r11, %r11, 208
	stw %r11, 1484(%r3)
	lis %r11, 6492
	ori %r11, %r11, 32537
	stw %r11, 1488(%r3)
	lis %r11, 20786
	ori %r11, %r11, 24277
	stw %r11, 1492(%r3)
	lis %r11, 25657
	ori %r11, %r11, 38845
	stw %r11, 1496(%r3)
	lis %r11, -32078
	ori %r11, %r11, 25855
	stw %r11, 1500(%r3)
	lis %r11, -28724
	ori %r11, %r11, 63374
	stw %r11, 1504(%r3)
	lis %r11, 10652
	ori %r11, %r11, 25397
	stw %r11, 1508(%r3)
	lis %r11, 19510
	ori %r11, %r11, 11761
	stw %r11, 1512(%r3)
	lis %r11, 13519
	ori %r11, %r11, 29260
	stw %r11, 1516(%r3)
	lis %r11, -13258
	ori %r11, %r11, 1016
	stw %r11, 1520(%r3)
	lis %r11, -16341
	ori %r11, %r11, 6481
	stw %r11, 1524(%r3)
	lis %r11, 9238
	ori %r11, %r11, 15220
	stw %r11, 1528(%r3)
	lis %r11, 21794
	ori %r11, %r11, 25159
	stw %r11, 1532(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1408(%r3)
	ld %r5, 1472(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1480(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1504(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	ld %r4, 1472(%r3)
	ld %r5, 256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r4, 1480(%r3)
	ld %r5, 264(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1480(%r3)
	ld %r4, 1488(%r3)
	ld %r5, 272(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1488(%r3)
	ld %r4, 1496(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1496(%r3)
	ld %r4, 1504(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1504(%r3)
	ld %r4, 1512(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1512(%r3)
	ld %r4, 1520(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1520(%r3)
	ld %r4, 1528(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1528(%r3)
	li %r4, 1152
	li %r5, 256
	li %r6, 1408
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6655(%r4)
	addi %r10, %r4, -1
	ld %r4, 1408(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	ld %r4, 1344(%r3)
	std %r4, 2944(%r3)
	ld %r4, 1352(%r3)
	std %r4, 2952(%r3)
	ld %r4, 1360(%r3)
	std %r4, 2960(%r3)
	ld %r4, 1368(%r3)
	std %r4, 2968(%r3)
	ld %r4, 1376(%r3)
	std %r4, 2976(%r3)
	ld %r4, 1384(%r3)
	std %r4, 2984(%r3)
	ld %r4, 1392(%r3)
	std %r4, 2992(%r3)
	ld %r4, 1400(%r3)
	std %r4, 3000(%r3)
	ld %r4, 1408(%r3)
	std %r4, 3008(%r3)
	ld %r4, 1416(%r3)
	std %r4, 3016(%r3)
	ld %r4, 1424(%r3)
	std %r4, 3024(%r3)
	ld %r4, 1432(%r3)
	std %r4, 3032(%r3)
	ld %r4, 1440(%r3)
	std %r4, 3040(%r3)
	ld %r4, 1448(%r3)
	std %r4, 3048(%r3)
	ld %r4, 1456(%r3)
	std %r4, 3056(%r3)
	ld %r4, 1464(%r3)
	std %r4, 3064(%r3)
	ld %r4, 1472(%r3)
	std %r4, 3072(%r3)
	ld %r4, 1480(%r3)
	std %r4, 3080(%r3)
	ld %r4, 1488(%r3)
	std %r4, 3088(%r3)
	ld %r4, 1496(%r3)
	std %r4, 3096(%r3)
	ld %r4, 1504(%r3)
	std %r4, 3104(%r3)
	ld %r4, 1512(%r3)
	std %r4, 3112(%r3)
	ld %r4, 1520(%r3)
	std %r4, 3120(%r3)
	ld %r4, 1528(%r3)
	std %r4, 3128(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1504(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1512(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1520(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1528(%r3)
	std %r4, 1144(%r3)
	li %r31, 42
22:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6153(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6151(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6149(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6147(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6145(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6155(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 4096
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 1344
	stxvd2x 32, %r3, %r4
	li %r4, 1360
	stxvd2x 33, %r3, %r4
	li %r4, 1376
	stxvd2x 34, %r3, %r4
	li %r4, 1392
	stxvd2x 35, %r3, %r4
	li %r4, 1408
	stxvd2x 36, %r3, %r4
	li %r4, 1424
	stxvd2x 37, %r3, %r4
	li %r4, 1440
	stxvd2x 38, %r3, %r4
	li %r4, 1456
	stxvd2x 39, %r3, %r4
	lis %r11, -22587
	ori %r11, %r11, 46861
	stw %r11, 1472(%r3)
	lis %r11, -10411
	ori %r11, %r11, 40873
	stw %r11, 1476(%r3)
	lis %r11, -11651
	ori %r11, %r11, 14714
	stw %r11, 1480(%r3)
	lis %r11, -10370
	ori %r11, %r11, 208
	stw %r11, 1484(%r3)
	lis %r11, 6492
	ori %r11, %r11, 32537
	stw %r11, 1488(%r3)
	lis %r11, 20786
	ori %r11, %r11, 24277
	stw %r11, 1492(%r3)
	lis %r11, 25657
	ori %r11, %r11, 38845
	stw %r11, 1496(%r3)
	lis %r11, -32078
	ori %r11, %r11, 25855
	stw %r11, 1500(%r3)
	lis %r11, -28724
	ori %r11, %r11, 63374
	stw %r11, 1504(%r3)
	lis %r11, 10652
	ori %r11, %r11, 25397
	stw %r11, 1508(%r3)
	lis %r11, 19510
	ori %r11, %r11, 11761
	stw %r11, 1512(%r3)
	lis %r11, 13519
	ori %r11, %r11, 29260
	stw %r11, 1516(%r3)
	lis %r11, -13258
	ori %r11, %r11, 1016
	stw %r11, 1520(%r3)
	lis %r11, -16341
	ori %r11, %r11, 6481
	stw %r11, 1524(%r3)
	lis %r11, 9238
	ori %r11, %r11, 15220
	stw %r11, 1528(%r3)
	lis %r11, 21794
	ori %r11, %r11, 25159
	stw %r11, 1532(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1408(%r3)
	ld %r5, 1472(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1480(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1504(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	ld %r4, 1472(%r3)
	ld %r5, 256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r4, 1480(%r3)
	ld %r5, 264(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1480(%r3)
	ld %r4, 1488(%r3)
	ld %r5, 272(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1488(%r3)
	ld %r4, 1496(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1496(%r3)
	ld %r4, 1504(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1504(%r3)
	ld %r4, 1512(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1512(%r3)
	ld %r4, 1520(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1520(%r3)
	ld %r4, 1528(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1528(%r3)
	li %r4, 1152
	li %r5, 256
	li %r6, 1408
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6155(%r4)
	addi %r10, %r4, -1
	ld %r4, 1408(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	li %r4, 1536
	li %r5, 1344
	li %r6, 3072
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1408
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1536
	li %r5, 1536
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 3008
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1664
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 2944
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3072
	li %r5, 3072
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1088
	li %r5, 1088
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 1600
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1600
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 3008
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3008
	li %r5, 1792
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r4, 1536
	li %r5, 3008
	li %r6, 3008
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1600
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1856
	li %r5, 1536
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1664
	li %r5, 1856
	li %r6, 3008
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1088
	li %r5, 1856
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 2944
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 2944
	li %r6, 2944
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1536
	li %r5, 1792
	li %r6, 1792
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1792
	li %r5, 1536
	li %r6, 1792
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 3072
	li %r6, 3072
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1536
	li %r5, 448
	li %r6, 1536
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 3072
	li %r5, 1600
	li %r6, 3072
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 1792
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1728
	li %r5, 1792
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3008
	li %r5, 1728
	li %r6, 1664
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r31, 0
	li %r12, 168
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6652(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6650(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6648(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6654(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 3, 61
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 1024
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	li %r7, 1
24:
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -9
	cmpldi %cr0, %r6, 0
	bne %cr0, 24b
	li %r4, 1344
	stxvd2x 32, %r3, %r4
	li %r4, 1360
	stxvd2x 33, %r3, %r4
	li %r4, 1376
	stxvd2x 34, %r3, %r4
	li %r4, 1392
	stxvd2x 35, %r3, %r4
	li %r4, 1408
	stxvd2x 36, %r3, %r4
	li %r4, 1424
	stxvd2x 37, %r3, %r4
	li %r4, 1440
	stxvd2x 38, %r3, %r4
	li %r4, 1456
	stxvd2x 39, %r3, %r4
	lis %r11, -22587
	ori %r11, %r11, 46861
	stw %r11, 1472(%r3)
	lis %r11, -10411
	ori %r11, %r11, 40873
	stw %r11, 1476(%r3)
	lis %r11, -11651
	ori %r11, %r11, 14714
	stw %r11, 1480(%r3)
	lis %r11, -10370
	ori %r11, %r11, 208
	stw %r11, 1484(%r3)
	lis %r11, 6492
	ori %r11, %r11, 32537
	stw %r11, 1488(%r3)
	lis %r11, 20786
	ori %r11, %r11, 24277
	stw %r11, 1492(%r3)
	lis %r11, 25657
	ori %r11, %r11, 38845
	stw %r11, 1496(%r3)
	lis %r11, -32078
	ori %r11, %r11, 25855
	stw %r11, 1500(%r3)
	lis %r11, -28724
	ori %r11, %r11, 63374
	stw %r11, 1504(%r3)
	lis %r11, 10652
	ori %r11, %r11, 25397
	stw %r11, 1508(%r3)
	lis %r11, 19510
	ori %r11, %r11, 11761
	stw %r11, 1512(%r3)
	lis %r11, 13519
	ori %r11, %r11, 29260
	stw %r11, 1516(%r3)
	lis %r11, -13258
	ori %r11, %r11, 1016
	stw %r11, 1520(%r3)
	lis %r11, -16341
	ori %r11, %r11, 6481
	stw %r11, 1524(%r3)
	lis %r11, 9238
	ori %r11, %r11, 15220
	stw %r11, 1528(%r3)
	lis %r11, 21794
	ori %r11, %r11, 25159
	stw %r11, 1532(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1408(%r3)
	ld %r5, 1472(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1480(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1504(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	ld %r4, 1472(%r3)
	ld %r5, 256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r4, 1480(%r3)
	ld %r5, 264(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1480(%r3)
	ld %r4, 1488(%r3)
	ld %r5, 272(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1488(%r3)
	ld %r4, 1496(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1496(%r3)
	ld %r4, 1504(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1504(%r3)
	ld %r4, 1512(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1512(%r3)
	ld %r4, 1520(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1520(%r3)
	ld %r4, 1528(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1528(%r3)
	li %r4, 1152
	li %r5, 256
	li %r6, 1408
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6654(%r4)
	addi %r10, %r4, -1
	ld %r4, 1408(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	li %r4, 1536
	li %r5, 1344
	li %r6, 3072
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1408
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1536
	li %r5, 1536
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 3008
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1664
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 2944
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3072
	li %r5, 3072
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1088
	li %r5, 1088
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 1600
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1600
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 3008
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3008
	li %r5, 1792
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r31, 42
25:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6152(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6150(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6148(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6146(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6144(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6154(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 4096
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	li %r7, 1
26:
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v6, %v6, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v7, %v7, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 26b
	li %r4, 1344
	stxvd2x 32, %r3, %r4
	li %r4, 1360
	stxvd2x 33, %r3, %r4
	li %r4, 1376
	stxvd2x 34, %r3, %r4
	li %r4, 1392
	stxvd2x 35, %r3, %r4
	li %r4, 1408
	stxvd2x 36, %r3, %r4
	li %r4, 1424
	stxvd2x 37, %r3, %r4
	li %r4, 1440
	stxvd2x 38, %r3, %r4
	li %r4, 1456
	stxvd2x 39, %r3, %r4
	lis %r11, -22587
	ori %r11, %r11, 46861
	stw %r11, 1472(%r3)
	lis %r11, -10411
	ori %r11, %r11, 40873
	stw %r11, 1476(%r3)
	lis %r11, -11651
	ori %r11, %r11, 14714
	stw %r11, 1480(%r3)
	lis %r11, -10370
	ori %r11, %r11, 208
	stw %r11, 1484(%r3)
	lis %r11, 6492
	ori %r11, %r11, 32537
	stw %r11, 1488(%r3)
	lis %r11, 20786
	ori %r11, %r11, 24277
	stw %r11, 1492(%r3)
	lis %r11, 25657
	ori %r11, %r11, 38845
	stw %r11, 1496(%r3)
	lis %r11, -32078
	ori %r11, %r11, 25855
	stw %r11, 1500(%r3)
	lis %r11, -28724
	ori %r11, %r11, 63374
	stw %r11, 1504(%r3)
	lis %r11, 10652
	ori %r11, %r11, 25397
	stw %r11, 1508(%r3)
	lis %r11, 19510
	ori %r11, %r11, 11761
	stw %r11, 1512(%r3)
	lis %r11, 13519
	ori %r11, %r11, 29260
	stw %r11, 1516(%r3)
	lis %r11, -13258
	ori %r11, %r11, 1016
	stw %r11, 1520(%r3)
	lis %r11, -16341
	ori %r11, %r11, 6481
	stw %r11, 1524(%r3)
	lis %r11, 9238
	ori %r11, %r11, 15220
	stw %r11, 1528(%r3)
	lis %r11, 21794
	ori %r11, %r11, 25159
	stw %r11, 1532(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1408(%r3)
	ld %r5, 1472(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1480(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1504(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	ld %r4, 1472(%r3)
	ld %r5, 256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r4, 1480(%r3)
	ld %r5, 264(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1480(%r3)
	ld %r4, 1488(%r3)
	ld %r5, 272(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1488(%r3)
	ld %r4, 1496(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1496(%r3)
	ld %r4, 1504(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1504(%r3)
	ld %r4, 1512(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1512(%r3)
	ld %r4, 1520(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1520(%r3)
	ld %r4, 1528(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1528(%r3)
	li %r4, 1152
	li %r5, 256
	li %r6, 1408
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6154(%r4)
	addi %r10, %r4, -1
	ld %r4, 1408(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1408(%r3)
	ld %r4, 1416(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1416(%r3)
	ld %r4, 1424(%r3)
	ld %r5, 1168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1424(%r3)
	ld %r4, 1432(%r3)
	ld %r5, 1176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	ld %r5, 1184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	ld %r4, 1448(%r3)
	ld %r5, 1192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	ld %r4, 1456(%r3)
	ld %r5, 1200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	ld %r4, 1464(%r3)
	ld %r5, 1208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	li %r4, 1536
	li %r5, 1344
	li %r6, 3072
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1408
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1536
	li %r5, 1536
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 3008
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1664
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 2944
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3072
	li %r5, 3072
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1088
	li %r5, 1088
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 1600
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 2944
	li %r5, 2944
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 2944
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1600
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 3008
	li %r6, 1728
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3008
	li %r5, 1792
	li %r6, 1728
	bl {vg_brainpoolp512r1_sub_mod_p}
	cmpldi %cr0, %r31, 0
	bne %cr0, 25b
	li %r4, 2944
	li %r5, 2944
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3008
	li %r5, 3008
	li %r6, 3072
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 3072
	li %r5, 3072
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	ld %r4, 2944(%r3)
	std %r4, 960(%r3)
	ld %r4, 2952(%r3)
	std %r4, 968(%r3)
	ld %r4, 2960(%r3)
	std %r4, 976(%r3)
	ld %r4, 2968(%r3)
	std %r4, 984(%r3)
	ld %r4, 2976(%r3)
	std %r4, 992(%r3)
	ld %r4, 2984(%r3)
	std %r4, 1000(%r3)
	ld %r4, 2992(%r3)
	std %r4, 1008(%r3)
	ld %r4, 3000(%r3)
	std %r4, 1016(%r3)
	ld %r4, 3008(%r3)
	std %r4, 1024(%r3)
	ld %r4, 3016(%r3)
	std %r4, 1032(%r3)
	ld %r4, 3024(%r3)
	std %r4, 1040(%r3)
	ld %r4, 3032(%r3)
	std %r4, 1048(%r3)
	ld %r4, 3040(%r3)
	std %r4, 1056(%r3)
	ld %r4, 3048(%r3)
	std %r4, 1064(%r3)
	ld %r4, 3056(%r3)
	std %r4, 1072(%r3)
	ld %r4, 3064(%r3)
	std %r4, 1080(%r3)
	ld %r4, 3072(%r3)
	std %r4, 1088(%r3)
	ld %r4, 3080(%r3)
	std %r4, 1096(%r3)
	ld %r4, 3088(%r3)
	std %r4, 1104(%r3)
	ld %r4, 3096(%r3)
	std %r4, 1112(%r3)
	ld %r4, 3104(%r3)
	std %r4, 1120(%r3)
	ld %r4, 3112(%r3)
	std %r4, 1128(%r3)
	ld %r4, 3120(%r3)
	std %r4, 1136(%r3)
	ld %r4, 3128(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1088(%r3)
	ld %r5, 1096(%r3)
	or %r4, %r4, %r5
	ld %r5, 1104(%r3)
	or %r4, %r4, %r5
	ld %r5, 1112(%r3)
	or %r4, %r4, %r5
	ld %r5, 1120(%r3)
	or %r4, %r4, %r5
	ld %r5, 1128(%r3)
	or %r4, %r4, %r5
	ld %r5, 1136(%r3)
	or %r4, %r4, %r5
	ld %r5, 1144(%r3)
	or %r4, %r4, %r5
	li %r5, 0
	subfc %r5, %r4, %r5
	subfe %r10, %r10, %r10
	ld %r4, 256(%r3)
	ld %r5, 960(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 960(%r3)
	ld %r4, 264(%r3)
	ld %r5, 968(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 968(%r3)
	ld %r4, 272(%r3)
	ld %r5, 976(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 976(%r3)
	ld %r4, 280(%r3)
	ld %r5, 984(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 984(%r3)
	ld %r4, 288(%r3)
	ld %r5, 992(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 992(%r3)
	ld %r4, 296(%r3)
	ld %r5, 1000(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1000(%r3)
	ld %r4, 304(%r3)
	ld %r5, 1008(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1008(%r3)
	ld %r4, 312(%r3)
	ld %r5, 1016(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1016(%r3)
	ld %r4, 1472(%r3)
	ld %r5, 1024(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1024(%r3)
	ld %r4, 1480(%r3)
	ld %r5, 1032(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1032(%r3)
	ld %r4, 1488(%r3)
	ld %r5, 1040(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1040(%r3)
	ld %r4, 1496(%r3)
	ld %r5, 1048(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1048(%r3)
	ld %r4, 1504(%r3)
	ld %r5, 1056(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1056(%r3)
	ld %r4, 1512(%r3)
	ld %r5, 1064(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1064(%r3)
	ld %r4, 1520(%r3)
	ld %r5, 1072(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1072(%r3)
	ld %r4, 1528(%r3)
	ld %r5, 1080(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1080(%r3)
	ld %r4, 256(%r3)
	ld %r5, 1088(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1088(%r3)
	ld %r4, 264(%r3)
	ld %r5, 1096(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1096(%r3)
	ld %r4, 272(%r3)
	ld %r5, 1104(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	ld %r4, 280(%r3)
	ld %r5, 1112(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	ld %r4, 288(%r3)
	ld %r5, 1120(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1120(%r3)
	ld %r4, 296(%r3)
	ld %r5, 1128(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1128(%r3)
	ld %r4, 304(%r3)
	ld %r5, 1136(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1136(%r3)
	ld %r4, 312(%r3)
	ld %r5, 1144(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr
	.p2align 6

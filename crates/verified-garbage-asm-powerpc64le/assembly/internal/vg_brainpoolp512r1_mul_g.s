// The functions of `src/internal/vg_brainpoolp512r1_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	li %r31, 36
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6155(%r4)
	add %r9, %r9, %r5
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
	lbz %r10, 6157(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 8192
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
20:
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
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 20b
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
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6157(%r4)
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
	std %r4, 960(%r3)
	ld %r4, 1352(%r3)
	std %r4, 968(%r3)
	ld %r4, 1360(%r3)
	std %r4, 976(%r3)
	ld %r4, 1368(%r3)
	std %r4, 984(%r3)
	ld %r4, 1376(%r3)
	std %r4, 992(%r3)
	ld %r4, 1384(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1392(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1400(%r3)
	std %r4, 1016(%r3)
	ld %r4, 1408(%r3)
	std %r4, 1024(%r3)
	ld %r4, 1416(%r3)
	std %r4, 1032(%r3)
	ld %r4, 1424(%r3)
	std %r4, 1040(%r3)
	ld %r4, 1432(%r3)
	std %r4, 1048(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1056(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1064(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1080(%r3)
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
21:
	addi %r31, %r31, -1
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6155(%r4)
	add %r9, %r9, %r5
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
	lbz %r10, 6157(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 8192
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
22:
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
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 22b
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
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6157(%r4)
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
	li %r5, 960
	li %r6, 1344
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1024
	li %r6, 1408
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 1344
	li %r6, 1408
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1792
	li %r5, 960
	li %r6, 1024
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1536
	li %r6, 1600
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1344
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 960
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1856
	li %r5, 1408
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1856
	li %r5, 1856
	li %r6, 1024
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1280
	li %r5, 448
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 512
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1152
	li %r6, 1280
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1152
	li %r5, 1600
	li %r6, 1280
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1280
	li %r5, 1600
	li %r6, 1280
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1216
	li %r5, 1152
	li %r6, 1280
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1664
	li %r5, 448
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 512
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1664
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1664
	li %r5, 448
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 1600
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 1856
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1728
	li %r6, 1152
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1152
	li %r6, 1536
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1536
	li %r5, 1728
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1856
	li %r6, 1280
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1280
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	ld %r4, 1152(%r3)
	std %r4, 960(%r3)
	ld %r4, 1160(%r3)
	std %r4, 968(%r3)
	ld %r4, 1168(%r3)
	std %r4, 976(%r3)
	ld %r4, 1176(%r3)
	std %r4, 984(%r3)
	ld %r4, 1184(%r3)
	std %r4, 992(%r3)
	ld %r4, 1192(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1200(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1208(%r3)
	std %r4, 1016(%r3)
	ld %r4, 1216(%r3)
	std %r4, 1024(%r3)
	ld %r4, 1224(%r3)
	std %r4, 1032(%r3)
	ld %r4, 1232(%r3)
	std %r4, 1040(%r3)
	ld %r4, 1240(%r3)
	std %r4, 1048(%r3)
	ld %r4, 1248(%r3)
	std %r4, 1056(%r3)
	ld %r4, 1256(%r3)
	std %r4, 1064(%r3)
	ld %r4, 1264(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1272(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1280(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1288(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1144(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	ld %r4, 960(%r3)
	std %r4, 1344(%r3)
	ld %r4, 968(%r3)
	std %r4, 1352(%r3)
	ld %r4, 976(%r3)
	std %r4, 1360(%r3)
	ld %r4, 984(%r3)
	std %r4, 1368(%r3)
	ld %r4, 992(%r3)
	std %r4, 1376(%r3)
	ld %r4, 1000(%r3)
	std %r4, 1384(%r3)
	ld %r4, 1008(%r3)
	std %r4, 1392(%r3)
	ld %r4, 1016(%r3)
	std %r4, 1400(%r3)
	ld %r4, 1024(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1032(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1040(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1048(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1056(%r3)
	std %r4, 1440(%r3)
	ld %r4, 1064(%r3)
	std %r4, 1448(%r3)
	ld %r4, 1072(%r3)
	std %r4, 1456(%r3)
	ld %r4, 1080(%r3)
	std %r4, 1464(%r3)
	ld %r4, 1088(%r3)
	std %r4, 1472(%r3)
	ld %r4, 1096(%r3)
	std %r4, 1480(%r3)
	ld %r4, 1104(%r3)
	std %r4, 1488(%r3)
	ld %r4, 1112(%r3)
	std %r4, 1496(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1504(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1512(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1520(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1528(%r3)
	li %r4, 1536
	li %r5, 960
	li %r6, 1344
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1024
	li %r6, 1408
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1664
	li %r5, 1088
	li %r6, 1472
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 960
	li %r6, 1024
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1792
	li %r5, 1344
	li %r6, 1408
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1536
	li %r6, 1600
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 960
	li %r6, 1088
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1856
	li %r5, 1344
	li %r6, 1472
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1856
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1856
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1856
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1856
	li %r5, 1024
	li %r6, 1088
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1152
	li %r5, 1408
	li %r6, 1472
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1856
	li %r5, 1856
	li %r6, 1152
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1600
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1856
	li %r5, 1856
	li %r6, 1152
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1280
	li %r5, 448
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 512
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1152
	li %r6, 1280
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1152
	li %r5, 1600
	li %r6, 1280
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1280
	li %r5, 1600
	li %r6, 1280
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1216
	li %r5, 1152
	li %r6, 1280
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1664
	li %r5, 448
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 512
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1664
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1664
	li %r5, 448
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 1600
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 1856
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1728
	li %r6, 1152
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1152
	li %r6, 1536
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1536
	li %r5, 1728
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1856
	li %r6, 1280
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1280
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	ld %r4, 1152(%r3)
	std %r4, 960(%r3)
	ld %r4, 1160(%r3)
	std %r4, 968(%r3)
	ld %r4, 1168(%r3)
	std %r4, 976(%r3)
	ld %r4, 1176(%r3)
	std %r4, 984(%r3)
	ld %r4, 1184(%r3)
	std %r4, 992(%r3)
	ld %r4, 1192(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1200(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1208(%r3)
	std %r4, 1016(%r3)
	ld %r4, 1216(%r3)
	std %r4, 1024(%r3)
	ld %r4, 1224(%r3)
	std %r4, 1032(%r3)
	ld %r4, 1232(%r3)
	std %r4, 1040(%r3)
	ld %r4, 1240(%r3)
	std %r4, 1048(%r3)
	ld %r4, 1248(%r3)
	std %r4, 1056(%r3)
	ld %r4, 1256(%r3)
	std %r4, 1064(%r3)
	ld %r4, 1264(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1272(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1280(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1288(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1144(%r3)
	li %r31, 37
23:
	addi %r31, %r31, -1
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6154(%r4)
	add %r9, %r9, %r5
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
	lbz %r10, 6156(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP512R1_HCOMB}
	li %r4, 8192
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
	addi %r6, %r7, -65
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
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6156(%r4)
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
	li %r5, 960
	li %r6, 1344
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1024
	li %r6, 1408
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1728
	li %r5, 1344
	li %r6, 1408
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1792
	li %r5, 960
	li %r6, 1024
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1536
	li %r6, 1600
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1728
	li %r5, 1728
	li %r6, 1792
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1792
	li %r5, 1344
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 960
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1856
	li %r5, 1408
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1856
	li %r5, 1856
	li %r6, 1024
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1280
	li %r5, 448
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 512
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1152
	li %r6, 1280
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1152
	li %r5, 1600
	li %r6, 1280
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1280
	li %r5, 1600
	li %r6, 1280
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1216
	li %r5, 1152
	li %r6, 1280
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1536
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1664
	li %r5, 448
	li %r6, 1088
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 512
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1600
	li %r5, 1600
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1664
	li %r5, 1536
	li %r6, 1664
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1664
	li %r5, 448
	li %r6, 1664
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1664
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 1600
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	li %r4, 1536
	li %r5, 1856
	li %r6, 1792
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1728
	li %r6, 1152
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1152
	li %r5, 1152
	li %r6, 1536
	bl {vg_brainpoolp512r1_sub_mod_p}
	li %r4, 1536
	li %r5, 1728
	li %r6, 1600
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1856
	li %r6, 1280
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 1280
	li %r5, 1280
	li %r6, 1536
	bl {vg_brainpoolp512r1_add_mod_p}
	ld %r4, 1152(%r3)
	std %r4, 960(%r3)
	ld %r4, 1160(%r3)
	std %r4, 968(%r3)
	ld %r4, 1168(%r3)
	std %r4, 976(%r3)
	ld %r4, 1176(%r3)
	std %r4, 984(%r3)
	ld %r4, 1184(%r3)
	std %r4, 992(%r3)
	ld %r4, 1192(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1200(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1208(%r3)
	std %r4, 1016(%r3)
	ld %r4, 1216(%r3)
	std %r4, 1024(%r3)
	ld %r4, 1224(%r3)
	std %r4, 1032(%r3)
	ld %r4, 1232(%r3)
	std %r4, 1040(%r3)
	ld %r4, 1240(%r3)
	std %r4, 1048(%r3)
	ld %r4, 1248(%r3)
	std %r4, 1056(%r3)
	ld %r4, 1256(%r3)
	std %r4, 1064(%r3)
	ld %r4, 1264(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1272(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1280(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1288(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1144(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr

// The functions of `src/internal/vg_p521_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	lis %r11, -20904
	ori %r11, %r11, 25479
	stw %r11, 2152(%r3)
	lis %r11, -32748
	ori %r11, %r11, 25935
	stw %r11, 2156(%r3)
	lis %r11, -5579
	ori %r11, %r11, 43039
	stw %r11, 2160(%r3)
	lis %r11, 30967
	ori %r11, %r11, 41615
	stw %r11, 2164(%r3)
	lis %r11, -15330
	ori %r11, %r11, 38426
	stw %r11, 2168(%r3)
	lis %r11, -31846
	ori %r11, %r11, 47599
	stw %r11, 2172(%r3)
	lis %r11, 24221
	ori %r11, %r11, 55519
	stw %r11, 2176(%r3)
	lis %r11, -17013
	ori %r11, %r11, 10592
	stw %r11, 2180(%r3)
	lis %r11, -22282
	ori %r11, %r11, 16201
	stw %r11, 2184(%r3)
	lis %r11, -3925
	ori %r11, %r11, 3228
	stw %r11, 2188(%r3)
	lis %r11, -14137
	ori %r11, %r11, 30852
	stw %r11, 2192(%r3)
	lis %r11, -1572
	ori %r11, %r11, 23108
	stw %r11, 2196(%r3)
	lis %r11, 11724
	ori %r11, %r11, 55690
	stw %r11, 2200(%r3)
	lis %r11, 30545
	ori %r11, %r11, 27961
	stw %r11, 2204(%r3)
	lis %r11, -12197
	ori %r11, %r11, 17056
	stw %r11, 2208(%r3)
	lis %r11, 4041
	ori %r11, %r11, 19728
	stw %r11, 2212(%r3)
	lis %r11, 0
	ori %r11, %r11, 77
	stw %r11, 2216(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 2220(%r3)
	li %r31, 0
20:
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 21f
	addi %r12, %r31, 0
	b 22f
21:
	li %r12, 21
22:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6423(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6419(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6415(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6411(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6407(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6403(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6427(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 9216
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
	vxor %v8, %v8, %v8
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6427(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 24f
	cmpldi %cr0, %r31, 0
	beq %cr0, 26f
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 3376
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 3448
	li %r5, 3448
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 1864
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 3376
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	b 27f
26:
	ld %r4, 1504(%r3)
	std %r4, 3304(%r3)
	ld %r4, 1512(%r3)
	std %r4, 3312(%r3)
	ld %r4, 1520(%r3)
	std %r4, 3320(%r3)
	ld %r4, 1528(%r3)
	std %r4, 3328(%r3)
	ld %r4, 1536(%r3)
	std %r4, 3336(%r3)
	ld %r4, 1544(%r3)
	std %r4, 3344(%r3)
	ld %r4, 1552(%r3)
	std %r4, 3352(%r3)
	ld %r4, 1560(%r3)
	std %r4, 3360(%r3)
	ld %r4, 1568(%r3)
	std %r4, 3368(%r3)
	ld %r4, 1576(%r3)
	std %r4, 3376(%r3)
	ld %r4, 1584(%r3)
	std %r4, 3384(%r3)
	ld %r4, 1592(%r3)
	std %r4, 3392(%r3)
	ld %r4, 1600(%r3)
	std %r4, 3400(%r3)
	ld %r4, 1608(%r3)
	std %r4, 3408(%r3)
	ld %r4, 1616(%r3)
	std %r4, 3416(%r3)
	ld %r4, 1624(%r3)
	std %r4, 3424(%r3)
	ld %r4, 1632(%r3)
	std %r4, 3432(%r3)
	ld %r4, 1640(%r3)
	std %r4, 3440(%r3)
	ld %r4, 1648(%r3)
	std %r4, 3448(%r3)
	ld %r4, 1656(%r3)
	std %r4, 3456(%r3)
	ld %r4, 1664(%r3)
	std %r4, 3464(%r3)
	ld %r4, 1672(%r3)
	std %r4, 3472(%r3)
	ld %r4, 1680(%r3)
	std %r4, 3480(%r3)
	ld %r4, 1688(%r3)
	std %r4, 3488(%r3)
	ld %r4, 1696(%r3)
	std %r4, 3496(%r3)
	ld %r4, 1704(%r3)
	std %r4, 3504(%r3)
	ld %r4, 1712(%r3)
	std %r4, 3512(%r3)
27:
	b 25f
24:
	ld %r4, 1504(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1512(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1520(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1528(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1536(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1544(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1552(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1560(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1568(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1576(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1584(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1592(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1600(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1608(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1616(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1624(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1632(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1640(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1648(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1656(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1664(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1672(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1680(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1688(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1696(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1704(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1712(%r3)
	std %r4, 1280(%r3)
25:
	addi %r31, %r31, 1
	addi %r6, %r31, -19
	cmpldi %cr0, %r6, 0
	bne %cr0, 20b
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_add_mod_p}
	li %r4, 1864
	li %r5, 3376
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3376
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 3448
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_add_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1936
	li %r5, 1792
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 1936
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r31, 0
28:
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 29f
	addi %r12, %r31, 0
	b 210f
29:
	li %r12, 20
210:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6422(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6418(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6414(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6410(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6406(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6402(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6426(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 9216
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
	vxor %v8, %v8, %v8
	li %r7, 1
211:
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 211b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6426(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 212f
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 3376
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 3448
	li %r5, 3448
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 1864
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 3376
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	b 213f
212:
	li %r4, 1720
	li %r5, 1216
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1144
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1072
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1144
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1144
	li %r5, 1864
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 1144
	li %r5, 2080
	li %r6, 1144
	bl {vg_p521_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
213:
	addi %r31, %r31, 1
	addi %r6, %r31, -19
	cmpldi %cr0, %r6, 0
	bne %cr0, 28b
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_add_mod_p}
	li %r4, 1864
	li %r5, 3376
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3376
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 3448
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_add_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1936
	li %r5, 1792
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 1936
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r31, 0
214:
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 215f
	addi %r12, %r31, 0
	b 216f
215:
	li %r12, 19
216:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6421(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6417(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6413(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6409(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6405(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6401(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6425(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 9216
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
	vxor %v8, %v8, %v8
	li %r7, 1
217:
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 217b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6425(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 218f
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 3376
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 3448
	li %r5, 3448
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 1864
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 3376
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	b 219f
218:
	li %r4, 1720
	li %r5, 1216
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1144
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1072
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1144
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1144
	li %r5, 1864
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 1144
	li %r5, 2080
	li %r6, 1144
	bl {vg_p521_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
219:
	addi %r31, %r31, 1
	addi %r6, %r31, -19
	cmpldi %cr0, %r6, 0
	bne %cr0, 214b
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_add_mod_p}
	li %r4, 1864
	li %r5, 3376
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3376
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1792
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 3448
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_add_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_sub_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 1864
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1936
	li %r5, 1792
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 1936
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r31, 0
220:
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 221f
	addi %r12, %r31, 0
	b 222f
221:
	li %r12, 18
222:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 6420(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6416(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6412(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6408(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6404(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 6400(%r4)
	add %r9, %r9, %r5
	lbz %r10, 6424(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P521_HCOMB}
	addi %r8, %r8, ({VG_P521_HCOMB}
	li %r4, 9216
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
	vxor %v8, %v8, %v8
	li %r7, 1
223:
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
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v8, %v8, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 223b
	li %r4, 1504
	stxvd2x 32, %r3, %r4
	li %r4, 1520
	stxvd2x 33, %r3, %r4
	li %r4, 1536
	stxvd2x 34, %r3, %r4
	li %r4, 1552
	stxvd2x 35, %r3, %r4
	li %r4, 1568
	stxvd2x 36, %r3, %r4
	li %r4, 1584
	stxvd2x 37, %r3, %r4
	li %r4, 1600
	stxvd2x 38, %r3, %r4
	li %r4, 1616
	stxvd2x 39, %r3, %r4
	li %r4, 1632
	stxvd2x 40, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 128
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1680(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1684(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1688(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1692(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1696(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1700(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1716(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 1576(%r3)
	ld %r5, 1648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	ld %r4, 1648(%r3)
	ld %r5, 280(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	ld %r4, 1656(%r3)
	ld %r5, 288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	ld %r4, 1664(%r3)
	ld %r5, 296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	ld %r4, 1672(%r3)
	ld %r5, 304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	ld %r4, 1680(%r3)
	ld %r5, 312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1680(%r3)
	ld %r4, 1688(%r3)
	ld %r5, 320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1688(%r3)
	ld %r4, 1696(%r3)
	ld %r5, 328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1696(%r3)
	ld %r4, 1704(%r3)
	ld %r5, 336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1704(%r3)
	ld %r4, 1712(%r3)
	ld %r5, 344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1712(%r3)
	li %r4, 1288
	li %r5, 280
	li %r6, 1576
	bl {vg_p521_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 6424(%r4)
	addi %r10, %r4, -1
	ld %r4, 1576(%r3)
	ld %r5, 1288(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1576(%r3)
	ld %r4, 1584(%r3)
	ld %r5, 1296(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1584(%r3)
	ld %r4, 1592(%r3)
	ld %r5, 1304(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1592(%r3)
	ld %r4, 1600(%r3)
	ld %r5, 1312(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	ld %r5, 1320(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	ld %r4, 1616(%r3)
	ld %r5, 1328(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	ld %r4, 1624(%r3)
	ld %r5, 1336(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	ld %r4, 1632(%r3)
	ld %r5, 1344(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	ld %r4, 1640(%r3)
	ld %r5, 1352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	addi %r6, %r31, -18
	cmpldi %cr0, %r6, 0
	beq %cr0, 224f
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 3304
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 3376
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 3448
	li %r5, 3448
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 1864
	li %r6, 3304
	bl {vg_p521_sub_mod_p}
	li %r4, 3376
	li %r5, 2080
	li %r6, 3376
	bl {vg_p521_mul_mod_p}
	li %r4, 3376
	li %r5, 3376
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	b 225f
224:
	li %r4, 1720
	li %r5, 1216
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1504
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 1576
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 2080
	li %r5, 2080
	li %r6, 1144
	bl {vg_p521_sub_mod_p}
	li %r4, 1720
	li %r5, 1936
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1072
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1144
	li %r6, 1792
	bl {vg_p521_mul_mod_p}
	li %r4, 1216
	li %r5, 1216
	li %r6, 1936
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 2080
	li %r6, 2080
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1144
	li %r5, 1864
	li %r6, 1072
	bl {vg_p521_sub_mod_p}
	li %r4, 1144
	li %r5, 2080
	li %r6, 1144
	bl {vg_p521_mul_mod_p}
	li %r4, 1144
	li %r5, 1144
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
225:
	addi %r31, %r31, 1
	addi %r6, %r31, -19
	cmpldi %cr0, %r6, 0
	bne %cr0, 220b
	li %r4, 1720
	li %r5, 3448
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 3304
	li %r5, 3304
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 3448
	li %r5, 1720
	li %r6, 3448
	bl {vg_p521_mul_mod_p}
	li %r4, 1720
	li %r5, 1216
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1072
	li %r5, 1072
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1216
	li %r5, 1720
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1720
	li %r5, 3304
	li %r6, 1072
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 3376
	li %r6, 1144
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 3448
	li %r6, 1216
	bl {vg_p521_mul_mod_p}
	li %r4, 1936
	li %r5, 3304
	li %r6, 3376
	bl {vg_p521_add_mod_p}
	li %r4, 2008
	li %r5, 1072
	li %r6, 1144
	bl {vg_p521_add_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 2008
	bl {vg_p521_mul_mod_p}
	li %r4, 2008
	li %r5, 1720
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	li %r4, 1936
	li %r5, 1936
	li %r6, 2008
	bl {vg_p521_sub_mod_p}
	li %r4, 2008
	li %r5, 3376
	li %r6, 3448
	bl {vg_p521_add_mod_p}
	li %r4, 1288
	li %r5, 1144
	li %r6, 1216
	bl {vg_p521_add_mod_p}
	li %r4, 2008
	li %r5, 2008
	li %r6, 1288
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1792
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 2008
	li %r5, 2008
	li %r6, 1288
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 3304
	li %r6, 3448
	bl {vg_p521_add_mod_p}
	li %r4, 1360
	li %r5, 1072
	li %r6, 1216
	bl {vg_p521_add_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1360
	bl {vg_p521_mul_mod_p}
	li %r4, 1360
	li %r5, 1720
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1360
	li %r5, 1288
	li %r6, 1360
	bl {vg_p521_sub_mod_p}
	li %r4, 1432
	li %r5, 2152
	li %r6, 1864
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1360
	li %r6, 1432
	bl {vg_p521_sub_mod_p}
	li %r4, 1432
	li %r5, 1288
	li %r6, 1288
	bl {vg_p521_add_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1432
	bl {vg_p521_add_mod_p}
	li %r4, 1432
	li %r5, 1792
	li %r6, 1288
	bl {vg_p521_sub_mod_p}
	li %r4, 1288
	li %r5, 1792
	li %r6, 1288
	bl {vg_p521_add_mod_p}
	li %r4, 1360
	li %r5, 2152
	li %r6, 1360
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1864
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1864
	li %r5, 1792
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1720
	bl {vg_p521_sub_mod_p}
	li %r4, 1792
	li %r5, 1360
	li %r6, 1360
	bl {vg_p521_add_mod_p}
	li %r4, 1360
	li %r5, 1792
	li %r6, 1360
	bl {vg_p521_add_mod_p}
	li %r4, 1792
	li %r5, 1720
	li %r6, 1720
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1792
	li %r6, 1720
	bl {vg_p521_add_mod_p}
	li %r4, 1720
	li %r5, 1720
	li %r6, 1864
	bl {vg_p521_sub_mod_p}
	li %r4, 1792
	li %r5, 2008
	li %r6, 1360
	bl {vg_p521_mul_mod_p}
	li %r4, 1864
	li %r5, 1720
	li %r6, 1360
	bl {vg_p521_mul_mod_p}
	li %r4, 1360
	li %r5, 1288
	li %r6, 1432
	bl {vg_p521_mul_mod_p}
	li %r4, 1360
	li %r5, 1360
	li %r6, 1864
	bl {vg_p521_add_mod_p}
	li %r4, 1288
	li %r5, 1936
	li %r6, 1288
	bl {vg_p521_mul_mod_p}
	li %r4, 1288
	li %r5, 1288
	li %r6, 1792
	bl {vg_p521_sub_mod_p}
	li %r4, 1432
	li %r5, 2008
	li %r6, 1432
	bl {vg_p521_mul_mod_p}
	li %r4, 1792
	li %r5, 1936
	li %r6, 1720
	bl {vg_p521_mul_mod_p}
	li %r4, 1432
	li %r5, 1432
	li %r6, 1792
	bl {vg_p521_add_mod_p}
	ld %r4, 1288(%r3)
	std %r4, 1072(%r3)
	ld %r4, 1296(%r3)
	std %r4, 1080(%r3)
	ld %r4, 1304(%r3)
	std %r4, 1088(%r3)
	ld %r4, 1312(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1320(%r3)
	std %r4, 1104(%r3)
	ld %r4, 1328(%r3)
	std %r4, 1112(%r3)
	ld %r4, 1336(%r3)
	std %r4, 1120(%r3)
	ld %r4, 1344(%r3)
	std %r4, 1128(%r3)
	ld %r4, 1352(%r3)
	std %r4, 1136(%r3)
	ld %r4, 1360(%r3)
	std %r4, 1144(%r3)
	ld %r4, 1368(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1376(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1384(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1392(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1400(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1408(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1416(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1424(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1432(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1280(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr

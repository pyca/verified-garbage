// The functions of `src/ec_p521.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p521_public_key:
	std %r14, 0(%r5)
	std %r31, 8(%r5)
	mflr %r0
	std %r0, 16(%r5)
	or %r14, %r3, %r3
	or %r3, %r5, %r5
	li %r9, 58
	ldbrx %r8, %r4, %r9
	std %r8, 2296(%r3)
	li %r9, 50
	ldbrx %r8, %r4, %r9
	std %r8, 2304(%r3)
	li %r9, 42
	ldbrx %r8, %r4, %r9
	std %r8, 2312(%r3)
	li %r9, 34
	ldbrx %r8, %r4, %r9
	std %r8, 2320(%r3)
	li %r9, 26
	ldbrx %r8, %r4, %r9
	std %r8, 2328(%r3)
	li %r9, 18
	ldbrx %r8, %r4, %r9
	std %r8, 2336(%r3)
	li %r9, 10
	ldbrx %r8, %r4, %r9
	std %r8, 2344(%r3)
	li %r9, 2
	ldbrx %r8, %r4, %r9
	std %r8, 2352(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	rldicl %r8, %r8, 16, 48
	std %r8, 2360(%r3)
	li %r9, 58
	ldbrx %r8, %r4, %r9
	std %r8, 2368(%r3)
	li %r9, 50
	ldbrx %r8, %r4, %r9
	std %r8, 2376(%r3)
	li %r9, 42
	ldbrx %r8, %r4, %r9
	std %r8, 2384(%r3)
	li %r9, 34
	ldbrx %r8, %r4, %r9
	std %r8, 2392(%r3)
	li %r9, 26
	ldbrx %r8, %r4, %r9
	std %r8, 2400(%r3)
	li %r9, 18
	ldbrx %r8, %r4, %r9
	std %r8, 2408(%r3)
	li %r9, 10
	ldbrx %r8, %r4, %r9
	std %r8, 2416(%r3)
	li %r9, 2
	ldbrx %r8, %r4, %r9
	std %r8, 2424(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	rldicl %r8, %r8, 16, 48
	std %r8, 2432(%r3)
	li %r9, 58
	ldbrx %r8, %r4, %r9
	std %r8, 2440(%r3)
	li %r9, 50
	ldbrx %r8, %r4, %r9
	std %r8, 2448(%r3)
	li %r9, 42
	ldbrx %r8, %r4, %r9
	std %r8, 2456(%r3)
	li %r9, 34
	ldbrx %r8, %r4, %r9
	std %r8, 2464(%r3)
	li %r9, 26
	ldbrx %r8, %r4, %r9
	std %r8, 2472(%r3)
	li %r9, 18
	ldbrx %r8, %r4, %r9
	std %r8, 2480(%r3)
	li %r9, 10
	ldbrx %r8, %r4, %r9
	std %r8, 2488(%r3)
	li %r9, 2
	ldbrx %r8, %r4, %r9
	std %r8, 2496(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	rldicl %r8, %r8, 16, 48
	std %r8, 2504(%r3)
	mflr %r11
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_P521_FRAME_CONSTS}
	addi %r4, %r4, ({VG_P521_FRAME_CONSTS}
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
	ld %r11, 48(%r4)
	std %r11, 112(%r9)
	ld %r11, 56(%r4)
	std %r11, 120(%r9)
	ld %r11, 64(%r4)
	std %r11, 128(%r9)
	addi %r4, %r4, 72
	addi %r9, %r9, 72
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 0
	addi %r4, %r4, -1
	std %r4, 3232(%r3)
	li %r31, 72
21:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2296(%r4)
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
	li %r31, 72
22:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 928(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4672(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4673(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4674(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4675(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4676(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4677(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4678(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4679(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r31, 72
23:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1000(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 5248(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 5249(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 5250(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 5251(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 5252(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 5253(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 5254(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 5255(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	lis %r11, -25550
	ori %r11, %r11, 1152
	stw %r11, 1504(%r3)
	lis %r11, -18469
	ori %r11, %r11, 36680
	stw %r11, 1508(%r3)
	lis %r11, -12765
	ori %r11, %r11, 55133
	stw %r11, 1512(%r3)
	lis %r11, -9500
	ori %r11, %r11, 56388
	stw %r11, 1516(%r3)
	lis %r11, -31534
	ori %r11, %r11, 59421
	stw %r11, 1520(%r3)
	lis %r11, -6656
	ori %r11, %r11, 42107
	stw %r11, 1524(%r3)
	lis %r11, -26677
	ori %r11, %r11, 13759
	stw %r11, 1528(%r3)
	lis %r11, -15549
	ori %r11, %r11, 49631
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 64808
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 65535
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2296(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2304(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2312(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2320(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2328(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2336(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2344(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2352(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2360(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 19993
	ori %r11, %r11, 576
	stw %r11, 1504(%r3)
	lis %r11, -9235
	ori %r11, %r11, 51108
	stw %r11, 1508(%r3)
	lis %r11, 26385
	ori %r11, %r11, 60334
	stw %r11, 1512(%r3)
	lis %r11, -4750
	ori %r11, %r11, 28194
	stw %r11, 1516(%r3)
	lis %r11, -15767
	ori %r11, %r11, 29710
	stw %r11, 1520(%r3)
	lis %r11, -3328
	ori %r11, %r11, 21053
	stw %r11, 1524(%r3)
	lis %r11, -13339
	ori %r11, %r11, 39647
	stw %r11, 1528(%r3)
	lis %r11, 24993
	ori %r11, %r11, 57583
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65172
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 32767
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 9996
	ori %r11, %r11, 33056
	stw %r11, 1504(%r3)
	lis %r11, 28150
	ori %r11, %r11, 58322
	stw %r11, 1508(%r3)
	lis %r11, 13192
	ori %r11, %r11, 62935
	stw %r11, 1512(%r3)
	lis %r11, 30393
	ori %r11, %r11, 14097
	stw %r11, 1516(%r3)
	lis %r11, -7884
	ori %r11, %r11, 47623
	stw %r11, 1520(%r3)
	lis %r11, -1664
	ori %r11, %r11, 10526
	stw %r11, 1524(%r3)
	lis %r11, -6670
	ori %r11, %r11, 52591
	stw %r11, 1528(%r3)
	lis %r11, 12496
	ori %r11, %r11, 61559
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65354
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 16383
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 4998
	ori %r11, %r11, 16528
	stw %r11, 1504(%r3)
	lis %r11, -18693
	ori %r11, %r11, 29161
	stw %r11, 1508(%r3)
	lis %r11, -26172
	ori %r11, %r11, 31467
	stw %r11, 1512(%r3)
	lis %r11, -17572
	ori %r11, %r11, 39816
	stw %r11, 1516(%r3)
	lis %r11, 28826
	ori %r11, %r11, 23811
	stw %r11, 1520(%r3)
	lis %r11, -832
	ori %r11, %r11, 5263
	stw %r11, 1524(%r3)
	lis %r11, -3335
	ori %r11, %r11, 26295
	stw %r11, 1528(%r3)
	lis %r11, 6248
	ori %r11, %r11, 30779
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65445
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 8191
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, -30269
	ori %r11, %r11, 8264
	stw %r11, 1504(%r3)
	lis %r11, -9347
	ori %r11, %r11, 47348
	stw %r11, 1508(%r3)
	lis %r11, 19682
	ori %r11, %r11, 15733
	stw %r11, 1512(%r3)
	lis %r11, -8786
	ori %r11, %r11, 19908
	stw %r11, 1516(%r3)
	lis %r11, -18355
	ori %r11, %r11, 11905
	stw %r11, 1520(%r3)
	lis %r11, -416
	ori %r11, %r11, 2631
	stw %r11, 1524(%r3)
	lis %r11, -1668
	ori %r11, %r11, 45915
	stw %r11, 1528(%r3)
	lis %r11, -29644
	ori %r11, %r11, 15389
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65490
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 4095
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 17633
	ori %r11, %r11, 36900
	stw %r11, 1504(%r3)
	lis %r11, -4674
	ori %r11, %r11, 56442
	stw %r11, 1508(%r3)
	lis %r11, 9841
	ori %r11, %r11, 7866
	stw %r11, 1512(%r3)
	lis %r11, -4393
	ori %r11, %r11, 9954
	stw %r11, 1516(%r3)
	lis %r11, -9178
	ori %r11, %r11, 38720
	stw %r11, 1520(%r3)
	lis %r11, -208
	ori %r11, %r11, 1315
	stw %r11, 1524(%r3)
	lis %r11, -834
	ori %r11, %r11, 22957
	stw %r11, 1528(%r3)
	lis %r11, 17946
	ori %r11, %r11, 7694
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65513
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 2047
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, 8816
	ori %r11, %r11, 51218
	stw %r11, 1504(%r3)
	lis %r11, 30431
	ori %r11, %r11, 28221
	stw %r11, 1508(%r3)
	lis %r11, 4920
	ori %r11, %r11, 36701
	stw %r11, 1512(%r3)
	lis %r11, 30571
	ori %r11, %r11, 37745
	stw %r11, 1516(%r3)
	lis %r11, -4589
	ori %r11, %r11, 19360
	stw %r11, 1520(%r3)
	lis %r11, -104
	ori %r11, %r11, 657
	stw %r11, 1524(%r3)
	lis %r11, 32351
	ori %r11, %r11, 11478
	stw %r11, 1528(%r3)
	lis %r11, -23795
	ori %r11, %r11, 3847
	stw %r11, 1532(%r3)
	lis %r11, -1
	ori %r11, %r11, 65524
	stw %r11, 1536(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1540(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1544(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1548(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1552(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1556(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1560(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 1564(%r3)
	lis %r11, 0
	ori %r11, %r11, 1023
	stw %r11, 1568(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1572(%r3)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 1504
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	ld %r4, 2224(%r3)
	std %r4, 1288(%r3)
	ld %r4, 2232(%r3)
	std %r4, 1296(%r3)
	ld %r4, 2240(%r3)
	std %r4, 1304(%r3)
	ld %r4, 2248(%r3)
	std %r4, 1312(%r3)
	ld %r4, 2256(%r3)
	std %r4, 1320(%r3)
	ld %r4, 2264(%r3)
	std %r4, 1328(%r3)
	ld %r4, 2272(%r3)
	std %r4, 1336(%r3)
	ld %r4, 2280(%r3)
	std %r4, 1344(%r3)
	ld %r4, 2288(%r3)
	std %r4, 1352(%r3)
	li %r11, 0
	std %r11, 1360(%r3)
	addi %r4, %r3, 2224
	addi %r7, %r3, 136
	ld %r11, 1288(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 208(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 216(%r3)
	ld %r11, 1304(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 224(%r3)
	ld %r11, 1312(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 232(%r3)
	ld %r11, 1320(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 240(%r3)
	ld %r11, 1328(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 248(%r3)
	ld %r11, 1336(%r3)
	ld %r12, 48(%r7)
	subfe %r11, %r12, %r11
	std %r11, 256(%r3)
	ld %r11, 1344(%r3)
	ld %r12, 56(%r7)
	subfe %r11, %r12, %r11
	std %r11, 264(%r3)
	ld %r11, 1352(%r3)
	ld %r12, 64(%r7)
	subfe %r11, %r12, %r11
	std %r11, 272(%r3)
	ld %r11, 1360(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 1288(%r3)
	ld %r12, 208(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 1296(%r3)
	ld %r12, 216(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 1304(%r3)
	ld %r12, 224(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 1312(%r3)
	ld %r12, 232(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 1320(%r3)
	ld %r12, 240(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 1328(%r3)
	ld %r12, 248(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	ld %r11, 1336(%r3)
	ld %r12, 256(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 48(%r4)
	ld %r11, 1344(%r3)
	ld %r12, 264(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 56(%r4)
	ld %r11, 1352(%r3)
	ld %r12, 272(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 64(%r4)
	lis %r11, -18589
	ori %r11, %r11, 52731
	stw %r11, 1288(%r3)
	lis %r11, -23992
	ori %r11, %r11, 9328
	stw %r11, 1292(%r3)
	lis %r11, -17615
	ori %r11, %r11, 56360
	stw %r11, 1296(%r3)
	lis %r11, -7643
	ori %r11, %r11, 6947
	stw %r11, 1300(%r3)
	lis %r11, -31621
	ori %r11, %r11, 11543
	stw %r11, 1304(%r3)
	lis %r11, 16409
	ori %r11, %r11, 65371
	stw %r11, 1308(%r3)
	lis %r11, 8296
	ori %r11, %r11, 13514
	stw %r11, 1312(%r3)
	lis %r11, -10436
	ori %r11, %r11, 48190
	stw %r11, 1316(%r3)
	lis %r11, 0
	ori %r11, %r11, 2
	stw %r11, 1320(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1324(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1328(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1332(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1336(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1340(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1344(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1348(%r3)
	lis %r11, 0
	ori %r11, %r11, 32512
	stw %r11, 1352(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1356(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1360(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1364(%r3)
	ld %r11, 2224(%r3)
	ld %r12, 1288(%r3)
	addc %r11, %r11, %r12
	std %r11, 2152(%r3)
	ld %r11, 2232(%r3)
	ld %r12, 1296(%r3)
	adde %r11, %r11, %r12
	std %r11, 2160(%r3)
	ld %r11, 2240(%r3)
	ld %r12, 1304(%r3)
	adde %r11, %r11, %r12
	std %r11, 2168(%r3)
	ld %r11, 2248(%r3)
	ld %r12, 1312(%r3)
	adde %r11, %r11, %r12
	std %r11, 2176(%r3)
	ld %r11, 2256(%r3)
	ld %r12, 1320(%r3)
	adde %r11, %r11, %r12
	std %r11, 2184(%r3)
	ld %r11, 2264(%r3)
	ld %r12, 1328(%r3)
	adde %r11, %r11, %r12
	std %r11, 2192(%r3)
	ld %r11, 2272(%r3)
	ld %r12, 1336(%r3)
	adde %r11, %r11, %r12
	std %r11, 2200(%r3)
	ld %r11, 2280(%r3)
	ld %r12, 1344(%r3)
	adde %r11, %r11, %r12
	std %r11, 2208(%r3)
	ld %r11, 2288(%r3)
	ld %r12, 1352(%r3)
	adde %r11, %r11, %r12
	std %r11, 2216(%r3)
	ld %r11, 1360(%r3)
	addze %r11, %r11
	std %r11, 2224(%r3)
	li %r31, 80
24:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2152(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 6400(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 6401(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 6402(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 6403(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 6404(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 6405(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 6406(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 6407(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	bl {vg_p521_mul_g}
	ld %r5, 1216(%r3)
	ld %r4, 1224(%r3)
	or %r5, %r5, %r4
	ld %r4, 1232(%r3)
	or %r5, %r5, %r4
	ld %r4, 1240(%r3)
	or %r5, %r5, %r4
	ld %r4, 1248(%r3)
	or %r5, %r5, %r4
	ld %r4, 1256(%r3)
	or %r5, %r5, %r4
	ld %r4, 1264(%r3)
	or %r5, %r5, %r4
	ld %r4, 1272(%r3)
	or %r5, %r5, %r4
	ld %r4, 1280(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 424(%r3)
	ld %r5, 1144(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	ld %r4, 432(%r3)
	ld %r5, 1152(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1152(%r3)
	ld %r4, 440(%r3)
	ld %r5, 1160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1160(%r3)
	ld %r4, 448(%r3)
	ld %r5, 1168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1168(%r3)
	ld %r4, 456(%r3)
	ld %r5, 1176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1176(%r3)
	ld %r4, 464(%r3)
	ld %r5, 1184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1184(%r3)
	ld %r4, 472(%r3)
	ld %r5, 1192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1192(%r3)
	ld %r4, 480(%r3)
	ld %r5, 1200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1200(%r3)
	ld %r4, 488(%r3)
	ld %r5, 1208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1208(%r3)
	bl {vg_p521_inv_mod_p}
	li %r4, 2512
	li %r5, 1072
	li %r6, 2152
	bl {vg_p521_mul_mod_p}
	li %r4, 2584
	li %r5, 2512
	li %r6, 352
	bl {vg_p521_mul_mod_p}
	li %r4, 2800
	li %r5, 1144
	li %r6, 2152
	bl {vg_p521_mul_mod_p}
	li %r4, 3160
	li %r5, 2800
	li %r6, 352
	bl {vg_p521_mul_mod_p}
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 2368(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2372(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2376(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2380(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2384(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2388(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2392(%r3)
	lwz %r8, 160(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2396(%r3)
	lwz %r8, 164(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2400(%r3)
	lwz %r8, 168(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2404(%r3)
	lwz %r8, 172(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2408(%r3)
	lwz %r8, 176(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2412(%r3)
	lwz %r8, 180(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2416(%r3)
	lwz %r8, 184(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2420(%r3)
	lwz %r8, 188(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2424(%r3)
	lwz %r8, 192(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2428(%r3)
	lwz %r8, 196(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2432(%r3)
	lwz %r8, 200(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2436(%r3)
	lwz %r8, 204(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 2368(%r3)
	ld %r4, 2376(%r3)
	or %r5, %r5, %r4
	ld %r4, 2384(%r3)
	or %r5, %r5, %r4
	ld %r4, 2392(%r3)
	or %r5, %r5, %r4
	ld %r4, 2400(%r3)
	or %r5, %r5, %r4
	ld %r4, 2408(%r3)
	or %r5, %r5, %r4
	ld %r4, 2416(%r3)
	or %r5, %r5, %r4
	ld %r4, 2424(%r3)
	or %r5, %r5, %r4
	ld %r4, 2432(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 3232(%r3)
	and %r4, %r4, %r5
	std %r4, 3232(%r3)
	ld %r5, 1216(%r3)
	ld %r4, 1224(%r3)
	or %r5, %r5, %r4
	ld %r4, 1232(%r3)
	or %r5, %r5, %r4
	ld %r4, 1240(%r3)
	or %r5, %r5, %r4
	ld %r4, 1248(%r3)
	or %r5, %r5, %r4
	ld %r4, 1256(%r3)
	or %r5, %r5, %r4
	ld %r4, 1264(%r3)
	or %r5, %r5, %r4
	ld %r4, 1272(%r3)
	or %r5, %r5, %r4
	ld %r4, 1280(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 3232(%r3)
	and %r4, %r4, %r5
	std %r4, 3232(%r3)
	ld %r10, 3232(%r3)
	li %r4, 4
	and %r4, %r4, %r10
	stb %r4, 0(%r14)
	ld %r4, 2584(%r3)
	and %r4, %r4, %r10
	li %r6, 59
	stdbrx %r4, %r14, %r6
	ld %r4, 2592(%r3)
	and %r4, %r4, %r10
	li %r6, 51
	stdbrx %r4, %r14, %r6
	ld %r4, 2600(%r3)
	and %r4, %r4, %r10
	li %r6, 43
	stdbrx %r4, %r14, %r6
	ld %r4, 2608(%r3)
	and %r4, %r4, %r10
	li %r6, 35
	stdbrx %r4, %r14, %r6
	ld %r4, 2616(%r3)
	and %r4, %r4, %r10
	li %r6, 27
	stdbrx %r4, %r14, %r6
	ld %r4, 2624(%r3)
	and %r4, %r4, %r10
	li %r6, 19
	stdbrx %r4, %r14, %r6
	ld %r4, 2632(%r3)
	and %r4, %r4, %r10
	li %r6, 11
	stdbrx %r4, %r14, %r6
	ld %r4, 2640(%r3)
	and %r4, %r4, %r10
	li %r6, 3
	stdbrx %r4, %r14, %r6
	ld %r4, 2648(%r3)
	and %r4, %r4, %r10
	rldicl %r5, %r4, 56, 8
	stb %r5, 1(%r14)
	stb %r4, 2(%r14)
	ld %r4, 3160(%r3)
	and %r4, %r4, %r10
	li %r6, 125
	stdbrx %r4, %r14, %r6
	ld %r4, 3168(%r3)
	and %r4, %r4, %r10
	li %r6, 117
	stdbrx %r4, %r14, %r6
	ld %r4, 3176(%r3)
	and %r4, %r4, %r10
	li %r6, 109
	stdbrx %r4, %r14, %r6
	ld %r4, 3184(%r3)
	and %r4, %r4, %r10
	li %r6, 101
	stdbrx %r4, %r14, %r6
	ld %r4, 3192(%r3)
	and %r4, %r4, %r10
	li %r6, 93
	stdbrx %r4, %r14, %r6
	ld %r4, 3200(%r3)
	and %r4, %r4, %r10
	li %r6, 85
	stdbrx %r4, %r14, %r6
	ld %r4, 3208(%r3)
	and %r4, %r4, %r10
	li %r6, 77
	stdbrx %r4, %r14, %r6
	ld %r4, 3216(%r3)
	and %r4, %r4, %r10
	li %r6, 69
	stdbrx %r4, %r14, %r6
	ld %r4, 3224(%r3)
	and %r4, %r4, %r10
	rldicl %r5, %r4, 56, 8
	stb %r5, 67(%r14)
	stb %r4, 68(%r14)
	li %r4, 1
	and %r4, %r10, %r4
	ld %r0, 16(%r3)
	mtlr %r0
	ld %r14, 0(%r3)
	ld %r31, 8(%r3)
	or %r3, %r4, %r4
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr

// The functions of `src/internal/vg_ecdsa_p224_sign_k.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p224_sign_k:
	std %r14, 0(%r7)
	std %r31, 8(%r7)
	mflr %r0
	std %r0, 16(%r7)
	or %r14, %r3, %r3
	or %r3, %r7, %r7
	li %r9, 20
	ldbrx %r8, %r6, %r9
	std %r8, 1056(%r3)
	li %r9, 12
	ldbrx %r8, %r6, %r9
	std %r8, 1064(%r3)
	li %r9, 4
	ldbrx %r8, %r6, %r9
	std %r8, 1072(%r3)
	li %r9, 0
	ldbrx %r8, %r6, %r9
	rldicl %r8, %r8, 32, 32
	std %r8, 1080(%r3)
	li %r9, 20
	ldbrx %r8, %r4, %r9
	std %r8, 1088(%r3)
	li %r9, 12
	ldbrx %r8, %r4, %r9
	std %r8, 1096(%r3)
	li %r9, 4
	ldbrx %r8, %r4, %r9
	std %r8, 1104(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	rldicl %r8, %r8, 32, 32
	std %r8, 1112(%r3)
	li %r9, 20
	ldbrx %r8, %r5, %r9
	std %r8, 1120(%r3)
	li %r9, 12
	ldbrx %r8, %r5, %r9
	std %r8, 1128(%r3)
	li %r9, 4
	ldbrx %r8, %r5, %r9
	std %r8, 1136(%r3)
	li %r9, 0
	ldbrx %r8, %r5, %r9
	rldicl %r8, %r8, 32, 32
	std %r8, 1144(%r3)
	mflr %r11
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_P224_FRAME_CONSTS}
	addi %r4, %r4, ({VG_P224_FRAME_CONSTS}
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
	addi %r4, %r4, 32
	addi %r9, %r9, 32
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 0
	addi %r4, %r4, -1
	std %r4, 1472(%r3)
	li %r31, 32
21:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1056(%r4)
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
	li %r31, 32
22:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 448(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4352(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4353(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4354(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4355(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4356(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4357(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4358(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4359(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r31, 32
23:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 480(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4608(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4609(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4610(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4611(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4612(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4613(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4614(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4615(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	ld %r4, 1056(%r3)
	std %r4, 608(%r3)
	ld %r4, 1064(%r3)
	std %r4, 616(%r3)
	ld %r4, 1072(%r3)
	std %r4, 624(%r3)
	ld %r4, 1080(%r3)
	std %r4, 632(%r3)
	li %r11, 0
	std %r11, 640(%r3)
	addi %r4, %r3, 1024
	addi %r7, %r3, 96
	ld %r11, 608(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 128(%r3)
	ld %r11, 616(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 136(%r3)
	ld %r11, 624(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 144(%r3)
	ld %r11, 632(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 152(%r3)
	ld %r11, 640(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 608(%r3)
	ld %r12, 128(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 616(%r3)
	ld %r12, 136(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 624(%r3)
	ld %r12, 144(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 632(%r3)
	ld %r12, 152(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	lis %r11, 20945
	ori %r11, %r11, 60129
	stw %r11, 608(%r3)
	lis %r11, -2543
	ori %r11, %r11, 27485
	stw %r11, 612(%r3)
	lis %r11, -28765
	ori %r11, %r11, 34784
	stw %r11, 616(%r3)
	lis %r11, 0
	ori %r11, %r11, 29870
	stw %r11, 620(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 624(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 628(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 632(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 636(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 640(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 644(%r3)
	ld %r11, 1024(%r3)
	ld %r12, 608(%r3)
	addc %r11, %r11, %r12
	std %r11, 992(%r3)
	ld %r11, 1032(%r3)
	ld %r12, 616(%r3)
	adde %r11, %r11, %r12
	std %r11, 1000(%r3)
	ld %r11, 1040(%r3)
	ld %r12, 624(%r3)
	adde %r11, %r11, %r12
	std %r11, 1008(%r3)
	ld %r11, 1048(%r3)
	ld %r12, 632(%r3)
	adde %r11, %r11, %r12
	std %r11, 1016(%r3)
	ld %r11, 640(%r3)
	addze %r11, %r11
	std %r11, 1024(%r3)
	li %r31, 40
24:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 992(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 608(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 609(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 610(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 611(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 612(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 613(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 614(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 615(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	bl {vg_p224_mul_g}
	lis %r11, 0
	ori %r11, %r11, 1235
	stw %r11, 128(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 132(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 136(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 140(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 144(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 148(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 156(%r3)
	li %r9, 0
	ld %r5, 1056(%r3)
	ld %r6, 128(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1064(%r3)
	ld %r6, 136(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1072(%r3)
	ld %r6, 144(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1080(%r3)
	ld %r6, 152(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	li %r5, 0
	subfc %r5, %r9, %r5
	subfe %r10, %r10, %r10
	or %r7, %r10, %r10
	lis %r11, 23644
	ori %r11, %r11, 12048
	stw %r11, 128(%r3)
	lis %r11, 5085
	ori %r11, %r11, 10565
	stw %r11, 132(%r3)
	lis %r11, -8008
	ori %r11, %r11, 61502
	stw %r11, 136(%r3)
	lis %r11, -1
	ori %r11, %r11, 5794
	stw %r11, 140(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 144(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 148(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 156(%r3)
	li %r9, 0
	ld %r5, 1056(%r3)
	ld %r6, 128(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1064(%r3)
	ld %r6, 136(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1072(%r3)
	ld %r6, 144(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1080(%r3)
	ld %r6, 152(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	li %r5, 0
	subfc %r5, %r9, %r5
	subfe %r10, %r10, %r10
	and %r7, %r7, %r10
	lis %r11, 23644
	ori %r11, %r11, 9578
	stw %r11, 128(%r3)
	lis %r11, 5085
	ori %r11, %r11, 10565
	stw %r11, 132(%r3)
	lis %r11, -8008
	ori %r11, %r11, 61502
	stw %r11, 136(%r3)
	lis %r11, -1
	ori %r11, %r11, 5794
	stw %r11, 140(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 144(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 148(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 152(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 156(%r3)
	li %r9, 0
	ld %r5, 1056(%r3)
	ld %r6, 128(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1064(%r3)
	ld %r6, 136(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1072(%r3)
	ld %r6, 144(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	ld %r5, 1080(%r3)
	ld %r6, 152(%r3)
	xor %r5, %r5, %r6
	or %r9, %r9, %r5
	li %r5, 0
	subfc %r5, %r9, %r5
	subfe %r10, %r10, %r10
	or %r8, %r10, %r10
	lis %r11, -17685
	ori %r11, %r11, 1481
	stw %r11, 736(%r3)
	lis %r11, 22823
	ori %r11, %r11, 61248
	stw %r11, 740(%r3)
	lis %r11, 9352
	ori %r11, %r11, 2828
	stw %r11, 744(%r3)
	lis %r11, -26499
	ori %r11, %r11, 31381
	stw %r11, 748(%r3)
	lis %r11, 32637
	ori %r11, %r11, 11335
	stw %r11, 752(%r3)
	lis %r11, 722
	ori %r11, %r11, 41101
	stw %r11, 756(%r3)
	lis %r11, 2477
	ori %r11, %r11, 55270
	stw %r11, 760(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 764(%r3)
	lis %r11, 17684
	ori %r11, %r11, 64056
	stw %r11, 768(%r3)
	lis %r11, -22824
	ori %r11, %r11, 4287
	stw %r11, 772(%r3)
	lis %r11, -9353
	ori %r11, %r11, 62707
	stw %r11, 776(%r3)
	lis %r11, 26498
	ori %r11, %r11, 34153
	stw %r11, 780(%r3)
	lis %r11, -32638
	ori %r11, %r11, 54200
	stw %r11, 784(%r3)
	lis %r11, -723
	ori %r11, %r11, 24434
	stw %r11, 788(%r3)
	lis %r11, -2478
	ori %r11, %r11, 10265
	stw %r11, 792(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 796(%r3)
	or %r10, %r8, %r8
	ld %r4, 768(%r3)
	ld %r5, 736(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 736(%r3)
	ld %r4, 776(%r3)
	ld %r5, 744(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 744(%r3)
	ld %r4, 784(%r3)
	ld %r5, 752(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 752(%r3)
	ld %r4, 792(%r3)
	ld %r5, 760(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 760(%r3)
	lis %r11, -1362
	ori %r11, %r11, 61381
	stw %r11, 704(%r3)
	lis %r11, 30398
	ori %r11, %r11, 27979
	stw %r11, 708(%r3)
	lis %r11, 25848
	ori %r11, %r11, 12187
	stw %r11, 712(%r3)
	lis %r11, 8143
	ori %r11, %r11, 23062
	stw %r11, 716(%r3)
	lis %r11, -28588
	ori %r11, %r11, 37125
	stw %r11, 720(%r3)
	lis %r11, -26961
	ori %r11, %r11, 22013
	stw %r11, 724(%r3)
	lis %r11, -27364
	ori %r11, %r11, 31856
	stw %r11, 728(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 732(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 768(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 772(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 776(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 780(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 784(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 788(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 792(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 796(%r3)
	and %r10, %r7, %r8
	ld %r4, 704(%r3)
	ld %r5, 512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 512(%r3)
	ld %r4, 712(%r3)
	ld %r5, 520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 520(%r3)
	ld %r4, 720(%r3)
	ld %r5, 528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 528(%r3)
	ld %r4, 728(%r3)
	ld %r5, 536(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 536(%r3)
	ld %r4, 736(%r3)
	ld %r5, 544(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 544(%r3)
	ld %r4, 744(%r3)
	ld %r5, 552(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 552(%r3)
	ld %r4, 752(%r3)
	ld %r5, 560(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 560(%r3)
	ld %r4, 760(%r3)
	ld %r5, 568(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 568(%r3)
	ld %r4, 768(%r3)
	ld %r5, 576(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 576(%r3)
	ld %r4, 776(%r3)
	ld %r5, 584(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 584(%r3)
	ld %r4, 784(%r3)
	ld %r5, 592(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 592(%r3)
	ld %r4, 792(%r3)
	ld %r5, 600(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 600(%r3)
	bl {vg_p224_inv_mod_p}
	li %r4, 1152
	li %r5, 512
	li %r6, 992
	bl {vg_p224_mul_mod_p}
	li %r4, 1184
	li %r5, 1152
	li %r6, 192
	bl {vg_p224_mul_mod_p}
	li %r4, 1216
	li %r5, 1184
	li %r6, 160
	bl {vg_p224_add_mod_n}
	li %r4, 1248
	li %r5, 1056
	li %r6, 384
	bl {vg_p224_mul_mod_n}
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 1088(%r3)
	lwz %r8, 96(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1092(%r3)
	lwz %r8, 100(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1096(%r3)
	lwz %r8, 104(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1100(%r3)
	lwz %r8, 108(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1104(%r3)
	lwz %r8, 112(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1108(%r3)
	lwz %r8, 116(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1112(%r3)
	lwz %r8, 120(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1116(%r3)
	lwz %r8, 124(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 1088(%r3)
	ld %r4, 1096(%r3)
	or %r5, %r5, %r4
	ld %r4, 1104(%r3)
	or %r5, %r5, %r4
	ld %r4, 1112(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 1472(%r3)
	and %r4, %r4, %r5
	std %r4, 1472(%r3)
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 1056(%r3)
	lwz %r8, 96(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1060(%r3)
	lwz %r8, 100(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1064(%r3)
	lwz %r8, 104(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1068(%r3)
	lwz %r8, 108(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1072(%r3)
	lwz %r8, 112(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1076(%r3)
	lwz %r8, 116(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1080(%r3)
	lwz %r8, 120(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 1084(%r3)
	lwz %r8, 124(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 1056(%r3)
	ld %r4, 1064(%r3)
	or %r5, %r5, %r4
	ld %r4, 1072(%r3)
	or %r5, %r5, %r4
	ld %r4, 1080(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 1472(%r3)
	and %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r5, 1216(%r3)
	ld %r4, 1224(%r3)
	or %r5, %r5, %r4
	ld %r4, 1232(%r3)
	or %r5, %r5, %r4
	ld %r4, 1240(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 1472(%r3)
	and %r4, %r4, %r5
	std %r4, 1472(%r3)
	bl {vg_p224_inv_mod_n}
	li %r4, 1280
	li %r5, 1216
	li %r6, 384
	bl {vg_p224_mul_mod_n}
	li %r4, 1312
	li %r5, 1088
	li %r6, 384
	bl {vg_p224_mul_mod_n}
	li %r4, 1344
	li %r5, 1120
	li %r6, 384
	bl {vg_p224_mul_mod_n}
	li %r4, 1376
	li %r5, 1280
	li %r6, 1312
	bl {vg_p224_mul_mod_n}
	li %r4, 1376
	li %r5, 1376
	li %r6, 1344
	bl {vg_p224_add_mod_n}
	li %r4, 1408
	li %r5, 992
	li %r6, 1376
	bl {vg_p224_mul_mod_n}
	li %r4, 1440
	li %r5, 1408
	li %r6, 192
	bl {vg_p224_mul_mod_n}
	ld %r5, 1440(%r3)
	ld %r4, 1448(%r3)
	or %r5, %r5, %r4
	ld %r4, 1456(%r3)
	or %r5, %r5, %r4
	ld %r4, 1464(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 1472(%r3)
	and %r4, %r4, %r5
	std %r4, 1472(%r3)
	ld %r10, 1472(%r3)
	ld %r4, 1216(%r3)
	and %r4, %r4, %r10
	li %r6, 20
	stdbrx %r4, %r14, %r6
	ld %r4, 1224(%r3)
	and %r4, %r4, %r10
	li %r6, 12
	stdbrx %r4, %r14, %r6
	ld %r4, 1232(%r3)
	and %r4, %r4, %r10
	li %r6, 4
	stdbrx %r4, %r14, %r6
	ld %r4, 1240(%r3)
	and %r4, %r4, %r10
	rldicl %r5, %r4, 40, 24
	stb %r5, 0(%r14)
	rldicl %r5, %r4, 48, 16
	stb %r5, 1(%r14)
	rldicl %r5, %r4, 56, 8
	stb %r5, 2(%r14)
	stb %r4, 3(%r14)
	ld %r4, 1440(%r3)
	and %r4, %r4, %r10
	li %r6, 48
	stdbrx %r4, %r14, %r6
	ld %r4, 1448(%r3)
	and %r4, %r4, %r10
	li %r6, 40
	stdbrx %r4, %r14, %r6
	ld %r4, 1456(%r3)
	and %r4, %r4, %r10
	li %r6, 32
	stdbrx %r4, %r14, %r6
	ld %r4, 1464(%r3)
	and %r4, %r4, %r10
	rldicl %r5, %r4, 40, 24
	stb %r5, 28(%r14)
	rldicl %r5, %r4, 48, 16
	stb %r5, 29(%r14)
	rldicl %r5, %r4, 56, 8
	stb %r5, 30(%r14)
	stb %r4, 31(%r14)
	li %r4, 1
	and %r4, %r10, %r4
	ld %r0, 16(%r3)
	mtlr %r0
	ld %r14, 0(%r3)
	ld %r31, 8(%r3)
	or %r3, %r4, %r4
	blr

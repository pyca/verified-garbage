// The functions of `src/internal/vg_ed25519_comb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb:
	mflr %r3
	std %r3, 1552(%r6)
	li %r0, 1
	li %r15, 0
20:
	add %r8, %r6, %r15
	lbz %r9, 1152(%r8)
	rldicr %r10, %r15, 2, 61
	add %r10, %r6, %r10
	and %r11, %r9, %r0
	stb %r11, 1216(%r10)
	rldicl %r11, %r9, 63, 1
	and %r11, %r11, %r0
	stb %r11, 1217(%r10)
	rldicl %r11, %r9, 62, 2
	and %r11, %r11, %r0
	stb %r11, 1218(%r10)
	rldicl %r11, %r9, 61, 3
	and %r11, %r11, %r0
	stb %r11, 1219(%r10)
	addi %r15, %r15, 1
	addi %r12, %r15, -64
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 736(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 740(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 744(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 748(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 752(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 756(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 760(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 764(%r6)
	lis %r7, 3906
	ori %r7, %r7, 10790
	stw %r7, 64(%r6)
	lis %r7, 27792
	ori %r7, %r7, 64995
	stw %r7, 68(%r6)
	lis %r7, -801
	ori %r7, %r7, 58777
	stw %r7, 72(%r6)
	lis %r7, -26992
	ori %r7, %r7, 9206
	stw %r7, 76(%r6)
	lis %r7, 27822
	ori %r7, %r7, 42603
	stw %r7, 80(%r6)
	lis %r7, -24034
	ori %r7, %r7, 53266
	stw %r7, 84(%r6)
	lis %r7, -16603
	ori %r7, %r7, 63758
	stw %r7, 88(%r6)
	lis %r7, 25346
	ori %r7, %r7, 34234
	stw %r7, 92(%r6)
	lis %r7, 25377
	ori %r7, %r7, 50432
	stw %r7, 96(%r6)
	lis %r7, -14277
	ori %r7, %r7, 41034
	stw %r7, 100(%r6)
	lis %r7, -1849
	ori %r7, %r7, 8128
	stw %r7, 104(%r6)
	lis %r7, -25293
	ori %r7, %r7, 27471
	stw %r7, 108(%r6)
	lis %r7, -8555
	ori %r7, %r7, 58610
	stw %r7, 112(%r6)
	lis %r7, -10659
	ori %r7, %r7, 12529
	stw %r7, 116(%r6)
	lis %r7, -29276
	ori %r7, %r7, 57671
	stw %r7, 120(%r6)
	lis %r7, 26558
	ori %r7, %r7, 54404
	stw %r7, 124(%r6)
	lis %r7, 0
	ori %r7, %r7, 1
	stw %r7, 128(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 132(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 136(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 140(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 144(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 148(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 152(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 156(%r6)
	lis %r7, 4070
	ori %r7, %r7, 15297
	stw %r7, 160(%r6)
	lis %r7, 27017
	ori %r7, %r7, 15639
	stw %r7, 164(%r6)
	lis %r7, 3986
	ori %r7, %r7, 39793
	stw %r7, 168(%r6)
	lis %r7, 1434
	ori %r7, %r7, 44046
	stw %r7, 172(%r6)
	lis %r7, 1876
	ori %r7, %r7, 57996
	stw %r7, 176(%r6)
	lis %r7, 14015
	ori %r7, %r7, 39643
	stw %r7, 180(%r6)
	lis %r7, 12337
	ori %r7, %r7, 26073
	stw %r7, 184(%r6)
	lis %r7, 17286
	ori %r7, %r7, 46295
	stw %r7, 188(%r6)
	lis %r7, -12726
	ori %r7, %r7, 4722
	stw %r7, 608(%r6)
	lis %r7, 26512
	ori %r7, %r7, 26269
	stw %r7, 612(%r6)
	lis %r7, 3691
	ori %r7, %r7, 54097
	stw %r7, 616(%r6)
	lis %r7, -2139
	ori %r7, %r7, 38636
	stw %r7, 620(%r6)
	lis %r7, 973
	ori %r7, %r7, 5995
	stw %r7, 624(%r6)
	lis %r7, -25083
	ori %r7, %r7, 15919
	stw %r7, 628(%r6)
	lis %r7, 27548
	ori %r7, %r7, 60574
	stw %r7, 632(%r6)
	lis %r7, 11706
	ori %r7, %r7, 60882
	stw %r7, 636(%r6)
	lis %r7, 26908
	ori %r7, %r7, 62161
	stw %r7, 640(%r6)
	lis %r7, -5503
	ori %r7, %r7, 62764
	stw %r7, 644(%r6)
	lis %r7, -30978
	ori %r7, %r7, 1956
	stw %r7, 648(%r6)
	lis %r7, 1547
	ori %r7, %r7, 16252
	stw %r7, 652(%r6)
	lis %r7, -31609
	ori %r7, %r7, 3188
	stw %r7, 656(%r6)
	lis %r7, -22935
	ori %r7, %r7, 31420
	stw %r7, 660(%r6)
	lis %r7, -28589
	ori %r7, %r7, 3145
	stw %r7, 664(%r6)
	lis %r7, 14914
	ori %r7, %r7, 13022
	stw %r7, 668(%r6)
	lis %r7, 0
	ori %r7, %r7, 1
	stw %r7, 672(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 676(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 680(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 684(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 688(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 692(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 696(%r6)
	lis %r7, 0
	ori %r7, %r7, 0
	stw %r7, 700(%r6)
	lis %r7, -7793
	ori %r7, %r7, 46578
	stw %r7, 704(%r6)
	lis %r7, -19083
	ori %r7, %r7, 10386
	stw %r7, 708(%r6)
	lis %r7, 17204
	ori %r7, %r7, 47556
	stw %r7, 712(%r6)
	lis %r7, 31994
	ori %r7, %r7, 50293
	stw %r7, 716(%r6)
	lis %r7, 16575
	ori %r7, %r7, 50261
	stw %r7, 720(%r6)
	lis %r7, 12614
	ori %r7, %r7, 59961
	stw %r7, 724(%r6)
	lis %r7, 31034
	ori %r7, %r7, 5139
	stw %r7, 728(%r6)
	lis %r7, 21492
	ori %r7, %r7, 45818
	stw %r7, 732(%r6)
	lbz %r11, 1471(%r6)
	li %r12, 0
	subf %r11, %r11, %r12
	lwz %r5, 64(%r6)
	lwz %r7, 608(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 64(%r6)
	stw %r7, 608(%r6)
	lwz %r5, 68(%r6)
	lwz %r7, 612(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 68(%r6)
	stw %r7, 612(%r6)
	lwz %r5, 72(%r6)
	lwz %r7, 616(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 72(%r6)
	stw %r7, 616(%r6)
	lwz %r5, 76(%r6)
	lwz %r7, 620(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 76(%r6)
	stw %r7, 620(%r6)
	lwz %r5, 80(%r6)
	lwz %r7, 624(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 80(%r6)
	stw %r7, 624(%r6)
	lwz %r5, 84(%r6)
	lwz %r7, 628(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 84(%r6)
	stw %r7, 628(%r6)
	lwz %r5, 88(%r6)
	lwz %r7, 632(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 88(%r6)
	stw %r7, 632(%r6)
	lwz %r5, 92(%r6)
	lwz %r7, 636(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 92(%r6)
	stw %r7, 636(%r6)
	lwz %r5, 96(%r6)
	lwz %r7, 640(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 96(%r6)
	stw %r7, 640(%r6)
	lwz %r5, 100(%r6)
	lwz %r7, 644(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 100(%r6)
	stw %r7, 644(%r6)
	lwz %r5, 104(%r6)
	lwz %r7, 648(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 104(%r6)
	stw %r7, 648(%r6)
	lwz %r5, 108(%r6)
	lwz %r7, 652(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 108(%r6)
	stw %r7, 652(%r6)
	lwz %r5, 112(%r6)
	lwz %r7, 656(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 112(%r6)
	stw %r7, 656(%r6)
	lwz %r5, 116(%r6)
	lwz %r7, 660(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 116(%r6)
	stw %r7, 660(%r6)
	lwz %r5, 120(%r6)
	lwz %r7, 664(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 120(%r6)
	stw %r7, 664(%r6)
	lwz %r5, 124(%r6)
	lwz %r7, 668(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 124(%r6)
	stw %r7, 668(%r6)
	lwz %r5, 128(%r6)
	lwz %r7, 672(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 128(%r6)
	stw %r7, 672(%r6)
	lwz %r5, 132(%r6)
	lwz %r7, 676(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 132(%r6)
	stw %r7, 676(%r6)
	lwz %r5, 136(%r6)
	lwz %r7, 680(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 136(%r6)
	stw %r7, 680(%r6)
	lwz %r5, 140(%r6)
	lwz %r7, 684(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 140(%r6)
	stw %r7, 684(%r6)
	lwz %r5, 144(%r6)
	lwz %r7, 688(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 144(%r6)
	stw %r7, 688(%r6)
	lwz %r5, 148(%r6)
	lwz %r7, 692(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 148(%r6)
	stw %r7, 692(%r6)
	lwz %r5, 152(%r6)
	lwz %r7, 696(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 152(%r6)
	stw %r7, 696(%r6)
	lwz %r5, 156(%r6)
	lwz %r7, 700(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 156(%r6)
	stw %r7, 700(%r6)
	lwz %r5, 160(%r6)
	lwz %r7, 704(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 160(%r6)
	stw %r7, 704(%r6)
	lwz %r5, 164(%r6)
	lwz %r7, 708(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 164(%r6)
	stw %r7, 708(%r6)
	lwz %r5, 168(%r6)
	lwz %r7, 712(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 168(%r6)
	stw %r7, 712(%r6)
	lwz %r5, 172(%r6)
	lwz %r7, 716(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 172(%r6)
	stw %r7, 716(%r6)
	lwz %r5, 176(%r6)
	lwz %r7, 720(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 176(%r6)
	stw %r7, 720(%r6)
	lwz %r5, 180(%r6)
	lwz %r7, 724(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 180(%r6)
	stw %r7, 724(%r6)
	lwz %r5, 184(%r6)
	lwz %r7, 728(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 184(%r6)
	stw %r7, 728(%r6)
	lwz %r5, 188(%r6)
	lwz %r7, 732(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 188(%r6)
	stw %r7, 732(%r6)
	li %r15, 0
	addi %r3, %r15, 7
	rldicl %r3, %r3, 59, 5
	li %r12, 25
	mulld %r3, %r3, %r12
	subf %r3, %r3, %r15
	li %r12, 1536
	mulld %r3, %r3, %r12
	bcl 20, 31, 2f
2:
	mflr %r16
	addis %r16, %r16, ({VG_ED25519_COMB}
	addi %r16, %r16, ({VG_ED25519_COMB}
	add %r16, %r16, %r3
	addi %r3, %r15, 7
	rldicl %r3, %r3, 59, 5
	li %r12, 255
	mulld %r3, %r3, %r12
	rldicr %r12, %r15, 3, 60
	add %r12, %r12, %r15
	add %r12, %r12, %r15
	addi %r12, %r12, 5
	subf %r12, %r3, %r12
	add %r12, %r6, %r12
	lbz %r3, 1220(%r12)
	lbz %r0, 1219(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	lbz %r0, 1218(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	lbz %r0, 1217(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	lbz %r0, 1216(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	li %r0, 0
	addi %r3, %r3, -16
	rldicl %r12, %r3, 1, 63
	subf %r12, %r12, %r0
	std %r12, 56(%r6)
	xor %r3, %r3, %r12
	subf %r3, %r12, %r3
	addi %r12, %r3, -1
	rldicl %r12, %r12, 1, 63
	std %r12, 1480(%r6)
	xori %r14, %r3, 1
	addi %r14, %r14, -1
	rldicl %r14, %r14, 1, 63
	subf %r14, %r14, %r0
	xori %r17, %r3, 2
	addi %r17, %r17, -1
	rldicl %r17, %r17, 1, 63
	subf %r17, %r17, %r0
	xori %r18, %r3, 3
	addi %r18, %r18, -1
	rldicl %r18, %r18, 1, 63
	subf %r18, %r18, %r0
	xori %r19, %r3, 4
	addi %r19, %r19, -1
	rldicl %r19, %r19, 1, 63
	subf %r19, %r19, %r0
	xori %r26, %r3, 5
	addi %r26, %r26, -1
	rldicl %r26, %r26, 1, 63
	subf %r26, %r26, %r0
	xori %r28, %r3, 6
	addi %r28, %r28, -1
	rldicl %r28, %r28, 1, 63
	subf %r28, %r28, %r0
	xori %r29, %r3, 7
	addi %r29, %r29, -1
	rldicl %r29, %r29, 1, 63
	subf %r29, %r29, %r0
	xori %r30, %r3, 8
	addi %r30, %r30, -1
	rldicl %r30, %r30, 1, 63
	subf %r30, %r30, %r0
	xori %r31, %r3, 9
	addi %r31, %r31, -1
	rldicl %r31, %r31, 1, 63
	subf %r31, %r31, %r0
	xori %r12, %r3, 10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1488(%r6)
	xori %r12, %r3, 11
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1496(%r6)
	xori %r12, %r3, 12
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1504(%r6)
	xori %r12, %r3, 13
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1512(%r6)
	xori %r12, %r3, 14
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1520(%r6)
	xori %r12, %r3, 15
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1528(%r6)
	xori %r12, %r3, 16
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1536(%r6)
	ld %r12, 1480(%r6)
	ld %r0, 0(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 96(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 192(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 288(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 384(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 480(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 576(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 672(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 768(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 864(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 960(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1056(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1152(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1248(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1344(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1440(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 192(%r6)
	li %r12, 0
	ld %r0, 8(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 104(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 200(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 296(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 392(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 488(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 584(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 680(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 776(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 872(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 968(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1064(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1160(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1256(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1352(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1448(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 200(%r6)
	li %r12, 0
	ld %r0, 16(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 112(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 208(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 304(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 400(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 496(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 592(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 688(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 784(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 880(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 976(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1072(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1168(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1264(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1360(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1456(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 208(%r6)
	li %r12, 0
	ld %r0, 24(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 120(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 216(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 312(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 408(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 504(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 600(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 696(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 792(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 888(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 984(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1080(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1176(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1272(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1368(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1464(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 216(%r6)
	ld %r12, 1480(%r6)
	ld %r0, 32(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 128(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 224(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 320(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 416(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 512(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 608(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 704(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 800(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 896(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 992(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1088(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1184(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1280(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1376(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1472(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 224(%r6)
	li %r12, 0
	ld %r0, 40(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 136(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 232(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 328(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 424(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 520(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 616(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 712(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 808(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 904(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1000(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1096(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1192(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1288(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1384(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1480(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 232(%r6)
	li %r12, 0
	ld %r0, 48(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 144(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 240(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 336(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 432(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 528(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 624(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 720(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 816(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 912(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1008(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1104(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1200(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1296(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1392(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1488(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 240(%r6)
	li %r12, 0
	ld %r0, 56(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 152(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 248(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 344(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 440(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 536(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 632(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 728(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 824(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 920(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1016(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1112(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1208(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1304(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1400(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1496(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 248(%r6)
	li %r12, 0
	ld %r0, 64(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 160(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 256(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 352(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 448(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 544(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 640(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 736(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 832(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 928(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1024(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1120(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1216(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1312(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1408(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1504(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 256(%r6)
	li %r12, 0
	ld %r0, 72(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 168(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 264(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 360(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 456(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 552(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 648(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 744(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 840(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 936(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1032(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1128(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1224(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1320(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1416(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1512(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 264(%r6)
	li %r12, 0
	ld %r0, 80(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 176(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 272(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 368(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 464(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 560(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 656(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 752(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 848(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 944(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1040(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1136(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1232(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1328(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1424(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1520(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 272(%r6)
	li %r12, 0
	ld %r0, 88(%r16)
	and %r0, %r0, %r14
	or %r12, %r12, %r0
	ld %r0, 184(%r16)
	and %r0, %r0, %r17
	or %r12, %r12, %r0
	ld %r0, 280(%r16)
	and %r0, %r0, %r18
	or %r12, %r12, %r0
	ld %r0, 376(%r16)
	and %r0, %r0, %r19
	or %r12, %r12, %r0
	ld %r0, 472(%r16)
	and %r0, %r0, %r26
	or %r12, %r12, %r0
	ld %r0, 568(%r16)
	and %r0, %r0, %r28
	or %r12, %r12, %r0
	ld %r0, 664(%r16)
	and %r0, %r0, %r29
	or %r12, %r12, %r0
	ld %r0, 760(%r16)
	and %r0, %r0, %r30
	or %r12, %r12, %r0
	ld %r0, 856(%r16)
	and %r0, %r0, %r31
	or %r12, %r12, %r0
	ld %r0, 952(%r16)
	ld %r3, 1488(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1048(%r16)
	ld %r3, 1496(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1144(%r16)
	ld %r3, 1504(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1240(%r16)
	ld %r3, 1512(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1336(%r16)
	ld %r3, 1520(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1432(%r16)
	ld %r3, 1528(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	ld %r0, 1528(%r16)
	ld %r3, 1536(%r6)
	and %r0, %r0, %r3
	or %r12, %r12, %r0
	std %r12, 280(%r6)
	li %r15, 1
	addi %r3, %r15, 7
	rldicl %r3, %r3, 59, 5
	li %r12, 25
	mulld %r3, %r3, %r12
	subf %r3, %r3, %r15
	li %r12, 1536
	mulld %r3, %r3, %r12
	bcl 20, 31, 2f
2:
	mflr %r16
	addis %r16, %r16, ({VG_ED25519_COMB}
	addi %r16, %r16, ({VG_ED25519_COMB}
	add %r16, %r16, %r3
21:
	ld %r8, 736(%r6)
	ld %r4, 256(%r6)
	subfc %r8, %r4, %r8
	ld %r9, 744(%r6)
	ld %r4, 264(%r6)
	subfe %r9, %r4, %r9
	ld %r10, 752(%r6)
	ld %r4, 272(%r6)
	subfe %r10, %r4, %r10
	ld %r11, 760(%r6)
	ld %r4, 280(%r6)
	subfe %r11, %r4, %r11
	li %r5, 38
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	std %r8, 288(%r6)
	std %r9, 296(%r6)
	std %r10, 304(%r6)
	std %r11, 312(%r6)
	ld %r11, 56(%r6)
	lwz %r5, 192(%r6)
	lwz %r7, 224(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 192(%r6)
	stw %r7, 224(%r6)
	lwz %r5, 196(%r6)
	lwz %r7, 228(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 196(%r6)
	stw %r7, 228(%r6)
	lwz %r5, 200(%r6)
	lwz %r7, 232(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 200(%r6)
	stw %r7, 232(%r6)
	lwz %r5, 204(%r6)
	lwz %r7, 236(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 204(%r6)
	stw %r7, 236(%r6)
	lwz %r5, 208(%r6)
	lwz %r7, 240(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 208(%r6)
	stw %r7, 240(%r6)
	lwz %r5, 212(%r6)
	lwz %r7, 244(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 212(%r6)
	stw %r7, 244(%r6)
	lwz %r5, 216(%r6)
	lwz %r7, 248(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 216(%r6)
	stw %r7, 248(%r6)
	lwz %r5, 220(%r6)
	lwz %r7, 252(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 220(%r6)
	stw %r7, 252(%r6)
	lwz %r5, 256(%r6)
	lwz %r7, 288(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 256(%r6)
	stw %r7, 288(%r6)
	lwz %r5, 260(%r6)
	lwz %r7, 292(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 260(%r6)
	stw %r7, 292(%r6)
	lwz %r5, 264(%r6)
	lwz %r7, 296(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 264(%r6)
	stw %r7, 296(%r6)
	lwz %r5, 268(%r6)
	lwz %r7, 300(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 268(%r6)
	stw %r7, 300(%r6)
	lwz %r5, 272(%r6)
	lwz %r7, 304(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 272(%r6)
	stw %r7, 304(%r6)
	lwz %r5, 276(%r6)
	lwz %r7, 308(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 276(%r6)
	stw %r7, 308(%r6)
	lwz %r5, 280(%r6)
	lwz %r7, 312(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 280(%r6)
	stw %r7, 312(%r6)
	lwz %r5, 284(%r6)
	lwz %r7, 316(%r6)
	xor %r8, %r5, %r7
	and %r8, %r8, %r11
	xor %r5, %r5, %r8
	xor %r7, %r7, %r8
	stw %r5, 284(%r6)
	stw %r7, 316(%r6)
	addi %r3, %r15, 7
	rldicl %r3, %r3, 59, 5
	li %r12, 255
	mulld %r3, %r3, %r12
	rldicr %r12, %r15, 3, 60
	add %r12, %r12, %r15
	add %r12, %r12, %r15
	addi %r12, %r12, 5
	subf %r12, %r3, %r12
	add %r12, %r6, %r12
	lbz %r3, 1220(%r12)
	lbz %r0, 1219(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	lbz %r0, 1218(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	lbz %r0, 1217(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	lbz %r0, 1216(%r12)
	add %r3, %r3, %r3
	add %r3, %r3, %r0
	li %r0, 0
	addi %r3, %r3, -16
	rldicl %r12, %r3, 1, 63
	subf %r12, %r12, %r0
	std %r12, 56(%r6)
	xor %r3, %r3, %r12
	subf %r3, %r12, %r3
	addi %r12, %r3, -1
	rldicl %r12, %r12, 1, 63
	std %r12, 1480(%r6)
	xori %r14, %r3, 1
	addi %r14, %r14, -1
	rldicl %r14, %r14, 1, 63
	subf %r14, %r14, %r0
	xori %r17, %r3, 2
	addi %r17, %r17, -1
	rldicl %r17, %r17, 1, 63
	subf %r17, %r17, %r0
	xori %r18, %r3, 3
	addi %r18, %r18, -1
	rldicl %r18, %r18, 1, 63
	subf %r18, %r18, %r0
	xori %r19, %r3, 4
	addi %r19, %r19, -1
	rldicl %r19, %r19, 1, 63
	subf %r19, %r19, %r0
	xori %r26, %r3, 5
	addi %r26, %r26, -1
	rldicl %r26, %r26, 1, 63
	subf %r26, %r26, %r0
	xori %r28, %r3, 6
	addi %r28, %r28, -1
	rldicl %r28, %r28, 1, 63
	subf %r28, %r28, %r0
	xori %r29, %r3, 7
	addi %r29, %r29, -1
	rldicl %r29, %r29, 1, 63
	subf %r29, %r29, %r0
	xori %r30, %r3, 8
	addi %r30, %r30, -1
	rldicl %r30, %r30, 1, 63
	subf %r30, %r30, %r0
	xori %r31, %r3, 9
	addi %r31, %r31, -1
	rldicl %r31, %r31, 1, 63
	subf %r31, %r31, %r0
	xori %r12, %r3, 10
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1488(%r6)
	xori %r12, %r3, 11
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1496(%r6)
	xori %r12, %r3, 12
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1504(%r6)
	xori %r12, %r3, 13
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1512(%r6)
	xori %r12, %r3, 14
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1520(%r6)
	xori %r12, %r3, 15
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1528(%r6)
	xori %r12, %r3, 16
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	subf %r12, %r12, %r0
	std %r12, 1536(%r6)
	ld %r8, 96(%r6)
	ld %r4, 64(%r6)
	subfc %r8, %r4, %r8
	ld %r9, 104(%r6)
	ld %r4, 72(%r6)
	subfe %r9, %r4, %r9
	ld %r10, 112(%r6)
	ld %r4, 80(%r6)
	subfe %r10, %r4, %r10
	ld %r11, 120(%r6)
	ld %r4, 88(%r6)
	subfe %r11, %r4, %r11
	li %r5, 38
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	std %r8, 320(%r6)
	std %r9, 328(%r6)
	std %r10, 336(%r6)
	std %r11, 344(%r6)
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r4, 320(%r6)
	ld %r5, 192(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 328(%r6)
	ld %r5, 192(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 320(%r6)
	ld %r5, 200(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 336(%r6)
	ld %r5, 192(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 328(%r6)
	ld %r5, 200(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 320(%r6)
	ld %r5, 208(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 344(%r6)
	ld %r5, 192(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 336(%r6)
	ld %r5, 200(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 328(%r6)
	ld %r5, 208(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 320(%r6)
	ld %r5, 216(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 344(%r6)
	ld %r5, 200(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 336(%r6)
	ld %r5, 208(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 328(%r6)
	ld %r5, 216(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 344(%r6)
	ld %r5, 208(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 336(%r6)
	ld %r5, 216(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 344(%r6)
	ld %r5, 216(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 320(%r6)
	std %r9, 328(%r6)
	std %r10, 336(%r6)
	std %r11, 344(%r6)
	ld %r8, 96(%r6)
	ld %r4, 64(%r6)
	addc %r8, %r8, %r4
	ld %r9, 104(%r6)
	ld %r4, 72(%r6)
	adde %r9, %r9, %r4
	ld %r10, 112(%r6)
	ld %r4, 80(%r6)
	adde %r10, %r10, %r4
	ld %r11, 120(%r6)
	ld %r4, 88(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 352(%r6)
	std %r9, 360(%r6)
	std %r10, 368(%r6)
	std %r11, 376(%r6)
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r4, 352(%r6)
	ld %r5, 224(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 360(%r6)
	ld %r5, 224(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 352(%r6)
	ld %r5, 232(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 368(%r6)
	ld %r5, 224(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 360(%r6)
	ld %r5, 232(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 352(%r6)
	ld %r5, 240(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 376(%r6)
	ld %r5, 224(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 368(%r6)
	ld %r5, 232(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 360(%r6)
	ld %r5, 240(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 352(%r6)
	ld %r5, 248(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 376(%r6)
	ld %r5, 232(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 368(%r6)
	ld %r5, 240(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 360(%r6)
	ld %r5, 248(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 376(%r6)
	ld %r5, 240(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 368(%r6)
	ld %r5, 248(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 376(%r6)
	ld %r5, 248(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 352(%r6)
	std %r9, 360(%r6)
	std %r10, 368(%r6)
	std %r11, 376(%r6)
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r4, 160(%r6)
	ld %r5, 256(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 168(%r6)
	ld %r5, 256(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 160(%r6)
	ld %r5, 264(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 176(%r6)
	ld %r5, 256(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 168(%r6)
	ld %r5, 264(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 160(%r6)
	ld %r5, 272(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 184(%r6)
	ld %r5, 256(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 176(%r6)
	ld %r5, 264(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 168(%r6)
	ld %r5, 272(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 160(%r6)
	ld %r5, 280(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 184(%r6)
	ld %r5, 264(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 176(%r6)
	ld %r5, 272(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 168(%r6)
	ld %r5, 280(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 184(%r6)
	ld %r5, 272(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 176(%r6)
	ld %r5, 280(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 184(%r6)
	ld %r5, 280(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 384(%r6)
	std %r9, 392(%r6)
	std %r10, 400(%r6)
	std %r11, 408(%r6)
	ld %r8, 128(%r6)
	ld %r4, 128(%r6)
	addc %r8, %r8, %r4
	ld %r9, 136(%r6)
	ld %r4, 136(%r6)
	adde %r9, %r9, %r4
	ld %r10, 144(%r6)
	ld %r4, 144(%r6)
	adde %r10, %r10, %r4
	ld %r11, 152(%r6)
	ld %r4, 152(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 416(%r6)
	std %r9, 424(%r6)
	std %r10, 432(%r6)
	std %r11, 440(%r6)
	ld %r8, 352(%r6)
	ld %r12, 1480(%r6)
	ld %r4, 320(%r6)
	ld %r0, 0(%r16)
	subfc %r8, %r4, %r8
	and %r0, %r0, %r14
	ld %r9, 360(%r6)
	or %r12, %r12, %r0
	ld %r4, 328(%r6)
	ld %r0, 96(%r16)
	subfe %r9, %r4, %r9
	ld %r10, 368(%r6)
	and %r0, %r0, %r17
	ld %r4, 336(%r6)
	or %r12, %r12, %r0
	subfe %r10, %r4, %r10
	ld %r0, 192(%r16)
	ld %r11, 376(%r6)
	and %r0, %r0, %r18
	ld %r4, 344(%r6)
	subfe %r11, %r4, %r11
	or %r12, %r12, %r0
	li %r5, 38
	ld %r0, 288(%r16)
	subfe %r7, %r7, %r7
	and %r0, %r0, %r19
	and %r4, %r7, %r5
	or %r12, %r12, %r0
	li %r7, 0
	subfc %r8, %r4, %r8
	ld %r0, 384(%r16)
	subfe %r9, %r7, %r9
	and %r0, %r0, %r26
	subfe %r10, %r7, %r10
	or %r12, %r12, %r0
	subfe %r11, %r7, %r11
	ld %r0, 480(%r16)
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	and %r0, %r0, %r28
	li %r7, 0
	or %r12, %r12, %r0
	subfc %r8, %r4, %r8
	ld %r0, 576(%r16)
	subfe %r9, %r7, %r9
	and %r0, %r0, %r29
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	or %r12, %r12, %r0
	std %r8, 448(%r6)
	ld %r0, 672(%r16)
	std %r9, 456(%r6)
	and %r0, %r0, %r30
	std %r10, 464(%r6)
	or %r12, %r12, %r0
	std %r11, 472(%r6)
	ld %r0, 768(%r16)
	ld %r8, 352(%r6)
	ld %r4, 320(%r6)
	and %r0, %r0, %r31
	addc %r8, %r8, %r4
	or %r12, %r12, %r0
	ld %r9, 360(%r6)
	ld %r0, 864(%r16)
	ld %r4, 328(%r6)
	ld %r3, 1488(%r6)
	adde %r9, %r9, %r4
	ld %r10, 368(%r6)
	and %r0, %r0, %r3
	ld %r4, 336(%r6)
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 960(%r16)
	ld %r11, 376(%r6)
	ld %r3, 1496(%r6)
	ld %r4, 344(%r6)
	adde %r11, %r11, %r4
	and %r0, %r0, %r3
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	ld %r0, 1056(%r16)
	li %r5, 38
	ld %r3, 1504(%r6)
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	and %r0, %r0, %r3
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 1152(%r16)
	addze %r11, %r11
	ld %r3, 1512(%r6)
	li %r7, 0
	addze %r7, %r7
	and %r0, %r0, %r3
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 1248(%r16)
	addze %r9, %r9
	ld %r3, 1520(%r6)
	addze %r10, %r10
	addze %r11, %r11
	and %r0, %r0, %r3
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	ld %r0, 1344(%r16)
	std %r8, 480(%r6)
	ld %r3, 1528(%r6)
	std %r9, 488(%r6)
	and %r0, %r0, %r3
	std %r10, 496(%r6)
	std %r11, 504(%r6)
	or %r12, %r12, %r0
	ld %r8, 416(%r6)
	ld %r0, 1440(%r16)
	ld %r4, 384(%r6)
	ld %r3, 1536(%r6)
	subfc %r8, %r4, %r8
	and %r0, %r0, %r3
	ld %r9, 424(%r6)
	ld %r4, 392(%r6)
	or %r12, %r12, %r0
	subfe %r9, %r4, %r9
	std %r12, 192(%r6)
	ld %r10, 432(%r6)
	li %r12, 0
	ld %r4, 400(%r6)
	ld %r0, 8(%r16)
	subfe %r10, %r4, %r10
	ld %r11, 440(%r6)
	and %r0, %r0, %r14
	ld %r4, 408(%r6)
	or %r12, %r12, %r0
	subfe %r11, %r4, %r11
	ld %r0, 104(%r16)
	li %r5, 38
	and %r0, %r0, %r17
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	or %r12, %r12, %r0
	li %r7, 0
	ld %r0, 200(%r16)
	subfc %r8, %r4, %r8
	and %r0, %r0, %r18
	subfe %r9, %r7, %r9
	or %r12, %r12, %r0
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	ld %r0, 296(%r16)
	subfe %r7, %r7, %r7
	and %r0, %r0, %r19
	and %r4, %r7, %r5
	or %r12, %r12, %r0
	li %r7, 0
	ld %r0, 392(%r16)
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	and %r0, %r0, %r26
	subfe %r10, %r7, %r10
	or %r12, %r12, %r0
	subfe %r11, %r7, %r11
	ld %r0, 488(%r16)
	std %r8, 512(%r6)
	and %r0, %r0, %r28
	std %r9, 520(%r6)
	or %r12, %r12, %r0
	std %r10, 528(%r6)
	std %r11, 536(%r6)
	ld %r0, 584(%r16)
	ld %r8, 416(%r6)
	and %r0, %r0, %r29
	ld %r4, 384(%r6)
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 680(%r16)
	ld %r9, 424(%r6)
	ld %r4, 392(%r6)
	and %r0, %r0, %r30
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	ld %r10, 432(%r6)
	ld %r0, 776(%r16)
	ld %r4, 400(%r6)
	and %r0, %r0, %r31
	adde %r10, %r10, %r4
	ld %r11, 440(%r6)
	or %r12, %r12, %r0
	ld %r4, 408(%r6)
	ld %r0, 872(%r16)
	adde %r11, %r11, %r4
	ld %r3, 1488(%r6)
	li %r7, 0
	and %r0, %r0, %r3
	addze %r7, %r7
	li %r5, 38
	or %r12, %r12, %r0
	mulld %r4, %r7, %r5
	ld %r0, 968(%r16)
	addc %r8, %r8, %r4
	ld %r3, 1496(%r6)
	addze %r9, %r9
	and %r0, %r0, %r3
	addze %r10, %r10
	addze %r11, %r11
	or %r12, %r12, %r0
	li %r7, 0
	ld %r0, 1064(%r16)
	addze %r7, %r7
	ld %r3, 1504(%r6)
	mulld %r4, %r7, %r5
	and %r0, %r0, %r3
	addc %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 1160(%r16)
	addze %r11, %r11
	ld %r3, 1512(%r6)
	li %r7, 0
	and %r0, %r0, %r3
	addze %r7, %r7
	or %r12, %r12, %r0
	std %r8, 544(%r6)
	std %r9, 552(%r6)
	ld %r0, 1256(%r16)
	std %r10, 560(%r6)
	ld %r3, 1520(%r6)
	std %r11, 568(%r6)
	and %r0, %r0, %r3
	li %r8, 0
	or %r12, %r12, %r0
	li %r9, 0
	li %r10, 0
	ld %r0, 1352(%r16)
	ld %r4, 448(%r6)
	ld %r3, 1528(%r6)
	ld %r5, 512(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	ld %r0, 1448(%r16)
	adde %r9, %r9, %r4
	ld %r3, 1536(%r6)
	addze %r10, %r10
	and %r0, %r0, %r3
	std %r8, 864(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	ld %r4, 456(%r6)
	std %r12, 200(%r6)
	ld %r5, 512(%r6)
	li %r12, 0
	mulld %r7, %r4, %r5
	ld %r0, 16(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r14
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	ld %r0, 112(%r16)
	ld %r4, 448(%r6)
	and %r0, %r0, %r17
	ld %r5, 520(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r0, 208(%r16)
	addc %r9, %r9, %r7
	and %r0, %r0, %r18
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	ld %r0, 304(%r16)
	std %r9, 872(%r6)
	and %r0, %r0, %r19
	li %r9, 0
	ld %r4, 464(%r6)
	or %r12, %r12, %r0
	ld %r5, 512(%r6)
	ld %r0, 400(%r16)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r26
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	ld %r0, 496(%r16)
	addze %r9, %r9
	and %r0, %r0, %r28
	ld %r4, 456(%r6)
	or %r12, %r12, %r0
	ld %r5, 520(%r6)
	ld %r0, 592(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r29
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	ld %r0, 688(%r16)
	addze %r9, %r9
	and %r0, %r0, %r30
	ld %r4, 448(%r6)
	ld %r5, 528(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	ld %r0, 784(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r31
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 880(%r16)
	std %r10, 880(%r6)
	ld %r3, 1488(%r6)
	li %r10, 0
	and %r0, %r0, %r3
	ld %r4, 472(%r6)
	or %r12, %r12, %r0
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	ld %r0, 976(%r16)
	mulhdu %r4, %r4, %r5
	ld %r3, 1496(%r6)
	addc %r8, %r8, %r7
	and %r0, %r0, %r3
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 1072(%r16)
	ld %r4, 464(%r6)
	ld %r5, 520(%r6)
	ld %r3, 1504(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	ld %r0, 1168(%r16)
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r3, 1512(%r6)
	ld %r4, 456(%r6)
	and %r0, %r0, %r3
	ld %r5, 528(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	ld %r0, 1264(%r16)
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	ld %r3, 1520(%r6)
	adde %r9, %r9, %r4
	and %r0, %r0, %r3
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 448(%r6)
	ld %r0, 1360(%r16)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	ld %r3, 1528(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	ld %r0, 1456(%r16)
	addze %r10, %r10
	std %r8, 888(%r6)
	ld %r3, 1536(%r6)
	li %r8, 0
	and %r0, %r0, %r3
	ld %r4, 472(%r6)
	or %r12, %r12, %r0
	ld %r5, 520(%r6)
	std %r12, 208(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r9, %r9, %r7
	ld %r0, 24(%r16)
	adde %r10, %r10, %r4
	and %r0, %r0, %r14
	addze %r8, %r8
	or %r12, %r12, %r0
	ld %r4, 464(%r6)
	ld %r0, 120(%r16)
	ld %r5, 528(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	ld %r0, 216(%r16)
	adde %r10, %r10, %r4
	and %r0, %r0, %r18
	addze %r8, %r8
	ld %r4, 456(%r6)
	or %r12, %r12, %r0
	ld %r5, 536(%r6)
	ld %r0, 312(%r16)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r19
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	ld %r0, 408(%r16)
	addze %r8, %r8
	and %r0, %r0, %r26
	std %r9, 896(%r6)
	or %r12, %r12, %r0
	li %r9, 0
	ld %r0, 504(%r16)
	ld %r4, 472(%r6)
	ld %r5, 528(%r6)
	and %r0, %r0, %r28
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 600(%r16)
	addc %r10, %r10, %r7
	and %r0, %r0, %r29
	adde %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	ld %r4, 464(%r6)
	ld %r0, 696(%r16)
	ld %r5, 536(%r6)
	and %r0, %r0, %r30
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 792(%r16)
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	and %r0, %r0, %r31
	addze %r9, %r9
	or %r12, %r12, %r0
	std %r10, 904(%r6)
	ld %r0, 888(%r16)
	li %r10, 0
	ld %r3, 1488(%r6)
	ld %r4, 472(%r6)
	ld %r5, 536(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 984(%r16)
	addc %r8, %r8, %r7
	ld %r3, 1496(%r6)
	adde %r9, %r9, %r4
	addze %r10, %r10
	and %r0, %r0, %r3
	std %r8, 912(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	ld %r0, 1080(%r16)
	std %r9, 920(%r6)
	ld %r3, 1504(%r6)
	li %r9, 0
	li %r5, 38
	and %r0, %r0, %r3
	ld %r8, 864(%r6)
	or %r12, %r12, %r0
	ld %r4, 896(%r6)
	ld %r0, 1176(%r16)
	mulld %r4, %r4, %r5
	ld %r3, 1512(%r6)
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	and %r0, %r0, %r3
	ld %r4, 904(%r6)
	or %r12, %r12, %r0
	mulld %r4, %r4, %r5
	ld %r0, 1272(%r16)
	adde %r9, %r9, %r4
	ld %r3, 1520(%r6)
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	and %r0, %r0, %r3
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 1368(%r16)
	ld %r11, 888(%r6)
	ld %r3, 1528(%r6)
	ld %r4, 920(%r6)
	and %r0, %r0, %r3
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	or %r12, %r12, %r0
	li %r7, 0
	ld %r0, 1464(%r16)
	addze %r7, %r7
	ld %r3, 1536(%r6)
	ld %r4, 896(%r6)
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	or %r12, %r12, %r0
	ld %r4, 904(%r6)
	std %r12, 216(%r6)
	mulhdu %r4, %r4, %r5
	ld %r12, 1480(%r6)
	adde %r10, %r10, %r4
	ld %r0, 32(%r16)
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r14
	adde %r11, %r11, %r4
	or %r12, %r12, %r0
	ld %r4, 920(%r6)
	ld %r0, 128(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r17
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 224(%r16)
	addze %r9, %r9
	and %r0, %r0, %r18
	addze %r10, %r10
	or %r12, %r12, %r0
	addze %r11, %r11
	li %r7, 0
	ld %r0, 320(%r16)
	addze %r7, %r7
	and %r0, %r0, %r19
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 416(%r16)
	addze %r9, %r9
	addze %r10, %r10
	and %r0, %r0, %r26
	addze %r11, %r11
	or %r12, %r12, %r0
	li %r7, 0
	ld %r0, 512(%r16)
	addze %r7, %r7
	and %r0, %r0, %r28
	std %r8, 64(%r6)
	or %r12, %r12, %r0
	std %r9, 72(%r6)
	std %r10, 80(%r6)
	ld %r0, 608(%r16)
	std %r11, 88(%r6)
	and %r0, %r0, %r29
	li %r8, 0
	or %r12, %r12, %r0
	li %r9, 0
	ld %r0, 704(%r16)
	li %r10, 0
	ld %r4, 544(%r6)
	and %r0, %r0, %r30
	ld %r5, 480(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	ld %r0, 800(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r31
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 896(%r16)
	std %r8, 864(%r6)
	ld %r3, 1488(%r6)
	li %r8, 0
	and %r0, %r0, %r3
	ld %r4, 552(%r6)
	ld %r5, 480(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	ld %r0, 992(%r16)
	mulhdu %r4, %r4, %r5
	ld %r3, 1496(%r6)
	addc %r9, %r9, %r7
	and %r0, %r0, %r3
	adde %r10, %r10, %r4
	addze %r8, %r8
	or %r12, %r12, %r0
	ld %r4, 544(%r6)
	ld %r0, 1088(%r16)
	ld %r5, 488(%r6)
	ld %r3, 1504(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 1184(%r16)
	addze %r8, %r8
	ld %r3, 1512(%r6)
	std %r9, 872(%r6)
	and %r0, %r0, %r3
	li %r9, 0
	or %r12, %r12, %r0
	ld %r4, 560(%r6)
	ld %r5, 480(%r6)
	ld %r0, 1280(%r16)
	mulld %r7, %r4, %r5
	ld %r3, 1520(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 1376(%r16)
	ld %r4, 552(%r6)
	ld %r3, 1528(%r6)
	ld %r5, 488(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	ld %r0, 1472(%r16)
	adde %r8, %r8, %r4
	ld %r3, 1536(%r6)
	addze %r9, %r9
	and %r0, %r0, %r3
	ld %r4, 544(%r6)
	or %r12, %r12, %r0
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	std %r12, 224(%r6)
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r10, %r10, %r7
	ld %r0, 40(%r16)
	adde %r8, %r8, %r4
	and %r0, %r0, %r14
	addze %r9, %r9
	std %r10, 880(%r6)
	or %r12, %r12, %r0
	li %r10, 0
	ld %r0, 136(%r16)
	ld %r4, 568(%r6)
	and %r0, %r0, %r17
	ld %r5, 480(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r0, 232(%r16)
	addc %r8, %r8, %r7
	and %r0, %r0, %r18
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 328(%r16)
	ld %r4, 560(%r6)
	and %r0, %r0, %r19
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 424(%r16)
	addc %r8, %r8, %r7
	and %r0, %r0, %r26
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r4, 552(%r6)
	ld %r0, 520(%r16)
	ld %r5, 496(%r6)
	and %r0, %r0, %r28
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 616(%r16)
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	and %r0, %r0, %r29
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 544(%r6)
	ld %r0, 712(%r16)
	ld %r5, 504(%r6)
	and %r0, %r0, %r30
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	ld %r0, 808(%r16)
	adde %r9, %r9, %r4
	and %r0, %r0, %r31
	addze %r10, %r10
	or %r12, %r12, %r0
	std %r8, 888(%r6)
	li %r8, 0
	ld %r0, 904(%r16)
	ld %r4, 568(%r6)
	ld %r3, 1488(%r6)
	ld %r5, 488(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	ld %r0, 1000(%r16)
	adde %r10, %r10, %r4
	ld %r3, 1496(%r6)
	addze %r8, %r8
	and %r0, %r0, %r3
	ld %r4, 560(%r6)
	or %r12, %r12, %r0
	ld %r5, 496(%r6)
	ld %r0, 1096(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r3, 1504(%r6)
	addc %r9, %r9, %r7
	and %r0, %r0, %r3
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	ld %r0, 1192(%r16)
	ld %r4, 552(%r6)
	ld %r5, 504(%r6)
	ld %r3, 1512(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	ld %r0, 1288(%r16)
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r3, 1520(%r6)
	std %r9, 896(%r6)
	and %r0, %r0, %r3
	li %r9, 0
	or %r12, %r12, %r0
	ld %r4, 568(%r6)
	ld %r0, 1384(%r16)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	ld %r3, 1528(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	ld %r0, 1480(%r16)
	addze %r9, %r9
	ld %r4, 560(%r6)
	ld %r3, 1536(%r6)
	ld %r5, 504(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	std %r12, 232(%r6)
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	li %r12, 0
	addze %r9, %r9
	ld %r0, 48(%r16)
	std %r10, 904(%r6)
	and %r0, %r0, %r14
	li %r10, 0
	or %r12, %r12, %r0
	ld %r4, 568(%r6)
	ld %r0, 144(%r16)
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	ld %r0, 240(%r16)
	adde %r9, %r9, %r4
	and %r0, %r0, %r18
	addze %r10, %r10
	std %r8, 912(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	ld %r0, 336(%r16)
	std %r9, 920(%r6)
	and %r0, %r0, %r19
	li %r9, 0
	or %r12, %r12, %r0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r0, 432(%r16)
	ld %r4, 896(%r6)
	and %r0, %r0, %r26
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 528(%r16)
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	and %r0, %r0, %r28
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	ld %r0, 624(%r16)
	ld %r10, 880(%r6)
	and %r0, %r0, %r29
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 720(%r16)
	ld %r11, 888(%r6)
	and %r0, %r0, %r30
	ld %r4, 920(%r6)
	or %r12, %r12, %r0
	mulld %r4, %r4, %r5
	ld %r0, 816(%r16)
	adde %r11, %r11, %r4
	li %r7, 0
	and %r0, %r0, %r31
	addze %r7, %r7
	or %r12, %r12, %r0
	ld %r4, 896(%r6)
	ld %r0, 912(%r16)
	mulhdu %r4, %r4, %r5
	ld %r3, 1488(%r6)
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 1008(%r16)
	ld %r4, 912(%r6)
	ld %r3, 1496(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	and %r0, %r0, %r3
	ld %r4, 920(%r6)
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 1104(%r16)
	adde %r7, %r7, %r4
	ld %r3, 1504(%r6)
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	and %r0, %r0, %r3
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 1200(%r16)
	addze %r11, %r11
	ld %r3, 1512(%r6)
	li %r7, 0
	addze %r7, %r7
	and %r0, %r0, %r3
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 1296(%r16)
	addze %r9, %r9
	ld %r3, 1520(%r6)
	addze %r10, %r10
	addze %r11, %r11
	and %r0, %r0, %r3
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	ld %r0, 1392(%r16)
	std %r8, 96(%r6)
	ld %r3, 1528(%r6)
	std %r9, 104(%r6)
	and %r0, %r0, %r3
	std %r10, 112(%r6)
	std %r11, 120(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	ld %r0, 1488(%r16)
	li %r9, 0
	ld %r3, 1536(%r6)
	li %r10, 0
	and %r0, %r0, %r3
	ld %r4, 512(%r6)
	ld %r5, 544(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	std %r12, 240(%r6)
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r8, %r8, %r7
	ld %r0, 56(%r16)
	adde %r9, %r9, %r4
	addze %r10, %r10
	and %r0, %r0, %r14
	std %r8, 864(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	ld %r0, 152(%r16)
	ld %r4, 520(%r6)
	and %r0, %r0, %r17
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 248(%r16)
	addc %r9, %r9, %r7
	and %r0, %r0, %r18
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	ld %r4, 512(%r6)
	ld %r0, 344(%r16)
	ld %r5, 552(%r6)
	and %r0, %r0, %r19
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 440(%r16)
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	and %r0, %r0, %r26
	addze %r8, %r8
	or %r12, %r12, %r0
	std %r9, 872(%r6)
	ld %r0, 536(%r16)
	li %r9, 0
	and %r0, %r0, %r28
	ld %r4, 528(%r6)
	or %r12, %r12, %r0
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	ld %r0, 632(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r29
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	ld %r0, 728(%r16)
	addze %r9, %r9
	ld %r4, 520(%r6)
	and %r0, %r0, %r30
	ld %r5, 552(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	ld %r0, 824(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r31
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	ld %r0, 920(%r16)
	ld %r4, 512(%r6)
	ld %r3, 1488(%r6)
	ld %r5, 560(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	ld %r0, 1016(%r16)
	adde %r8, %r8, %r4
	ld %r3, 1496(%r6)
	addze %r9, %r9
	and %r0, %r0, %r3
	std %r10, 880(%r6)
	li %r10, 0
	or %r12, %r12, %r0
	ld %r4, 536(%r6)
	ld %r0, 1112(%r16)
	ld %r5, 544(%r6)
	ld %r3, 1504(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	ld %r0, 1208(%r16)
	addze %r10, %r10
	ld %r3, 1512(%r6)
	ld %r4, 528(%r6)
	and %r0, %r0, %r3
	ld %r5, 552(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r0, 1304(%r16)
	addc %r8, %r8, %r7
	ld %r3, 1520(%r6)
	adde %r9, %r9, %r4
	and %r0, %r0, %r3
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 520(%r6)
	ld %r5, 560(%r6)
	ld %r0, 1400(%r16)
	mulld %r7, %r4, %r5
	ld %r3, 1528(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r0, 1496(%r16)
	ld %r4, 512(%r6)
	ld %r3, 1536(%r6)
	ld %r5, 568(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	std %r12, 248(%r6)
	adde %r9, %r9, %r4
	li %r12, 0
	addze %r10, %r10
	ld %r0, 64(%r16)
	std %r8, 888(%r6)
	and %r0, %r0, %r14
	li %r8, 0
	ld %r4, 536(%r6)
	or %r12, %r12, %r0
	ld %r5, 552(%r6)
	ld %r0, 160(%r16)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	ld %r0, 256(%r16)
	addze %r8, %r8
	and %r0, %r0, %r18
	ld %r4, 528(%r6)
	or %r12, %r12, %r0
	ld %r5, 560(%r6)
	ld %r0, 352(%r16)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r19
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 448(%r16)
	addze %r8, %r8
	and %r0, %r0, %r26
	ld %r4, 520(%r6)
	or %r12, %r12, %r0
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	ld %r0, 544(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r28
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 640(%r16)
	addze %r8, %r8
	std %r9, 896(%r6)
	and %r0, %r0, %r29
	li %r9, 0
	or %r12, %r12, %r0
	ld %r4, 536(%r6)
	ld %r0, 736(%r16)
	ld %r5, 560(%r6)
	and %r0, %r0, %r30
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	ld %r0, 832(%r16)
	adde %r8, %r8, %r4
	and %r0, %r0, %r31
	addze %r9, %r9
	or %r12, %r12, %r0
	ld %r4, 528(%r6)
	ld %r5, 568(%r6)
	ld %r0, 928(%r16)
	mulld %r7, %r4, %r5
	ld %r3, 1488(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 1024(%r16)
	std %r10, 904(%r6)
	ld %r3, 1496(%r6)
	li %r10, 0
	and %r0, %r0, %r3
	ld %r4, 536(%r6)
	or %r12, %r12, %r0
	ld %r5, 568(%r6)
	ld %r0, 1120(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r3, 1504(%r6)
	addc %r8, %r8, %r7
	and %r0, %r0, %r3
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 1216(%r16)
	std %r8, 912(%r6)
	li %r8, 0
	ld %r3, 1512(%r6)
	std %r9, 920(%r6)
	and %r0, %r0, %r3
	li %r9, 0
	or %r12, %r12, %r0
	li %r5, 38
	ld %r0, 1312(%r16)
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	ld %r3, 1520(%r6)
	mulld %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r8, %r8, %r4
	or %r12, %r12, %r0
	ld %r9, 872(%r6)
	ld %r0, 1408(%r16)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	ld %r3, 1528(%r6)
	adde %r9, %r9, %r4
	and %r0, %r0, %r3
	ld %r10, 880(%r6)
	or %r12, %r12, %r0
	ld %r4, 912(%r6)
	ld %r0, 1504(%r16)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r3, 1536(%r6)
	ld %r11, 888(%r6)
	and %r0, %r0, %r3
	ld %r4, 920(%r6)
	or %r12, %r12, %r0
	mulld %r4, %r4, %r5
	std %r12, 256(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	li %r12, 0
	addze %r7, %r7
	ld %r0, 72(%r16)
	ld %r4, 896(%r6)
	and %r0, %r0, %r14
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r4
	ld %r0, 168(%r16)
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r17
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	ld %r4, 912(%r6)
	ld %r0, 264(%r16)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r18
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 360(%r16)
	adde %r7, %r7, %r4
	and %r0, %r0, %r19
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 456(%r16)
	addze %r10, %r10
	and %r0, %r0, %r26
	addze %r11, %r11
	or %r12, %r12, %r0
	li %r7, 0
	ld %r0, 552(%r16)
	addze %r7, %r7
	mulld %r4, %r7, %r5
	and %r0, %r0, %r28
	addc %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	ld %r0, 648(%r16)
	addze %r10, %r10
	and %r0, %r0, %r29
	addze %r11, %r11
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	ld %r0, 744(%r16)
	std %r8, 128(%r6)
	and %r0, %r0, %r30
	std %r9, 136(%r6)
	or %r12, %r12, %r0
	std %r10, 144(%r6)
	ld %r0, 840(%r16)
	std %r11, 152(%r6)
	li %r8, 0
	and %r0, %r0, %r31
	li %r9, 0
	or %r12, %r12, %r0
	li %r10, 0
	ld %r0, 936(%r16)
	ld %r4, 448(%r6)
	ld %r3, 1488(%r6)
	ld %r5, 480(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	ld %r0, 1032(%r16)
	adde %r9, %r9, %r4
	ld %r3, 1496(%r6)
	addze %r10, %r10
	std %r8, 864(%r6)
	and %r0, %r0, %r3
	li %r8, 0
	or %r12, %r12, %r0
	ld %r4, 456(%r6)
	ld %r0, 1128(%r16)
	ld %r5, 480(%r6)
	ld %r3, 1504(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r0, 1224(%r16)
	addze %r8, %r8
	ld %r3, 1512(%r6)
	ld %r4, 448(%r6)
	ld %r5, 488(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 1320(%r16)
	addc %r9, %r9, %r7
	ld %r3, 1520(%r6)
	adde %r10, %r10, %r4
	addze %r8, %r8
	and %r0, %r0, %r3
	std %r9, 872(%r6)
	or %r12, %r12, %r0
	li %r9, 0
	ld %r0, 1416(%r16)
	ld %r4, 464(%r6)
	ld %r3, 1528(%r6)
	ld %r5, 480(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	ld %r0, 1512(%r16)
	adde %r8, %r8, %r4
	ld %r3, 1536(%r6)
	addze %r9, %r9
	and %r0, %r0, %r3
	ld %r4, 456(%r6)
	ld %r5, 488(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	std %r12, 264(%r6)
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r10, %r10, %r7
	ld %r0, 80(%r16)
	adde %r8, %r8, %r4
	addze %r9, %r9
	and %r0, %r0, %r14
	ld %r4, 448(%r6)
	or %r12, %r12, %r0
	ld %r5, 496(%r6)
	ld %r0, 176(%r16)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	ld %r0, 272(%r16)
	addze %r9, %r9
	and %r0, %r0, %r18
	std %r10, 880(%r6)
	or %r12, %r12, %r0
	li %r10, 0
	ld %r4, 472(%r6)
	ld %r0, 368(%r16)
	ld %r5, 480(%r6)
	and %r0, %r0, %r19
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 464(%r16)
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	and %r0, %r0, %r26
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 464(%r6)
	ld %r0, 560(%r16)
	ld %r5, 488(%r6)
	and %r0, %r0, %r28
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	ld %r0, 656(%r16)
	adde %r9, %r9, %r4
	and %r0, %r0, %r29
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 456(%r6)
	ld %r0, 752(%r16)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r30
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	ld %r0, 848(%r16)
	adde %r9, %r9, %r4
	and %r0, %r0, %r31
	addze %r10, %r10
	ld %r4, 448(%r6)
	or %r12, %r12, %r0
	ld %r5, 504(%r6)
	ld %r0, 944(%r16)
	mulld %r7, %r4, %r5
	ld %r3, 1488(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r0, 1040(%r16)
	std %r8, 888(%r6)
	ld %r3, 1496(%r6)
	li %r8, 0
	and %r0, %r0, %r3
	ld %r4, 472(%r6)
	ld %r5, 488(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	ld %r0, 1136(%r16)
	mulhdu %r4, %r4, %r5
	ld %r3, 1504(%r6)
	addc %r9, %r9, %r7
	and %r0, %r0, %r3
	adde %r10, %r10, %r4
	addze %r8, %r8
	or %r12, %r12, %r0
	ld %r4, 464(%r6)
	ld %r0, 1232(%r16)
	ld %r5, 496(%r6)
	ld %r3, 1512(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	ld %r0, 1328(%r16)
	addze %r8, %r8
	ld %r3, 1520(%r6)
	ld %r4, 456(%r6)
	and %r0, %r0, %r3
	ld %r5, 504(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r0, 1424(%r16)
	addc %r9, %r9, %r7
	ld %r3, 1528(%r6)
	adde %r10, %r10, %r4
	and %r0, %r0, %r3
	addze %r8, %r8
	or %r12, %r12, %r0
	std %r9, 896(%r6)
	li %r9, 0
	ld %r0, 1520(%r16)
	ld %r4, 472(%r6)
	ld %r3, 1536(%r6)
	ld %r5, 496(%r6)
	and %r0, %r0, %r3
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	std %r12, 272(%r6)
	adde %r8, %r8, %r4
	li %r12, 0
	addze %r9, %r9
	ld %r0, 88(%r16)
	ld %r4, 464(%r6)
	and %r0, %r0, %r14
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	ld %r0, 184(%r16)
	addc %r10, %r10, %r7
	and %r0, %r0, %r17
	adde %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	std %r10, 904(%r6)
	ld %r0, 280(%r16)
	li %r10, 0
	and %r0, %r0, %r18
	ld %r4, 472(%r6)
	or %r12, %r12, %r0
	ld %r5, 504(%r6)
	ld %r0, 376(%r16)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r19
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	ld %r0, 472(%r16)
	addze %r10, %r10
	and %r0, %r0, %r26
	std %r8, 912(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	std %r9, 920(%r6)
	ld %r0, 568(%r16)
	li %r9, 0
	and %r0, %r0, %r28
	li %r5, 38
	or %r12, %r12, %r0
	ld %r8, 864(%r6)
	ld %r0, 664(%r16)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	and %r0, %r0, %r29
	addc %r8, %r8, %r4
	or %r12, %r12, %r0
	ld %r9, 872(%r6)
	ld %r0, 760(%r16)
	ld %r4, 904(%r6)
	and %r0, %r0, %r30
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	ld %r10, 880(%r6)
	ld %r0, 856(%r16)
	ld %r4, 912(%r6)
	and %r0, %r0, %r31
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r0, 952(%r16)
	ld %r4, 920(%r6)
	ld %r3, 1488(%r6)
	mulld %r4, %r4, %r5
	and %r0, %r0, %r3
	adde %r11, %r11, %r4
	or %r12, %r12, %r0
	li %r7, 0
	addze %r7, %r7
	ld %r0, 1048(%r16)
	ld %r4, 896(%r6)
	ld %r3, 1496(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r3
	addc %r9, %r9, %r4
	or %r12, %r12, %r0
	ld %r4, 904(%r6)
	ld %r0, 1144(%r16)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r3, 1504(%r6)
	ld %r4, 912(%r6)
	and %r0, %r0, %r3
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r11, %r11, %r4
	ld %r0, 1240(%r16)
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	ld %r3, 1512(%r6)
	adde %r7, %r7, %r4
	and %r0, %r0, %r3
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r0, 1336(%r16)
	addze %r9, %r9
	addze %r10, %r10
	ld %r3, 1520(%r6)
	addze %r11, %r11
	and %r0, %r0, %r3
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	ld %r0, 1432(%r16)
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	ld %r3, 1528(%r6)
	addze %r9, %r9
	and %r0, %r0, %r3
	addze %r10, %r10
	or %r12, %r12, %r0
	addze %r11, %r11
	ld %r0, 1528(%r16)
	li %r7, 0
	addze %r7, %r7
	ld %r3, 1536(%r6)
	std %r8, 160(%r6)
	and %r0, %r0, %r3
	std %r9, 168(%r6)
	or %r12, %r12, %r0
	std %r10, 176(%r6)
	std %r12, 280(%r6)
	std %r11, 184(%r6)
	addi %r15, %r15, 1
	addi %r3, %r15, 7
	rldicl %r3, %r3, 59, 5
	li %r12, 25
	mulld %r3, %r3, %r12
	subf %r3, %r3, %r15
	li %r12, 1536
	mulld %r3, %r3, %r12
	bcl 20, 31, 2f
2:
	mflr %r16
	addis %r16, %r16, ({VG_ED25519_COMB}
	addi %r16, %r16, ({VG_ED25519_COMB}
	add %r16, %r16, %r3
	addi %r7, %r15, -26
	cmpldi %cr0, %r7, 0
	beq %cr0, 22f
	b 23f
22:
	li %r19, 5
24:
	bl {vg_ed25519_comb_double}
	addi %r19, %r19, -1
	cmpldi %cr0, %r19, 0
	bne %cr0, 24b
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r4, 416(%r6)
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 424(%r6)
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 416(%r6)
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 432(%r6)
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 424(%r6)
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 416(%r6)
	ld %r5, 528(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 440(%r6)
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 432(%r6)
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 424(%r6)
	ld %r5, 528(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 416(%r6)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 440(%r6)
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 432(%r6)
	ld %r5, 528(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 424(%r6)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 440(%r6)
	ld %r5, 528(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 432(%r6)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 440(%r6)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 160(%r6)
	std %r9, 168(%r6)
	std %r10, 176(%r6)
	std %r11, 184(%r6)
23:
	addi %r7, %r15, -52
	cmpldi %cr0, %r7, 0
	bne %cr0, 21b
	ld %r3, 1552(%r6)
	mtlr %r3
	blr

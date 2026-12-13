// The functions of `src/internal/vg_ed25519_comb.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb:
	mflr %r3
	std %r3, 1552(%r6)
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
	lis %r7, 1164
	ori %r7, %r7, 50259
	stw %r7, 64(%r6)
	lis %r7, 28371
	ori %r7, %r7, 44383
	stw %r7, 68(%r6)
	lis %r7, 2829
	ori %r7, %r7, 45951
	stw %r7, 72(%r6)
	lis %r7, 25731
	ori %r7, %r7, 10079
	stw %r7, 76(%r6)
	lis %r7, -21233
	ori %r7, %r7, 48262
	stw %r7, 80(%r6)
	lis %r7, 30929
	ori %r7, %r7, 54610
	stw %r7, 84(%r6)
	lis %r7, 18140
	ori %r7, %r7, 26734
	stw %r7, 88(%r6)
	lis %r7, 23305
	ori %r7, %r7, 20261
	stw %r7, 92(%r6)
	lis %r7, -16329
	ori %r7, %r7, 62515
	stw %r7, 96(%r6)
	lis %r7, 13022
	ori %r7, %r7, 38084
	stw %r7, 100(%r6)
	lis %r7, 21444
	ori %r7, %r7, 8273
	stw %r7, 104(%r6)
	lis %r7, -28606
	ori %r7, %r7, 38313
	stw %r7, 108(%r6)
	lis %r7, -19169
	ori %r7, %r7, 4194
	stw %r7, 112(%r6)
	lis %r7, 3149
	ori %r7, %r7, 25949
	stw %r7, 116(%r6)
	lis %r7, 20338
	ori %r7, %r7, 18226
	stw %r7, 120(%r6)
	lis %r7, 20583
	ori %r7, %r7, 25623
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
	lis %r7, -23319
	ori %r7, %r7, 1599
	stw %r7, 160(%r6)
	lis %r7, -27705
	ori %r7, %r7, 7981
	stw %r7, 164(%r6)
	lis %r7, 7984
	ori %r7, %r7, 37884
	stw %r7, 168(%r6)
	lis %r7, -3303
	ori %r7, %r7, 48553
	stw %r7, 172(%r6)
	lis %r7, -31849
	ori %r7, %r7, 17807
	stw %r7, 176(%r6)
	lis %r7, -29921
	ori %r7, %r7, 58383
	stw %r7, 180(%r6)
	lis %r7, -29865
	ori %r7, %r7, 50115
	stw %r7, 184(%r6)
	lis %r7, 29551
	ori %r7, %r7, 27029
	stw %r7, 188(%r6)
	li %r15, 0
	li %r3, 31
	and %r3, %r15, %r3
	li %r12, 768
	mulld %r3, %r3, %r12
	bcl 20, 31, 2f
2:
	mflr %r16
	addis %r16, %r16, ({VG_ED25519_COMB}
	addi %r16, %r16, ({VG_ED25519_COMB}
	add %r16, %r16, %r3
	li %r3, 31
	and %r3, %r15, %r3
	add %r3, %r3, %r3
	addi %r3, %r3, 1
	rldicl %r12, %r15, 59, 5
	subf %r3, %r12, %r3
	add %r3, %r6, %r3
	lbz %r3, 1152(%r3)
	li %r0, 0
	addi %r3, %r3, -8
	rldicl %r12, %r3, 1, 63
	subf %r12, %r12, %r0
	std %r12, 56(%r6)
	xor %r3, %r3, %r12
	subf %r3, %r12, %r3
	addi %r31, %r3, -1
	rldicl %r31, %r31, 1, 63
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
	addi %r12, %r31, 0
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
	std %r12, 216(%r6)
	addi %r12, %r31, 0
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
	std %r12, 280(%r6)
	li %r15, 1
	li %r3, 31
	and %r3, %r15, %r3
	li %r12, 768
	mulld %r3, %r3, %r12
	bcl 20, 31, 2f
2:
	mflr %r16
	addis %r16, %r16, ({VG_ED25519_COMB}
	addi %r16, %r16, ({VG_ED25519_COMB}
	add %r16, %r16, %r3
20:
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
	li %r3, 31
	and %r3, %r15, %r3
	add %r3, %r3, %r3
	addi %r3, %r3, 1
	rldicl %r12, %r15, 59, 5
	subf %r3, %r12, %r3
	add %r3, %r6, %r3
	lbz %r3, 1152(%r3)
	li %r0, 0
	addi %r3, %r3, -8
	rldicl %r12, %r3, 1, 63
	subf %r12, %r12, %r0
	std %r12, 56(%r6)
	xor %r3, %r3, %r12
	subf %r3, %r12, %r3
	addi %r31, %r3, -1
	rldicl %r31, %r31, 1, 63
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
	addi %r12, %r31, 0
	ld %r4, 320(%r6)
	subfc %r8, %r4, %r8
	ld %r0, 0(%r16)
	ld %r9, 360(%r6)
	ld %r4, 328(%r6)
	subfe %r9, %r4, %r9
	and %r0, %r0, %r14
	ld %r10, 368(%r6)
	ld %r4, 336(%r6)
	subfe %r10, %r4, %r10
	or %r12, %r12, %r0
	ld %r11, 376(%r6)
	ld %r4, 344(%r6)
	ld %r0, 96(%r16)
	subfe %r11, %r4, %r11
	li %r5, 38
	subfe %r7, %r7, %r7
	and %r0, %r0, %r17
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	or %r12, %r12, %r0
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	ld %r0, 192(%r16)
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	and %r0, %r0, %r18
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	or %r12, %r12, %r0
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	std %r8, 448(%r6)
	ld %r0, 288(%r16)
	std %r9, 456(%r6)
	std %r10, 464(%r6)
	and %r0, %r0, %r19
	std %r11, 472(%r6)
	ld %r8, 352(%r6)
	ld %r4, 320(%r6)
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r9, 360(%r6)
	ld %r4, 328(%r6)
	ld %r0, 384(%r16)
	adde %r9, %r9, %r4
	ld %r10, 368(%r6)
	ld %r4, 336(%r6)
	and %r0, %r0, %r26
	adde %r10, %r10, %r4
	ld %r11, 376(%r6)
	or %r12, %r12, %r0
	ld %r4, 344(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	ld %r0, 480(%r16)
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	and %r0, %r0, %r28
	addc %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	ld %r0, 576(%r16)
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	and %r0, %r0, %r29
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	or %r12, %r12, %r0
	li %r7, 0
	addze %r7, %r7
	ld %r0, 672(%r16)
	std %r8, 480(%r6)
	std %r9, 488(%r6)
	std %r10, 496(%r6)
	and %r0, %r0, %r30
	std %r11, 504(%r6)
	ld %r8, 416(%r6)
	ld %r4, 384(%r6)
	or %r12, %r12, %r0
	subfc %r8, %r4, %r8
	ld %r9, 424(%r6)
	std %r12, 192(%r6)
	ld %r4, 392(%r6)
	subfe %r9, %r4, %r9
	ld %r10, 432(%r6)
	li %r12, 0
	ld %r4, 400(%r6)
	subfe %r10, %r4, %r10
	ld %r11, 440(%r6)
	ld %r0, 8(%r16)
	ld %r4, 408(%r6)
	subfe %r11, %r4, %r11
	li %r5, 38
	and %r0, %r0, %r14
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	or %r12, %r12, %r0
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	ld %r0, 104(%r16)
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	subfe %r7, %r7, %r7
	and %r0, %r0, %r17
	and %r4, %r7, %r5
	li %r7, 0
	or %r12, %r12, %r0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	ld %r0, 200(%r16)
	subfe %r11, %r7, %r11
	std %r8, 512(%r6)
	std %r9, 520(%r6)
	and %r0, %r0, %r18
	std %r10, 528(%r6)
	std %r11, 536(%r6)
	ld %r8, 416(%r6)
	or %r12, %r12, %r0
	ld %r4, 384(%r6)
	addc %r8, %r8, %r4
	ld %r0, 296(%r16)
	ld %r9, 424(%r6)
	ld %r4, 392(%r6)
	adde %r9, %r9, %r4
	and %r0, %r0, %r19
	ld %r10, 432(%r6)
	ld %r4, 400(%r6)
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	ld %r11, 440(%r6)
	ld %r4, 408(%r6)
	adde %r11, %r11, %r4
	ld %r0, 392(%r16)
	li %r7, 0
	addze %r7, %r7
	and %r0, %r0, %r26
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	ld %r0, 488(%r16)
	li %r7, 0
	addze %r7, %r7
	and %r0, %r0, %r28
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	ld %r0, 584(%r16)
	addze %r7, %r7
	std %r8, 544(%r6)
	std %r9, 552(%r6)
	and %r0, %r0, %r29
	std %r10, 560(%r6)
	std %r11, 568(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r0, 680(%r16)
	ld %r4, 448(%r6)
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r30
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	std %r12, 200(%r6)
	li %r8, 0
	ld %r4, 456(%r6)
	ld %r5, 512(%r6)
	li %r12, 0
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	ld %r0, 16(%r16)
	adde %r10, %r10, %r4
	addze %r8, %r8
	and %r0, %r0, %r14
	ld %r4, 448(%r6)
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	ld %r0, 112(%r16)
	addze %r8, %r8
	std %r9, 872(%r6)
	and %r0, %r0, %r17
	li %r9, 0
	ld %r4, 464(%r6)
	ld %r5, 512(%r6)
	or %r12, %r12, %r0
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	ld %r0, 208(%r16)
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 456(%r6)
	and %r0, %r0, %r18
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	ld %r0, 304(%r16)
	addze %r9, %r9
	ld %r4, 448(%r6)
	ld %r5, 528(%r6)
	and %r0, %r0, %r19
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 400(%r16)
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 472(%r6)
	and %r0, %r0, %r26
	ld %r5, 512(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	ld %r0, 496(%r16)
	addze %r10, %r10
	ld %r4, 464(%r6)
	ld %r5, 520(%r6)
	and %r0, %r0, %r28
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r0, 592(%r16)
	ld %r4, 456(%r6)
	ld %r5, 528(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r29
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r4, 448(%r6)
	ld %r5, 536(%r6)
	ld %r0, 688(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r30
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	or %r12, %r12, %r0
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 472(%r6)
	std %r12, 208(%r6)
	ld %r5, 520(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	ld %r0, 24(%r16)
	addze %r8, %r8
	ld %r4, 464(%r6)
	ld %r5, 528(%r6)
	and %r0, %r0, %r14
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r0, 120(%r16)
	ld %r4, 456(%r6)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r0, 216(%r16)
	ld %r4, 472(%r6)
	ld %r5, 528(%r6)
	and %r0, %r0, %r18
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 464(%r6)
	ld %r0, 312(%r16)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r19
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r0, 408(%r16)
	ld %r4, 472(%r6)
	ld %r5, 536(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r26
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	ld %r0, 504(%r16)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	and %r0, %r0, %r28
	li %r5, 38
	ld %r8, 864(%r6)
	or %r12, %r12, %r0
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r0, 600(%r16)
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	and %r0, %r0, %r29
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	or %r12, %r12, %r0
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r0, 696(%r16)
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	and %r0, %r0, %r30
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	or %r12, %r12, %r0
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	std %r12, 216(%r6)
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	addi %r12, %r31, 0
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	ld %r0, 32(%r16)
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r14
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	ld %r0, 128(%r16)
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	and %r0, %r0, %r17
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	ld %r0, 224(%r16)
	li %r7, 0
	addze %r7, %r7
	std %r8, 64(%r6)
	and %r0, %r0, %r18
	std %r9, 72(%r6)
	std %r10, 80(%r6)
	std %r11, 88(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	li %r9, 0
	ld %r0, 320(%r16)
	li %r10, 0
	ld %r4, 544(%r6)
	ld %r5, 480(%r6)
	and %r0, %r0, %r19
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	ld %r0, 416(%r16)
	li %r8, 0
	ld %r4, 552(%r6)
	and %r0, %r0, %r26
	ld %r5, 480(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r0, 512(%r16)
	ld %r4, 544(%r6)
	ld %r5, 488(%r6)
	and %r0, %r0, %r28
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	ld %r0, 608(%r16)
	li %r9, 0
	ld %r4, 560(%r6)
	ld %r5, 480(%r6)
	and %r0, %r0, %r29
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 704(%r16)
	ld %r4, 552(%r6)
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r30
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 544(%r6)
	std %r12, 224(%r6)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 40(%r16)
	std %r10, 880(%r6)
	li %r10, 0
	and %r0, %r0, %r14
	ld %r4, 568(%r6)
	ld %r5, 480(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	ld %r0, 136(%r16)
	addze %r10, %r10
	ld %r4, 560(%r6)
	and %r0, %r0, %r17
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r0, 232(%r16)
	ld %r4, 552(%r6)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r18
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 544(%r6)
	ld %r0, 328(%r16)
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r19
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r0, 424(%r16)
	ld %r4, 568(%r6)
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r26
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	ld %r4, 560(%r6)
	ld %r0, 520(%r16)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r28
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	or %r12, %r12, %r0
	ld %r4, 552(%r6)
	ld %r5, 504(%r6)
	ld %r0, 616(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	and %r0, %r0, %r29
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	or %r12, %r12, %r0
	li %r9, 0
	ld %r4, 568(%r6)
	ld %r5, 496(%r6)
	ld %r0, 712(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r30
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	ld %r4, 560(%r6)
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	std %r12, 232(%r6)
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	li %r12, 0
	addze %r9, %r9
	std %r10, 904(%r6)
	ld %r0, 48(%r16)
	li %r10, 0
	ld %r4, 568(%r6)
	ld %r5, 504(%r6)
	and %r0, %r0, %r14
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r0, 144(%r16)
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	and %r0, %r0, %r17
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	or %r12, %r12, %r0
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r0, 240(%r16)
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	and %r0, %r0, %r18
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	or %r12, %r12, %r0
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r0, 336(%r16)
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	and %r0, %r0, %r19
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	ld %r0, 432(%r16)
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r26
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	ld %r0, 528(%r16)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	and %r0, %r0, %r28
	addc %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	ld %r0, 624(%r16)
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	and %r0, %r0, %r29
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	or %r12, %r12, %r0
	li %r7, 0
	addze %r7, %r7
	ld %r0, 720(%r16)
	std %r8, 96(%r6)
	std %r9, 104(%r6)
	std %r10, 112(%r6)
	and %r0, %r0, %r30
	std %r11, 120(%r6)
	li %r8, 0
	li %r9, 0
	or %r12, %r12, %r0
	li %r10, 0
	ld %r4, 512(%r6)
	std %r12, 240(%r6)
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r0, 56(%r16)
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 520(%r6)
	and %r0, %r0, %r14
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	ld %r0, 152(%r16)
	addze %r8, %r8
	ld %r4, 512(%r6)
	ld %r5, 552(%r6)
	and %r0, %r0, %r17
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r0, 248(%r16)
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 528(%r6)
	and %r0, %r0, %r18
	ld %r5, 544(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	ld %r0, 344(%r16)
	addze %r9, %r9
	ld %r4, 520(%r6)
	ld %r5, 552(%r6)
	and %r0, %r0, %r19
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 512(%r6)
	ld %r0, 440(%r16)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r26
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r0, 536(%r16)
	ld %r4, 536(%r6)
	ld %r5, 544(%r6)
	and %r0, %r0, %r28
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	or %r12, %r12, %r0
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 528(%r6)
	ld %r0, 632(%r16)
	ld %r5, 552(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r29
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r4, 520(%r6)
	ld %r5, 560(%r6)
	ld %r0, 728(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	and %r0, %r0, %r30
	adde %r9, %r9, %r4
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 512(%r6)
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	std %r12, 248(%r6)
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	li %r12, 0
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r0, 64(%r16)
	ld %r4, 536(%r6)
	ld %r5, 552(%r6)
	and %r0, %r0, %r14
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 528(%r6)
	ld %r0, 160(%r16)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	or %r12, %r12, %r0
	addze %r8, %r8
	ld %r4, 520(%r6)
	ld %r5, 568(%r6)
	ld %r0, 256(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	and %r0, %r0, %r18
	adde %r10, %r10, %r4
	addze %r8, %r8
	or %r12, %r12, %r0
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 536(%r6)
	ld %r0, 352(%r16)
	ld %r5, 560(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r19
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	ld %r4, 528(%r6)
	ld %r5, 568(%r6)
	ld %r0, 448(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	and %r0, %r0, %r26
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	or %r12, %r12, %r0
	li %r10, 0
	ld %r4, 536(%r6)
	ld %r0, 544(%r16)
	ld %r5, 568(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r28
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	or %r12, %r12, %r0
	std %r8, 912(%r6)
	li %r8, 0
	ld %r0, 640(%r16)
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	and %r0, %r0, %r29
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	ld %r0, 736(%r16)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	and %r0, %r0, %r30
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	std %r12, 256(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	li %r12, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	ld %r0, 72(%r16)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	and %r0, %r0, %r14
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r0, 168(%r16)
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	and %r0, %r0, %r17
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	ld %r0, 264(%r16)
	addze %r7, %r7
	mulld %r4, %r7, %r5
	and %r0, %r0, %r18
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	or %r12, %r12, %r0
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	ld %r0, 360(%r16)
	std %r8, 128(%r6)
	std %r9, 136(%r6)
	and %r0, %r0, %r19
	std %r10, 144(%r6)
	std %r11, 152(%r6)
	li %r8, 0
	or %r12, %r12, %r0
	li %r9, 0
	li %r10, 0
	ld %r4, 448(%r6)
	ld %r0, 456(%r16)
	ld %r5, 480(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r26
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r0, 552(%r16)
	ld %r4, 456(%r6)
	ld %r5, 480(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r28
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	or %r12, %r12, %r0
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 448(%r6)
	ld %r0, 648(%r16)
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r29
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	or %r12, %r12, %r0
	std %r9, 872(%r6)
	li %r9, 0
	ld %r0, 744(%r16)
	ld %r4, 464(%r6)
	ld %r5, 480(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r30
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	or %r12, %r12, %r0
	addze %r9, %r9
	ld %r4, 456(%r6)
	std %r12, 264(%r6)
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	li %r12, 0
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r0, 80(%r16)
	ld %r4, 448(%r6)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r14
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	or %r12, %r12, %r0
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	ld %r0, 176(%r16)
	li %r10, 0
	ld %r4, 472(%r6)
	ld %r5, 480(%r6)
	and %r0, %r0, %r17
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	or %r12, %r12, %r0
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r0, 272(%r16)
	ld %r4, 464(%r6)
	ld %r5, 488(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r18
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	ld %r4, 456(%r6)
	ld %r0, 368(%r16)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r19
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	or %r12, %r12, %r0
	ld %r4, 448(%r6)
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	ld %r0, 464(%r16)
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	and %r0, %r0, %r26
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	or %r12, %r12, %r0
	li %r8, 0
	ld %r4, 472(%r6)
	ld %r5, 488(%r6)
	ld %r0, 560(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r28
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	or %r12, %r12, %r0
	ld %r4, 464(%r6)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	ld %r0, 656(%r16)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	and %r0, %r0, %r29
	addze %r8, %r8
	ld %r4, 456(%r6)
	or %r12, %r12, %r0
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	ld %r0, 752(%r16)
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	and %r0, %r0, %r30
	std %r9, 896(%r6)
	li %r9, 0
	or %r12, %r12, %r0
	ld %r4, 472(%r6)
	ld %r5, 496(%r6)
	mulld %r7, %r4, %r5
	std %r12, 272(%r6)
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	li %r12, 0
	addze %r9, %r9
	ld %r4, 464(%r6)
	ld %r5, 504(%r6)
	ld %r0, 88(%r16)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	and %r0, %r0, %r14
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	or %r12, %r12, %r0
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 472(%r6)
	ld %r0, 184(%r16)
	ld %r5, 504(%r6)
	mulld %r7, %r4, %r5
	and %r0, %r0, %r17
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	or %r12, %r12, %r0
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	ld %r0, 280(%r16)
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	and %r0, %r0, %r18
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	or %r12, %r12, %r0
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r0, 376(%r16)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	and %r0, %r0, %r19
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	or %r12, %r12, %r0
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r0, 472(%r16)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	and %r0, %r0, %r26
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	or %r12, %r12, %r0
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r0, 568(%r16)
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	and %r0, %r0, %r28
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	or %r12, %r12, %r0
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	ld %r0, 664(%r16)
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	and %r0, %r0, %r29
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	or %r12, %r12, %r0
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	ld %r0, 760(%r16)
	addc %r8, %r8, %r4
	addze %r9, %r9
	and %r0, %r0, %r30
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	or %r12, %r12, %r0
	addze %r7, %r7
	std %r8, 160(%r6)
	std %r9, 168(%r6)
	std %r12, 280(%r6)
	std %r10, 176(%r6)
	std %r11, 184(%r6)
	addi %r15, %r15, 1
	li %r3, 31
	and %r3, %r15, %r3
	li %r12, 768
	mulld %r3, %r3, %r12
	bcl 20, 31, 2f
2:
	mflr %r16
	addis %r16, %r16, ({VG_ED25519_COMB}
	addi %r16, %r16, ({VG_ED25519_COMB}
	add %r16, %r16, %r3
	addi %r7, %r15, -33
	cmpldi %cr0, %r7, 0
	beq %cr0, 21f
	b 22f
21:
	li %r19, 4
23:
	bl {vg_ed25519_comb_double}
	addi %r19, %r19, -1
	cmpldi %cr0, %r19, 0
	bne %cr0, 23b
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
22:
	addi %r7, %r15, -65
	cmpldi %cr0, %r7, 0
	bne %cr0, 20b
	ld %r3, 1552(%r6)
	mtlr %r3
	blr
	.p2align 6

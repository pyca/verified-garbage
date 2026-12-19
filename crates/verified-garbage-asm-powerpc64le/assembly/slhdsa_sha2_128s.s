// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen:
	mflr %r0
	std %r0, 1600(%r6)
	std %r19, 1536(%r6)
	std %r20, 1544(%r6)
	std %r21, 1552(%r6)
	std %r22, 1560(%r6)
	std %r23, 1568(%r6)
	std %r24, 1576(%r6)
	std %r25, 1584(%r6)
	std %r28, 1592(%r6)
	addi %r19, %r6, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	ld %r7, 0(%r3)
	std %r7, 1664(%r19)
	ld %r7, 8(%r3)
	std %r7, 1672(%r19)
	ld %r7, 16(%r3)
	std %r7, 1696(%r19)
	ld %r7, 24(%r3)
	std %r7, 1704(%r19)
	ld %r7, 32(%r3)
	std %r7, 1728(%r19)
	ld %r7, 40(%r3)
	std %r7, 1736(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3216(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3224(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3728(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3736(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3344(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3352(%r19)
	ld %r7, 1728(%r19)
	std %r7, 5936(%r19)
	ld %r7, 1736(%r19)
	std %r7, 5944(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3472(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3480(%r19)
	ld %r7, 1728(%r19)
	std %r7, 8144(%r19)
	ld %r7, 1736(%r19)
	std %r7, 8152(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3600(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3608(%r19)
	ld %r7, 1728(%r19)
	std %r7, 10352(%r19)
	ld %r7, 1736(%r19)
	std %r7, 10360(%r19)
	li %r10, 6
	li %r11, 0
	li %r7, 0
	li %r9, 3232
	stwbrx %r10, %r19, %r9
	stw %r7, 3236(%r19)
	li %r9, 3240
	stdbrx %r11, %r19, %r9
	li %r9, 3744
	stwbrx %r10, %r19, %r9
	stw %r7, 3748(%r19)
	li %r9, 3752
	stdbrx %r11, %r19, %r9
	li %r9, 3360
	stwbrx %r10, %r19, %r9
	stw %r7, 3364(%r19)
	li %r9, 3368
	stdbrx %r11, %r19, %r9
	li %r9, 5952
	stwbrx %r10, %r19, %r9
	stw %r7, 5956(%r19)
	li %r9, 5960
	stdbrx %r11, %r19, %r9
	li %r9, 3488
	stwbrx %r10, %r19, %r9
	stw %r7, 3492(%r19)
	li %r9, 3496
	stdbrx %r11, %r19, %r9
	li %r9, 8160
	stwbrx %r10, %r19, %r9
	stw %r7, 8164(%r19)
	li %r9, 8168
	stdbrx %r11, %r19, %r9
	li %r9, 3616
	stwbrx %r10, %r19, %r9
	stw %r7, 3620(%r19)
	li %r9, 3624
	stdbrx %r11, %r19, %r9
	li %r9, 10368
	stwbrx %r10, %r19, %r9
	stw %r7, 10372(%r19)
	li %r9, 10376
	stdbrx %r11, %r19, %r9
	addi %r3, %r19, 0
	li %r4, 0
	oris %r4, %r4, 65535
	ori %r4, %r4, 65535
	addi %r5, %r19, 30224
	std %r3, 3184(%r19)
	std %r4, 3192(%r19)
	std %r5, 3200(%r19)
	ld %r9, 1728(%r19)
	std %r9, 640(%r19)
	ld %r9, 1736(%r19)
	std %r9, 648(%r19)
	li %r9, 0
	std %r9, 656(%r19)
	std %r9, 664(%r19)
	std %r9, 672(%r19)
	std %r9, 680(%r19)
	std %r9, 688(%r19)
	std %r9, 696(%r19)
	lis %r9, 27145
	ori %r9, %r9, 58983
	stw %r9, 3152(%r19)
	lis %r9, -17561
	ori %r9, %r9, 44677
	stw %r9, 3156(%r19)
	lis %r9, 15470
	ori %r9, %r9, 62322
	stw %r9, 3160(%r19)
	lis %r9, -23217
	ori %r9, %r9, 62778
	stw %r9, 3164(%r19)
	lis %r9, 20750
	ori %r9, %r9, 21119
	stw %r9, 3168(%r19)
	lis %r9, -25851
	ori %r9, %r9, 26764
	stw %r9, 3172(%r19)
	lis %r9, 8067
	ori %r9, %r9, 55723
	stw %r9, 3176(%r19)
	lis %r9, 23520
	ori %r9, %r9, 52505
	stw %r9, 3180(%r19)
	addi %r3, %r19, 3152
	addi %r4, %r19, 640
	li %r5, 1
	addi %r6, %r19, 768
	bl {vg_sha256_compress}
	ld %r3, 3184(%r19)
	ld %r4, 3192(%r19)
	ld %r5, 3200(%r19)
	bl {vg_slhdsa_sha2_xmss_128s}
	ld %r7, 1984(%r19)
	std %r7, 1760(%r19)
	ld %r7, 1992(%r19)
	std %r7, 1768(%r19)
	ld %r7, 1664(%r19)
	std %r7, 0(%r20)
	ld %r7, 1672(%r19)
	std %r7, 8(%r20)
	ld %r7, 1696(%r19)
	std %r7, 16(%r20)
	ld %r7, 1704(%r19)
	std %r7, 24(%r20)
	ld %r7, 1728(%r19)
	std %r7, 32(%r20)
	ld %r7, 1736(%r19)
	std %r7, 40(%r20)
	ld %r7, 1760(%r19)
	std %r7, 48(%r20)
	ld %r7, 1768(%r19)
	std %r7, 56(%r20)
	ld %r7, 1728(%r19)
	std %r7, 0(%r21)
	ld %r7, 1736(%r19)
	std %r7, 8(%r21)
	ld %r7, 1760(%r19)
	std %r7, 16(%r21)
	ld %r7, 1768(%r19)
	std %r7, 24(%r21)
	ld %r0, 1600(%r19)
	mtlr %r0
	ld %r20, 1544(%r19)
	ld %r21, 1552(%r19)
	ld %r22, 1560(%r19)
	ld %r23, 1568(%r19)
	ld %r24, 1576(%r19)
	ld %r25, 1584(%r19)
	ld %r28, 1592(%r19)
	ld %r19, 1536(%r19)
	li %r0, 0
	li %r3, 0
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
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	blr

vg_slhdsa_sha2_128s_sign:
	rldicl %r11, %r7, 56, 8
	cmpldi %cr0, %r11, 0
	bne %cr0, 20f
	mflr %r0
	std %r0, 1600(%r10)
	std %r19, 1536(%r10)
	std %r20, 1544(%r10)
	std %r21, 1552(%r10)
	std %r22, 1560(%r10)
	std %r23, 1568(%r10)
	std %r24, 1576(%r10)
	std %r25, 1584(%r10)
	std %r28, 1592(%r10)
	addi %r19, %r10, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	addi %r22, %r6, 0
	addi %r23, %r7, 0
	addi %r24, %r8, 0
	addi %r25, %r9, 0
	addi %r28, %r19, 2368
	li %r9, 0
	stb %r9, 1632(%r19)
	stb %r23, 1633(%r19)
	ld %r7, 0(%r3)
	std %r7, 1664(%r19)
	ld %r7, 8(%r3)
	std %r7, 1672(%r19)
	ld %r7, 16(%r3)
	std %r7, 1696(%r19)
	ld %r7, 24(%r3)
	std %r7, 1704(%r19)
	ld %r7, 32(%r3)
	std %r7, 1728(%r19)
	ld %r7, 40(%r3)
	std %r7, 1736(%r19)
	ld %r7, 48(%r3)
	std %r7, 1760(%r19)
	ld %r7, 56(%r3)
	std %r7, 1768(%r19)
	li %r6, 0
	oris %r6, %r6, 13878
	ori %r6, %r6, 13878
	rldicr %r6, %r6, 32, 31
	oris %r6, %r6, 13878
	ori %r6, %r6, 13878
	ld %r9, 1696(%r19)
	xor %r9, %r9, %r6
	std %r9, 2368(%r19)
	ld %r9, 1704(%r19)
	xor %r9, %r9, %r6
	std %r9, 2376(%r19)
	std %r6, 2384(%r19)
	std %r6, 2392(%r19)
	std %r6, 2400(%r19)
	std %r6, 2408(%r19)
	std %r6, 2416(%r19)
	std %r6, 2424(%r19)
	addi %r3, %r19, 2536
	bl {vg_sha256_init}
	addi %r3, %r19, 2536
	li %r4, 0
	addi %r5, %r19, 2368
	li %r6, 64
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 64
	addi %r5, %r24, 0
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 80
	addi %r5, %r19, 1632
	li %r6, 2
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 82
	addi %r5, %r22, 0
	addi %r6, %r23, 0
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	addi %r4, %r23, 82
	addi %r5, %r20, 0
	addi %r6, %r21, 0
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	addi %r4, %r23, 82
	add %r4, %r4, %r21
	addi %r5, %r19, 2432
	addi %r6, %r19, 2632
	bl {vg_sha256_finalize_scratch}
	li %r6, 0
	oris %r6, %r6, 23644
	ori %r6, %r6, 23644
	rldicr %r6, %r6, 32, 31
	oris %r6, %r6, 23644
	ori %r6, %r6, 23644
	ld %r9, 1696(%r19)
	xor %r9, %r9, %r6
	std %r9, 2368(%r19)
	ld %r9, 1704(%r19)
	xor %r9, %r9, %r6
	std %r9, 2376(%r19)
	std %r6, 2384(%r19)
	std %r6, 2392(%r19)
	std %r6, 2400(%r19)
	std %r6, 2408(%r19)
	std %r6, 2416(%r19)
	std %r6, 2424(%r19)
	addi %r3, %r19, 2536
	bl {vg_sha256_init}
	addi %r3, %r19, 2536
	li %r4, 0
	addi %r5, %r19, 2368
	li %r6, 64
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 64
	addi %r5, %r19, 2432
	li %r6, 32
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 96
	addi %r5, %r25, 0
	addi %r6, %r19, 2632
	bl {vg_sha256_finalize_scratch}
	addi %r3, %r19, 2536
	bl {vg_sha256_init}
	addi %r3, %r19, 2536
	li %r4, 0
	addi %r5, %r25, 0
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 16
	addi %r5, %r19, 1728
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 32
	addi %r5, %r19, 1760
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 48
	addi %r5, %r19, 1632
	li %r6, 2
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 50
	addi %r5, %r22, 0
	addi %r6, %r23, 0
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	addi %r4, %r23, 50
	addi %r5, %r20, 0
	addi %r6, %r21, 0
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	addi %r4, %r23, 50
	add %r4, %r4, %r21
	addi %r5, %r19, 2496
	addi %r6, %r19, 2632
	bl {vg_sha256_finalize_scratch}
	ld %r7, 0(%r25)
	std %r7, 2464(%r19)
	ld %r7, 8(%r25)
	std %r7, 2472(%r19)
	ld %r7, 1728(%r19)
	std %r7, 2480(%r19)
	ld %r7, 1736(%r19)
	std %r7, 2488(%r19)
	li %r9, 0
	stw %r9, 2528(%r19)
	addi %r3, %r19, 2536
	bl {vg_sha256_init}
	addi %r3, %r19, 2536
	li %r4, 0
	addi %r5, %r19, 2464
	li %r6, 68
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 68
	addi %r5, %r19, 1792
	addi %r6, %r19, 2632
	bl {vg_sha256_finalize_scratch}
	std %r3, 3184(%r19)
	std %r4, 3192(%r19)
	std %r5, 3200(%r19)
	ld %r9, 1728(%r19)
	std %r9, 640(%r19)
	ld %r9, 1736(%r19)
	std %r9, 648(%r19)
	li %r9, 0
	std %r9, 656(%r19)
	std %r9, 664(%r19)
	std %r9, 672(%r19)
	std %r9, 680(%r19)
	std %r9, 688(%r19)
	std %r9, 696(%r19)
	lis %r9, 27145
	ori %r9, %r9, 58983
	stw %r9, 3152(%r19)
	lis %r9, -17561
	ori %r9, %r9, 44677
	stw %r9, 3156(%r19)
	lis %r9, 15470
	ori %r9, %r9, 62322
	stw %r9, 3160(%r19)
	lis %r9, -23217
	ori %r9, %r9, 62778
	stw %r9, 3164(%r19)
	lis %r9, 20750
	ori %r9, %r9, 21119
	stw %r9, 3168(%r19)
	lis %r9, -25851
	ori %r9, %r9, 26764
	stw %r9, 3172(%r19)
	lis %r9, 8067
	ori %r9, %r9, 55723
	stw %r9, 3176(%r19)
	lis %r9, 23520
	ori %r9, %r9, 52505
	stw %r9, 3180(%r19)
	addi %r3, %r19, 3152
	addi %r4, %r19, 640
	li %r5, 1
	addi %r6, %r19, 768
	bl {vg_sha256_compress}
	ld %r3, 3184(%r19)
	ld %r4, 3192(%r19)
	ld %r5, 3200(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3216(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3224(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3728(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3736(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3344(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3352(%r19)
	ld %r7, 1728(%r19)
	std %r7, 5936(%r19)
	ld %r7, 1736(%r19)
	std %r7, 5944(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3472(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3480(%r19)
	ld %r7, 1728(%r19)
	std %r7, 8144(%r19)
	ld %r7, 1736(%r19)
	std %r7, 8152(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3600(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3608(%r19)
	ld %r7, 1728(%r19)
	std %r7, 10352(%r19)
	ld %r7, 1736(%r19)
	std %r7, 10360(%r19)
	li %r9, 1813
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 56, 8
	rldicr %r10, %r10, 10, 53
	rldicl %r10, %r10, 54, 10
	addi %r22, %r10, 0
	li %r9, 1820
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 16, 48
	li %r11, 511
	and %r23, %r10, %r11
	li %r10, 0
	li %r7, 0
	li %r9, 3232
	stwbrx %r10, %r19, %r9
	stw %r7, 3236(%r19)
	li %r9, 3240
	stdbrx %r22, %r19, %r9
	li %r9, 3744
	stwbrx %r10, %r19, %r9
	stw %r7, 3748(%r19)
	li %r9, 3752
	stdbrx %r22, %r19, %r9
	li %r9, 3360
	stwbrx %r10, %r19, %r9
	stw %r7, 3364(%r19)
	li %r9, 3368
	stdbrx %r22, %r19, %r9
	li %r9, 5952
	stwbrx %r10, %r19, %r9
	stw %r7, 5956(%r19)
	li %r9, 5960
	stdbrx %r22, %r19, %r9
	li %r9, 3488
	stwbrx %r10, %r19, %r9
	stw %r7, 3492(%r19)
	li %r9, 3496
	stdbrx %r22, %r19, %r9
	li %r9, 8160
	stwbrx %r10, %r19, %r9
	stw %r7, 8164(%r19)
	li %r9, 8168
	stdbrx %r22, %r19, %r9
	li %r9, 3616
	stwbrx %r10, %r19, %r9
	stw %r7, 3620(%r19)
	li %r9, 3624
	stdbrx %r22, %r19, %r9
	li %r9, 10368
	stwbrx %r10, %r19, %r9
	stw %r7, 10372(%r19)
	li %r9, 10376
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r25, 16
	addi %r5, %r23, 0
	bl {vg_slhdsa_sha2_fors_128s}
	li %r21, 0
	addi %r20, %r25, 2928
22:
	li %r7, 0
	li %r9, 3232
	stwbrx %r21, %r19, %r9
	stw %r7, 3236(%r19)
	li %r9, 3240
	stdbrx %r22, %r19, %r9
	li %r9, 3744
	stwbrx %r21, %r19, %r9
	stw %r7, 3748(%r19)
	li %r9, 3752
	stdbrx %r22, %r19, %r9
	li %r9, 3360
	stwbrx %r21, %r19, %r9
	stw %r7, 3364(%r19)
	li %r9, 3368
	stdbrx %r22, %r19, %r9
	li %r9, 5952
	stwbrx %r21, %r19, %r9
	stw %r7, 5956(%r19)
	li %r9, 5960
	stdbrx %r22, %r19, %r9
	li %r9, 3488
	stwbrx %r21, %r19, %r9
	stw %r7, 3492(%r19)
	li %r9, 3496
	stdbrx %r22, %r19, %r9
	li %r9, 8160
	stwbrx %r21, %r19, %r9
	stw %r7, 8164(%r19)
	li %r9, 8168
	stdbrx %r22, %r19, %r9
	li %r9, 3616
	stwbrx %r21, %r19, %r9
	stw %r7, 3620(%r19)
	li %r9, 3624
	stdbrx %r22, %r19, %r9
	li %r9, 10368
	stwbrx %r21, %r19, %r9
	stw %r7, 10372(%r19)
	li %r9, 10376
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r23, 0
	addi %r5, %r20, 0
	bl {vg_slhdsa_sha2_xmss_128s}
	addi %r20, %r20, 704
	li %r11, 511
	and %r23, %r22, %r11
	rldicl %r22, %r22, 55, 9
	addi %r21, %r21, 1
	addi %r9, %r21, -7
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
	ld %r0, 1600(%r19)
	mtlr %r0
	ld %r20, 1544(%r19)
	ld %r21, 1552(%r19)
	ld %r22, 1560(%r19)
	ld %r23, 1568(%r19)
	ld %r24, 1576(%r19)
	ld %r25, 1584(%r19)
	ld %r28, 1592(%r19)
	ld %r19, 1536(%r19)
	li %r3, 1
	b 21f
20:
	li %r3, 2
21:
	li %r0, 0
	stdu %r1, -48(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	addi %r1, %r1, 48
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
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	blr

vg_slhdsa_sha2_128s_sign_deterministic:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r10, %r9, 0
	addi %r9, %r8, 0
	addi %r8, %r3, 32
	bl {vg_slhdsa_sha2_128s_sign_body}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	li %r0, 0
	stdu %r1, -96(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	addi %r1, %r1, 96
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
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	blr

vg_slhdsa_sha2_128s_verify:
	rldicl %r11, %r7, 56, 8
	li %r12, 7856
	subf %r12, %r12, %r9
	or %r11, %r11, %r12
	cmpldi %cr0, %r11, 0
	bne %cr0, 20f
	mflr %r0
	std %r0, 1600(%r10)
	std %r19, 1536(%r10)
	std %r20, 1544(%r10)
	std %r21, 1552(%r10)
	std %r22, 1560(%r10)
	std %r23, 1568(%r10)
	std %r24, 1576(%r10)
	std %r25, 1584(%r10)
	std %r28, 1592(%r10)
	addi %r19, %r10, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	addi %r22, %r6, 0
	addi %r23, %r7, 0
	addi %r24, %r8, 0
	addi %r28, %r19, 2368
	li %r9, 0
	stb %r9, 1632(%r19)
	stb %r23, 1633(%r19)
	ld %r7, 0(%r3)
	std %r7, 1728(%r19)
	ld %r7, 8(%r3)
	std %r7, 1736(%r19)
	ld %r7, 16(%r3)
	std %r7, 1760(%r19)
	ld %r7, 24(%r3)
	std %r7, 1768(%r19)
	addi %r3, %r19, 2536
	bl {vg_sha256_init}
	addi %r3, %r19, 2536
	li %r4, 0
	addi %r5, %r24, 0
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 16
	addi %r5, %r19, 1728
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 32
	addi %r5, %r19, 1760
	li %r6, 16
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 48
	addi %r5, %r19, 1632
	li %r6, 2
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 50
	addi %r5, %r22, 0
	addi %r6, %r23, 0
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	addi %r4, %r23, 50
	addi %r5, %r20, 0
	addi %r6, %r21, 0
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	addi %r4, %r23, 50
	add %r4, %r4, %r21
	addi %r5, %r19, 2496
	addi %r6, %r19, 2632
	bl {vg_sha256_finalize_scratch}
	ld %r7, 0(%r24)
	std %r7, 2464(%r19)
	ld %r7, 8(%r24)
	std %r7, 2472(%r19)
	ld %r7, 1728(%r19)
	std %r7, 2480(%r19)
	ld %r7, 1736(%r19)
	std %r7, 2488(%r19)
	li %r9, 0
	stw %r9, 2528(%r19)
	addi %r3, %r19, 2536
	bl {vg_sha256_init}
	addi %r3, %r19, 2536
	li %r4, 0
	addi %r5, %r19, 2464
	li %r6, 68
	addi %r7, %r19, 2632
	bl {vg_sha256_update_scratch}
	addi %r3, %r19, 2536
	li %r4, 68
	addi %r5, %r19, 1792
	addi %r6, %r19, 2632
	bl {vg_sha256_finalize_scratch}
	std %r3, 3184(%r19)
	std %r4, 3192(%r19)
	std %r5, 3200(%r19)
	ld %r9, 1728(%r19)
	std %r9, 640(%r19)
	ld %r9, 1736(%r19)
	std %r9, 648(%r19)
	li %r9, 0
	std %r9, 656(%r19)
	std %r9, 664(%r19)
	std %r9, 672(%r19)
	std %r9, 680(%r19)
	std %r9, 688(%r19)
	std %r9, 696(%r19)
	lis %r9, 27145
	ori %r9, %r9, 58983
	stw %r9, 3152(%r19)
	lis %r9, -17561
	ori %r9, %r9, 44677
	stw %r9, 3156(%r19)
	lis %r9, 15470
	ori %r9, %r9, 62322
	stw %r9, 3160(%r19)
	lis %r9, -23217
	ori %r9, %r9, 62778
	stw %r9, 3164(%r19)
	lis %r9, 20750
	ori %r9, %r9, 21119
	stw %r9, 3168(%r19)
	lis %r9, -25851
	ori %r9, %r9, 26764
	stw %r9, 3172(%r19)
	lis %r9, 8067
	ori %r9, %r9, 55723
	stw %r9, 3176(%r19)
	lis %r9, 23520
	ori %r9, %r9, 52505
	stw %r9, 3180(%r19)
	addi %r3, %r19, 3152
	addi %r4, %r19, 640
	li %r5, 1
	addi %r6, %r19, 768
	bl {vg_sha256_compress}
	ld %r3, 3184(%r19)
	ld %r4, 3192(%r19)
	ld %r5, 3200(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3216(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3224(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3728(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3736(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3344(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3352(%r19)
	ld %r7, 1728(%r19)
	std %r7, 5936(%r19)
	ld %r7, 1736(%r19)
	std %r7, 5944(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3472(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3480(%r19)
	ld %r7, 1728(%r19)
	std %r7, 8144(%r19)
	ld %r7, 1736(%r19)
	std %r7, 8152(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3600(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3608(%r19)
	ld %r7, 1728(%r19)
	std %r7, 10352(%r19)
	ld %r7, 1736(%r19)
	std %r7, 10360(%r19)
	li %r9, 1813
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 56, 8
	rldicr %r10, %r10, 10, 53
	rldicl %r10, %r10, 54, 10
	addi %r22, %r10, 0
	li %r9, 1820
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 16, 48
	li %r11, 511
	and %r23, %r10, %r11
	li %r10, 0
	li %r7, 0
	li %r9, 3232
	stwbrx %r10, %r19, %r9
	stw %r7, 3236(%r19)
	li %r9, 3240
	stdbrx %r22, %r19, %r9
	li %r9, 3744
	stwbrx %r10, %r19, %r9
	stw %r7, 3748(%r19)
	li %r9, 3752
	stdbrx %r22, %r19, %r9
	li %r9, 3360
	stwbrx %r10, %r19, %r9
	stw %r7, 3364(%r19)
	li %r9, 3368
	stdbrx %r22, %r19, %r9
	li %r9, 5952
	stwbrx %r10, %r19, %r9
	stw %r7, 5956(%r19)
	li %r9, 5960
	stdbrx %r22, %r19, %r9
	li %r9, 3488
	stwbrx %r10, %r19, %r9
	stw %r7, 3492(%r19)
	li %r9, 3496
	stdbrx %r22, %r19, %r9
	li %r9, 8160
	stwbrx %r10, %r19, %r9
	stw %r7, 8164(%r19)
	li %r9, 8168
	stdbrx %r22, %r19, %r9
	li %r9, 3616
	stwbrx %r10, %r19, %r9
	stw %r7, 3620(%r19)
	li %r9, 3624
	stdbrx %r22, %r19, %r9
	li %r9, 10368
	stwbrx %r10, %r19, %r9
	stw %r7, 10372(%r19)
	li %r9, 10376
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r24, 16
	addi %r5, %r23, 0
	bl {vg_slhdsa_sha2_forspk_128s}
	li %r21, 0
	addi %r20, %r24, 2928
22:
	li %r7, 0
	li %r9, 3232
	stwbrx %r21, %r19, %r9
	stw %r7, 3236(%r19)
	li %r9, 3240
	stdbrx %r22, %r19, %r9
	li %r9, 3744
	stwbrx %r21, %r19, %r9
	stw %r7, 3748(%r19)
	li %r9, 3752
	stdbrx %r22, %r19, %r9
	li %r9, 3360
	stwbrx %r21, %r19, %r9
	stw %r7, 3364(%r19)
	li %r9, 3368
	stdbrx %r22, %r19, %r9
	li %r9, 5952
	stwbrx %r21, %r19, %r9
	stw %r7, 5956(%r19)
	li %r9, 5960
	stdbrx %r22, %r19, %r9
	li %r9, 3488
	stwbrx %r21, %r19, %r9
	stw %r7, 3492(%r19)
	li %r9, 3496
	stdbrx %r22, %r19, %r9
	li %r9, 8160
	stwbrx %r21, %r19, %r9
	stw %r7, 8164(%r19)
	li %r9, 8168
	stdbrx %r22, %r19, %r9
	li %r9, 3616
	stwbrx %r21, %r19, %r9
	stw %r7, 3620(%r19)
	li %r9, 3624
	stdbrx %r22, %r19, %r9
	li %r9, 10368
	stwbrx %r21, %r19, %r9
	stw %r7, 10372(%r19)
	li %r9, 10376
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r23, 0
	addi %r5, %r20, 0
	li %r6, 9
	bl {vg_slhdsa_sha2_xmsspk_n16}
	addi %r20, %r20, 704
	li %r11, 511
	and %r23, %r22, %r11
	rldicl %r22, %r22, 55, 9
	addi %r21, %r21, 1
	addi %r9, %r21, -7
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
	li %r9, 0
	ld %r10, 1984(%r19)
	ld %r11, 1760(%r19)
	xor %r10, %r10, %r11
	or %r9, %r9, %r10
	ld %r10, 1992(%r19)
	ld %r11, 1768(%r19)
	xor %r10, %r10, %r11
	or %r9, %r9, %r10
	li %r10, 0
	subf %r10, %r9, %r10
	or %r10, %r10, %r9
	rldicl %r10, %r10, 1, 63
	li %r11, 1
	subf %r9, %r10, %r11
	ld %r0, 1600(%r19)
	mtlr %r0
	ld %r20, 1544(%r19)
	ld %r21, 1552(%r19)
	ld %r22, 1560(%r19)
	ld %r23, 1568(%r19)
	ld %r24, 1576(%r19)
	ld %r25, 1584(%r19)
	ld %r28, 1592(%r19)
	ld %r19, 1536(%r19)
	addi %r3, %r9, 0
	b 21f
20:
	li %r3, 0
21:
	li %r0, 0
	stdu %r1, -48(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	addi %r1, %r1, 48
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
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	blr

vg_slhdsa_sha2_128s_public_key:
	ld %r7, 32(%r3)
	std %r7, 0(%r4)
	ld %r7, 40(%r3)
	std %r7, 8(%r4)
	ld %r7, 48(%r3)
	std %r7, 16(%r4)
	ld %r7, 56(%r3)
	std %r7, 24(%r4)
	li %r7, 0
	blr

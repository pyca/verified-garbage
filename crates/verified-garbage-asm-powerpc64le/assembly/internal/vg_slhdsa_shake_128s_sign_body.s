// The functions of `src/internal/vg_slhdsa_shake_128s_sign_body.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_128s_sign_body:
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
	li %r0, 0
	std %r0, 0(%r28)
	std %r0, 8(%r28)
	std %r0, 16(%r28)
	std %r0, 24(%r28)
	std %r0, 32(%r28)
	std %r0, 40(%r28)
	std %r0, 48(%r28)
	std %r0, 56(%r28)
	std %r0, 64(%r28)
	std %r0, 72(%r28)
	std %r0, 80(%r28)
	std %r0, 88(%r28)
	std %r0, 96(%r28)
	std %r0, 104(%r28)
	std %r0, 112(%r28)
	std %r0, 120(%r28)
	std %r0, 128(%r28)
	std %r0, 136(%r28)
	std %r0, 144(%r28)
	std %r0, 152(%r28)
	std %r0, 160(%r28)
	std %r0, 168(%r28)
	std %r0, 176(%r28)
	std %r0, 184(%r28)
	std %r0, 192(%r28)
	li %r5, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1696
	li %r7, 16
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r24, 0
	li %r7, 16
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1632
	li %r7, 2
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r22, 0
	addi %r7, %r23, 0
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r20, 0
	addi %r7, %r21, 0
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r28, 200
	bl {vg_keccak_pad_scratch}
	addi %r3, %r28, 0
	li %r4, 136
	li %r5, 0
	addi %r6, %r25, 0
	li %r7, 16
	addi %r8, %r28, 200
	bl {vg_keccak_squeeze_scratch}
	li %r0, 0
	std %r0, 0(%r28)
	std %r0, 8(%r28)
	std %r0, 16(%r28)
	std %r0, 24(%r28)
	std %r0, 32(%r28)
	std %r0, 40(%r28)
	std %r0, 48(%r28)
	std %r0, 56(%r28)
	std %r0, 64(%r28)
	std %r0, 72(%r28)
	std %r0, 80(%r28)
	std %r0, 88(%r28)
	std %r0, 96(%r28)
	std %r0, 104(%r28)
	std %r0, 112(%r28)
	std %r0, 120(%r28)
	std %r0, 128(%r28)
	std %r0, 136(%r28)
	std %r0, 144(%r28)
	std %r0, 152(%r28)
	std %r0, 160(%r28)
	std %r0, 168(%r28)
	std %r0, 176(%r28)
	std %r0, 184(%r28)
	std %r0, 192(%r28)
	li %r5, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r25, 0
	li %r7, 16
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1728
	li %r7, 16
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1760
	li %r7, 16
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1632
	li %r7, 2
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r22, 0
	addi %r7, %r23, 0
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r20, 0
	addi %r7, %r21, 0
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r28, 200
	bl {vg_keccak_pad_scratch}
	addi %r3, %r28, 0
	li %r4, 136
	li %r5, 0
	addi %r6, %r19, 1792
	li %r7, 30
	addi %r8, %r28, 200
	bl {vg_keccak_squeeze_scratch}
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
	bl {vg_slhdsa_shake_fors_128s}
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
	bl {vg_slhdsa_shake_xmss_128s}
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
	blr

// The functions of `src/slhdsa_shake_256s.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen:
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
	std %r7, 1680(%r19)
	ld %r7, 24(%r3)
	std %r7, 1688(%r19)
	ld %r7, 32(%r3)
	std %r7, 1696(%r19)
	ld %r7, 40(%r3)
	std %r7, 1704(%r19)
	ld %r7, 48(%r3)
	std %r7, 1712(%r19)
	ld %r7, 56(%r3)
	std %r7, 1720(%r19)
	ld %r7, 64(%r3)
	std %r7, 1728(%r19)
	ld %r7, 72(%r3)
	std %r7, 1736(%r19)
	ld %r7, 80(%r3)
	std %r7, 1744(%r19)
	ld %r7, 88(%r3)
	std %r7, 1752(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3216(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3224(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3232(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3240(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3728(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3736(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3744(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3752(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3344(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3352(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3360(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3368(%r19)
	ld %r7, 1728(%r19)
	std %r7, 5936(%r19)
	ld %r7, 1736(%r19)
	std %r7, 5944(%r19)
	ld %r7, 1744(%r19)
	std %r7, 5952(%r19)
	ld %r7, 1752(%r19)
	std %r7, 5960(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3472(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3480(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3488(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3496(%r19)
	ld %r7, 1728(%r19)
	std %r7, 8144(%r19)
	ld %r7, 1736(%r19)
	std %r7, 8152(%r19)
	ld %r7, 1744(%r19)
	std %r7, 8160(%r19)
	ld %r7, 1752(%r19)
	std %r7, 8168(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3600(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3608(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3616(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3624(%r19)
	ld %r7, 1728(%r19)
	std %r7, 10352(%r19)
	ld %r7, 1736(%r19)
	std %r7, 10360(%r19)
	ld %r7, 1744(%r19)
	std %r7, 10368(%r19)
	ld %r7, 1752(%r19)
	std %r7, 10376(%r19)
	li %r10, 7
	li %r11, 0
	li %r7, 0
	li %r9, 3248
	stwbrx %r10, %r19, %r9
	stw %r7, 3252(%r19)
	li %r9, 3256
	stdbrx %r11, %r19, %r9
	li %r9, 3760
	stwbrx %r10, %r19, %r9
	stw %r7, 3764(%r19)
	li %r9, 3768
	stdbrx %r11, %r19, %r9
	li %r9, 3376
	stwbrx %r10, %r19, %r9
	stw %r7, 3380(%r19)
	li %r9, 3384
	stdbrx %r11, %r19, %r9
	li %r9, 5968
	stwbrx %r10, %r19, %r9
	stw %r7, 5972(%r19)
	li %r9, 5976
	stdbrx %r11, %r19, %r9
	li %r9, 3504
	stwbrx %r10, %r19, %r9
	stw %r7, 3508(%r19)
	li %r9, 3512
	stdbrx %r11, %r19, %r9
	li %r9, 8176
	stwbrx %r10, %r19, %r9
	stw %r7, 8180(%r19)
	li %r9, 8184
	stdbrx %r11, %r19, %r9
	li %r9, 3632
	stwbrx %r10, %r19, %r9
	stw %r7, 3636(%r19)
	li %r9, 3640
	stdbrx %r11, %r19, %r9
	li %r9, 10384
	stwbrx %r10, %r19, %r9
	stw %r7, 10388(%r19)
	li %r9, 10392
	stdbrx %r11, %r19, %r9
	addi %r3, %r19, 0
	li %r4, 0
	oris %r4, %r4, 65535
	ori %r4, %r4, 65535
	addi %r5, %r19, 30224
	bl {vg_slhdsa_shake_xmss_256s}
	ld %r7, 1984(%r19)
	std %r7, 1760(%r19)
	ld %r7, 1992(%r19)
	std %r7, 1768(%r19)
	ld %r7, 2000(%r19)
	std %r7, 1776(%r19)
	ld %r7, 2008(%r19)
	std %r7, 1784(%r19)
	ld %r7, 1664(%r19)
	std %r7, 0(%r20)
	ld %r7, 1672(%r19)
	std %r7, 8(%r20)
	ld %r7, 1680(%r19)
	std %r7, 16(%r20)
	ld %r7, 1688(%r19)
	std %r7, 24(%r20)
	ld %r7, 1696(%r19)
	std %r7, 32(%r20)
	ld %r7, 1704(%r19)
	std %r7, 40(%r20)
	ld %r7, 1712(%r19)
	std %r7, 48(%r20)
	ld %r7, 1720(%r19)
	std %r7, 56(%r20)
	ld %r7, 1728(%r19)
	std %r7, 64(%r20)
	ld %r7, 1736(%r19)
	std %r7, 72(%r20)
	ld %r7, 1744(%r19)
	std %r7, 80(%r20)
	ld %r7, 1752(%r19)
	std %r7, 88(%r20)
	ld %r7, 1760(%r19)
	std %r7, 96(%r20)
	ld %r7, 1768(%r19)
	std %r7, 104(%r20)
	ld %r7, 1776(%r19)
	std %r7, 112(%r20)
	ld %r7, 1784(%r19)
	std %r7, 120(%r20)
	ld %r7, 1728(%r19)
	std %r7, 0(%r21)
	ld %r7, 1736(%r19)
	std %r7, 8(%r21)
	ld %r7, 1744(%r19)
	std %r7, 16(%r21)
	ld %r7, 1752(%r19)
	std %r7, 24(%r21)
	ld %r7, 1760(%r19)
	std %r7, 32(%r21)
	ld %r7, 1768(%r19)
	std %r7, 40(%r21)
	ld %r7, 1776(%r19)
	std %r7, 48(%r21)
	ld %r7, 1784(%r19)
	std %r7, 56(%r21)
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

vg_slhdsa_shake_256s_sign:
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
	std %r7, 1680(%r19)
	ld %r7, 24(%r3)
	std %r7, 1688(%r19)
	ld %r7, 32(%r3)
	std %r7, 1696(%r19)
	ld %r7, 40(%r3)
	std %r7, 1704(%r19)
	ld %r7, 48(%r3)
	std %r7, 1712(%r19)
	ld %r7, 56(%r3)
	std %r7, 1720(%r19)
	ld %r7, 64(%r3)
	std %r7, 1728(%r19)
	ld %r7, 72(%r3)
	std %r7, 1736(%r19)
	ld %r7, 80(%r3)
	std %r7, 1744(%r19)
	ld %r7, 88(%r3)
	std %r7, 1752(%r19)
	ld %r7, 96(%r3)
	std %r7, 1760(%r19)
	ld %r7, 104(%r3)
	std %r7, 1768(%r19)
	ld %r7, 112(%r3)
	std %r7, 1776(%r19)
	ld %r7, 120(%r3)
	std %r7, 1784(%r19)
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
	li %r7, 32
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r24, 0
	li %r7, 32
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
	li %r7, 32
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
	li %r7, 32
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1728
	li %r7, 32
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1760
	li %r7, 32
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
	li %r7, 47
	addi %r8, %r28, 200
	bl {vg_keccak_squeeze_scratch}
	ld %r7, 1728(%r19)
	std %r7, 3216(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3224(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3232(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3240(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3728(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3736(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3744(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3752(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3344(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3352(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3360(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3368(%r19)
	ld %r7, 1728(%r19)
	std %r7, 5936(%r19)
	ld %r7, 1736(%r19)
	std %r7, 5944(%r19)
	ld %r7, 1744(%r19)
	std %r7, 5952(%r19)
	ld %r7, 1752(%r19)
	std %r7, 5960(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3472(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3480(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3488(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3496(%r19)
	ld %r7, 1728(%r19)
	std %r7, 8144(%r19)
	ld %r7, 1736(%r19)
	std %r7, 8152(%r19)
	ld %r7, 1744(%r19)
	std %r7, 8160(%r19)
	ld %r7, 1752(%r19)
	std %r7, 8168(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3600(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3608(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3616(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3624(%r19)
	ld %r7, 1728(%r19)
	std %r7, 10352(%r19)
	ld %r7, 1736(%r19)
	std %r7, 10360(%r19)
	ld %r7, 1744(%r19)
	std %r7, 10368(%r19)
	ld %r7, 1752(%r19)
	std %r7, 10376(%r19)
	li %r9, 1831
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 56, 8
	rldicr %r10, %r10, 8, 55
	rldicl %r10, %r10, 56, 8
	addi %r22, %r10, 0
	li %r9, 1838
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 8, 56
	li %r11, 255
	and %r23, %r10, %r11
	li %r10, 0
	li %r7, 0
	li %r9, 3248
	stwbrx %r10, %r19, %r9
	stw %r7, 3252(%r19)
	li %r9, 3256
	stdbrx %r22, %r19, %r9
	li %r9, 3760
	stwbrx %r10, %r19, %r9
	stw %r7, 3764(%r19)
	li %r9, 3768
	stdbrx %r22, %r19, %r9
	li %r9, 3376
	stwbrx %r10, %r19, %r9
	stw %r7, 3380(%r19)
	li %r9, 3384
	stdbrx %r22, %r19, %r9
	li %r9, 5968
	stwbrx %r10, %r19, %r9
	stw %r7, 5972(%r19)
	li %r9, 5976
	stdbrx %r22, %r19, %r9
	li %r9, 3504
	stwbrx %r10, %r19, %r9
	stw %r7, 3508(%r19)
	li %r9, 3512
	stdbrx %r22, %r19, %r9
	li %r9, 8176
	stwbrx %r10, %r19, %r9
	stw %r7, 8180(%r19)
	li %r9, 8184
	stdbrx %r22, %r19, %r9
	li %r9, 3632
	stwbrx %r10, %r19, %r9
	stw %r7, 3636(%r19)
	li %r9, 3640
	stdbrx %r22, %r19, %r9
	li %r9, 10384
	stwbrx %r10, %r19, %r9
	stw %r7, 10388(%r19)
	li %r9, 10392
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r25, 32
	addi %r5, %r23, 0
	bl {vg_slhdsa_shake_fors_256s}
	li %r21, 0
	addi %r20, %r25, 10592
22:
	li %r7, 0
	li %r9, 3248
	stwbrx %r21, %r19, %r9
	stw %r7, 3252(%r19)
	li %r9, 3256
	stdbrx %r22, %r19, %r9
	li %r9, 3760
	stwbrx %r21, %r19, %r9
	stw %r7, 3764(%r19)
	li %r9, 3768
	stdbrx %r22, %r19, %r9
	li %r9, 3376
	stwbrx %r21, %r19, %r9
	stw %r7, 3380(%r19)
	li %r9, 3384
	stdbrx %r22, %r19, %r9
	li %r9, 5968
	stwbrx %r21, %r19, %r9
	stw %r7, 5972(%r19)
	li %r9, 5976
	stdbrx %r22, %r19, %r9
	li %r9, 3504
	stwbrx %r21, %r19, %r9
	stw %r7, 3508(%r19)
	li %r9, 3512
	stdbrx %r22, %r19, %r9
	li %r9, 8176
	stwbrx %r21, %r19, %r9
	stw %r7, 8180(%r19)
	li %r9, 8184
	stdbrx %r22, %r19, %r9
	li %r9, 3632
	stwbrx %r21, %r19, %r9
	stw %r7, 3636(%r19)
	li %r9, 3640
	stdbrx %r22, %r19, %r9
	li %r9, 10384
	stwbrx %r21, %r19, %r9
	stw %r7, 10388(%r19)
	li %r9, 10392
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r23, 0
	addi %r5, %r20, 0
	bl {vg_slhdsa_shake_xmss_256s}
	addi %r20, %r20, 2400
	li %r11, 255
	and %r23, %r22, %r11
	rldicl %r22, %r22, 56, 8
	addi %r21, %r21, 1
	addi %r9, %r21, -8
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

vg_slhdsa_shake_256s_sign_deterministic:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r10, %r9, 0
	addi %r9, %r8, 0
	addi %r8, %r3, 64
	bl {vg_slhdsa_shake_256s_sign_body}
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

vg_slhdsa_shake_256s_verify:
	rldicl %r11, %r7, 56, 8
	li %r12, 29792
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
	std %r7, 1744(%r19)
	ld %r7, 24(%r3)
	std %r7, 1752(%r19)
	ld %r7, 32(%r3)
	std %r7, 1760(%r19)
	ld %r7, 40(%r3)
	std %r7, 1768(%r19)
	ld %r7, 48(%r3)
	std %r7, 1776(%r19)
	ld %r7, 56(%r3)
	std %r7, 1784(%r19)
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
	addi %r6, %r24, 0
	li %r7, 32
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1728
	li %r7, 32
	addi %r8, %r28, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r28, 0
	li %r4, 136
	addi %r6, %r19, 1760
	li %r7, 32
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
	li %r7, 47
	addi %r8, %r28, 200
	bl {vg_keccak_squeeze_scratch}
	ld %r7, 1728(%r19)
	std %r7, 3216(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3224(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3232(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3240(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3728(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3736(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3744(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3752(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3344(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3352(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3360(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3368(%r19)
	ld %r7, 1728(%r19)
	std %r7, 5936(%r19)
	ld %r7, 1736(%r19)
	std %r7, 5944(%r19)
	ld %r7, 1744(%r19)
	std %r7, 5952(%r19)
	ld %r7, 1752(%r19)
	std %r7, 5960(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3472(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3480(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3488(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3496(%r19)
	ld %r7, 1728(%r19)
	std %r7, 8144(%r19)
	ld %r7, 1736(%r19)
	std %r7, 8152(%r19)
	ld %r7, 1744(%r19)
	std %r7, 8160(%r19)
	ld %r7, 1752(%r19)
	std %r7, 8168(%r19)
	ld %r7, 1728(%r19)
	std %r7, 3600(%r19)
	ld %r7, 1736(%r19)
	std %r7, 3608(%r19)
	ld %r7, 1744(%r19)
	std %r7, 3616(%r19)
	ld %r7, 1752(%r19)
	std %r7, 3624(%r19)
	ld %r7, 1728(%r19)
	std %r7, 10352(%r19)
	ld %r7, 1736(%r19)
	std %r7, 10360(%r19)
	ld %r7, 1744(%r19)
	std %r7, 10368(%r19)
	ld %r7, 1752(%r19)
	std %r7, 10376(%r19)
	li %r9, 1831
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 56, 8
	rldicr %r10, %r10, 8, 55
	rldicl %r10, %r10, 56, 8
	addi %r22, %r10, 0
	li %r9, 1838
	ldbrx %r10, %r19, %r9
	rldicl %r10, %r10, 8, 56
	li %r11, 255
	and %r23, %r10, %r11
	li %r10, 0
	li %r7, 0
	li %r9, 3248
	stwbrx %r10, %r19, %r9
	stw %r7, 3252(%r19)
	li %r9, 3256
	stdbrx %r22, %r19, %r9
	li %r9, 3760
	stwbrx %r10, %r19, %r9
	stw %r7, 3764(%r19)
	li %r9, 3768
	stdbrx %r22, %r19, %r9
	li %r9, 3376
	stwbrx %r10, %r19, %r9
	stw %r7, 3380(%r19)
	li %r9, 3384
	stdbrx %r22, %r19, %r9
	li %r9, 5968
	stwbrx %r10, %r19, %r9
	stw %r7, 5972(%r19)
	li %r9, 5976
	stdbrx %r22, %r19, %r9
	li %r9, 3504
	stwbrx %r10, %r19, %r9
	stw %r7, 3508(%r19)
	li %r9, 3512
	stdbrx %r22, %r19, %r9
	li %r9, 8176
	stwbrx %r10, %r19, %r9
	stw %r7, 8180(%r19)
	li %r9, 8184
	stdbrx %r22, %r19, %r9
	li %r9, 3632
	stwbrx %r10, %r19, %r9
	stw %r7, 3636(%r19)
	li %r9, 3640
	stdbrx %r22, %r19, %r9
	li %r9, 10384
	stwbrx %r10, %r19, %r9
	stw %r7, 10388(%r19)
	li %r9, 10392
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r24, 32
	addi %r5, %r23, 0
	bl {vg_slhdsa_shake_forspk_256s}
	li %r21, 0
	addi %r20, %r24, 10592
22:
	li %r7, 0
	li %r9, 3248
	stwbrx %r21, %r19, %r9
	stw %r7, 3252(%r19)
	li %r9, 3256
	stdbrx %r22, %r19, %r9
	li %r9, 3760
	stwbrx %r21, %r19, %r9
	stw %r7, 3764(%r19)
	li %r9, 3768
	stdbrx %r22, %r19, %r9
	li %r9, 3376
	stwbrx %r21, %r19, %r9
	stw %r7, 3380(%r19)
	li %r9, 3384
	stdbrx %r22, %r19, %r9
	li %r9, 5968
	stwbrx %r21, %r19, %r9
	stw %r7, 5972(%r19)
	li %r9, 5976
	stdbrx %r22, %r19, %r9
	li %r9, 3504
	stwbrx %r21, %r19, %r9
	stw %r7, 3508(%r19)
	li %r9, 3512
	stdbrx %r22, %r19, %r9
	li %r9, 8176
	stwbrx %r21, %r19, %r9
	stw %r7, 8180(%r19)
	li %r9, 8184
	stdbrx %r22, %r19, %r9
	li %r9, 3632
	stwbrx %r21, %r19, %r9
	stw %r7, 3636(%r19)
	li %r9, 3640
	stdbrx %r22, %r19, %r9
	li %r9, 10384
	stwbrx %r21, %r19, %r9
	stw %r7, 10388(%r19)
	li %r9, 10392
	stdbrx %r22, %r19, %r9
	addi %r3, %r19, 0
	addi %r4, %r23, 0
	addi %r5, %r20, 0
	li %r6, 8
	bl {vg_slhdsa_shake_xmsspk_n32}
	addi %r20, %r20, 2400
	li %r11, 255
	and %r23, %r22, %r11
	rldicl %r22, %r22, 56, 8
	addi %r21, %r21, 1
	addi %r9, %r21, -8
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
	ld %r10, 2000(%r19)
	ld %r11, 1776(%r19)
	xor %r10, %r10, %r11
	or %r9, %r9, %r10
	ld %r10, 2008(%r19)
	ld %r11, 1784(%r19)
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

vg_slhdsa_shake_256s_public_key:
	ld %r7, 64(%r3)
	std %r7, 0(%r4)
	ld %r7, 72(%r3)
	std %r7, 8(%r4)
	ld %r7, 80(%r3)
	std %r7, 16(%r4)
	ld %r7, 88(%r3)
	std %r7, 24(%r4)
	ld %r7, 96(%r3)
	std %r7, 32(%r4)
	ld %r7, 104(%r3)
	std %r7, 40(%r4)
	ld %r7, 112(%r3)
	std %r7, 48(%r4)
	ld %r7, 120(%r3)
	std %r7, 56(%r4)
	li %r7, 0
	blr

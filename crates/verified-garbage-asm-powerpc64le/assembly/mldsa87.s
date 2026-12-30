// The functions of `src/mldsa87.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_keygen:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	std %r24, 840(%r6)
	std %r25, 848(%r6)
	std %r26, 856(%r6)
	std %r27, 864(%r6)
	std %r28, 872(%r6)
	std %r29, 880(%r6)
	std %r30, 888(%r6)
	std %r31, 896(%r6)
	std %r0, 904(%r6)
	addi %r30, %r3, 0
	addi %r29, %r4, 0
	addi %r28, %r5, 0
	addi %r31, %r6, 0
	li %r24, 1
	li %r0, 8
	stb %r0, 920(%r31)
	li %r0, 7
	stb %r0, 921(%r31)
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r30, 0
	li %r7, 32
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r31, 920
	li %r7, 2
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r31, 1024
	li %r7, 128
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 1024
	addi %r4, %r31, 1152
	li %r5, 32
20:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	addi %r3, %r31, 1056
	addi %r4, %r31, 1216
	li %r5, 64
21:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 21b
	li %r0, 0
	stb %r0, 1281(%r31)
	li %r0, 0
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 4096
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 4096
	bl {vg_mldsa_mask_poly}
	li %r0, 1
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 5120
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 5120
	bl {vg_mldsa_mask_poly}
	li %r0, 2
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 6144
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 6144
	bl {vg_mldsa_mask_poly}
	li %r0, 3
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 7168
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 7168
	bl {vg_mldsa_mask_poly}
	li %r0, 4
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 8192
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 8192
	bl {vg_mldsa_mask_poly}
	li %r0, 5
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 9216
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 9216
	bl {vg_mldsa_mask_poly}
	li %r0, 6
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 10240
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 10240
	bl {vg_mldsa_mask_poly}
	li %r0, 7
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 11264
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 11264
	bl {vg_mldsa_mask_poly}
	li %r0, 8
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 12288
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 12288
	bl {vg_mldsa_mask_poly}
	li %r0, 9
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 13312
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 13312
	bl {vg_mldsa_mask_poly}
	li %r0, 10
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 14336
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 14336
	bl {vg_mldsa_mask_poly}
	li %r0, 11
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 15360
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 15360
	bl {vg_mldsa_mask_poly}
	li %r0, 12
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 16384
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 16384
	bl {vg_mldsa_mask_poly}
	li %r0, 13
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 17408
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 17408
	bl {vg_mldsa_mask_poly}
	li %r0, 14
	stb %r0, 1280(%r31)
	addi %r3, %r31, 1216
	li %r4, 2
	addi %r5, %r31, 18432
	addi %r6, %r31, 2048
	bl {vg_mldsa_rej_bounded_poly}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 18432
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1024
	addi %r4, %r29, 0
	li %r5, 32
22:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 22b
	addi %r3, %r31, 1024
	addi %r4, %r28, 0
	li %r5, 32
23:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 23b
	addi %r3, %r31, 1120
	addi %r4, %r28, 32
	li %r5, 32
24:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 24b
	addi %r3, %r31, 4096
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 128
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 5120
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 224
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 6144
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 320
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 7168
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 416
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 8192
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 512
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 9216
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 608
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 10240
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 704
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 11264
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 800
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 12288
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 896
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 13312
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 992
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 14336
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 1088
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 15360
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 1184
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 16384
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 1280
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 17408
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 1376
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 18432
	li %r4, 2
	li %r5, 2
	addi %r6, %r28, 1472
	li %r7, 96
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 4096
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 5120
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 7168
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 9216
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 10240
	addi %r4, %r31, 2048
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 1152
	addi %r4, %r31, 24576
	addi %r5, %r31, 25600
	addi %r6, %r31, 19456
	li %r7, 0
	li %r8, 1
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 25600
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 24576
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 26624
	addi %r5, %r31, 27648
	addi %r6, %r31, 19456
	li %r7, 2
	li %r8, 3
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 27648
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 26624
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 28672
	addi %r5, %r31, 29696
	addi %r6, %r31, 19456
	li %r7, 4
	li %r8, 5
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 28672
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 30720
	addi %r5, %r31, 31744
	addi %r6, %r31, 19456
	li %r7, 6
	li %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 32752
	addi %r5, %r5, 1040
	addi %r6, %r31, 19456
	li %r7, 257
	li %r8, 258
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 32752
	addi %r5, %r5, 3088
	addi %r6, %r31, 19456
	li %r7, 259
	li %r8, 260
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 19456
	li %r7, 261
	li %r8, 262
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 19456
	addi %r4, %r31, 24576
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 25600
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 26624
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 27648
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 28672
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 29696
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 30720
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 11264
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 32
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 1568
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 19456
	addi %r4, %r31, 31744
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 12288
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 352
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 1984
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 1152
	addi %r4, %r31, 24576
	addi %r5, %r31, 25600
	addi %r6, %r31, 19456
	li %r7, 512
	li %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 25600
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 24576
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 26624
	addi %r5, %r31, 27648
	addi %r6, %r31, 19456
	li %r7, 514
	li %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 27648
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 26624
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 28672
	addi %r5, %r31, 29696
	addi %r6, %r31, 19456
	li %r7, 516
	li %r8, 517
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 28672
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 30720
	addi %r5, %r31, 31744
	addi %r6, %r31, 19456
	li %r7, 518
	li %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 32752
	addi %r5, %r5, 1040
	addi %r6, %r31, 19456
	li %r7, 769
	li %r8, 770
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 32752
	addi %r5, %r5, 3088
	addi %r6, %r31, 19456
	li %r7, 771
	li %r8, 772
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 19456
	li %r7, 773
	li %r8, 774
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 19456
	addi %r4, %r31, 24576
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 25600
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 26624
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 27648
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 28672
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 29696
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 30720
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 13312
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 672
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 2400
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 19456
	addi %r4, %r31, 31744
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 14336
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 992
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 2816
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 1152
	addi %r4, %r31, 24576
	addi %r5, %r31, 25600
	addi %r6, %r31, 19456
	li %r7, 1024
	li %r8, 1025
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 25600
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 24576
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 26624
	addi %r5, %r31, 27648
	addi %r6, %r31, 19456
	li %r7, 1026
	li %r8, 1027
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 27648
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 26624
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 28672
	addi %r5, %r31, 29696
	addi %r6, %r31, 19456
	li %r7, 1028
	li %r8, 1029
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 28672
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 30720
	addi %r5, %r31, 31744
	addi %r6, %r31, 19456
	li %r7, 1030
	li %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 32752
	addi %r5, %r5, 1040
	addi %r6, %r31, 19456
	li %r7, 1281
	li %r8, 1282
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 32752
	addi %r5, %r5, 3088
	addi %r6, %r31, 19456
	li %r7, 1283
	li %r8, 1284
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 19456
	li %r7, 1285
	li %r8, 1286
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 19456
	addi %r4, %r31, 24576
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 25600
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 26624
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 27648
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 28672
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 29696
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 30720
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 15360
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 1312
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 3232
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 19456
	addi %r4, %r31, 31744
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 16384
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 1632
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 3648
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 1152
	addi %r4, %r31, 24576
	addi %r5, %r31, 25600
	addi %r6, %r31, 19456
	li %r7, 1536
	li %r8, 1537
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 25600
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 24576
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 26624
	addi %r5, %r31, 27648
	addi %r6, %r31, 19456
	li %r7, 1538
	li %r8, 1539
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 27648
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 26624
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 28672
	addi %r5, %r31, 29696
	addi %r6, %r31, 19456
	li %r7, 1540
	li %r8, 1541
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 28672
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 30720
	addi %r5, %r31, 31744
	addi %r6, %r31, 19456
	li %r7, 1542
	li %r8, 1792
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 32752
	addi %r5, %r5, 1040
	addi %r6, %r31, 19456
	li %r7, 1793
	li %r8, 1794
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 32752
	addi %r5, %r5, 3088
	addi %r6, %r31, 19456
	li %r7, 1795
	li %r8, 1796
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 1152
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 19456
	li %r7, 1797
	li %r8, 1798
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 19456
	addi %r4, %r31, 24576
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 25600
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 26624
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 27648
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 28672
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 29696
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 30720
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 17408
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 1952
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 4064
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 19456
	addi %r4, %r31, 31744
	addi %r5, %r31, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 5120
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 6144
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	addi %r5, %r31, 7168
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 8192
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 9216
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 2048
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 18432
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	bl {vg_mldsa_power2round}
	addi %r3, %r31, 20480
	li %r4, 1023
	addi %r5, %r29, 2272
	li %r6, 320
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	li %r4, 4095
	li %r5, 4096
	addi %r6, %r28, 4480
	li %r7, 416
	bl {vg_mldsa_bit_pack}
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r29, 0
	li %r7, 2592
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r28, 64
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r24, 0
	ld %r0, 904(%r31)
	mtlr %r0
	ld %r24, 840(%r31)
	ld %r25, 848(%r31)
	ld %r26, 856(%r31)
	ld %r27, 864(%r31)
	ld %r28, 872(%r31)
	ld %r29, 880(%r31)
	ld %r30, 888(%r31)
	ld %r31, 896(%r31)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_pk_tr:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	addi %r6, %r5, 0
	mflr %r0
	std %r24, 840(%r6)
	std %r25, 848(%r6)
	std %r26, 856(%r6)
	std %r27, 864(%r6)
	std %r28, 872(%r6)
	std %r29, 880(%r6)
	std %r30, 888(%r6)
	std %r31, 896(%r6)
	std %r0, 904(%r6)
	addi %r30, %r3, 0
	addi %r29, %r3, 0
	addi %r28, %r4, 0
	addi %r31, %r6, 0
	li %r24, 1
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r29, 0
	li %r7, 2592
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r28, 0
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r24, 0
	ld %r0, 904(%r31)
	mtlr %r0
	ld %r24, 840(%r31)
	ld %r25, 848(%r31)
	ld %r26, 856(%r31)
	ld %r27, 864(%r31)
	ld %r28, 872(%r31)
	ld %r29, 880(%r31)
	ld %r30, 888(%r31)
	ld %r31, 896(%r31)
	li %r0, 0
	stdu %r1, -48(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	addi %r1, %r1, 48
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_prepare_verifying_key_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	std %r24, 840(%r5)
	std %r25, 848(%r5)
	std %r26, 856(%r5)
	std %r27, 864(%r5)
	std %r28, 872(%r5)
	std %r29, 880(%r5)
	std %r30, 888(%r5)
	std %r31, 896(%r5)
	std %r0, 904(%r5)
	addi %r30, %r3, 0
	addi %r29, %r4, 0
	addi %r28, %r3, 0
	addi %r31, %r5, 0
	li %r24, 1
	addi %r3, %r30, 0
	addi %r9, %r29, 0
	li %r5, 324
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	addi %r3, %r30, 32
	addi %r4, %r29, 2624
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 2624
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 352
	addi %r4, %r29, 10816
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 10816
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 672
	addi %r4, %r29, 19008
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 19008
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 992
	addi %r4, %r29, 27200
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 27200
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1312
	addi %r4, %r29, 32752
	addi %r4, %r4, 2640
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 32752
	addi %r3, %r3, 2640
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1632
	addi %r4, %r29, 32752
	addi %r4, %r4, 10832
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 32752
	addi %r3, %r3, 10832
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1952
	addi %r4, %r29, 32752
	addi %r4, %r4, 19024
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 32752
	addi %r3, %r3, 19024
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 2272
	addi %r4, %r29, 32752
	addi %r4, %r4, 27216
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r29, 32752
	addi %r3, %r3, 27216
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 0
	addi %r4, %r29, 3648
	addi %r5, %r29, 4672
	addi %r6, %r31, 8192
	li %r7, 0
	li %r8, 1
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 5696
	addi %r5, %r29, 6720
	addi %r6, %r31, 8192
	li %r7, 2
	li %r8, 3
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 7744
	addi %r5, %r29, 8768
	addi %r6, %r31, 8192
	li %r7, 4
	li %r8, 5
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 9792
	addi %r5, %r29, 11840
	addi %r6, %r31, 8192
	li %r7, 6
	li %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 12864
	addi %r5, %r29, 13888
	addi %r6, %r31, 8192
	li %r7, 257
	li %r8, 258
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 14912
	addi %r5, %r29, 15936
	addi %r6, %r31, 8192
	li %r7, 259
	li %r8, 260
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 16960
	addi %r5, %r29, 17984
	addi %r6, %r31, 8192
	li %r7, 261
	li %r8, 262
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 20032
	addi %r5, %r29, 21056
	addi %r6, %r31, 8192
	li %r7, 512
	li %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 22080
	addi %r5, %r29, 23104
	addi %r6, %r31, 8192
	li %r7, 514
	li %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 24128
	addi %r5, %r29, 25152
	addi %r6, %r31, 8192
	li %r7, 516
	li %r8, 517
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 26176
	addi %r5, %r29, 28224
	addi %r6, %r31, 8192
	li %r7, 518
	li %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 29248
	addi %r5, %r29, 30272
	addi %r6, %r31, 8192
	li %r7, 769
	li %r8, 770
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 31296
	addi %r5, %r29, 32320
	addi %r6, %r31, 8192
	li %r7, 771
	li %r8, 772
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 592
	addi %r5, %r29, 32752
	addi %r5, %r5, 1616
	addi %r6, %r31, 8192
	li %r7, 773
	li %r8, 774
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 3664
	addi %r5, %r29, 32752
	addi %r5, %r5, 4688
	addi %r6, %r31, 8192
	li %r7, 1024
	li %r8, 1025
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 5712
	addi %r5, %r29, 32752
	addi %r5, %r5, 6736
	addi %r6, %r31, 8192
	li %r7, 1026
	li %r8, 1027
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 7760
	addi %r5, %r29, 32752
	addi %r5, %r5, 8784
	addi %r6, %r31, 8192
	li %r7, 1028
	li %r8, 1029
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 9808
	addi %r5, %r29, 32752
	addi %r5, %r5, 11856
	addi %r6, %r31, 8192
	li %r7, 1030
	li %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 12880
	addi %r5, %r29, 32752
	addi %r5, %r5, 13904
	addi %r6, %r31, 8192
	li %r7, 1281
	li %r8, 1282
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 14928
	addi %r5, %r29, 32752
	addi %r5, %r5, 15952
	addi %r6, %r31, 8192
	li %r7, 1283
	li %r8, 1284
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 16976
	addi %r5, %r29, 32752
	addi %r5, %r5, 18000
	addi %r6, %r31, 8192
	li %r7, 1285
	li %r8, 1286
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 20048
	addi %r5, %r29, 32752
	addi %r5, %r5, 21072
	addi %r6, %r31, 8192
	li %r7, 1536
	li %r8, 1537
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 22096
	addi %r5, %r29, 32752
	addi %r5, %r5, 23120
	addi %r6, %r31, 8192
	li %r7, 1538
	li %r8, 1539
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 24144
	addi %r5, %r29, 32752
	addi %r5, %r5, 25168
	addi %r6, %r31, 8192
	li %r7, 1540
	li %r8, 1541
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 26192
	addi %r5, %r29, 32752
	addi %r5, %r5, 28240
	addi %r6, %r31, 8192
	li %r7, 1542
	li %r8, 1792
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 29264
	addi %r5, %r29, 32752
	addi %r5, %r5, 30288
	addi %r6, %r31, 8192
	li %r7, 1793
	li %r8, 1794
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 31312
	addi %r5, %r29, 32752
	addi %r5, %r5, 32336
	addi %r6, %r31, 8192
	li %r7, 1795
	li %r8, 1796
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	lis %r4, 1
	ori %r4, %r4, 576
	add %r4, %r29, %r4
	lis %r5, 1
	ori %r5, %r5, 1600
	add %r5, %r29, %r5
	addi %r6, %r31, 8192
	li %r7, 1797
	li %r8, 1798
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	std %r24, 2592(%r29)
	addi %r3, %r24, 0
	ld %r0, 904(%r31)
	mtlr %r0
	ld %r24, 840(%r31)
	ld %r25, 848(%r31)
	ld %r26, 856(%r31)
	ld %r27, 864(%r31)
	ld %r28, 872(%r31)
	ld %r29, 880(%r31)
	ld %r30, 888(%r31)
	ld %r31, 896(%r31)
	li %r0, 0
	stdu %r1, -48(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	addi %r1, %r1, 48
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_prepare_signing_key_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	bl {vg_mldsa87_prepare_signing_key_matrix_core}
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_sign:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r7, %r7
	bl {vg_mldsa87_sign_core}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 1
	ori %r4, %r4, 56320
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_sign_prepared_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r7, %r7
	bl {vg_mldsa87_sign_prepared_matrix_core}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 0
	ori %r4, %r4, 57344
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_sign_message:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r10, %r10
	bl {vg_mldsa87_sign_message_core}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 1
	ori %r4, %r4, 57344
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_sign_message_prepared_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r10, %r10
	bl {vg_mldsa87_sign_message_prepared_matrix_core}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 0
	ori %r4, %r4, 58368
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_sign_message_deterministic:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	addi %r10, %r9, 0
	addi %r9, %r8, 0
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_MLDSA_ZERO_RND}
	addi %r8, %r8, ({VG_MLDSA_ZERO_RND}
	mtlr %r0
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r10, %r10
	bl {vg_mldsa87_sign_message_core}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 1
	ori %r4, %r4, 57344
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_sign_message_prepared_deterministic_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	addi %r10, %r9, 0
	addi %r9, %r8, 0
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_MLDSA_ZERO_RND}
	addi %r8, %r8, ({VG_MLDSA_ZERO_RND}
	mtlr %r0
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r10, %r10
	bl {vg_mldsa87_sign_message_prepared_matrix_core}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 0
	ori %r4, %r4, 58368
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_verify:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r7, %r3, 0
	li %r8, 0
	bl {vg_mldsa87_verify_with_rows}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	li %r0, 0
	stdu %r1, -192(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	addi %r1, %r1, 192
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_verify_prepared_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	ld %r8, 2592(%r3)
	cmpldi %cr0, %r8, 0
	bne %cr0, 20f
	li %r3, 0
	b 21f
20:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	ld %r8, 2592(%r3)
	addi %r7, %r3, 2624
	lis %r10, 1
	ori %r10, %r10, 0
	mulld %r8, %r8, %r10
	bl {vg_mldsa87_verify_with_rows}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
21:
	li %r0, 0
	stdu %r1, -192(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	addi %r1, %r1, 192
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_verify_message_cached:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	rldicl %r11, %r7, 56, 8
	cmpldi %cr0, %r11, 0
	beq %cr0, 20f
	li %r3, 2
	b 21f
20:
	lis %r12, 0
	ori %r12, %r12, 53248
	add %r12, %r9, %r12
	mflr %r0
	std %r22, 904(%r12)
	std %r23, 912(%r12)
	std %r24, 920(%r12)
	std %r25, 928(%r12)
	std %r26, 936(%r12)
	std %r27, 944(%r12)
	std %r28, 952(%r12)
	std %r29, 960(%r12)
	std %r30, 968(%r12)
	std %r0, 976(%r12)
	addi %r22, %r3, 0
	addi %r23, %r4, 0
	addi %r24, %r5, 0
	addi %r25, %r6, 0
	addi %r26, %r7, 0
	addi %r27, %r8, 0
	addi %r28, %r10, 0
	addi %r29, %r9, 0
	addi %r30, %r12, 0
	li %r0, 0
	stb %r0, 984(%r30)
	stb %r26, 985(%r30)
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	std %r0, 16(%r30)
	std %r0, 24(%r30)
	std %r0, 32(%r30)
	std %r0, 40(%r30)
	std %r0, 48(%r30)
	std %r0, 56(%r30)
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	std %r0, 80(%r30)
	std %r0, 88(%r30)
	std %r0, 96(%r30)
	std %r0, 104(%r30)
	std %r0, 112(%r30)
	std %r0, 120(%r30)
	std %r0, 128(%r30)
	std %r0, 136(%r30)
	std %r0, 144(%r30)
	std %r0, 152(%r30)
	std %r0, 160(%r30)
	std %r0, 168(%r30)
	std %r0, 176(%r30)
	std %r0, 184(%r30)
	std %r0, 192(%r30)
	li %r5, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r28, 0
	li %r7, 64
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r30, 984
	li %r7, 2
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r25, 0
	addi %r7, %r26, 0
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r23, 0
	addi %r7, %r24, 0
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r30, 200
	bl {vg_keccak_pad_scratch}
	addi %r3, %r30, 0
	li %r4, 136
	li %r5, 0
	addi %r6, %r30, 840
	li %r7, 64
	addi %r8, %r30, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r22, 0
	addi %r4, %r30, 840
	addi %r5, %r27, 0
	addi %r6, %r29, 0
	bl {vg_mldsa87_verify_core}
	ld %r0, 976(%r30)
	ld %r22, 904(%r30)
	ld %r23, 912(%r30)
	ld %r24, 920(%r30)
	ld %r25, 928(%r30)
	ld %r26, 936(%r30)
	ld %r27, 944(%r30)
	ld %r28, 952(%r30)
	ld %r29, 960(%r30)
	ld %r30, 968(%r30)
	mtlr %r0
21:
	li %r0, 0
	stdu %r1, -192(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	addi %r1, %r1, 192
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
	addi %r1, %r1, 32
	blr

vg_mldsa87_verify_message_prepared_matrix:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	rldicl %r11, %r7, 56, 8
	cmpldi %cr0, %r11, 0
	beq %cr0, 20f
	li %r3, 2
	b 21f
20:
	lis %r12, 0
	ori %r12, %r12, 27648
	add %r12, %r9, %r12
	mflr %r0
	std %r22, 904(%r12)
	std %r23, 912(%r12)
	std %r24, 920(%r12)
	std %r25, 928(%r12)
	std %r26, 936(%r12)
	std %r27, 944(%r12)
	std %r28, 952(%r12)
	std %r29, 960(%r12)
	std %r30, 968(%r12)
	std %r0, 976(%r12)
	addi %r22, %r3, 0
	addi %r23, %r4, 0
	addi %r24, %r5, 0
	addi %r25, %r6, 0
	addi %r26, %r7, 0
	addi %r27, %r8, 0
	addi %r28, %r10, 0
	addi %r29, %r9, 0
	addi %r30, %r12, 0
	li %r0, 0
	stb %r0, 984(%r30)
	stb %r26, 985(%r30)
	li %r0, 0
	std %r0, 0(%r30)
	std %r0, 8(%r30)
	std %r0, 16(%r30)
	std %r0, 24(%r30)
	std %r0, 32(%r30)
	std %r0, 40(%r30)
	std %r0, 48(%r30)
	std %r0, 56(%r30)
	std %r0, 64(%r30)
	std %r0, 72(%r30)
	std %r0, 80(%r30)
	std %r0, 88(%r30)
	std %r0, 96(%r30)
	std %r0, 104(%r30)
	std %r0, 112(%r30)
	std %r0, 120(%r30)
	std %r0, 128(%r30)
	std %r0, 136(%r30)
	std %r0, 144(%r30)
	std %r0, 152(%r30)
	std %r0, 160(%r30)
	std %r0, 168(%r30)
	std %r0, 176(%r30)
	std %r0, 184(%r30)
	std %r0, 192(%r30)
	li %r5, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r28, 0
	li %r7, 64
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r30, 984
	li %r7, 2
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r25, 0
	addi %r7, %r26, 0
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	addi %r6, %r23, 0
	addi %r7, %r24, 0
	addi %r8, %r30, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r30, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r30, 200
	bl {vg_keccak_pad_scratch}
	addi %r3, %r30, 0
	li %r4, 136
	li %r5, 0
	addi %r6, %r30, 840
	li %r7, 64
	addi %r8, %r30, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r22, 0
	addi %r4, %r30, 840
	addi %r5, %r27, 0
	addi %r6, %r29, 0
	bl {vg_mldsa87_verify_prepared_matrix_core}
	ld %r0, 976(%r30)
	ld %r22, 904(%r30)
	ld %r23, 912(%r30)
	ld %r24, 920(%r30)
	ld %r25, 928(%r30)
	ld %r26, 936(%r30)
	ld %r27, 944(%r30)
	ld %r28, 952(%r30)
	ld %r29, 960(%r30)
	ld %r30, 968(%r30)
	mtlr %r0
21:
	li %r0, 0
	stdu %r1, -192(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	addi %r1, %r1, 192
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
	addi %r1, %r1, 32
	blr

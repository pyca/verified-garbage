// The functions of `src/internal/vg_mldsa65_sign_prepared_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_prepared_matrix_core:
	mflr %r0
	std %r24, 840(%r7)
	std %r25, 848(%r7)
	std %r26, 856(%r7)
	std %r27, 864(%r7)
	std %r28, 872(%r7)
	std %r29, 880(%r7)
	std %r30, 888(%r7)
	std %r31, 896(%r7)
	std %r0, 904(%r7)
	addi %r30, %r3, 0
	addi %r29, %r4, 0
	addi %r28, %r5, 0
	addi %r31, %r7, 0
	std %r6, 912(%r31)
	ld %r24, 4032(%r3)
	cmpldi %cr0, %r24, 0
	bne %cr0, 20f
	b 21f
20:
	addi %r3, %r28, 0
	addi %r4, %r31, 2048
	li %r5, 32
22:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 22b
	addi %r3, %r29, 0
	addi %r4, %r31, 2080
	li %r5, 64
23:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 23b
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
	addi %r6, %r30, 32
	li %r7, 32
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r31, 2048
	li %r7, 96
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
	addi %r6, %r31, 960
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	ld %r28, 912(%r31)
	addi %r3, %r30, 128
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 27648
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 27648
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 256
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 28672
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 28672
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 384
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 29696
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 29696
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 512
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 30720
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 30720
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 640
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 31744
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 31744
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 768
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 32752
	addi %r7, %r7, 16
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 896
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 32752
	addi %r7, %r7, 1040
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 1040
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1024
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 32752
	addi %r7, %r7, 2064
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 2064
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1152
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 32752
	addi %r7, %r7, 3088
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 3088
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1280
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 32752
	addi %r7, %r7, 4112
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 4112
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1408
	li %r4, 128
	li %r5, 4
	li %r6, 4
	addi %r7, %r31, 32752
	addi %r7, %r7, 5136
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 5136
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	li %r27, 0
	li %r25, 814
24:
	addi %r7, %r27, 0
	addi %r8, %r27, 1
	addi %r3, %r31, 960
	addi %r4, %r31, 16384
	addi %r5, %r31, 17408
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_19}
	addi %r3, %r31, 16384
	addi %r9, %r31, 10240
	li %r5, 128
25:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 25b
	addi %r3, %r31, 10240
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 17408
	addi %r9, %r31, 11264
	li %r5, 128
26:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 26b
	addi %r3, %r31, 11264
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r7, %r27, 2
	addi %r8, %r27, 3
	addi %r3, %r31, 960
	addi %r4, %r31, 18432
	addi %r5, %r31, 19456
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_19}
	addi %r3, %r31, 18432
	addi %r9, %r31, 12288
	li %r5, 128
27:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	addi %r3, %r31, 12288
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 19456
	addi %r9, %r31, 13312
	li %r5, 128
28:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 28b
	addi %r3, %r31, 13312
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r27, 4
	stb %r3, 1024(%r31)
	rldicl %r3, %r3, 56, 8
	stb %r3, 1025(%r31)
	addi %r3, %r31, 960
	lis %r4, 8
	ori %r4, %r4, 0
	addi %r5, %r31, 20480
	addi %r6, %r31, 3072
	bl {vg_mldsa_expand_mask_poly}
	addi %r3, %r31, 20480
	addi %r9, %r31, 14336
	li %r5, 128
29:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 29b
	addi %r3, %r31, 14336
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 5120
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 6144
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 7168
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 8192
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 9216
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r30, 11264
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r30, 12288
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r30, 13312
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r30, 14336
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r30, 15360
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r30, 17408
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r30, 18432
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r30, 19456
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r30, 20480
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r30, 21504
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r30, 23552
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r30, 24576
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r30, 25600
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r30, 26624
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r30, 27648
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 29696
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 30720
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 31744
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 32752
	addi %r4, %r4, 16
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 32752
	addi %r4, %r4, 4112
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 32752
	addi %r4, %r4, 5136
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 32752
	addi %r4, %r4, 6160
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 32752
	addi %r4, %r4, 7184
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 21504
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2048
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 22528
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2176
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 23552
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2304
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 24576
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2432
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 25600
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2560
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 26624
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2688
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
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
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r31, 2048
	li %r7, 768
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
	addi %r6, %r31, 1040
	li %r7, 48
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 1040
	li %r4, 48
	li %r5, 49
	addi %r6, %r31, 5120
	addi %r7, %r31, 3072
	bl {vg_mldsa_sample_in_ball}
	cmplwi %cr0, %r3, 0
	bne %cr0, 210f
	li %r24, 0
	li %r25, 1
	b 211f
210:
	addi %r3, %r31, 5120
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	li %r24, 1
	li %r26, 0
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 27648
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 16384
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 16384
	lis %r4, 7
	ori %r4, %r4, 65340
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 212f
	b 213f
212:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 28672
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 17408
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 17408
	lis %r4, 7
	ori %r4, %r4, 65340
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 214f
	b 215f
214:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 29696
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 18432
	lis %r4, 7
	ori %r4, %r4, 65340
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 216f
	b 217f
216:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 30720
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	lis %r4, 7
	ori %r4, %r4, 65340
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 218f
	b 219f
218:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 31744
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 20480
	lis %r4, 7
	ori %r4, %r4, 65340
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 220f
220:
219:
217:
215:
213:
	cmpldi %cr0, %r24, 0
	bne %cr0, 221f
	b 222f
221:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 16
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 21504
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65084
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 223f
	b 224f
223:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 1040
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 22528
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65084
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 225f
	b 226f
225:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 2064
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 23552
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65084
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 227f
	b 228f
227:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 3088
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 24576
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65084
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 229f
	b 230f
229:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 4112
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 25600
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65084
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 231f
	b 232f
231:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65084
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 233f
233:
232:
230:
228:
226:
224:
	cmpldi %cr0, %r24, 0
	bne %cr0, 234f
	b 235f
234:
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 4096
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 3
	ori %r4, %r4, 65280
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
236:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 236b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 21504
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 21504
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 10240
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 3
	ori %r4, %r4, 65280
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
237:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 237b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 22528
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 22528
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 11264
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 3
	ori %r4, %r4, 65280
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
238:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 238b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 23552
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 23552
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 12288
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 22528
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 3
	ori %r4, %r4, 65280
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
239:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 239b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 24576
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 24576
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 13312
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 28672
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 3
	ori %r4, %r4, 65280
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
240:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 240b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 25600
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 25600
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 14336
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 32752
	addi %r5, %r5, 2064
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 3
	ori %r4, %r4, 65280
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
241:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 241b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 15360
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r26, -56
	rldicl %r3, %r3, 1, 63
	and %r24, %r24, %r3
235:
222:
	cmpldi %cr0, %r24, 0
	bne %cr0, 242f
	addi %r27, %r27, 5
	b 243f
242:
	li %r25, 1
243:
211:
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 24b
	cmpldi %cr0, %r24, 0
	bne %cr0, 244f
	b 245f
244:
	addi %r3, %r31, 1040
	addi %r4, %r28, 0
	li %r5, 48
246:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 246b
	addi %r3, %r31, 16384
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 48
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 17408
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 688
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 18432
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 1328
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 19456
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 1968
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 20480
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 2608
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 10240
	li %r4, 1536
	li %r5, 55
	addi %r6, %r28, 3248
	li %r7, 61
	bl {vg_mldsa_hint_bit_pack}
245:
21:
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
	blr

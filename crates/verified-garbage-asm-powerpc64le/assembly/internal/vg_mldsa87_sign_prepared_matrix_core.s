// The functions of `src/internal/vg_mldsa87_sign_prepared_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_prepared_matrix_core:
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
	ld %r24, 4896(%r3)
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
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 1040
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 1040
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 224
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 2064
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 2064
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 320
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 3088
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 3088
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 416
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 4112
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 4112
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 512
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 5136
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 5136
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 608
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 6160
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 6160
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 704
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 7184
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 7184
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 800
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 8208
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 8208
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 896
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 9232
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 9232
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 992
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 10256
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 10256
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1088
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 11280
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 11280
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1184
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 12304
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 12304
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1280
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 13328
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 13328
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1376
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 14352
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 14352
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1472
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 32752
	addi %r7, %r7, 15376
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 15376
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	li %r27, 0
	li %r25, 814
24:
	addi %r7, %r27, 0
	addi %r8, %r27, 1
	addi %r3, %r31, 960
	addi %r4, %r31, 18432
	addi %r5, %r31, 19456
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_19}
	addi %r3, %r31, 18432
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
	addi %r3, %r31, 19456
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
	addi %r4, %r31, 20480
	addi %r5, %r31, 21504
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_19}
	addi %r3, %r31, 20480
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
	addi %r3, %r31, 21504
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
	addi %r7, %r27, 4
	addi %r8, %r27, 5
	addi %r3, %r31, 960
	addi %r4, %r31, 22528
	addi %r5, %r31, 23552
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_19}
	addi %r3, %r31, 22528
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
	addi %r3, %r31, 23552
	addi %r9, %r31, 15360
	li %r5, 128
210:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 210b
	addi %r3, %r31, 15360
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r27, 6
	stb %r3, 1024(%r31)
	rldicl %r3, %r3, 56, 8
	stb %r3, 1025(%r31)
	addi %r3, %r31, 960
	lis %r4, 8
	ori %r4, %r4, 0
	addi %r5, %r31, 24576
	addi %r6, %r31, 3072
	bl {vg_mldsa_expand_mask_poly}
	addi %r3, %r31, 24576
	addi %r9, %r31, 16384
	li %r5, 128
211:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 211b
	addi %r3, %r31, 16384
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 5952
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 6976
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 8000
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 9024
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 10048
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 11072
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r30, 12096
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 14144
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 15168
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 16192
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 17216
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 18240
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 19264
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 20288
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 22336
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 23360
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 24384
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 25408
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 26432
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 27456
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r30, 28480
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 30528
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 31552
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 32576
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 32752
	addi %r4, %r4, 848
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 32752
	addi %r4, %r4, 1872
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 32752
	addi %r4, %r4, 2896
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r30, 32752
	addi %r4, %r4, 3920
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 5968
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 6992
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 8016
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 9040
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 10064
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 11088
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r30, 32752
	addi %r4, %r4, 12112
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 14160
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 15184
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 16208
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 17232
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 18256
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 19280
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r30, 32752
	addi %r4, %r4, 20304
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 22352
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 23376
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 24400
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 25424
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 26448
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 27472
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r30, 32752
	addi %r4, %r4, 28496
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r30, 32752
	addi %r4, %r4, 30544
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r30, 32752
	addi %r4, %r4, 31568
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r30, 32752
	addi %r4, %r4, 32592
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	lis %r4, 1
	ori %r4, %r4, 832
	add %r4, %r30, %r4
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	lis %r4, 1
	ori %r4, %r4, 1856
	add %r4, %r30, %r4
	addi %r5, %r31, 14336
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	lis %r4, 1
	ori %r4, %r4, 2880
	add %r4, %r30, %r4
	addi %r5, %r31, 15360
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	lis %r4, 1
	ori %r4, %r4, 3904
	add %r4, %r30, %r4
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 25600
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2048
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 26624
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2176
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 27648
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2304
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 28672
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2432
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 29696
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2560
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 30720
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2688
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 31744
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2816
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 15
	addi %r5, %r31, 2944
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
	li %r7, 1024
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
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 1040
	li %r4, 64
	li %r5, 60
	addi %r6, %r31, 5120
	addi %r7, %r31, 3072
	bl {vg_mldsa_sample_in_ball}
	cmplwi %cr0, %r3, 0
	bne %cr0, 212f
	li %r24, 0
	li %r25, 1
	b 213f
212:
	addi %r3, %r31, 5120
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	li %r24, 1
	li %r26, 0
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 1040
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 18432
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 214f
	b 215f
214:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 2064
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 19456
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 216f
	b 217f
216:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 3088
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 20480
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 218f
	b 219f
218:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 4112
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 21504
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 220f
	b 221f
220:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 22528
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 222f
	b 223f
222:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 6160
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 23552
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 224f
	b 225f
224:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 7184
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 24576
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 24576
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 226f
226:
225:
223:
221:
219:
217:
215:
	cmpldi %cr0, %r24, 0
	bne %cr0, 227f
	b 228f
227:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 8208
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
	ori %r4, %r4, 65160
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
	addi %r5, %r5, 9232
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
	ori %r4, %r4, 65160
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
	addi %r5, %r5, 10256
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 27648
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 27648
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65160
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 233f
	b 234f
233:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 11280
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 28672
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 28672
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65160
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 235f
	b 236f
235:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 12304
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 29696
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 29696
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65160
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 237f
	b 238f
237:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 13328
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 30720
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 30720
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65160
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 239f
	b 240f
239:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 14352
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 31744
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 31744
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65160
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 241f
	b 242f
241:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 32752
	addi %r5, %r5, 15376
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	lis %r4, 3
	ori %r4, %r4, 65280
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 3
	ori %r4, %r4, 65160
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 243f
243:
242:
240:
238:
236:
234:
232:
230:
	cmpldi %cr0, %r24, 0
	bne %cr0, 244f
	b 245f
244:
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 4928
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
246:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 246b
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
	addi %r6, %r31, 10240
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 13120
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
247:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 247b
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
	addi %r6, %r31, 11264
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 21312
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
248:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 248b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 27648
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 27648
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 12288
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 29504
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
249:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 249b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 28672
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 28672
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 13312
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 32752
	addi %r5, %r5, 4944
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
250:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 250b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 29696
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 29696
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 14336
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 32752
	addi %r5, %r5, 13136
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
251:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 251b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 30720
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 30720
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 15360
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 32752
	addi %r5, %r5, 21328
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
252:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 252b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 31744
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 31744
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 16384
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 32752
	addi %r5, %r5, 29520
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
253:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 253b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 32752
	addi %r3, %r3, 16
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 17408
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r26, -76
	rldicl %r3, %r3, 1, 63
	and %r24, %r24, %r3
245:
228:
	cmpldi %cr0, %r24, 0
	bne %cr0, 254f
	addi %r27, %r27, 7
	b 255f
254:
	li %r25, 1
255:
213:
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 24b
	cmpldi %cr0, %r24, 0
	bne %cr0, 256f
	b 257f
256:
	addi %r3, %r31, 1040
	addi %r4, %r28, 0
	li %r5, 64
258:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 258b
	addi %r3, %r31, 18432
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 64
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 19456
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 704
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 20480
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 1344
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 21504
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 1984
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 22528
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 2624
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 23552
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 3264
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 24576
	lis %r4, 7
	ori %r4, %r4, 65535
	lis %r5, 8
	ori %r5, %r5, 0
	addi %r6, %r28, 3904
	li %r7, 640
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 10240
	li %r4, 2048
	li %r5, 75
	addi %r6, %r28, 4544
	li %r7, 83
	bl {vg_mldsa_hint_bit_pack}
257:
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

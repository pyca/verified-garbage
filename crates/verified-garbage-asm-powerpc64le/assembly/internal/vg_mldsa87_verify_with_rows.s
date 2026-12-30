// The functions of `src/internal/vg_mldsa87_verify_with_rows.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_with_rows:
	stdu %r1, -48(%r1)
	std %r14, 32(%r1)
	stdu %r1, -48(%r1)
	std %r15, 32(%r1)
	addi %r14, %r7, 0
	addi %r15, %r8, 0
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
	addi %r27, %r3, 0
	addi %r3, %r28, 4544
	li %r4, 83
	li %r5, 75
	addi %r6, %r31, 8192
	li %r7, 2048
	bl {vg_mldsa_hint_bit_unpack}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 20f
	b 21f
20:
	addi %r3, %r28, 64
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 16384
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 16384
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r28, 704
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 17408
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 17408
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r28, 1344
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 18432
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 18432
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r28, 1984
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 19456
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 19456
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r28, 2624
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 20480
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 20480
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r28, 3264
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 21504
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 21504
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r28, 3904
	li %r4, 640
	lis %r5, 7
	ori %r5, %r5, 65535
	lis %r6, 8
	ori %r6, %r6, 0
	addi %r7, %r31, 22528
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 22528
	lis %r4, 7
	ori %r4, %r4, 65416
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 22f
	b 23f
22:
	addi %r3, %r30, 0
	addi %r4, %r31, 920
	li %r5, 32
24:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 24b
	addi %r3, %r28, 0
	li %r4, 64
	li %r5, 60
	addi %r6, %r31, 23552
	addi %r7, %r31, 4096
	bl {vg_mldsa_sample_in_ball}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r7, %r3, -1
	addi %r4, %r31, 23552
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 16384
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 17408
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 22528
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r31, 23552
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	cmpldi %cr0, %r15, 0
	bne %cr0, 25f
	addi %r3, %r31, 920
	addi %r4, %r31, 29696
	addi %r5, %r31, 30720
	addi %r6, %r31, 24576
	li %r7, 0
	li %r8, 1
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 31744
	addi %r5, %r31, 32752
	addi %r5, %r5, 16
	addi %r6, %r31, 24576
	li %r7, 2
	li %r8, 3
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 32752
	addi %r5, %r5, 2064
	addi %r6, %r31, 24576
	li %r7, 4
	li %r8, 5
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 24576
	li %r7, 6
	li %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	addi %r5, %r31, 32752
	addi %r5, %r5, 7184
	addi %r6, %r31, 24576
	li %r7, 257
	li %r8, 258
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 7184
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	addi %r5, %r31, 32752
	addi %r5, %r5, 9232
	addi %r6, %r31, 24576
	li %r7, 259
	li %r8, 260
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 9232
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	addi %r5, %r31, 32752
	addi %r5, %r5, 11280
	addi %r6, %r31, 24576
	li %r7, 261
	li %r8, 262
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 11280
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	bl {vg_mldsa_mask_poly}
	addi %r3, %r30, 32
	addi %r4, %r31, 28672
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 28672
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 28672
	b 26f
25:
	addi %r30, %r14, 0
26:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1024
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 27f
	addi %r3, %r30, 352
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 32752
	addi %r3, %r3, 4112
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 32752
	addi %r30, %r30, 4112
	b 28f
27:
	addi %r30, %r14, 8192
28:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 9216
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1152
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 29f
	addi %r3, %r31, 920
	addi %r4, %r31, 29696
	addi %r5, %r31, 30720
	addi %r6, %r31, 24576
	li %r7, 512
	li %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 31744
	addi %r5, %r31, 32752
	addi %r5, %r5, 16
	addi %r6, %r31, 24576
	li %r7, 514
	li %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 32752
	addi %r5, %r5, 2064
	addi %r6, %r31, 24576
	li %r7, 516
	li %r8, 517
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 24576
	li %r7, 518
	li %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	addi %r5, %r31, 32752
	addi %r5, %r5, 7184
	addi %r6, %r31, 24576
	li %r7, 769
	li %r8, 770
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 7184
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	addi %r5, %r31, 32752
	addi %r5, %r5, 9232
	addi %r6, %r31, 24576
	li %r7, 771
	li %r8, 772
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 9232
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	addi %r5, %r31, 32752
	addi %r5, %r5, 11280
	addi %r6, %r31, 24576
	li %r7, 773
	li %r8, 774
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 11280
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	bl {vg_mldsa_mask_poly}
	addi %r3, %r30, 672
	addi %r4, %r31, 28672
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 28672
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 28672
	b 210f
29:
	addi %r30, %r14, 16384
210:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 10240
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1280
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 211f
	addi %r3, %r30, 992
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 32752
	addi %r3, %r3, 4112
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 32752
	addi %r30, %r30, 4112
	b 212f
211:
	addi %r30, %r14, 24576
212:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 11264
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1408
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 213f
	addi %r3, %r31, 920
	addi %r4, %r31, 29696
	addi %r5, %r31, 30720
	addi %r6, %r31, 24576
	li %r7, 1024
	li %r8, 1025
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 31744
	addi %r5, %r31, 32752
	addi %r5, %r5, 16
	addi %r6, %r31, 24576
	li %r7, 1026
	li %r8, 1027
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 32752
	addi %r5, %r5, 2064
	addi %r6, %r31, 24576
	li %r7, 1028
	li %r8, 1029
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 24576
	li %r7, 1030
	li %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	addi %r5, %r31, 32752
	addi %r5, %r5, 7184
	addi %r6, %r31, 24576
	li %r7, 1281
	li %r8, 1282
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 7184
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	addi %r5, %r31, 32752
	addi %r5, %r5, 9232
	addi %r6, %r31, 24576
	li %r7, 1283
	li %r8, 1284
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 9232
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	addi %r5, %r31, 32752
	addi %r5, %r5, 11280
	addi %r6, %r31, 24576
	li %r7, 1285
	li %r8, 1286
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 11280
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	bl {vg_mldsa_mask_poly}
	addi %r3, %r30, 1312
	addi %r4, %r31, 28672
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 28672
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 28672
	b 214f
213:
	addi %r30, %r14, 32752
	addi %r30, %r30, 16
214:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 12288
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1536
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 215f
	addi %r3, %r30, 1632
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 32752
	addi %r3, %r3, 4112
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 32752
	addi %r30, %r30, 4112
	b 216f
215:
	addi %r30, %r14, 32752
	addi %r30, %r30, 8208
216:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 13312
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1664
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 217f
	addi %r3, %r31, 920
	addi %r4, %r31, 29696
	addi %r5, %r31, 30720
	addi %r6, %r31, 24576
	li %r7, 1536
	li %r8, 1537
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 30720
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 29696
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 31744
	addi %r5, %r31, 32752
	addi %r5, %r5, 16
	addi %r6, %r31, 24576
	li %r7, 1538
	li %r8, 1539
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 16
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 31744
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	addi %r5, %r31, 32752
	addi %r5, %r5, 2064
	addi %r6, %r31, 24576
	li %r7, 1540
	li %r8, 1541
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 2064
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 1040
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	addi %r5, %r31, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 24576
	li %r7, 1542
	li %r8, 1792
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 5136
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 3088
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	addi %r5, %r31, 32752
	addi %r5, %r5, 7184
	addi %r6, %r31, 24576
	li %r7, 1793
	li %r8, 1794
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 7184
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 6160
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	addi %r5, %r31, 32752
	addi %r5, %r5, 9232
	addi %r6, %r31, 24576
	li %r7, 1795
	li %r8, 1796
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 9232
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 8208
	bl {vg_mldsa_mask_poly}
	addi %r3, %r31, 920
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	addi %r5, %r31, 32752
	addi %r5, %r5, 11280
	addi %r6, %r31, 24576
	li %r7, 1797
	li %r8, 1798
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r7, %r4, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 11280
	bl {vg_mldsa_mask_poly}
	addi %r7, %r3, -1
	addi %r4, %r31, 32752
	addi %r4, %r4, 10256
	bl {vg_mldsa_mask_poly}
	addi %r3, %r30, 1952
	addi %r4, %r31, 28672
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 28672
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 28672
	b 218f
217:
	addi %r30, %r14, 32752
	addi %r30, %r30, 16400
218:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 14336
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1792
	li %r6, 128
	bl {vg_mldsa_simple_bit_pack}
	cmpldi %cr0, %r15, 0
	bne %cr0, 219f
	addi %r3, %r30, 2272
	addi %r4, %r31, 32752
	addi %r4, %r4, 4112
	bl {vg_mldsa_unpack_t1}
	addi %r3, %r31, 32752
	addi %r3, %r3, 4112
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r30, %r31, 32752
	addi %r30, %r30, 4112
	b 220f
219:
	addi %r30, %r14, 32752
	addi %r30, %r30, 24592
220:
	addi %r3, %r31, 26624
	addi %r4, %r30, 1024
	addi %r5, %r31, 16384
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 2048
	addi %r5, %r31, 17408
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 3072
	addi %r5, %r31, 18432
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 4096
	addi %r5, %r31, 19456
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 5120
	addi %r5, %r31, 20480
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 6144
	addi %r5, %r31, 21504
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 26624
	addi %r4, %r30, 7168
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 25600
	addi %r4, %r31, 23552
	addi %r5, %r30, 0
	bl {vg_mldsa_multiply_ntt}
	addi %r30, %r27, 0
	addi %r3, %r31, 26624
	addi %r4, %r31, 25600
	bl {vg_mldsa_sub}
	addi %r3, %r31, 26624
	addi %r4, %r31, 4096
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 15360
	addi %r4, %r31, 26624
	lis %r5, 3
	ori %r5, %r5, 65280
	addi %r6, %r31, 24576
	bl {vg_mldsa_use_hint}
	addi %r3, %r31, 24576
	li %r4, 15
	addi %r5, %r31, 1920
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
	addi %r6, %r31, 1024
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
	addi %r6, %r31, 2048
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 2048
	addi %r4, %r28, 0
	li %r26, 64
	li %r12, 0
221:
	lbz %r5, 0(%r3)
	lbz %r6, 0(%r4)
	xor %r5, %r5, %r6
	or %r12, %r12, %r5
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r26, %r26, -1
	cmpldi %cr0, %r26, 0
	bne %cr0, 221b
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	and %r24, %r24, %r12
23:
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
	ld %r15, 32(%r1)
	addi %r1, %r1, 48
	ld %r14, 32(%r1)
	addi %r1, %r1, 48
	blr

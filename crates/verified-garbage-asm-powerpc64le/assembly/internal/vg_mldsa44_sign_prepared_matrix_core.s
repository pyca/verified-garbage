// The functions of `src/internal/vg_mldsa44_sign_prepared_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_sign_prepared_matrix_core:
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
	ld %r24, 2560(%r3)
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
	addi %r7, %r31, 22528
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 22528
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 224
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 23552
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 23552
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 320
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 24576
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 24576
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 416
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 25600
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 25600
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 512
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 26624
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 26624
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 608
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 27648
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 27648
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 704
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 28672
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 28672
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 800
	li %r4, 96
	li %r5, 2
	li %r6, 2
	addi %r7, %r31, 29696
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r31, 29696
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	li %r27, 0
	li %r25, 814
24:
	addi %r7, %r27, 0
	addi %r8, %r27, 1
	addi %r3, %r31, 960
	addi %r4, %r31, 14336
	addi %r5, %r31, 15360
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_17}
	addi %r3, %r31, 14336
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
	addi %r3, %r31, 15360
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
	addi %r4, %r31, 16384
	addi %r5, %r31, 17408
	addi %r6, %r31, 5120
	bl {vg_mldsa_expand_mask_x2_17}
	addi %r3, %r31, 16384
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
	addi %r3, %r31, 17408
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
	addi %r3, %r31, 18432
	addi %r4, %r30, 3648
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r30, 4672
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r30, 5696
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r30, 6720
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r30, 8768
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r30, 9792
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r30, 10816
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r30, 11840
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r30, 13888
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r30, 14912
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r30, 15936
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r30, 16960
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 19008
	addi %r5, %r31, 10240
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 20032
	addi %r5, %r31, 11264
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 21056
	addi %r5, %r31, 12288
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r30, 22080
	addi %r5, %r31, 13312
	bl {vg_mldsa_multiply_add_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 18432
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 43
	addi %r5, %r31, 2048
	li %r6, 192
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 19456
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 43
	addi %r5, %r31, 2240
	li %r6, 192
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 20480
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 43
	addi %r5, %r31, 2432
	li %r6, 192
	bl {vg_mldsa_simple_bit_pack}
	addi %r3, %r31, 21504
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 6144
	bl {vg_mldsa_high_bits}
	addi %r3, %r31, 6144
	li %r4, 43
	addi %r5, %r31, 2624
	li %r6, 192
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
	li %r7, 32
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 1040
	li %r4, 32
	li %r5, 39
	addi %r6, %r31, 5120
	addi %r7, %r31, 3072
	bl {vg_mldsa_sample_in_ball}
	cmplwi %cr0, %r3, 0
	bne %cr0, 29f
	li %r24, 0
	li %r25, 1
	b 210f
29:
	addi %r3, %r31, 5120
	addi %r4, %r31, 3072
	bl {vg_mldsa_ntt}
	li %r24, 1
	li %r26, 0
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 22528
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 14336
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 14336
	lis %r4, 1
	ori %r4, %r4, 65458
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 211f
	b 212f
211:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 23552
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 15360
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 15360
	lis %r4, 1
	ori %r4, %r4, 65458
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 213f
	b 214f
213:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 24576
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 16384
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 16384
	lis %r4, 1
	ori %r4, %r4, 65458
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 215f
	b 216f
215:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 25600
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 17408
	addi %r4, %r31, 6144
	bl {vg_mldsa_add}
	addi %r3, %r31, 17408
	lis %r4, 1
	ori %r4, %r4, 65458
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 217f
217:
216:
214:
212:
	cmpldi %cr0, %r24, 0
	bne %cr0, 218f
	b 219f
218:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 26624
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 18432
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 18432
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 1
	ori %r4, %r4, 29618
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 220f
	b 221f
220:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 27648
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 19456
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 19456
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 1
	ori %r4, %r4, 29618
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 222f
	b 223f
222:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 28672
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 20480
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 20480
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 1
	ori %r4, %r4, 29618
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 224f
	b 225f
224:
	addi %r3, %r31, 6144
	addi %r4, %r31, 5120
	addi %r5, %r31, 29696
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 6144
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 21504
	addi %r4, %r31, 6144
	bl {vg_mldsa_sub}
	addi %r3, %r31, 21504
	lis %r4, 1
	ori %r4, %r4, 29696
	addi %r5, %r31, 7168
	bl {vg_mldsa_low_bits}
	addi %r3, %r31, 7168
	lis %r4, 1
	ori %r4, %r4, 29618
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	cmpldi %cr0, %r24, 0
	bne %cr0, 226f
226:
225:
223:
221:
	cmpldi %cr0, %r24, 0
	bne %cr0, 227f
	b 228f
227:
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 2624
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 1
	ori %r4, %r4, 29696
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
229:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 229b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 18432
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 18432
	lis %r5, 1
	ori %r5, %r5, 29696
	addi %r6, %r31, 10240
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 7744
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 1
	ori %r4, %r4, 29696
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
230:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 230b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 19456
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 19456
	lis %r5, 1
	ori %r5, %r5, 29696
	addi %r6, %r31, 11264
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 12864
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 1
	ori %r4, %r4, 29696
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
231:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 231b
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 9216
	addi %r4, %r31, 8192
	bl {vg_mldsa_sub}
	addi %r3, %r31, 20480
	addi %r4, %r31, 8192
	bl {vg_mldsa_add}
	addi %r3, %r31, 9216
	addi %r4, %r31, 20480
	lis %r5, 1
	ori %r5, %r5, 29696
	addi %r6, %r31, 12288
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r31, 8192
	addi %r4, %r31, 5120
	addi %r5, %r30, 17984
	bl {vg_mldsa_multiply_ntt}
	addi %r3, %r31, 8192
	addi %r4, %r31, 3072
	bl {vg_mldsa_inv_ntt}
	addi %r3, %r31, 8192
	lis %r4, 1
	ori %r4, %r4, 29696
	bl {vg_mldsa_norm_lt}
	rlwinm %r3, %r3, 0, 0, 31
	and %r24, %r24, %r3
	addi %r3, %r31, 8192
	addi %r9, %r31, 9216
	li %r5, 128
232:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 232b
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
	lis %r5, 1
	ori %r5, %r5, 29696
	addi %r6, %r31, 13312
	bl {vg_mldsa_make_hint}
	rlwinm %r3, %r3, 0, 0, 31
	add %r26, %r26, %r3
	addi %r3, %r26, -81
	rldicl %r3, %r3, 1, 63
	and %r24, %r24, %r3
228:
219:
	cmpldi %cr0, %r24, 0
	bne %cr0, 233f
	addi %r27, %r27, 4
	b 234f
233:
	li %r25, 1
234:
210:
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 24b
	cmpldi %cr0, %r24, 0
	bne %cr0, 235f
	b 236f
235:
	addi %r3, %r31, 1040
	addi %r4, %r28, 0
	li %r5, 32
237:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 237b
	addi %r3, %r31, 14336
	lis %r4, 1
	ori %r4, %r4, 65535
	lis %r5, 2
	ori %r5, %r5, 0
	addi %r6, %r28, 32
	li %r7, 576
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 15360
	lis %r4, 1
	ori %r4, %r4, 65535
	lis %r5, 2
	ori %r5, %r5, 0
	addi %r6, %r28, 608
	li %r7, 576
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 16384
	lis %r4, 1
	ori %r4, %r4, 65535
	lis %r5, 2
	ori %r5, %r5, 0
	addi %r6, %r28, 1184
	li %r7, 576
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 17408
	lis %r4, 1
	ori %r4, %r4, 65535
	lis %r5, 2
	ori %r5, %r5, 0
	addi %r6, %r28, 1760
	li %r7, 576
	bl {vg_mldsa_bit_pack}
	addi %r3, %r31, 10240
	li %r4, 1024
	li %r5, 80
	addi %r6, %r28, 2336
	li %r7, 84
	bl {vg_mldsa_hint_bit_pack}
236:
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

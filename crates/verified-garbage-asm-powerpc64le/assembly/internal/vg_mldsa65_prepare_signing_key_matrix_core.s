// The functions of `src/internal/vg_mldsa65_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_prepare_signing_key_matrix_core:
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
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r9, 0
	ori %r9, %r9, 0
	add %r9, %r29, %r9
	lis %r5, 0
	ori %r5, %r5, 504
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	lis %r3, 0
	ori %r3, %r3, 1536
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 4096
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 4096
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 1952
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 10240
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 10240
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 2368
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 16384
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 16384
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 2784
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 22528
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 22528
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 3200
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 28672
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 28672
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 3616
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 34816
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 34816
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 5120
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 6144
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 0
	lis %r8, 0
	ori %r8, %r8, 1
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 7168
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 8192
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 2
	lis %r8, 0
	ori %r8, %r8, 3
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 9216
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 11264
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 4
	lis %r8, 0
	ori %r8, %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 12288
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 13312
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 257
	lis %r8, 0
	ori %r8, %r8, 258
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 14336
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 15360
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 259
	lis %r8, 0
	ori %r8, %r8, 260
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 17408
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 18432
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 512
	lis %r8, 0
	ori %r8, %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 19456
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 20480
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 514
	lis %r8, 0
	ori %r8, %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 21504
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 23552
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 516
	lis %r8, 0
	ori %r8, %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 24576
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 25600
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 769
	lis %r8, 0
	ori %r8, %r8, 770
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 26624
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 27648
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 771
	lis %r8, 0
	ori %r8, %r8, 772
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 29696
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 30720
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1024
	lis %r8, 0
	ori %r8, %r8, 1025
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 31744
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 32768
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1026
	lis %r8, 0
	ori %r8, %r8, 1027
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 33792
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 35840
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1028
	lis %r8, 0
	ori %r8, %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 36864
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 37888
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1281
	lis %r8, 0
	ori %r8, %r8, 1282
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 38912
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 39936
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1283
	lis %r8, 0
	ori %r8, %r8, 1284
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	std %r24, 4032(%r29)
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

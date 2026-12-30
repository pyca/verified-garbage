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
	addi %r3, %r30, 0
	addi %r9, %r29, 0
	li %r5, 504
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	addi %r3, %r30, 1536
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 4096
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 4096
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1952
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 10240
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 10240
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 2368
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 16384
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 16384
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 2784
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 22528
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 22528
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 3200
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 28672
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 28672
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 3616
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 32752
	addi %r7, %r7, 2064
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 32752
	addi %r3, %r3, 2064
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 0
	addi %r4, %r29, 5120
	addi %r5, %r29, 6144
	addi %r6, %r31, 8192
	li %r7, 0
	li %r8, 1
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 7168
	addi %r5, %r29, 8192
	addi %r6, %r31, 8192
	li %r7, 2
	li %r8, 3
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 9216
	addi %r5, %r29, 11264
	addi %r6, %r31, 8192
	li %r7, 4
	li %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 12288
	addi %r5, %r29, 13312
	addi %r6, %r31, 8192
	li %r7, 257
	li %r8, 258
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 14336
	addi %r5, %r29, 15360
	addi %r6, %r31, 8192
	li %r7, 259
	li %r8, 260
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 17408
	addi %r5, %r29, 18432
	addi %r6, %r31, 8192
	li %r7, 512
	li %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 19456
	addi %r5, %r29, 20480
	addi %r6, %r31, 8192
	li %r7, 514
	li %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 21504
	addi %r5, %r29, 23552
	addi %r6, %r31, 8192
	li %r7, 516
	li %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 24576
	addi %r5, %r29, 25600
	addi %r6, %r31, 8192
	li %r7, 769
	li %r8, 770
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 26624
	addi %r5, %r29, 27648
	addi %r6, %r31, 8192
	li %r7, 771
	li %r8, 772
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 29696
	addi %r5, %r29, 30720
	addi %r6, %r31, 8192
	li %r7, 1024
	li %r8, 1025
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 31744
	addi %r5, %r29, 32752
	addi %r5, %r5, 16
	addi %r6, %r31, 8192
	li %r7, 1026
	li %r8, 1027
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 1040
	addi %r5, %r29, 32752
	addi %r5, %r5, 3088
	addi %r6, %r31, 8192
	li %r7, 1028
	li %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 4112
	addi %r5, %r29, 32752
	addi %r5, %r5, 5136
	addi %r6, %r31, 8192
	li %r7, 1281
	li %r8, 1282
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 6160
	addi %r5, %r29, 32752
	addi %r5, %r5, 7184
	addi %r6, %r31, 8192
	li %r7, 1283
	li %r8, 1284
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

// The functions of `src/internal/vg_mldsa87_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_prepare_signing_key_matrix_core:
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
	li %r5, 612
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	addi %r3, %r30, 1568
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 4928
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 4928
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1984
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 13120
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 13120
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 2400
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 21312
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 21312
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 2816
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 29504
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 29504
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 3232
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 32752
	addi %r7, %r7, 4944
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 32752
	addi %r3, %r3, 4944
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 3648
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 32752
	addi %r7, %r7, 13136
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 32752
	addi %r3, %r3, 13136
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 4064
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 32752
	addi %r7, %r7, 21328
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 32752
	addi %r3, %r3, 21328
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 4480
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 32752
	addi %r7, %r7, 29520
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 32752
	addi %r3, %r3, 29520
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 0
	addi %r4, %r29, 5952
	addi %r5, %r29, 6976
	addi %r6, %r31, 8192
	li %r7, 0
	li %r8, 1
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 8000
	addi %r5, %r29, 9024
	addi %r6, %r31, 8192
	li %r7, 2
	li %r8, 3
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 10048
	addi %r5, %r29, 11072
	addi %r6, %r31, 8192
	li %r7, 4
	li %r8, 5
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 12096
	addi %r5, %r29, 14144
	addi %r6, %r31, 8192
	li %r7, 6
	li %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 15168
	addi %r5, %r29, 16192
	addi %r6, %r31, 8192
	li %r7, 257
	li %r8, 258
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 17216
	addi %r5, %r29, 18240
	addi %r6, %r31, 8192
	li %r7, 259
	li %r8, 260
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 19264
	addi %r5, %r29, 20288
	addi %r6, %r31, 8192
	li %r7, 261
	li %r8, 262
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 22336
	addi %r5, %r29, 23360
	addi %r6, %r31, 8192
	li %r7, 512
	li %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 24384
	addi %r5, %r29, 25408
	addi %r6, %r31, 8192
	li %r7, 514
	li %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 26432
	addi %r5, %r29, 27456
	addi %r6, %r31, 8192
	li %r7, 516
	li %r8, 517
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 28480
	addi %r5, %r29, 30528
	addi %r6, %r31, 8192
	li %r7, 518
	li %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 31552
	addi %r5, %r29, 32576
	addi %r6, %r31, 8192
	li %r7, 769
	li %r8, 770
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 848
	addi %r5, %r29, 32752
	addi %r5, %r5, 1872
	addi %r6, %r31, 8192
	li %r7, 771
	li %r8, 772
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 2896
	addi %r5, %r29, 32752
	addi %r5, %r5, 3920
	addi %r6, %r31, 8192
	li %r7, 773
	li %r8, 774
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 5968
	addi %r5, %r29, 32752
	addi %r5, %r5, 6992
	addi %r6, %r31, 8192
	li %r7, 1024
	li %r8, 1025
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 8016
	addi %r5, %r29, 32752
	addi %r5, %r5, 9040
	addi %r6, %r31, 8192
	li %r7, 1026
	li %r8, 1027
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 10064
	addi %r5, %r29, 32752
	addi %r5, %r5, 11088
	addi %r6, %r31, 8192
	li %r7, 1028
	li %r8, 1029
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 12112
	addi %r5, %r29, 32752
	addi %r5, %r5, 14160
	addi %r6, %r31, 8192
	li %r7, 1030
	li %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 15184
	addi %r5, %r29, 32752
	addi %r5, %r5, 16208
	addi %r6, %r31, 8192
	li %r7, 1281
	li %r8, 1282
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 17232
	addi %r5, %r29, 32752
	addi %r5, %r5, 18256
	addi %r6, %r31, 8192
	li %r7, 1283
	li %r8, 1284
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 19280
	addi %r5, %r29, 32752
	addi %r5, %r5, 20304
	addi %r6, %r31, 8192
	li %r7, 1285
	li %r8, 1286
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 22352
	addi %r5, %r29, 32752
	addi %r5, %r5, 23376
	addi %r6, %r31, 8192
	li %r7, 1536
	li %r8, 1537
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 24400
	addi %r5, %r29, 32752
	addi %r5, %r5, 25424
	addi %r6, %r31, 8192
	li %r7, 1538
	li %r8, 1539
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 26448
	addi %r5, %r29, 32752
	addi %r5, %r5, 27472
	addi %r6, %r31, 8192
	li %r7, 1540
	li %r8, 1541
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 28496
	addi %r5, %r29, 32752
	addi %r5, %r5, 30544
	addi %r6, %r31, 8192
	li %r7, 1542
	li %r8, 1792
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 32752
	addi %r4, %r4, 31568
	addi %r5, %r29, 32752
	addi %r5, %r5, 32592
	addi %r6, %r31, 8192
	li %r7, 1793
	li %r8, 1794
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	lis %r4, 1
	ori %r4, %r4, 832
	add %r4, %r29, %r4
	lis %r5, 1
	ori %r5, %r5, 1856
	add %r5, %r29, %r5
	addi %r6, %r31, 8192
	li %r7, 1795
	li %r8, 1796
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	lis %r4, 1
	ori %r4, %r4, 2880
	add %r4, %r29, %r4
	lis %r5, 1
	ori %r5, %r5, 3904
	add %r5, %r29, %r5
	addi %r6, %r31, 8192
	li %r7, 1797
	li %r8, 1798
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	std %r24, 4896(%r29)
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

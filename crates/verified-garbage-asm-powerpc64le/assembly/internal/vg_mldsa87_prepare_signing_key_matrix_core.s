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
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r9, 0
	ori %r9, %r9, 0
	add %r9, %r29, %r9
	lis %r5, 0
	ori %r5, %r5, 612
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	lis %r3, 0
	ori %r3, %r3, 1568
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 4928
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 4928
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 1984
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 13120
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 13120
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 2400
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 21312
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 21312
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 2816
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 29504
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 29504
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 3232
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 37696
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 37696
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 3648
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 45888
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 45888
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 4064
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 54080
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 54080
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 4480
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 62272
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 62272
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 5952
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 6976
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
	ori %r4, %r4, 8000
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 9024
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
	ori %r4, %r4, 10048
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 11072
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 4
	lis %r8, 0
	ori %r8, %r8, 5
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 12096
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 14144
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 6
	lis %r8, 0
	ori %r8, %r8, 256
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 15168
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 16192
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
	ori %r4, %r4, 17216
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 18240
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
	ori %r4, %r4, 19264
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 20288
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 261
	lis %r8, 0
	ori %r8, %r8, 262
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 22336
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 23360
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
	ori %r4, %r4, 24384
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 25408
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
	ori %r4, %r4, 26432
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 27456
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 516
	lis %r8, 0
	ori %r8, %r8, 517
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 28480
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 30528
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 518
	lis %r8, 0
	ori %r8, %r8, 768
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 31552
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 32576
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
	ori %r4, %r4, 33600
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 34624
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
	ori %r4, %r4, 35648
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 36672
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 773
	lis %r8, 0
	ori %r8, %r8, 774
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 38720
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 39744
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
	ori %r4, %r4, 40768
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 41792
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
	ori %r4, %r4, 42816
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 43840
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1028
	lis %r8, 0
	ori %r8, %r8, 1029
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 44864
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 46912
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1030
	lis %r8, 0
	ori %r8, %r8, 1280
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 47936
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 48960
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
	ori %r4, %r4, 49984
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 51008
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
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 52032
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 53056
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1285
	lis %r8, 0
	ori %r8, %r8, 1286
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 55104
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 56128
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1536
	lis %r8, 0
	ori %r8, %r8, 1537
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 57152
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 58176
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1538
	lis %r8, 0
	ori %r8, %r8, 1539
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 59200
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 60224
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1540
	lis %r8, 0
	ori %r8, %r8, 1541
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 61248
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 63296
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1542
	lis %r8, 0
	ori %r8, %r8, 1792
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 64320
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 65344
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1793
	lis %r8, 0
	ori %r8, %r8, 1794
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 1
	ori %r4, %r4, 832
	add %r4, %r29, %r4
	lis %r5, 1
	ori %r5, %r5, 1856
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1795
	lis %r8, 0
	ori %r8, %r8, 1796
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 1
	ori %r4, %r4, 2880
	add %r4, %r29, %r4
	lis %r5, 1
	ori %r5, %r5, 3904
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 1797
	lis %r8, 0
	ori %r8, %r8, 1798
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

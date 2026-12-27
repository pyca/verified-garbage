// The functions of `src/internal/vg_mldsa44_prepare_signing_key_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_prepare_signing_key_matrix_core:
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
	ori %r5, %r5, 320
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	lis %r3, 0
	ori %r3, %r3, 896
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 2624
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 2624
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 1312
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 7744
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 7744
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 1728
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 12864
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 12864
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 2144
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 416
	lis %r5, 0
	ori %r5, %r5, 4095
	lis %r6, 0
	ori %r6, %r6, 4096
	lis %r7, 0
	ori %r7, %r7, 17984
	add %r7, %r29, %r7
	bl {vg_mldsa_bit_unpack}
	lis %r3, 0
	ori %r3, %r3, 17984
	add %r3, %r29, %r3
	lis %r4, 0
	ori %r4, %r4, 4096
	add %r4, %r31, %r4
	bl {vg_mldsa_ntt}
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 3648
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 4672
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
	ori %r4, %r4, 5696
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 6720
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
	ori %r4, %r4, 8768
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 9792
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 256
	lis %r8, 0
	ori %r8, %r8, 257
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 10816
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 11840
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 258
	lis %r8, 0
	ori %r8, %r8, 259
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 13888
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 14912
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
	ori %r4, %r4, 15936
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 16960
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
	ori %r4, %r4, 19008
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 20032
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 768
	lis %r8, 0
	ori %r8, %r8, 769
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	lis %r3, 0
	ori %r3, %r3, 0
	add %r3, %r30, %r3
	lis %r4, 0
	ori %r4, %r4, 21056
	add %r4, %r29, %r4
	lis %r5, 0
	ori %r5, %r5, 22080
	add %r5, %r29, %r5
	lis %r6, 0
	ori %r6, %r6, 8192
	add %r6, %r31, %r6
	lis %r7, 0
	ori %r7, %r7, 770
	lis %r8, 0
	ori %r8, %r8, 771
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	std %r24, 2560(%r29)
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

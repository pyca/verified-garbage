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
	addi %r3, %r30, 0
	addi %r9, %r29, 0
	li %r5, 320
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	addi %r3, %r30, 896
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 2624
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 2624
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1312
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 7744
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 7744
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 1728
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 12864
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 12864
	addi %r4, %r31, 4096
	bl {vg_mldsa_ntt}
	addi %r3, %r30, 2144
	li %r4, 416
	li %r5, 4095
	li %r6, 4096
	addi %r7, %r29, 17984
	bl {vg_mldsa_bit_unpack}
	addi %r3, %r29, 17984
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
	addi %r4, %r29, 8768
	addi %r5, %r29, 9792
	addi %r6, %r31, 8192
	li %r7, 256
	li %r8, 257
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 10816
	addi %r5, %r29, 11840
	addi %r6, %r31, 8192
	li %r7, 258
	li %r8, 259
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 13888
	addi %r5, %r29, 14912
	addi %r6, %r31, 8192
	li %r7, 512
	li %r8, 513
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 15936
	addi %r5, %r29, 16960
	addi %r6, %r31, 8192
	li %r7, 514
	li %r8, 515
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 19008
	addi %r5, %r29, 20032
	addi %r6, %r31, 8192
	li %r7, 768
	li %r8, 769
	bl {vg_mldsa_rej_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	addi %r3, %r30, 0
	addi %r4, %r29, 21056
	addi %r5, %r29, 22080
	addi %r6, %r31, 8192
	li %r7, 770
	li %r8, 771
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

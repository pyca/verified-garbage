// The functions of `src/internal/vg_keccak_f1600_x2.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600_x2:
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	li %r0, 0
	li %r9, 16
	li %r10, 32
	li %r11, 48
	li %r12, 64
	li %r14, 80
	li %r15, 96
	li %r16, 112
	li %r17, 128
	li %r18, 144
	li %r19, 160
	li %r20, 176
	addi %r5, %r3, 192
	addi %r6, %r3, 384
	lxvd2x 44, %r3, %r0
	xxlor 0, 44, 44
	lxvd2x 32, %r3, %r9
	lxvd2x 33, %r3, %r10
	lxvd2x 34, %r3, %r11
	lxvd2x 35, %r3, %r12
	lxvd2x 36, %r3, %r14
	lxvd2x 37, %r3, %r15
	lxvd2x 38, %r3, %r16
	lxvd2x 39, %r3, %r17
	lxvd2x 40, %r3, %r18
	lxvd2x 41, %r3, %r19
	lxvd2x 42, %r3, %r20
	lxvd2x 43, %r5, %r0
	lxvd2x 49, %r5, %r9
	xxlor 1, 49, 49
	lxvd2x 50, %r5, %r10
	xxlor 2, 50, 50
	lxvd2x 51, %r5, %r11
	xxlor 3, 51, 51
	lxvd2x 44, %r5, %r12
	xxlor 4, 44, 44
	lxvd2x 45, %r5, %r14
	xxlor 5, 45, 45
	lxvd2x 46, %r5, %r15
	xxlor 6, 46, 46
	lxvd2x 47, %r5, %r16
	xxlor 7, 47, 47
	lxvd2x 48, %r5, %r17
	xxlor 8, 48, 48
	lxvd2x 49, %r5, %r18
	xxlor 9, 49, 49
	lxvd2x 50, %r5, %r19
	xxlor 10, 50, 50
	lxvd2x 51, %r5, %r20
	xxlor 11, 51, 51
	lxvd2x 44, %r6, %r0
	xxlor 12, 44, 44
	mflr %r8
	bcl 20, 31, 2f
2:
	mflr %r5
	addis %r5, %r5, ({VG_KECCAK_X2_PPC64LE_ROT_A}
	addi %r5, %r5, ({VG_KECCAK_X2_PPC64LE_ROT_A}
	bcl 20, 31, 2f
2:
	mflr %r6
	addis %r6, %r6, ({VG_KECCAK_X2_PPC64LE_ROT_B}
	addi %r6, %r6, ({VG_KECCAK_X2_PPC64LE_ROT_B}
	bcl 20, 31, 2f
2:
	mflr %r7
	addis %r7, %r7, ({VG_KECCAK_X2_PPC64LE_RC}
	addi %r7, %r7, ({VG_KECCAK_X2_PPC64LE_RC}
	mtlr %r8
	li %r8, 384
20:
	addi %r8, %r8, -16
	xxlxor 44, 0, 36
	vxor %v12, %v12, %v9
	xxlxor 44, 44, 3
	xxlxor 44, 44, 8
	vxor %v13, %v0, %v5
	vxor %v13, %v13, %v10
	xxlxor 45, 45, 4
	xxlxor 45, 45, 9
	vxor %v14, %v1, %v6
	vxor %v14, %v14, %v11
	xxlxor 46, 46, 5
	xxlxor 46, 46, 10
	vxor %v15, %v2, %v7
	xxlxor 47, 47, 1
	xxlxor 47, 47, 6
	xxlxor 47, 47, 11
	vxor %v16, %v3, %v8
	xxlxor 48, 48, 2
	xxlxor 48, 48, 7
	xxlxor 48, 48, 12
	vspltisw %v19, 1
	vrld %v17, %v16, %v19
	vxor %v17, %v17, %v14
	vrld %v14, %v14, %v19
	vxor %v14, %v14, %v12
	vrld %v12, %v12, %v19
	vxor %v12, %v12, %v15
	vrld %v15, %v15, %v19
	vxor %v15, %v15, %v13
	vrld %v13, %v13, %v19
	vxor %v13, %v13, %v16
	xxlxor 0, 0, 45
	lxvd2x 51, %r5, %r0
	vxor %v16, %v0, %v14
	vrld %v16, %v16, %v19
	lxvd2x 51, %r5, %r9
	vxor %v18, %v5, %v14
	vrld %v0, %v18, %v19
	lxvd2x 51, %r5, %r10
	vxor %v18, %v8, %v12
	vrld %v5, %v18, %v19
	lxvd2x 51, %r5, %r11
	xxlxor 50, 10, 47
	vrld %v8, %v18, %v19
	lxvd2x 51, %r5, %r12
	xxlxor 50, 2, 44
	vrld %v18, %v18, %v19
	xxlor 10, 50, 50
	lxvd2x 51, %r5, %r14
	xxlxor 50, 8, 45
	vrld %v18, %v18, %v19
	xxlor 2, 50, 50
	lxvd2x 51, %r5, %r15
	vxor %v18, %v1, %v15
	vrld %v18, %v18, %v19
	xxlor 8, 50, 50
	lxvd2x 51, %r5, %r16
	vxor %v18, %v11, %v15
	vrld %v1, %v18, %v19
	lxvd2x 51, %r5, %r17
	xxlxor 50, 1, 49
	vrld %v11, %v18, %v19
	lxvd2x 51, %r5, %r18
	xxlxor 50, 7, 44
	vrld %v18, %v18, %v19
	xxlor 1, 50, 50
	lxvd2x 51, %r5, %r19
	xxlxor 50, 11, 49
	vrld %v18, %v18, %v19
	xxlor 7, 50, 50
	lxvd2x 51, %r5, %r20
	xxlxor 50, 3, 45
	vrld %v18, %v18, %v19
	xxlor 11, 50, 50
	lxvd2x 51, %r6, %r0
	vxor %v18, %v3, %v12
	vrld %v18, %v18, %v19
	xxlor 3, 50, 50
	lxvd2x 51, %r6, %r9
	xxlxor 50, 12, 44
	vrld %v3, %v18, %v19
	lxvd2x 51, %r6, %r10
	xxlxor 50, 9, 46
	vrld %v18, %v18, %v19
	xxlor 12, 50, 50
	lxvd2x 51, %r6, %r11
	vxor %v18, %v7, %v17
	vrld %v18, %v18, %v19
	xxlor 9, 50, 50
	lxvd2x 51, %r6, %r12
	xxlxor 50, 4, 46
	vrld %v7, %v18, %v19
	lxvd2x 51, %r6, %r14
	vxor %v18, %v4, %v13
	vrld %v18, %v18, %v19
	xxlor 4, 50, 50
	lxvd2x 51, %r6, %r15
	vxor %v18, %v2, %v17
	vrld %v4, %v18, %v19
	lxvd2x 51, %r6, %r16
	xxlxor 50, 6, 49
	vrld %v2, %v18, %v19
	lxvd2x 51, %r6, %r17
	xxlxor 50, 5, 47
	vrld %v18, %v18, %v19
	xxlor 6, 50, 50
	lxvd2x 51, %r6, %r18
	vxor %v18, %v10, %v14
	vrld %v18, %v18, %v19
	xxlor 5, 50, 50
	lxvd2x 51, %r6, %r19
	vxor %v18, %v6, %v15
	vrld %v10, %v18, %v19
	lxvd2x 51, %r6, %r20
	vxor %v18, %v9, %v13
	vrld %v6, %v18, %v19
	vor %v9, %v16, %v16
	vandc %v13, %v1, %v0
	vandc %v14, %v2, %v1
	vandc %v15, %v3, %v2
	vxor %v1, %v1, %v15
	xxlandc 47, 0, 35
	vxor %v2, %v2, %v15
	xxlandc 47, 32, 0
	vxor %v3, %v3, %v15
	xxlxor 0, 0, 45
	vxor %v0, %v0, %v14
	vandc %v13, %v6, %v5
	vandc %v14, %v7, %v6
	vandc %v15, %v8, %v7
	vxor %v6, %v6, %v15
	vandc %v15, %v4, %v8
	vxor %v7, %v7, %v15
	vandc %v15, %v5, %v4
	vxor %v8, %v8, %v15
	vxor %v4, %v4, %v13
	vxor %v5, %v5, %v14
	vandc %v13, %v11, %v10
	xxlandc 46, 1, 43
	xxlandc 47, 2, 1
	vxor %v11, %v11, %v15
	xxlandc 47, 41, 2
	xxlxor 1, 1, 47
	vandc %v15, %v10, %v9
	xxlxor 2, 2, 47
	vxor %v9, %v9, %v13
	vxor %v10, %v10, %v14
	xxlandc 45, 5, 4
	xxlandc 46, 6, 5
	xxlandc 47, 7, 6
	xxlxor 5, 5, 47
	xxlandc 47, 3, 7
	xxlxor 6, 6, 47
	xxlandc 47, 4, 3
	xxlxor 7, 7, 47
	xxlxor 3, 3, 45
	xxlxor 4, 4, 46
	xxlandc 45, 10, 9
	xxlandc 46, 11, 10
	xxlandc 47, 12, 11
	xxlxor 10, 10, 47
	xxlandc 47, 8, 12
	xxlxor 11, 11, 47
	xxlandc 47, 9, 8
	xxlxor 12, 12, 47
	xxlxor 8, 8, 45
	xxlxor 9, 9, 46
	lxvd2x 48, %r7, %r8
	xxlxor 0, 0, 48
	addi %r8, %r8, -16
	xxlxor 44, 0, 36
	vxor %v12, %v12, %v9
	xxlxor 44, 44, 3
	xxlxor 44, 44, 8
	vxor %v13, %v0, %v5
	vxor %v13, %v13, %v10
	xxlxor 45, 45, 4
	xxlxor 45, 45, 9
	vxor %v14, %v1, %v6
	vxor %v14, %v14, %v11
	xxlxor 46, 46, 5
	xxlxor 46, 46, 10
	vxor %v15, %v2, %v7
	xxlxor 47, 47, 1
	xxlxor 47, 47, 6
	xxlxor 47, 47, 11
	vxor %v16, %v3, %v8
	xxlxor 48, 48, 2
	xxlxor 48, 48, 7
	xxlxor 48, 48, 12
	vspltisw %v19, 1
	vrld %v17, %v16, %v19
	vxor %v17, %v17, %v14
	vrld %v14, %v14, %v19
	vxor %v14, %v14, %v12
	vrld %v12, %v12, %v19
	vxor %v12, %v12, %v15
	vrld %v15, %v15, %v19
	vxor %v15, %v15, %v13
	vrld %v13, %v13, %v19
	vxor %v13, %v13, %v16
	xxlxor 0, 0, 45
	lxvd2x 51, %r5, %r0
	vxor %v16, %v0, %v14
	vrld %v16, %v16, %v19
	lxvd2x 51, %r5, %r9
	vxor %v18, %v5, %v14
	vrld %v0, %v18, %v19
	lxvd2x 51, %r5, %r10
	vxor %v18, %v8, %v12
	vrld %v5, %v18, %v19
	lxvd2x 51, %r5, %r11
	xxlxor 50, 10, 47
	vrld %v8, %v18, %v19
	lxvd2x 51, %r5, %r12
	xxlxor 50, 2, 44
	vrld %v18, %v18, %v19
	xxlor 10, 50, 50
	lxvd2x 51, %r5, %r14
	xxlxor 50, 8, 45
	vrld %v18, %v18, %v19
	xxlor 2, 50, 50
	lxvd2x 51, %r5, %r15
	vxor %v18, %v1, %v15
	vrld %v18, %v18, %v19
	xxlor 8, 50, 50
	lxvd2x 51, %r5, %r16
	vxor %v18, %v11, %v15
	vrld %v1, %v18, %v19
	lxvd2x 51, %r5, %r17
	xxlxor 50, 1, 49
	vrld %v11, %v18, %v19
	lxvd2x 51, %r5, %r18
	xxlxor 50, 7, 44
	vrld %v18, %v18, %v19
	xxlor 1, 50, 50
	lxvd2x 51, %r5, %r19
	xxlxor 50, 11, 49
	vrld %v18, %v18, %v19
	xxlor 7, 50, 50
	lxvd2x 51, %r5, %r20
	xxlxor 50, 3, 45
	vrld %v18, %v18, %v19
	xxlor 11, 50, 50
	lxvd2x 51, %r6, %r0
	vxor %v18, %v3, %v12
	vrld %v18, %v18, %v19
	xxlor 3, 50, 50
	lxvd2x 51, %r6, %r9
	xxlxor 50, 12, 44
	vrld %v3, %v18, %v19
	lxvd2x 51, %r6, %r10
	xxlxor 50, 9, 46
	vrld %v18, %v18, %v19
	xxlor 12, 50, 50
	lxvd2x 51, %r6, %r11
	vxor %v18, %v7, %v17
	vrld %v18, %v18, %v19
	xxlor 9, 50, 50
	lxvd2x 51, %r6, %r12
	xxlxor 50, 4, 46
	vrld %v7, %v18, %v19
	lxvd2x 51, %r6, %r14
	vxor %v18, %v4, %v13
	vrld %v18, %v18, %v19
	xxlor 4, 50, 50
	lxvd2x 51, %r6, %r15
	vxor %v18, %v2, %v17
	vrld %v4, %v18, %v19
	lxvd2x 51, %r6, %r16
	xxlxor 50, 6, 49
	vrld %v2, %v18, %v19
	lxvd2x 51, %r6, %r17
	xxlxor 50, 5, 47
	vrld %v18, %v18, %v19
	xxlor 6, 50, 50
	lxvd2x 51, %r6, %r18
	vxor %v18, %v10, %v14
	vrld %v18, %v18, %v19
	xxlor 5, 50, 50
	lxvd2x 51, %r6, %r19
	vxor %v18, %v6, %v15
	vrld %v10, %v18, %v19
	lxvd2x 51, %r6, %r20
	vxor %v18, %v9, %v13
	vrld %v6, %v18, %v19
	vor %v9, %v16, %v16
	vandc %v13, %v1, %v0
	vandc %v14, %v2, %v1
	vandc %v15, %v3, %v2
	vxor %v1, %v1, %v15
	xxlandc 47, 0, 35
	vxor %v2, %v2, %v15
	xxlandc 47, 32, 0
	vxor %v3, %v3, %v15
	xxlxor 0, 0, 45
	vxor %v0, %v0, %v14
	vandc %v13, %v6, %v5
	vandc %v14, %v7, %v6
	vandc %v15, %v8, %v7
	vxor %v6, %v6, %v15
	vandc %v15, %v4, %v8
	vxor %v7, %v7, %v15
	vandc %v15, %v5, %v4
	vxor %v8, %v8, %v15
	vxor %v4, %v4, %v13
	vxor %v5, %v5, %v14
	vandc %v13, %v11, %v10
	xxlandc 46, 1, 43
	xxlandc 47, 2, 1
	vxor %v11, %v11, %v15
	xxlandc 47, 41, 2
	xxlxor 1, 1, 47
	vandc %v15, %v10, %v9
	xxlxor 2, 2, 47
	vxor %v9, %v9, %v13
	vxor %v10, %v10, %v14
	xxlandc 45, 5, 4
	xxlandc 46, 6, 5
	xxlandc 47, 7, 6
	xxlxor 5, 5, 47
	xxlandc 47, 3, 7
	xxlxor 6, 6, 47
	xxlandc 47, 4, 3
	xxlxor 7, 7, 47
	xxlxor 3, 3, 45
	xxlxor 4, 4, 46
	xxlandc 45, 10, 9
	xxlandc 46, 11, 10
	xxlandc 47, 12, 11
	xxlxor 10, 10, 47
	xxlandc 47, 8, 12
	xxlxor 11, 11, 47
	xxlandc 47, 9, 8
	xxlxor 12, 12, 47
	xxlxor 8, 8, 45
	xxlxor 9, 9, 46
	lxvd2x 48, %r7, %r8
	xxlxor 0, 0, 48
	cmpldi %cr0, %r8, 0
	bne %cr0, 20b
	addi %r5, %r3, 192
	addi %r6, %r3, 384
	xxlor 44, 0, 0
	stxvd2x 44, %r3, %r0
	stxvd2x 32, %r3, %r9
	stxvd2x 33, %r3, %r10
	stxvd2x 34, %r3, %r11
	stxvd2x 35, %r3, %r12
	stxvd2x 36, %r3, %r14
	stxvd2x 37, %r3, %r15
	stxvd2x 38, %r3, %r16
	stxvd2x 39, %r3, %r17
	stxvd2x 40, %r3, %r18
	stxvd2x 41, %r3, %r19
	stxvd2x 42, %r3, %r20
	stxvd2x 43, %r5, %r0
	xxlor 49, 1, 1
	stxvd2x 49, %r5, %r9
	xxlor 50, 2, 2
	stxvd2x 50, %r5, %r10
	xxlor 51, 3, 3
	stxvd2x 51, %r5, %r11
	xxlor 44, 4, 4
	stxvd2x 44, %r5, %r12
	xxlor 45, 5, 5
	stxvd2x 45, %r5, %r14
	xxlor 46, 6, 6
	stxvd2x 46, %r5, %r15
	xxlor 47, 7, 7
	stxvd2x 47, %r5, %r16
	xxlor 48, 8, 8
	stxvd2x 48, %r5, %r17
	xxlor 49, 9, 9
	stxvd2x 49, %r5, %r18
	xxlor 50, 10, 10
	stxvd2x 50, %r5, %r19
	xxlor 51, 11, 11
	stxvd2x 51, %r5, %r20
	xxlor 44, 12, 12
	stxvd2x 44, %r6, %r0
	ld %r14, 0(%r4)
	ld %r15, 8(%r4)
	ld %r16, 16(%r4)
	ld %r17, 24(%r4)
	ld %r18, 32(%r4)
	ld %r19, 40(%r4)
	ld %r20, 48(%r4)
	blr
	.p2align 6

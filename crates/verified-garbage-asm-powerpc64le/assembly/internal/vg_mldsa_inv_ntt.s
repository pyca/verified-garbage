// The functions of `src/internal/vg_mldsa_inv_ntt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_inv_ntt:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_MLDSA_INV_NTT_PPC64LE_ZETAS}
	addi %r4, %r4, ({VG_MLDSA_INV_NTT_PPC64LE_ZETAS}
	mtlr %r0
	lis %r12, 127
	ori %r12, %r12, 57345
	mtvsrd 36, %r12
	vspltw %v4, %v4, 1
	lis %r12, 1
	ori %r12, %r12, 515
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 4113
	ori %r12, %r12, 4627
	lis %r11, 2057
	ori %r11, %r11, 2571
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 6169
	ori %r11, %r11, 6683
	mtvsrd 38, %r12
	mtvsrd 39, %r11
	vsldoi %v5, %v6, %v6, 8
	vsldoi %v5, %v5, %v7, 8
	lis %r12, 1
	ori %r12, %r12, 515
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 4113
	ori %r12, %r12, 4627
	lis %r11, 1029
	ori %r11, %r11, 1543
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 5141
	ori %r11, %r11, 5655
	mtvsrd 38, %r12
	mtvsrd 39, %r11
	vsldoi %v16, %v6, %v6, 8
	vsldoi %v16, %v16, %v7, 8
	lis %r12, 2057
	ori %r12, %r12, 2571
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 6169
	ori %r12, %r12, 6683
	lis %r11, 3085
	ori %r11, %r11, 3599
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 7197
	ori %r11, %r11, 7711
	mtvsrd 38, %r12
	mtvsrd 39, %r11
	vsldoi %v17, %v6, %v6, 8
	vsldoi %v17, %v17, %v7, 8
	lis %r12, 1
	ori %r12, %r12, 515
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 1029
	ori %r12, %r12, 1543
	lis %r11, 4113
	ori %r11, %r11, 4627
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 5141
	ori %r11, %r11, 5655
	mtvsrd 38, %r12
	mtvsrd 39, %r11
	vsldoi %v18, %v6, %v6, 8
	vsldoi %v18, %v18, %v7, 8
	lis %r12, 2057
	ori %r12, %r12, 2571
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 3085
	ori %r12, %r12, 3599
	lis %r11, 6169
	ori %r11, %r11, 6683
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 7197
	ori %r11, %r11, 7711
	mtvsrd 38, %r12
	mtvsrd 39, %r11
	vsldoi %v19, %v6, %v6, 8
	vsldoi %v19, %v19, %v7, 8
	vadduwm %v0, %v4, %v4
	addi %r5, %r3, 0
	li %r9, 0
	li %r8, 16
	li %r11, 32
	li %r12, 48
	li %r10, 16
	li %r6, 512
20:
	lxvd2x 40, %r5, %r9
	lxvd2x 41, %r5, %r8
	lxvd2x 42, %r5, %r11
	lxvd2x 43, %r5, %r12
	vperm %v12, %v8, %v9, %v16
	vperm %v13, %v8, %v9, %v17
	vperm %v14, %v10, %v11, %v16
	vperm %v15, %v10, %v11, %v17
	vperm %v8, %v12, %v14, %v18
	vperm %v9, %v12, %v14, %v19
	vperm %v10, %v13, %v15, %v18
	vperm %v11, %v13, %v15, %v19
	lxvd2x 34, %r4, %r6
	addi %r6, %r6, 16
	lxvd2x 35, %r4, %r6
	addi %r6, %r6, 16
	vadduwm %v6, %v8, %v0
	vsubuwm %v6, %v6, %v9
	vadduwm %v7, %v9, %v8
	vsubuwm %v9, %v7, %v0
	vminuw %v9, %v7, %v9
	vmuleuw %v7, %v6, %v3
	vmulouw %v8, %v6, %v3
	vperm %v7, %v7, %v8, %v5
	vmuluwm %v8, %v6, %v2
	vmuluwm %v7, %v7, %v4
	vsubuwm %v8, %v8, %v7
	lxvd2x 34, %r4, %r6
	addi %r6, %r6, 16
	lxvd2x 35, %r4, %r6
	addi %r6, %r6, 16
	vadduwm %v6, %v10, %v0
	vsubuwm %v6, %v6, %v11
	vadduwm %v7, %v11, %v10
	vsubuwm %v11, %v7, %v0
	vminuw %v11, %v7, %v11
	vmuleuw %v7, %v6, %v3
	vmulouw %v10, %v6, %v3
	vperm %v7, %v7, %v10, %v5
	vmuluwm %v10, %v6, %v2
	vmuluwm %v7, %v7, %v4
	vsubuwm %v10, %v10, %v7
	lxvd2x 34, %r4, %r6
	addi %r6, %r6, 16
	lxvd2x 35, %r4, %r6
	addi %r6, %r6, 16
	vadduwm %v6, %v11, %v0
	vsubuwm %v6, %v6, %v9
	vadduwm %v7, %v9, %v11
	vsubuwm %v9, %v7, %v0
	vminuw %v9, %v7, %v9
	vmuleuw %v7, %v6, %v3
	vmulouw %v11, %v6, %v3
	vperm %v7, %v7, %v11, %v5
	vmuluwm %v11, %v6, %v2
	vmuluwm %v7, %v7, %v4
	vsubuwm %v11, %v11, %v7
	vadduwm %v6, %v10, %v0
	vsubuwm %v6, %v6, %v8
	vadduwm %v7, %v8, %v10
	vsubuwm %v8, %v7, %v0
	vminuw %v8, %v7, %v8
	vmuleuw %v7, %v6, %v3
	vmulouw %v10, %v6, %v3
	vperm %v7, %v7, %v10, %v5
	vmuluwm %v10, %v6, %v2
	vmuluwm %v7, %v7, %v4
	vsubuwm %v10, %v10, %v7
	vperm %v12, %v8, %v9, %v16
	vperm %v13, %v8, %v9, %v17
	vperm %v14, %v10, %v11, %v16
	vperm %v15, %v10, %v11, %v17
	vperm %v8, %v12, %v14, %v18
	vperm %v9, %v12, %v14, %v19
	vperm %v10, %v13, %v15, %v18
	vperm %v11, %v13, %v15, %v19
	stxvd2x 40, %r5, %r9
	stxvd2x 41, %r5, %r8
	stxvd2x 42, %r5, %r11
	stxvd2x 43, %r5, %r12
	addi %r5, %r5, 64
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	vadduwm %v8, %v4, %v4
	li %r8, 16
	addi %r11, %r3, 1024
	li %r9, 0
	li %r7, 0
21:
	addi %r5, %r3, 0
22:
	lxvd2x 35, %r4, %r7
	vspltw %v2, %v3, 1
	vspltw %v3, %v3, 0
	addi %r7, %r7, 8
	rldicl %r10, %r8, 60, 4
23:
	lxvd2x 32, %r5, %r9
	lxvd2x 33, %r5, %r8
	vadduwm %v6, %v1, %v8
	vsubuwm %v6, %v6, %v0
	vadduwm %v7, %v0, %v1
	vsubuwm %v0, %v7, %v8
	vminuw %v0, %v7, %v0
	vmuleuw %v7, %v6, %v3
	vmulouw %v1, %v6, %v3
	vperm %v7, %v7, %v1, %v5
	vmuluwm %v1, %v6, %v2
	vmuluwm %v7, %v7, %v4
	vsubuwm %v1, %v1, %v7
	stxvd2x 32, %r5, %r9
	stxvd2x 33, %r5, %r8
	addi %r5, %r5, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 23b
	add %r5, %r5, %r8
	subf %r12, %r11, %r5
	cmpldi %cr0, %r12, 0
	bne %cr0, 22b
	rldicr %r8, %r8, 1, 62
	addi %r12, %r8, -1024
	cmpldi %cr0, %r12, 0
	bne %cr0, 21b
	lis %r12, 127
	ori %r12, %r12, 24609
	mtvsrd 34, %r12
	vspltw %v2, %v2, 1
	lis %r12, -256
	ori %r12, %r12, 2
	mtvsrd 35, %r12
	vspltw %v3, %v3, 1
	addi %r5, %r3, 0
	li %r8, 16
	li %r11, 32
	li %r12, 48
	li %r10, 16
24:
	lxvd2x 40, %r5, %r9
	lxvd2x 41, %r5, %r8
	lxvd2x 42, %r5, %r11
	lxvd2x 43, %r5, %r12
	vmuleuw %v6, %v8, %v3
	vmulouw %v7, %v8, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v8, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v8, %v7, %v6
	vmuleuw %v6, %v9, %v3
	vmulouw %v7, %v9, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v9, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v9, %v7, %v6
	vmuleuw %v6, %v10, %v3
	vmulouw %v7, %v10, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v10, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v10, %v7, %v6
	vmuleuw %v6, %v11, %v3
	vmulouw %v7, %v11, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v11, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v11, %v7, %v6
	stxvd2x 40, %r5, %r9
	stxvd2x 41, %r5, %r8
	stxvd2x 42, %r5, %r11
	stxvd2x 43, %r5, %r12
	addi %r5, %r5, 64
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 24b
	blr
	.p2align 6

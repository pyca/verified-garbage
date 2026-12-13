// The functions of `src/internal/vg_mldsa_ntt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_ntt:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_MLDSA_NTT_PPC64LE_ZETAS}
	addi %r4, %r4, ({VG_MLDSA_NTT_PPC64LE_ZETAS}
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
	vadduwm %v8, %v4, %v4
	li %r8, 512
	addi %r11, %r3, 1024
	li %r9, 0
	li %r7, 0
20:
	addi %r5, %r3, 0
21:
	lxvd2x 35, %r4, %r7
	vspltw %v2, %v3, 1
	vspltw %v3, %v3, 0
	addi %r7, %r7, 8
	rldicl %r10, %r8, 60, 4
22:
	lxvd2x 32, %r5, %r9
	lxvd2x 33, %r5, %r8
	vmuleuw %v6, %v1, %v3
	vmulouw %v7, %v1, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v1, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vadduwm %v1, %v0, %v8
	vsubuwm %v1, %v1, %v7
	vadduwm %v0, %v0, %v7
	stxvd2x 32, %r5, %r9
	stxvd2x 33, %r5, %r8
	addi %r5, %r5, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 22b
	add %r5, %r5, %r8
	subf %r12, %r11, %r5
	cmpldi %cr0, %r12, 0
	bne %cr0, 21b
	rldicl %r8, %r8, 63, 1
	addi %r12, %r8, -8
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	li %r12, 512
	mtvsrd 32, %r12
	vspltw %v0, %v0, 1
	addi %r5, %r3, 0
	li %r8, 16
	li %r11, 32
	li %r12, 48
	li %r10, 16
	li %r6, 512
23:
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
	vmuleuw %v6, %v9, %v0
	vmulouw %v7, %v9, %v0
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v6, %v6, %v4
	vsubuwm %v9, %v9, %v6
	vsubuwm %v7, %v9, %v4
	vminuw %v9, %v9, %v7
	vmuleuw %v6, %v8, %v0
	vmulouw %v7, %v8, %v0
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v6, %v6, %v4
	vsubuwm %v8, %v8, %v6
	vsubuwm %v7, %v8, %v4
	vminuw %v8, %v8, %v7
	lxvd2x 34, %r4, %r6
	addi %r6, %r6, 16
	lxvd2x 35, %r4, %r6
	addi %r6, %r6, 16
	vmuleuw %v6, %v11, %v3
	vmulouw %v7, %v11, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v11, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v7, %v7, %v6
	vadduwm %v6, %v9, %v7
	vsubuwm %v11, %v9, %v7
	vsubuwm %v9, %v6, %v4
	vminuw %v9, %v6, %v9
	vadduwm %v6, %v11, %v4
	vminuw %v11, %v11, %v6
	vmuleuw %v6, %v10, %v3
	vmulouw %v7, %v10, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v10, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v7, %v7, %v6
	vadduwm %v6, %v8, %v7
	vsubuwm %v10, %v8, %v7
	vsubuwm %v8, %v6, %v4
	vminuw %v8, %v6, %v8
	vadduwm %v6, %v10, %v4
	vminuw %v10, %v10, %v6
	lxvd2x 34, %r4, %r6
	addi %r6, %r6, 16
	lxvd2x 35, %r4, %r6
	addi %r6, %r6, 16
	vmuleuw %v6, %v8, %v3
	vmulouw %v7, %v8, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v8, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v7, %v7, %v6
	vadduwm %v6, %v9, %v7
	vsubuwm %v8, %v9, %v7
	vsubuwm %v9, %v6, %v4
	vminuw %v9, %v6, %v9
	vadduwm %v6, %v8, %v4
	vminuw %v8, %v8, %v6
	lxvd2x 34, %r4, %r6
	addi %r6, %r6, 16
	lxvd2x 35, %r4, %r6
	addi %r6, %r6, 16
	vmuleuw %v6, %v10, %v3
	vmulouw %v7, %v10, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v10, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v7, %v7, %v6
	vadduwm %v6, %v11, %v7
	vsubuwm %v10, %v11, %v7
	vsubuwm %v11, %v6, %v4
	vminuw %v11, %v6, %v11
	vadduwm %v6, %v10, %v4
	vminuw %v10, %v10, %v6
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
	bne %cr0, 23b
	blr
	.p2align 6

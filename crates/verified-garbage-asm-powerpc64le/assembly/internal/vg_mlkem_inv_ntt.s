// The functions of `src/internal/vg_mlkem_inv_ntt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_inv_ntt:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_MLKEM_NTT_PPC64LE_ZETAS}
	addi %r4, %r4, ({VG_MLKEM_NTT_PPC64LE_ZETAS}
	mtlr %r0
	vspltisw %v14, 0
	lis %r11, 0
	ori %r11, %r11, 3329
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 0
	ori %r11, %r11, 3329
	lis %r12, 0
	ori %r12, %r12, 3329
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 0
	ori %r12, %r12, 3329
	mtvsrd 32, %r11
	mtvsrd 47, %r12
	vsldoi %v0, %v14, %v0, 8
	vsldoi %v0, %v0, %v15, 8
	lis %r11, 1
	ori %r11, %r11, 515
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 4113
	ori %r11, %r11, 4627
	lis %r12, 2057
	ori %r12, %r12, 2571
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 6169
	ori %r12, %r12, 6683
	mtvsrd 33, %r11
	mtvsrd 47, %r12
	vsldoi %v1, %v14, %v1, 8
	vsldoi %v1, %v1, %v15, 8
	lis %r11, 1
	ori %r11, %r11, 515
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 1029
	ori %r11, %r11, 1543
	lis %r12, 4113
	ori %r12, %r12, 4627
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 5141
	ori %r12, %r12, 5655
	mtvsrd 34, %r11
	mtvsrd 47, %r12
	vsldoi %v2, %v14, %v2, 8
	vsldoi %v2, %v2, %v15, 8
	lis %r11, 2057
	ori %r11, %r11, 2571
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 3085
	ori %r11, %r11, 3599
	lis %r12, 6169
	ori %r12, %r12, 6683
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 7197
	ori %r12, %r12, 7711
	mtvsrd 35, %r11
	mtvsrd 47, %r12
	vsldoi %v3, %v14, %v3, 8
	vsldoi %v3, %v3, %v15, 8
	lis %r11, 1029
	ori %r11, %r11, 1543
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 1029
	ori %r11, %r11, 1543
	lis %r12, 3085
	ori %r12, %r12, 3599
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 3085
	ori %r12, %r12, 3599
	mtvsrd 44, %r11
	mtvsrd 47, %r12
	vsldoi %v12, %v14, %v12, 8
	vsldoi %v12, %v12, %v15, 8
	lis %r11, 1
	ori %r11, %r11, 515
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 1
	ori %r11, %r11, 515
	lis %r12, 2057
	ori %r12, %r12, 2571
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 2057
	ori %r12, %r12, 2571
	mtvsrd 45, %r11
	mtvsrd 47, %r12
	vsldoi %v13, %v14, %v13, 8
	vsldoi %v13, %v13, %v15, 8
	li %r7, 1008
	li %r5, 0
	li %r10, 32
20:
	lxvd2x 43, %r4, %r7
	vperm %v4, %v11, %v11, %v12
	vperm %v5, %v11, %v11, %v13
	addi %r6, %r5, 16
	lxvd2x 40, %r3, %r5
	lxvd2x 41, %r3, %r6
	vperm %v6, %v9, %v8, %v2
	vperm %v7, %v9, %v8, %v3
	vadduwm %v10, %v6, %v7
	vadduwm %v7, %v7, %v0
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v10, %v0
	vminuw %v6, %v10, %v6
	vmuleuw %v8, %v7, %v5
	vmulouw %v9, %v7, %v5
	vperm %v8, %v8, %v9, %v1
	vmuluwm %v9, %v7, %v4
	vmuluwm %v8, %v8, %v0
	vsubuwm %v8, %v9, %v8
	vsubuwm %v9, %v8, %v0
	vminuw %v8, %v8, %v9
	vperm %v9, %v6, %v8, %v2
	vperm %v10, %v6, %v8, %v3
	stxvd2x 41, %r3, %r6
	stxvd2x 42, %r3, %r5
	addi %r5, %r5, 32
	addi %r7, %r7, -16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	li %r7, 504
	li %r9, 16
21:
	li %r5, 0
22:
	lxvd2x 43, %r4, %r7
	vspltw %v4, %v11, 1
	vspltw %v5, %v11, 0
	addi %r7, %r7, -8
	add %r6, %r5, %r9
	rldicl %r10, %r9, 60, 4
23:
	lxvd2x 38, %r3, %r5
	lxvd2x 39, %r3, %r6
	vadduwm %v10, %v6, %v7
	vadduwm %v7, %v7, %v0
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v10, %v0
	vminuw %v6, %v10, %v6
	vmuleuw %v8, %v7, %v5
	vmulouw %v9, %v7, %v5
	vperm %v8, %v8, %v9, %v1
	vmuluwm %v9, %v7, %v4
	vmuluwm %v8, %v8, %v0
	vsubuwm %v8, %v9, %v8
	vsubuwm %v9, %v8, %v0
	vminuw %v8, %v8, %v9
	stxvd2x 38, %r3, %r5
	stxvd2x 40, %r3, %r6
	addi %r5, %r5, 16
	addi %r6, %r6, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 23b
	addi %r5, %r6, 0
	addi %r0, %r5, -1024
	cmpldi %cr0, %r0, 0
	bne %cr0, 22b
	rldicr %r9, %r9, 1, 62
	addi %r0, %r9, -1024
	cmpldi %cr0, %r0, 0
	bne %cr0, 21b
	vspltisw %v14, 0
	lis %r11, 0
	ori %r11, %r11, 3303
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 0
	ori %r11, %r11, 3303
	lis %r12, 0
	ori %r12, %r12, 3303
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 0
	ori %r12, %r12, 3303
	mtvsrd 36, %r11
	mtvsrd 47, %r12
	vsldoi %v4, %v14, %v4, 8
	vsldoi %v4, %v4, %v15, 8
	lis %r11, -512
	ori %r11, %r11, 10079
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 65024
	ori %r11, %r11, 10079
	lis %r12, -512
	ori %r12, %r12, 10079
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 65024
	ori %r12, %r12, 10079
	mtvsrd 37, %r11
	mtvsrd 47, %r12
	vsldoi %v5, %v14, %v5, 8
	vsldoi %v5, %v5, %v15, 8
	li %r5, 0
	li %r10, 64
24:
	lxvd2x 39, %r3, %r5
	vmuleuw %v8, %v7, %v5
	vmulouw %v9, %v7, %v5
	vperm %v8, %v8, %v9, %v1
	vmuluwm %v9, %v7, %v4
	vmuluwm %v8, %v8, %v0
	vsubuwm %v8, %v9, %v8
	vsubuwm %v9, %v8, %v0
	vminuw %v8, %v8, %v9
	stxvd2x 40, %r3, %r5
	addi %r5, %r5, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 24b
	blr

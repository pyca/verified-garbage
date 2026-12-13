// The functions of `src/internal/vg_mlkem_decode12.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_decode12:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r12
	addis %r12, %r12, ({VG_MLKEM_DECODE12_PPC64LE_TABLE}
	addi %r12, %r12, ({VG_MLKEM_DECODE12_PPC64LE_TABLE}
	mtlr %r0
	li %r5, 0
	lxvd2x 32, %r12, %r5
	li %r6, 16
	lxvd2x 33, %r12, %r6
	li %r7, 32
	lxvd2x 34, %r12, %r7
	li %r8, 48
	lxvd2x 35, %r12, %r8
	li %r9, 64
	lxvd2x 36, %r12, %r9
	li %r9, 80
	lxvd2x 37, %r12, %r9
	li %r9, 96
	lxvd2x 38, %r12, %r9
	li %r9, 112
	lxvd2x 39, %r12, %r9
	li %r9, 128
	lxvd2x 40, %r12, %r9
	li %r9, 144
	lxvd2x 41, %r12, %r9
	li %r9, 160
	lxvd2x 42, %r12, %r9
	li %r9, 8
20:
	lxvd2x 43, %r3, %r5
	lxvd2x 44, %r3, %r6
	lxvd2x 45, %r3, %r7
	vperm %v14, %v11, %v12, %v0
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r5
	vperm %v14, %v11, %v12, %v1
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r6
	vperm %v14, %v11, %v12, %v2
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r7
	vperm %v14, %v12, %v13, %v3
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r8
	addi %r4, %r4, 64
	vperm %v14, %v12, %v13, %v4
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r5
	vperm %v14, %v12, %v13, %v5
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r6
	vperm %v14, %v12, %v13, %v6
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r7
	vperm %v14, %v12, %v13, %v7
	vrlw %v14, %v14, %v8
	vand %v14, %v14, %v9
	vsubuwm %v15, %v14, %v10
	vminuw %v14, %v14, %v15
	stxvd2x 46, %r4, %r8
	addi %r4, %r4, 64
	addi %r3, %r3, 48
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	blr
	.p2align 6

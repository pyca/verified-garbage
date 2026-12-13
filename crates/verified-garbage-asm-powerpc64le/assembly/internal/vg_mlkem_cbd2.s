// The functions of `src/internal/vg_mlkem_cbd2.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_cbd2:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r12
	addis %r12, %r12, ({VG_MLKEM_CBD2_PPC64LE_TABLE}
	addi %r12, %r12, ({VG_MLKEM_CBD2_PPC64LE_TABLE}
	mtlr %r0
	li %r5, 0
	lxvd2x 32, %r12, %r5
	li %r6, 16
	lxvd2x 33, %r12, %r6
	li %r7, 32
	lxvd2x 38, %r12, %r7
	li %r8, 48
	lxvd2x 34, %r12, %r8
	li %r9, 64
	lxvd2x 35, %r12, %r9
	li %r9, 80
	lxvd2x 36, %r12, %r9
	li %r9, 96
	lxvd2x 37, %r12, %r9
	vspltish %v7, 1
	vspltish %v8, 4
	vslh %v9, %v7, %v8
	li %r9, 8
20:
	lxvd2x 42, %r3, %r5
	vsrh %v11, %v10, %v8
	vand %v10, %v10, %v6
	vand %v11, %v11, %v6
	vperm %v12, %v10, %v11, %v2
	vor %v12, %v12, %v9
	vperm %v12, %v0, %v1, %v12
	vmuleuh %v13, %v12, %v7
	vmulouh %v14, %v12, %v7
	stxvd2x 45, %r4, %r5
	stxvd2x 46, %r4, %r6
	vperm %v12, %v10, %v11, %v3
	vor %v12, %v12, %v9
	vperm %v12, %v0, %v1, %v12
	vmuleuh %v13, %v12, %v7
	vmulouh %v14, %v12, %v7
	stxvd2x 45, %r4, %r7
	stxvd2x 46, %r4, %r8
	addi %r4, %r4, 64
	vperm %v12, %v10, %v11, %v4
	vor %v12, %v12, %v9
	vperm %v12, %v0, %v1, %v12
	vmuleuh %v13, %v12, %v7
	vmulouh %v14, %v12, %v7
	stxvd2x 45, %r4, %r5
	stxvd2x 46, %r4, %r6
	vperm %v12, %v10, %v11, %v5
	vor %v12, %v12, %v9
	vperm %v12, %v0, %v1, %v12
	vmuleuh %v13, %v12, %v7
	vmulouh %v14, %v12, %v7
	stxvd2x 45, %r4, %r7
	stxvd2x 46, %r4, %r8
	addi %r4, %r4, 64
	addi %r3, %r3, 16
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	blr
	.p2align 6

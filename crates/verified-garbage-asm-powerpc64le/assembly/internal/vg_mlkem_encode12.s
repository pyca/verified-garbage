// The functions of `src/internal/vg_mlkem_encode12.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_encode12:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r12
	addis %r12, %r12, ({VG_MLKEM_ENCODE12_PPC64LE_TABLE}
	addi %r12, %r12, ({VG_MLKEM_ENCODE12_PPC64LE_TABLE}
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
	li %r9, 8
20:
	lxvd2x 37, %r3, %r5
	lxvd2x 38, %r3, %r6
	lxvd2x 39, %r3, %r7
	lxvd2x 40, %r3, %r8
	addi %r3, %r3, 64
	lxvd2x 41, %r3, %r5
	lxvd2x 42, %r3, %r6
	lxvd2x 43, %r3, %r7
	lxvd2x 44, %r3, %r8
	addi %r3, %r3, 64
	vrld %v13, %v5, %v4
	vaddudm %v5, %v5, %v13
	vrld %v13, %v6, %v4
	vaddudm %v6, %v6, %v13
	vrld %v13, %v7, %v4
	vaddudm %v7, %v7, %v13
	vrld %v13, %v8, %v4
	vaddudm %v8, %v8, %v13
	vrld %v13, %v9, %v4
	vaddudm %v9, %v9, %v13
	vrld %v13, %v10, %v4
	vaddudm %v10, %v10, %v13
	vrld %v13, %v11, %v4
	vaddudm %v11, %v11, %v13
	vrld %v13, %v12, %v4
	vaddudm %v12, %v12, %v13
	vperm %v5, %v5, %v6, %v0
	vperm %v7, %v7, %v8, %v0
	vperm %v9, %v9, %v10, %v0
	vperm %v11, %v11, %v12, %v0
	vperm %v13, %v5, %v7, %v1
	stxvd2x 45, %r4, %r5
	vperm %v13, %v7, %v9, %v2
	stxvd2x 45, %r4, %r6
	vperm %v13, %v9, %v11, %v3
	stxvd2x 45, %r4, %r7
	addi %r4, %r4, 48
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	blr
	.p2align 6

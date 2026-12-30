// The functions of `src/internal/vg_sm4_expand_key_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key_core:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_SM4_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_SM4_PPC64LE_AFFINE}
	bcl 20, 31, 2f
2:
	mflr %r12
	addis %r12, %r12, ({VG_SM4_PPC64LE_KEY}
	addi %r12, %r12, ({VG_SM4_PPC64LE_KEY}
	mtlr %r0
	li %r11, 0
	lxvd2x 44, %r10, %r11
	li %r11, 16
	lxvd2x 45, %r10, %r11
	li %r11, 32
	lxvd2x 46, %r10, %r11
	li %r11, 48
	lxvd2x 47, %r10, %r11
	li %r11, 64
	lxvd2x 35, %r10, %r11
	li %r11, 80
	lxvd2x 36, %r10, %r11
	li %r11, 96
	lxvd2x 37, %r10, %r11
	li %r11, 112
	lxvd2x 38, %r10, %r11
	vspltisw %v7, -4
	vspltisw %v8, 13
	vspltisw %v9, -9
	li %r11, 0
	lxvd2x 32, %r3, %r11
	li %r11, 0
	lxvd2x 33, %r3, %r11
	li %r11, 0
	lxvd2x 34, %r3, %r11
	li %r11, 0
	lxvd2x 48, %r3, %r11
	vperm %v17, %v0, %v1, %v4
	vperm %v0, %v0, %v1, %v3
	vperm %v1, %v2, %v16, %v4
	vperm %v2, %v2, %v16, %v3
	vperm %v16, %v17, %v1, %v5
	xxlor 0, 48, 48
	vperm %v16, %v0, %v2, %v5
	xxlor 1, 48, 48
	vperm %v16, %v17, %v1, %v6
	xxlor 2, 48, 48
	vperm %v16, %v0, %v2, %v6
	xxlor 3, 48, 48
	li %r11, 0
	lxvd2x 48, %r12, %r11
	vspltw %v17, %v16, 0
	xxlxor 0, 0, 49
	vspltw %v17, %v16, 1
	xxlxor 1, 1, 49
	vspltw %v17, %v16, 2
	xxlxor 2, 2, 49
	vspltw %v17, %v16, 3
	xxlxor 3, 3, 49
	li %r11, 16
	li %r9, 8
20:
	lxvd2x 48, %r12, %r11
	vspltw %v17, %v16, 0
	xxlxor 32, 49, 1
	xxlxor 32, 32, 2
	xxlxor 32, 32, 3
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v1, %v0, %v7
	vperm %v0, %v14, %v14, %v0
	vperm %v1, %v15, %v15, %v1
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	vrlw %v2, %v0, %v9
	xxlxor 33, 33, 0
	xxlxor 32, 32, 34
	xxlxor 0, 32, 33
	vspltw %v17, %v16, 1
	xxlxor 32, 49, 2
	xxlxor 32, 32, 3
	xxlxor 32, 32, 0
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v1, %v0, %v7
	vperm %v0, %v14, %v14, %v0
	vperm %v1, %v15, %v15, %v1
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	vrlw %v2, %v0, %v9
	xxlxor 33, 33, 1
	xxlxor 32, 32, 34
	xxlxor 1, 32, 33
	vspltw %v17, %v16, 2
	xxlxor 32, 49, 3
	xxlxor 32, 32, 0
	xxlxor 32, 32, 1
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v1, %v0, %v7
	vperm %v0, %v14, %v14, %v0
	vperm %v1, %v15, %v15, %v1
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	vrlw %v2, %v0, %v9
	xxlxor 33, 33, 2
	xxlxor 32, 32, 34
	xxlxor 2, 32, 33
	vspltw %v17, %v16, 3
	xxlxor 32, 49, 0
	xxlxor 32, 32, 1
	xxlxor 32, 32, 2
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v1, %v0, %v7
	vperm %v0, %v14, %v14, %v0
	vperm %v1, %v15, %v15, %v1
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	vrlw %v2, %v0, %v9
	xxlxor 33, 33, 3
	xxlxor 32, 32, 34
	xxlxor 3, 32, 33
	xxlor 32, 0, 0
	mfvsrd %r10, 32
	stw %r10, 0(%r4)
	xxlor 32, 1, 1
	mfvsrd %r10, 32
	stw %r10, 4(%r4)
	xxlor 32, 2, 2
	mfvsrd %r10, 32
	stw %r10, 8(%r4)
	xxlor 32, 3, 3
	mfvsrd %r10, 32
	stw %r10, 12(%r4)
	addi %r4, %r4, 16
	addi %r11, %r11, 16
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	blr

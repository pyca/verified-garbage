// The functions of `src/internal/vg_sm4_serial.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_serial:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_SM4_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_SM4_PPC64LE_AFFINE}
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
	vspltisw %v8, 2
	vspltisw %v9, 10
	vspltisw %v10, -14
	vspltisw %v11, -8
	li %r11, 0
	lxvd2x 32, %r5, %r11
	li %r11, 0
	lxvd2x 33, %r5, %r11
	li %r11, 0
	lxvd2x 34, %r5, %r11
	li %r11, 0
	lxvd2x 48, %r5, %r11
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
	li %r11, 8
20:
	lwz %r10, 0(%r3)
	add %r3, %r3, %r9
	mtvsrd 49, %r10
	vspltw %v17, %v17, 1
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
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v10
	xxlxor 34, 34, 0
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 0, 32, 33
	lwz %r10, 0(%r3)
	add %r3, %r3, %r9
	mtvsrd 49, %r10
	vspltw %v17, %v17, 1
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
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v10
	xxlxor 34, 34, 1
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 1, 32, 33
	lwz %r10, 0(%r3)
	add %r3, %r3, %r9
	mtvsrd 49, %r10
	vspltw %v17, %v17, 1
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
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v10
	xxlxor 34, 34, 2
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 2, 32, 33
	lwz %r10, 0(%r3)
	add %r3, %r3, %r9
	mtvsrd 49, %r10
	vspltw %v17, %v17, 1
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
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v10
	xxlxor 34, 34, 3
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 3, 32, 33
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
	rldicr %r10, %r9, 5, 58
	subf %r3, %r10, %r3
	xxlor 32, 3, 3
	xxlor 33, 2, 2
	xxlor 34, 1, 1
	xxlor 48, 0, 0
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 0
	stxvd2x 48, %r5, %r11
	blr

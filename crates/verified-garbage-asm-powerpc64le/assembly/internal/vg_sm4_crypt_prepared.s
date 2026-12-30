// The functions of `src/internal/vg_sm4_crypt_prepared.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_crypt_prepared:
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
	lxvd2x 32, %r3, %r11
	li %r11, 16
	lxvd2x 33, %r3, %r11
	li %r11, 32
	lxvd2x 34, %r3, %r11
	li %r11, 48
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
	li %r11, 64
	lxvd2x 32, %r3, %r11
	li %r11, 80
	lxvd2x 33, %r3, %r11
	li %r11, 96
	lxvd2x 34, %r3, %r11
	li %r11, 112
	lxvd2x 48, %r3, %r11
	vperm %v17, %v0, %v1, %v4
	vperm %v0, %v0, %v1, %v3
	vperm %v1, %v2, %v16, %v4
	vperm %v2, %v2, %v16, %v3
	vperm %v16, %v17, %v1, %v5
	xxlor 4, 48, 48
	vperm %v16, %v0, %v2, %v5
	xxlor 5, 48, 48
	vperm %v16, %v17, %v1, %v6
	xxlor 6, 48, 48
	vperm %v16, %v0, %v2, %v6
	xxlor 7, 48, 48
	li %r11, 128
	lxvd2x 32, %r3, %r11
	li %r11, 144
	lxvd2x 33, %r3, %r11
	li %r11, 160
	lxvd2x 34, %r3, %r11
	li %r11, 176
	lxvd2x 48, %r3, %r11
	vperm %v17, %v0, %v1, %v4
	vperm %v0, %v0, %v1, %v3
	vperm %v1, %v2, %v16, %v4
	vperm %v2, %v2, %v16, %v3
	vperm %v16, %v17, %v1, %v5
	xxlor 8, 48, 48
	vperm %v16, %v0, %v2, %v5
	xxlor 9, 48, 48
	vperm %v16, %v17, %v1, %v6
	xxlor 10, 48, 48
	vperm %v16, %v0, %v2, %v6
	xxlor 11, 48, 48
	li %r11, 192
	lxvd2x 32, %r3, %r11
	li %r11, 208
	lxvd2x 33, %r3, %r11
	li %r11, 224
	lxvd2x 34, %r3, %r11
	li %r11, 240
	lxvd2x 48, %r3, %r11
	vperm %v17, %v0, %v1, %v4
	vperm %v0, %v0, %v1, %v3
	vperm %v1, %v2, %v16, %v4
	vperm %v2, %v2, %v16, %v3
	vperm %v16, %v17, %v1, %v5
	xxlor 12, 48, 48
	vperm %v16, %v0, %v2, %v5
	xxlor 13, 48, 48
	vperm %v16, %v17, %v1, %v6
	xxlor 50, 48, 48
	vperm %v16, %v0, %v2, %v6
	xxlor 51, 48, 48
	li %r10, 256
	li %r11, 8
20:
	lxvd2x 48, %r3, %r10
	vspltw %v17, %v16, 1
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
	xxlxor 32, 49, 5
	xxlxor 32, 32, 6
	xxlxor 32, 32, 7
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
	xxlxor 34, 34, 4
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 4, 32, 33
	xxlxor 32, 49, 9
	xxlxor 32, 32, 10
	xxlxor 32, 32, 11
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
	xxlxor 34, 34, 8
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 8, 32, 33
	xxlxor 32, 49, 13
	xxlxor 32, 32, 50
	xxlxor 32, 32, 51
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
	xxlxor 34, 34, 12
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 12, 32, 33
	vspltw %v17, %v16, 0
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
	xxlxor 32, 49, 6
	xxlxor 32, 32, 7
	xxlxor 32, 32, 4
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
	xxlxor 34, 34, 5
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 5, 32, 33
	xxlxor 32, 49, 10
	xxlxor 32, 32, 11
	xxlxor 32, 32, 8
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
	xxlxor 34, 34, 9
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 9, 32, 33
	xxlxor 32, 49, 50
	xxlxor 32, 32, 51
	xxlxor 32, 32, 12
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
	xxlxor 34, 34, 13
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 13, 32, 33
	vspltw %v17, %v16, 3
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
	xxlxor 32, 49, 7
	xxlxor 32, 32, 4
	xxlxor 32, 32, 5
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
	xxlxor 34, 34, 6
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 6, 32, 33
	xxlxor 32, 49, 11
	xxlxor 32, 32, 8
	xxlxor 32, 32, 9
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
	xxlxor 34, 34, 10
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 10, 32, 33
	xxlxor 32, 49, 51
	xxlxor 32, 32, 12
	xxlxor 32, 32, 13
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
	xxlxor 34, 34, 50
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 50, 32, 33
	vspltw %v17, %v16, 2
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
	xxlxor 32, 49, 4
	xxlxor 32, 32, 5
	xxlxor 32, 32, 6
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
	xxlxor 34, 34, 7
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 7, 32, 33
	xxlxor 32, 49, 8
	xxlxor 32, 32, 9
	xxlxor 32, 32, 10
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
	xxlxor 34, 34, 11
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 11, 32, 33
	xxlxor 32, 49, 12
	xxlxor 32, 32, 13
	xxlxor 32, 32, 50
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
	xxlxor 34, 34, 51
	xxlxor 33, 33, 34
	vrlw %v2, %v0, %v11
	xxlxor 32, 32, 34
	xxlxor 51, 32, 33
	addi %r10, %r10, 16
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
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
	stxvd2x 48, %r3, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 16
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 32
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 48
	stxvd2x 48, %r3, %r11
	xxlor 32, 7, 7
	xxlor 33, 6, 6
	xxlor 34, 5, 5
	xxlor 48, 4, 4
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 64
	stxvd2x 48, %r3, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 80
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 96
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 112
	stxvd2x 48, %r3, %r11
	xxlor 32, 11, 11
	xxlor 33, 10, 10
	xxlor 34, 9, 9
	xxlor 48, 8, 8
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 128
	stxvd2x 48, %r3, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 144
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 160
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 176
	stxvd2x 48, %r3, %r11
	xxlor 32, 51, 51
	xxlor 33, 50, 50
	xxlor 34, 13, 13
	xxlor 48, 12, 12
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 192
	stxvd2x 48, %r3, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 208
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 224
	stxvd2x 48, %r3, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 240
	stxvd2x 48, %r3, %r11
	blr

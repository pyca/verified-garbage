// The functions of `src/internal/vg_seed_blocks.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_blocks:
	or %r8, %r6, %r6
	rldicl %r9, %r7, 58, 6
	rldicr %r9, %r9, 4, 59
	li %r0, 8
	subf %r0, %r9, %r0
	add %r7, %r3, %r7
	cmpldi %cr0, %r5, 0
	beq %cr0, 20f
21:
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 22f
	or %r12, %r5, %r5
	b 23f
22:
	li %r12, 16
23:
	or %r6, %r4, %r4
	or %r10, %r8, %r8
	or %r3, %r12, %r12
24:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 24b
	or %r3, %r7, %r7
	mflr %r6
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	mtlr %r6
	li %r11, 0
	lxvd2x 35, %r10, %r11
	li %r11, 16
	lxvd2x 36, %r10, %r11
	li %r11, 32
	lxvd2x 37, %r10, %r11
	li %r11, 48
	lxvd2x 38, %r10, %r11
	li %r11, 0
	lxvd2x 32, %r8, %r11
	li %r11, 16
	lxvd2x 33, %r8, %r11
	li %r11, 32
	lxvd2x 34, %r8, %r11
	li %r11, 48
	lxvd2x 48, %r8, %r11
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
	lxvd2x 32, %r8, %r11
	li %r11, 80
	lxvd2x 33, %r8, %r11
	li %r11, 96
	lxvd2x 34, %r8, %r11
	li %r11, 112
	lxvd2x 48, %r8, %r11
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
	lxvd2x 32, %r8, %r11
	li %r11, 144
	lxvd2x 33, %r8, %r11
	li %r11, 160
	lxvd2x 34, %r8, %r11
	li %r11, 176
	lxvd2x 48, %r8, %r11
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
	lxvd2x 32, %r8, %r11
	li %r11, 208
	lxvd2x 33, %r8, %r11
	li %r11, 224
	lxvd2x 34, %r8, %r11
	li %r11, 240
	lxvd2x 48, %r8, %r11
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
	li %r11, 64
	lxvd2x 44, %r10, %r11
	li %r11, 80
	lxvd2x 45, %r10, %r11
	li %r11, 96
	lxvd2x 46, %r10, %r11
	li %r11, 112
	lxvd2x 47, %r10, %r11
	li %r11, 128
	lxvd2x 48, %r10, %r11
	li %r11, 144
	lxvd2x 49, %r10, %r11
	li %r11, 160
	lxvd2x 41, %r10, %r11
	li %r11, 176
	lxvd2x 42, %r10, %r11
	li %r11, 192
	lxvd2x 43, %r10, %r11
	vspltisw %v7, -4
	vspltisw %v8, -8
	li %r6, 16
25:
	ld %r11, 0(%r3)
	add %r3, %r3, %r0
	mtvsrd 36, %r11
	vspltw %v3, %v4, 1
	vspltw %v4, %v4, 0
	xxlxor 37, 2, 35
	xxlxor 32, 37, 3
	xxlxor 32, 32, 36
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 38, 32, 32
	vadduwm %v0, %v0, %v5
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 37, 32, 32
	vadduwm %v0, %v0, %v6
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	vadduwm %v5, %v0, %v5
	xxlxor 32, 32, 1
	xxlxor 37, 37, 0
	xxlor 0, 2, 2
	xxlor 1, 3, 3
	xxlor 2, 37, 37
	xxlor 3, 32, 32
	xxlxor 37, 6, 35
	xxlxor 32, 37, 7
	xxlxor 32, 32, 36
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 38, 32, 32
	vadduwm %v0, %v0, %v5
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 37, 32, 32
	vadduwm %v0, %v0, %v6
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	vadduwm %v5, %v0, %v5
	xxlxor 32, 32, 5
	xxlxor 37, 37, 4
	xxlor 4, 6, 6
	xxlor 5, 7, 7
	xxlor 6, 37, 37
	xxlor 7, 32, 32
	xxlxor 37, 10, 35
	xxlxor 32, 37, 11
	xxlxor 32, 32, 36
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 38, 32, 32
	vadduwm %v0, %v0, %v5
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 37, 32, 32
	vadduwm %v0, %v0, %v6
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	vadduwm %v5, %v0, %v5
	xxlxor 32, 32, 9
	xxlxor 37, 37, 8
	xxlor 8, 10, 10
	xxlor 9, 11, 11
	xxlor 10, 37, 37
	xxlor 11, 32, 32
	xxlxor 37, 50, 35
	xxlxor 32, 37, 51
	xxlxor 32, 32, 36
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 38, 32, 32
	vadduwm %v0, %v0, %v5
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	xxlor 37, 32, 32
	vadduwm %v0, %v0, %v6
	vrlw %v1, %v0, %v7
	vperm %v0, %v12, %v12, %v0
	vperm %v1, %v13, %v13, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v2, %v0, %v7
	vsel %v1, %v0, %v10, %v9
	vsel %v2, %v2, %v10, %v9
	vperm %v0, %v15, %v14, %v1
	vperm %v1, %v17, %v16, %v2
	xxlxor 32, 32, 33
	vrlw %v1, %v0, %v8
	xxland 32, 32, 42
	xxland 34, 33, 43
	xxlxor 32, 32, 34
	vrlw %v2, %v1, %v8
	xxland 33, 33, 42
	xxland 34, 34, 43
	xxlxor 33, 33, 34
	vrlw %v1, %v1, %v8
	xxlxor 32, 32, 33
	vadduwm %v5, %v0, %v5
	xxlxor 32, 32, 13
	xxlxor 37, 37, 12
	xxlor 12, 50, 50
	xxlor 13, 51, 51
	xxlor 50, 37, 37
	xxlor 51, 32, 32
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 25b
	li %r11, 0
	lxvd2x 35, %r10, %r11
	li %r11, 16
	lxvd2x 36, %r10, %r11
	li %r11, 32
	lxvd2x 37, %r10, %r11
	li %r11, 48
	lxvd2x 38, %r10, %r11
	xxlor 32, 2, 2
	xxlor 33, 3, 3
	xxlor 34, 0, 0
	xxlor 48, 1, 1
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 0
	stxvd2x 48, %r8, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 16
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 32
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 48
	stxvd2x 48, %r8, %r11
	xxlor 32, 6, 6
	xxlor 33, 7, 7
	xxlor 34, 4, 4
	xxlor 48, 5, 5
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 64
	stxvd2x 48, %r8, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 80
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 96
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 112
	stxvd2x 48, %r8, %r11
	xxlor 32, 10, 10
	xxlor 33, 11, 11
	xxlor 34, 8, 8
	xxlor 48, 9, 9
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 128
	stxvd2x 48, %r8, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 144
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 160
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 176
	stxvd2x 48, %r8, %r11
	xxlor 32, 50, 50
	xxlor 33, 51, 51
	xxlor 34, 12, 12
	xxlor 48, 13, 13
	vperm %v17, %v0, %v2, %v5
	vperm %v0, %v0, %v2, %v6
	vperm %v2, %v1, %v16, %v5
	vperm %v1, %v1, %v16, %v6
	vperm %v16, %v2, %v17, %v3
	li %r11, 192
	stxvd2x 48, %r8, %r11
	vperm %v16, %v2, %v17, %v4
	li %r11, 208
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v3
	li %r11, 224
	stxvd2x 48, %r8, %r11
	vperm %v16, %v1, %v0, %v4
	li %r11, 240
	stxvd2x 48, %r8, %r11
	or %r6, %r8, %r8
	or %r10, %r4, %r4
	or %r3, %r12, %r12
26:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 26b
	subf %r5, %r12, %r5
	addi %r4, %r4, 256
	cmpldi %cr0, %r5, 0
	bne %cr0, 21b
20:
	or %r3, %r7, %r7
	blr

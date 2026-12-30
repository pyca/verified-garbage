// The functions of `src/internal/vg_camellia_crypt8.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_crypt8:
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_CAMELLIA_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_CAMELLIA_PPC64LE_AFFINE}
	mtlr %r0
	rldicl %r12, %r28, 61, 3
	addi %r12, %r12, 1
	rldicr %r12, %r12, 6, 57
	cmpldi %cr0, %r4, 0
	beq %cr0, 20f
	add %r7, %r3, %r12
	or %r8, %r3, %r3
	or %r4, %r7, %r7
	li %r9, 0
	addi %r9, %r9, -8
	b 21f
20:
	or %r7, %r3, %r3
	add %r8, %r3, %r12
	addi %r4, %r3, 8
	li %r9, 8
21:
	li %r6, 0
	ldbrx %r11, %r7, %r6
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 8, 33, 33
	li %r6, 8
	ldbrx %r11, %r7, %r6
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 9, 33, 33
	li %r11, 0
	lxvd2x 35, %r10, %r11
	li %r11, 16
	lxvd2x 36, %r10, %r11
	li %r11, 0
	lxvd2x 32, %r5, %r11
	li %r11, 16
	lxvd2x 33, %r5, %r11
	vperm %v2, %v0, %v1, %v3
	xxlxor 0, 34, 8
	vperm %v2, %v0, %v1, %v4
	xxlxor 1, 34, 9
	li %r11, 32
	lxvd2x 32, %r5, %r11
	li %r11, 48
	lxvd2x 33, %r5, %r11
	vperm %v2, %v0, %v1, %v3
	xxlxor 2, 34, 8
	vperm %v2, %v0, %v1, %v4
	xxlxor 3, 34, 9
	li %r11, 64
	lxvd2x 32, %r5, %r11
	li %r11, 80
	lxvd2x 33, %r5, %r11
	vperm %v2, %v0, %v1, %v3
	xxlxor 4, 34, 8
	vperm %v2, %v0, %v1, %v4
	xxlxor 5, 34, 9
	li %r11, 96
	lxvd2x 32, %r5, %r11
	li %r11, 112
	lxvd2x 33, %r5, %r11
	vperm %v2, %v0, %v1, %v3
	xxlxor 6, 34, 8
	vperm %v2, %v0, %v1, %v4
	xxlxor 7, 34, 9
	li %r11, 32
	lxvd2x 35, %r10, %r11
	li %r11, 48
	lxvd2x 37, %r10, %r11
	li %r11, 64
	lxvd2x 38, %r10, %r11
	li %r11, 80
	lxvd2x 39, %r10, %r11
	li %r11, 96
	lxvd2x 40, %r10, %r11
	li %r11, 112
	lxvd2x 41, %r10, %r11
	li %r11, 128
	lxvd2x 42, %r10, %r11
	li %r11, 144
	lxvd2x 43, %r10, %r11
	li %r11, 160
	lxvd2x 44, %r10, %r11
	li %r11, 176
	lxvd2x 45, %r10, %r11
	li %r11, 192
	lxvd2x 46, %r10, %r11
	li %r11, 208
	lxvd2x 47, %r10, %r11
	li %r11, 224
	lxvd2x 48, %r10, %r11
	li %r11, 240
	lxvd2x 49, %r10, %r11
	li %r11, 256
	lxvd2x 50, %r10, %r11
	li %r11, 272
	lxvd2x 51, %r10, %r11
	xxlor 10, 35, 35
	vspltisw %v4, -4
22:
	li %r6, 6
23:
	ldbrx %r11, %r4, %r9
	add %r4, %r4, %r9
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 8, 33, 33
	xxlxor 32, 0, 8
	vrlw %v1, %v0, %v4
	vsel %v0, %v0, %v16, %v15
	vsel %v1, %v1, %v16, %v15
	vperm %v0, %v5, %v6, %v0
	vperm %v1, %v7, %v8, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v3, %v0, %v4
	vperm %v2, %v13, %v13, %v0
	vperm %v1, %v14, %v14, %v3
	xxlxor 34, 34, 33
	vsel %v0, %v0, %v17, %v15
	vsel %v3, %v3, %v17, %v15
	vperm %v0, %v9, %v10, %v0
	vperm %v3, %v11, %v12, %v3
	xxlxor 32, 32, 35
	vsel %v0, %v0, %v2, %v18
	vrlw %v1, %v0, %v17
	xxlxor 33, 33, 32
	vrlw %v2, %v1, %v15
	xxlxor 34, 34, 32
	vperm %v0, %v2, %v1, %v19
	vperm %v2, %v2, %v2, %v16
	xxlxor 32, 32, 34
	xxlxor 32, 32, 1
	xxlor 1, 0, 0
	xxlor 0, 32, 32
	xxlxor 32, 2, 8
	vrlw %v1, %v0, %v4
	vsel %v0, %v0, %v16, %v15
	vsel %v1, %v1, %v16, %v15
	vperm %v0, %v5, %v6, %v0
	vperm %v1, %v7, %v8, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v3, %v0, %v4
	vperm %v2, %v13, %v13, %v0
	vperm %v1, %v14, %v14, %v3
	xxlxor 34, 34, 33
	vsel %v0, %v0, %v17, %v15
	vsel %v3, %v3, %v17, %v15
	vperm %v0, %v9, %v10, %v0
	vperm %v3, %v11, %v12, %v3
	xxlxor 32, 32, 35
	vsel %v0, %v0, %v2, %v18
	vrlw %v1, %v0, %v17
	xxlxor 33, 33, 32
	vrlw %v2, %v1, %v15
	xxlxor 34, 34, 32
	vperm %v0, %v2, %v1, %v19
	vperm %v2, %v2, %v2, %v16
	xxlxor 32, 32, 34
	xxlxor 32, 32, 3
	xxlor 3, 2, 2
	xxlor 2, 32, 32
	xxlxor 32, 4, 8
	vrlw %v1, %v0, %v4
	vsel %v0, %v0, %v16, %v15
	vsel %v1, %v1, %v16, %v15
	vperm %v0, %v5, %v6, %v0
	vperm %v1, %v7, %v8, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v3, %v0, %v4
	vperm %v2, %v13, %v13, %v0
	vperm %v1, %v14, %v14, %v3
	xxlxor 34, 34, 33
	vsel %v0, %v0, %v17, %v15
	vsel %v3, %v3, %v17, %v15
	vperm %v0, %v9, %v10, %v0
	vperm %v3, %v11, %v12, %v3
	xxlxor 32, 32, 35
	vsel %v0, %v0, %v2, %v18
	vrlw %v1, %v0, %v17
	xxlxor 33, 33, 32
	vrlw %v2, %v1, %v15
	xxlxor 34, 34, 32
	vperm %v0, %v2, %v1, %v19
	vperm %v2, %v2, %v2, %v16
	xxlxor 32, 32, 34
	xxlxor 32, 32, 5
	xxlor 5, 4, 4
	xxlor 4, 32, 32
	xxlxor 32, 6, 8
	vrlw %v1, %v0, %v4
	vsel %v0, %v0, %v16, %v15
	vsel %v1, %v1, %v16, %v15
	vperm %v0, %v5, %v6, %v0
	vperm %v1, %v7, %v8, %v1
	xxlxor 32, 32, 33
	vsbox %v0, %v0
	vrlw %v3, %v0, %v4
	vperm %v2, %v13, %v13, %v0
	vperm %v1, %v14, %v14, %v3
	xxlxor 34, 34, 33
	vsel %v0, %v0, %v17, %v15
	vsel %v3, %v3, %v17, %v15
	vperm %v0, %v9, %v10, %v0
	vperm %v3, %v11, %v12, %v3
	xxlxor 32, 32, 35
	vsel %v0, %v0, %v2, %v18
	vrlw %v1, %v0, %v17
	xxlxor 33, 33, 32
	vrlw %v2, %v1, %v15
	xxlxor 34, 34, 32
	vperm %v0, %v2, %v1, %v19
	vperm %v2, %v2, %v2, %v16
	xxlxor 32, 32, 34
	xxlxor 32, 32, 7
	xxlor 7, 6, 6
	xxlor 6, 32, 32
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	addi %r12, %r12, -64
	cmpldi %cr0, %r12, 0
	bne %cr0, 24f
	b 25f
24:
	ldbrx %r11, %r4, %r9
	add %r4, %r4, %r9
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 8, 33, 33
	ldbrx %r11, %r4, %r9
	add %r4, %r4, %r9
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 9, 33, 33
	vspltisw %v3, 1
	xxland 32, 0, 8
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 0, 0, 32
	xxlor 32, 0, 8
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 0, 0, 32
	xxlor 32, 1, 9
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 1, 1, 32
	xxland 32, 1, 9
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 1, 1, 32
	xxland 32, 2, 8
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 2, 2, 32
	xxlor 32, 2, 8
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 2, 2, 32
	xxlor 32, 3, 9
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 3, 3, 32
	xxland 32, 3, 9
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 3, 3, 32
	xxland 32, 4, 8
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 4, 4, 32
	xxlor 32, 4, 8
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 4, 4, 32
	xxlor 32, 5, 9
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 5, 5, 32
	xxland 32, 5, 9
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 5, 5, 32
	xxland 32, 6, 8
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 6, 6, 32
	xxlor 32, 6, 8
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 6, 6, 32
	xxlor 32, 7, 9
	vsldoi %v0, %v0, %v0, 4
	xxlandc 32, 32, 10
	xxlxor 7, 7, 32
	xxland 32, 7, 9
	vrlw %v0, %v0, %v3
	vsldoi %v0, %v0, %v0, 12
	xxland 32, 32, 10
	xxlxor 7, 7, 32
25:
	cmpldi %cr0, %r12, 0
	bne %cr0, 22b
	li %r6, 0
	ldbrx %r11, %r8, %r6
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 8, 33, 33
	li %r6, 8
	ldbrx %r11, %r8, %r6
	mtvsrd 32, %r11
	vsldoi %v1, %v0, %v0, 8
	vsldoi %v1, %v1, %v0, 8
	xxlor 9, 33, 33
	li %r11, 0
	lxvd2x 35, %r10, %r11
	li %r11, 16
	lxvd2x 36, %r10, %r11
	xxlxor 32, 1, 8
	xxlxor 33, 0, 9
	vperm %v2, %v0, %v1, %v3
	li %r11, 0
	stxvd2x 34, %r5, %r11
	vperm %v2, %v0, %v1, %v4
	li %r11, 16
	stxvd2x 34, %r5, %r11
	xxlxor 32, 3, 8
	xxlxor 33, 2, 9
	vperm %v2, %v0, %v1, %v3
	li %r11, 32
	stxvd2x 34, %r5, %r11
	vperm %v2, %v0, %v1, %v4
	li %r11, 48
	stxvd2x 34, %r5, %r11
	xxlxor 32, 5, 8
	xxlxor 33, 4, 9
	vperm %v2, %v0, %v1, %v3
	li %r11, 64
	stxvd2x 34, %r5, %r11
	vperm %v2, %v0, %v1, %v4
	li %r11, 80
	stxvd2x 34, %r5, %r11
	xxlxor 32, 7, 8
	xxlxor 33, 6, 9
	vperm %v2, %v0, %v1, %v3
	li %r11, 96
	stxvd2x 34, %r5, %r11
	vperm %v2, %v0, %v1, %v4
	li %r11, 112
	stxvd2x 34, %r5, %r11
	blr

// The functions of `src/seed.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_expand_key:
	mflr %r6
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_SEED_PPC64LE_AFFINE}
	mtlr %r6
	li %r11, 32
	lxvd2x 37, %r10, %r11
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
	li %r9, 0
	ldbrx %r6, %r3, %r9
	li %r9, 8
	ldbrx %r7, %r3, %r9
	lis %r8, -25033
	ori %r8, %r8, 31161
	li %r9, 8
20:
	rldicl %r10, %r6, 32, 32
	rldicl %r11, %r7, 32, 32
	add %r10, %r10, %r11
	subf %r10, %r8, %r10
	rlwinm %r10, %r10, 0, 0, 31
	subf %r11, %r7, %r6
	add %r11, %r11, %r8
	rldicr %r11, %r11, 32, 31
	or %r10, %r10, %r11
	rlwinm %r8, %r8, 1, 0, 31
	mtvsrd 32, %r10
	rldicl %r6, %r6, 56, 0
	rldicl %r10, %r6, 32, 32
	rldicl %r11, %r7, 32, 32
	add %r10, %r10, %r11
	subf %r10, %r8, %r10
	rlwinm %r10, %r10, 0, 0, 31
	subf %r11, %r7, %r6
	add %r11, %r11, %r8
	rldicr %r11, %r11, 32, 31
	or %r10, %r10, %r11
	rlwinm %r8, %r8, 1, 0, 31
	mtvsrd 33, %r10
	rldicl %r7, %r7, 8, 0
	vperm %v0, %v0, %v1, %v5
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
	li %r11, 0
	stxvd2x 32, %r4, %r11
	addi %r4, %r4, 16
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	li %r4, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v5, %v5, %v5
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	blr

vg_seed_ecb_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -288(%r1)
	addi %r6, %r1, 32
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	li %r7, 0
	bl {vg_seed_blocks}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	addi %r1, %r1, 288
	mflr %r4
	stdu %r1, -352(%r1)
	li %r5, 320
	bl {vg_clear_all}
	addi %r1, %r1, 352
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr

vg_seed_ecb_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -288(%r1)
	addi %r6, %r1, 32
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	li %r7, 120
	bl {vg_seed_blocks}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	addi %r1, %r1, 288
	mflr %r4
	stdu %r1, -352(%r1)
	li %r5, 320
	bl {vg_clear_all}
	addi %r1, %r1, 352
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr

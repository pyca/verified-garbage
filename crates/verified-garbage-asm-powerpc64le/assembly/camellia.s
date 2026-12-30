// The functions of `src/camellia.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_expand_key:
	li %r11, 0
	ldbrx %r6, %r3, %r11
	li %r11, 8
	ldbrx %r7, %r3, %r11
	addi %r12, %r4, -16
	cmpldi %cr0, %r12, 0
	beq %cr0, 20f
	li %r11, 16
	ldbrx %r8, %r3, %r11
	addi %r12, %r4, -24
	cmpldi %cr0, %r12, 0
	beq %cr0, 22f
	li %r11, 24
	ldbrx %r9, %r3, %r11
	b 23f
22:
	li %r9, 0
	addi %r9, %r9, -1
	xor %r9, %r9, %r8
23:
	b 21f
20:
	li %r8, 0
	li %r9, 0
21:
	mtvsrd 32, %r6
	xxlor 2, 32, 32
	mtvsrd 32, %r7
	xxlor 3, 32, 32
	mtvsrd 32, %r8
	xxlor 4, 32, 32
	mtvsrd 32, %r9
	xxlor 5, 32, 32
	xxlxor 0, 2, 4
	xxlxor 1, 3, 5
	mflr %r0
	bcl 20, 31, 2f
2:
	mflr %r10
	addis %r10, %r10, ({VG_CAMELLIA_PPC64LE_AFFINE}
	addi %r10, %r10, ({VG_CAMELLIA_PPC64LE_AFFINE}
	mtlr %r0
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
	li %r3, 288
	li %r12, 3
24:
	li %r11, 2
25:
	lxvd2x 32, %r10, %r3
	xxlor 8, 32, 32
	addi %r3, %r3, 16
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
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 25b
	xxlor 6, 11, 11
	xxlor 7, 12, 12
	xxlor 11, 0, 0
	xxlor 12, 1, 1
	xxlxor 0, 0, 2
	xxlxor 1, 1, 3
	xxlor 2, 4, 4
	xxlor 3, 5, 5
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 24b
	xxlor 32, 6, 6
	mfvsrd %r10, 32
	xxlor 32, 7, 7
	mfvsrd %r11, 32
	xxlor 32, 11, 11
	mfvsrd %r3, 32
	xxlor 32, 12, 12
	mfvsrd %r12, 32
	addi %r4, %r4, -16
	cmpldi %cr0, %r4, 0
	beq %cr0, 26f
	or %r4, %r6, %r6
	li %r0, 0
	stdbrx %r4, %r5, %r0
	or %r4, %r7, %r7
	li %r0, 8
	stdbrx %r4, %r5, %r0
	or %r4, %r3, %r3
	li %r0, 16
	stdbrx %r4, %r5, %r0
	or %r4, %r12, %r12
	li %r0, 24
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r8, 15, 48
	rldicl %r0, %r9, 15, 49
	or %r4, %r4, %r0
	li %r0, 32
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r9, 15, 48
	rldicl %r0, %r8, 15, 49
	or %r4, %r4, %r0
	li %r0, 40
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 15, 48
	rldicl %r0, %r11, 15, 49
	or %r4, %r4, %r0
	li %r0, 48
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 15, 48
	rldicl %r0, %r10, 15, 49
	or %r4, %r4, %r0
	li %r0, 56
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r8, 30, 33
	rldicl %r0, %r9, 30, 34
	or %r4, %r4, %r0
	li %r0, 64
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r9, 30, 33
	rldicl %r0, %r8, 30, 34
	or %r4, %r4, %r0
	li %r0, 72
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r3, 30, 33
	rldicl %r0, %r12, 30, 34
	or %r4, %r4, %r0
	li %r0, 80
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r12, 30, 33
	rldicl %r0, %r3, 30, 34
	or %r4, %r4, %r0
	li %r0, 88
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 45, 18
	rldicl %r0, %r7, 45, 19
	or %r4, %r4, %r0
	li %r0, 96
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 45, 18
	rldicl %r0, %r6, 45, 19
	or %r4, %r4, %r0
	li %r0, 104
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 45, 18
	rldicl %r0, %r11, 45, 19
	or %r4, %r4, %r0
	li %r0, 112
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 45, 18
	rldicl %r0, %r10, 45, 19
	or %r4, %r4, %r0
	li %r0, 120
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 60, 3
	rldicl %r0, %r7, 60, 4
	or %r4, %r4, %r0
	li %r0, 128
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 60, 3
	rldicl %r0, %r6, 60, 4
	or %r4, %r4, %r0
	li %r0, 136
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r8, 60, 3
	rldicl %r0, %r9, 60, 4
	or %r4, %r4, %r0
	li %r0, 144
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r9, 60, 3
	rldicl %r0, %r8, 60, 4
	or %r4, %r4, %r0
	li %r0, 152
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r3, 60, 3
	rldicl %r0, %r12, 60, 4
	or %r4, %r4, %r0
	li %r0, 160
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r12, 60, 3
	rldicl %r0, %r3, 60, 4
	or %r4, %r4, %r0
	li %r0, 168
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 13, 50
	rldicl %r0, %r6, 13, 51
	or %r4, %r4, %r0
	li %r0, 176
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 13, 50
	rldicl %r0, %r7, 13, 51
	or %r4, %r4, %r0
	li %r0, 184
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 13, 50
	rldicl %r0, %r10, 13, 51
	or %r4, %r4, %r0
	li %r0, 192
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 13, 50
	rldicl %r0, %r11, 13, 51
	or %r4, %r4, %r0
	li %r0, 200
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r9, 30, 33
	rldicl %r0, %r8, 30, 34
	or %r4, %r4, %r0
	li %r0, 208
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r8, 30, 33
	rldicl %r0, %r9, 30, 34
	or %r4, %r4, %r0
	li %r0, 216
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 30, 33
	rldicl %r0, %r10, 30, 34
	or %r4, %r4, %r0
	li %r0, 224
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 30, 33
	rldicl %r0, %r11, 30, 34
	or %r4, %r4, %r0
	li %r0, 232
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 47, 16
	rldicl %r0, %r6, 47, 17
	or %r4, %r4, %r0
	li %r0, 240
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 47, 16
	rldicl %r0, %r7, 47, 17
	or %r4, %r4, %r0
	li %r0, 248
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r12, 47, 16
	rldicl %r0, %r3, 47, 17
	or %r4, %r4, %r0
	li %r0, 256
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r3, 47, 16
	rldicl %r0, %r12, 47, 17
	or %r4, %r4, %r0
	li %r0, 264
	stdbrx %r4, %r5, %r0
	b 27f
26:
	or %r4, %r6, %r6
	li %r0, 0
	stdbrx %r4, %r5, %r0
	or %r4, %r7, %r7
	li %r0, 8
	stdbrx %r4, %r5, %r0
	or %r4, %r10, %r10
	li %r0, 16
	stdbrx %r4, %r5, %r0
	or %r4, %r11, %r11
	li %r0, 24
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 15, 48
	rldicl %r0, %r7, 15, 49
	or %r4, %r4, %r0
	li %r0, 32
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 15, 48
	rldicl %r0, %r6, 15, 49
	or %r4, %r4, %r0
	li %r0, 40
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 15, 48
	rldicl %r0, %r11, 15, 49
	or %r4, %r4, %r0
	li %r0, 48
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 15, 48
	rldicl %r0, %r10, 15, 49
	or %r4, %r4, %r0
	li %r0, 56
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 30, 33
	rldicl %r0, %r11, 30, 34
	or %r4, %r4, %r0
	li %r0, 64
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 30, 33
	rldicl %r0, %r10, 30, 34
	or %r4, %r4, %r0
	li %r0, 72
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 45, 18
	rldicl %r0, %r7, 45, 19
	or %r4, %r4, %r0
	li %r0, 80
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 45, 18
	rldicl %r0, %r6, 45, 19
	or %r4, %r4, %r0
	li %r0, 88
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 45, 18
	rldicl %r0, %r11, 45, 19
	or %r4, %r4, %r0
	li %r0, 96
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 60, 3
	rldicl %r0, %r6, 60, 4
	or %r4, %r4, %r0
	li %r0, 104
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 60, 3
	rldicl %r0, %r11, 60, 4
	or %r4, %r4, %r0
	li %r0, 112
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 60, 3
	rldicl %r0, %r10, 60, 4
	or %r4, %r4, %r0
	li %r0, 120
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 13, 50
	rldicl %r0, %r6, 13, 51
	or %r4, %r4, %r0
	li %r0, 128
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 13, 50
	rldicl %r0, %r7, 13, 51
	or %r4, %r4, %r0
	li %r0, 136
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 30, 33
	rldicl %r0, %r6, 30, 34
	or %r4, %r4, %r0
	li %r0, 144
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 30, 33
	rldicl %r0, %r7, 30, 34
	or %r4, %r4, %r0
	li %r0, 152
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 30, 33
	rldicl %r0, %r10, 30, 34
	or %r4, %r4, %r0
	li %r0, 160
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 30, 33
	rldicl %r0, %r11, 30, 34
	or %r4, %r4, %r0
	li %r0, 168
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r7, 47, 16
	rldicl %r0, %r6, 47, 17
	or %r4, %r4, %r0
	li %r0, 176
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r6, 47, 16
	rldicl %r0, %r7, 47, 17
	or %r4, %r4, %r0
	li %r0, 184
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r11, 47, 16
	rldicl %r0, %r10, 47, 17
	or %r4, %r4, %r0
	li %r0, 192
	stdbrx %r4, %r5, %r0
	rldicr %r4, %r10, 47, 16
	rldicl %r0, %r11, 47, 17
	or %r4, %r4, %r0
	li %r0, 200
	stdbrx %r4, %r5, %r0
27:
	li %r0, 0
	li %r3, 0
	li %r4, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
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
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	blr

vg_camellia_ecb_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -64(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 0(%r7)
	std %r28, 8(%r7)
	std %r30, 16(%r7)
	std %r31, 24(%r7)
	or %r28, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r7, %r7
	rldicl %r4, %r30, 61, 3
	cmpldi %cr0, %r4, 0
	beq %cr0, 20f
21:
	li %r4, 0
	bl {vg_camellia_crypt8}
	addi %r5, %r5, 128
	addi %r30, %r30, -8
	rldicl %r4, %r30, 61, 3
	cmpldi %cr0, %r4, 0
	bne %cr0, 21b
20:
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	li %r4, 0
	bl {vg_camellia_crypt1}
	addi %r5, %r5, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	ld %r28, 8(%r31)
	ld %r30, 16(%r31)
	ld %r0, 0(%r31)
	ld %r31, 24(%r31)
	mtlr %r0
	addi %r12, %r1, 32
	li %r0, 0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	addi %r1, %r1, 64
	li %r0, 0
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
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
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	addi %r1, %r1, 32
	blr

vg_camellia_ecb_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -64(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 0(%r7)
	std %r28, 8(%r7)
	std %r30, 16(%r7)
	std %r31, 24(%r7)
	or %r28, %r4, %r4
	or %r30, %r6, %r6
	or %r31, %r7, %r7
	rldicl %r4, %r30, 61, 3
	cmpldi %cr0, %r4, 0
	beq %cr0, 20f
21:
	li %r4, 1
	bl {vg_camellia_crypt8}
	addi %r5, %r5, 128
	addi %r30, %r30, -8
	rldicl %r4, %r30, 61, 3
	cmpldi %cr0, %r4, 0
	bne %cr0, 21b
20:
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
23:
	li %r4, 1
	bl {vg_camellia_crypt1}
	addi %r5, %r5, 16
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 23b
22:
	ld %r28, 8(%r31)
	ld %r30, 16(%r31)
	ld %r0, 0(%r31)
	ld %r31, 24(%r31)
	mtlr %r0
	addi %r12, %r1, 32
	li %r0, 0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	addi %r1, %r1, 64
	li %r0, 0
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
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
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	addi %r1, %r1, 32
	blr

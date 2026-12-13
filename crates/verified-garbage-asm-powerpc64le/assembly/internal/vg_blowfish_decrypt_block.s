// The functions of `src/internal/vg_blowfish_decrypt_block.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_decrypt_block:
	li %r0, 0
	addi %r8, %r3, 4160
20:
	lwz %r12, 4(%r8)
	xor %r4, %r4, %r12
	rldicr %r9, %r4, 32, 31
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 0
	li %r11, 16
	li %r14, 256
	li %r9, 272
21:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -256
	cmpldi %cr0, %r12, 0
	bne %cr0, 21b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	or %r7, %r10, %r10
	rldicr %r9, %r4, 40, 23
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 1024
	li %r11, 16
	li %r14, 256
	li %r9, 272
22:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -1280
	cmpldi %cr0, %r12, 0
	bne %cr0, 22b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	rldicr %r9, %r4, 48, 15
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 2048
	li %r11, 16
	li %r14, 256
	li %r9, 272
23:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -2304
	cmpldi %cr0, %r12, 0
	bne %cr0, 23b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	xor %r7, %r7, %r10
	rldicr %r9, %r4, 56, 7
	rldicl %r9, %r9, 8, 56
	vxor %v0, %v0, %v0
	li %r12, 7
	xor %r12, %r9, %r12
	rldicr %r12, %r12, 56, 7
	mtvsrd 33, %r12
	vperm %v1, %v1, %v1, %v0
	rldicl %r12, %r9, 59, 5
	rldicr %r12, %r12, 56, 7
	mtvsrd 34, %r12
	vperm %v2, %v2, %v2, %v0
	li %r12, 255
	rldicr %r12, %r12, 56, 7
	mtvsrd 35, %r12
	addi %r15, %r3, 3072
	li %r11, 16
	li %r14, 256
	li %r9, 272
24:
	vperm %v4, %v3, %v3, %v2
	vsldoi %v3, %v0, %v3, 15
	lxvd2x 37, %r15, %r0
	vsel %v6, %v6, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v7, %v7, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v8, %v8, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v9, %v9, %v5, %v4
	addi %r15, %r15, 512
	lxvd2x 37, %r15, %r0
	vsel %v10, %v10, %v5, %v4
	lxvd2x 37, %r15, %r11
	vsel %v11, %v11, %v5, %v4
	lxvd2x 37, %r15, %r14
	vsel %v12, %v12, %v5, %v4
	lxvd2x 37, %r15, %r9
	vsel %v13, %v13, %v5, %v4
	addi %r15, %r15, -480
	subf %r12, %r3, %r15
	addi %r12, %r12, -3328
	cmpldi %cr0, %r12, 0
	bne %cr0, 24b
	vperm %v14, %v6, %v7, %v1
	vperm %v15, %v8, %v9, %v1
	vperm %v16, %v10, %v11, %v1
	vperm %v17, %v12, %v13, %v1
	mfvsrd %r10, 46
	rldicl %r10, %r10, 8, 56
	mfvsrd %r12, 47
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r10, %r10, %r12
	mfvsrd %r12, 48
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 16, 47
	or %r10, %r10, %r12
	mfvsrd %r12, 49
	rldicl %r12, %r12, 8, 56
	rldicr %r12, %r12, 24, 39
	or %r10, %r10, %r12
	add %r7, %r7, %r10
	xor %r5, %r5, %r7
	or %r12, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r12, %r12
	addi %r8, %r8, -4
	subf %r12, %r3, %r8
	addi %r12, %r12, -4096
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	lwz %r12, 4(%r8)
	xor %r12, %r4, %r12
	lwz %r4, 0(%r8)
	xor %r4, %r4, %r5
	or %r5, %r12, %r12
	blr

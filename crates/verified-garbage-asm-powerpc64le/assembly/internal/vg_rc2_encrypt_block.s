// The functions of `src/internal/vg_rc2_encrypt_block.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_encrypt_block:
	ld %r11, 0(%r4)
	rldicr %r6, %r11, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r7, %r11, 32, 31
	rldicl %r7, %r7, 16, 48
	rldicr %r8, %r11, 16, 47
	rldicl %r8, %r8, 16, 48
	rldicl %r9, %r11, 16, 48
	addi %r5, %r3, 0
20:
	and %r10, %r9, %r8
	and %r11, %r9, %r7
	xor %r11, %r7, %r11
	lwz %r12, 0(%r5)
	add %r6, %r6, %r12
	add %r6, %r6, %r10
	add %r6, %r6, %r11
	rldicr %r6, %r6, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r6, 1, 62
	rldicl %r6, %r6, 49, 15
	or %r6, %r6, %r0
	rldicr %r6, %r6, 48, 15
	rldicl %r6, %r6, 16, 48
	and %r10, %r6, %r9
	and %r11, %r6, %r8
	xor %r11, %r8, %r11
	lwz %r12, 2(%r5)
	add %r7, %r7, %r12
	add %r7, %r7, %r10
	add %r7, %r7, %r11
	rldicr %r7, %r7, 48, 15
	rldicl %r7, %r7, 16, 48
	rldicr %r0, %r7, 2, 61
	rldicl %r7, %r7, 50, 14
	or %r7, %r7, %r0
	rldicr %r7, %r7, 48, 15
	rldicl %r7, %r7, 16, 48
	and %r10, %r7, %r6
	and %r11, %r7, %r9
	xor %r11, %r9, %r11
	lwz %r12, 4(%r5)
	add %r8, %r8, %r12
	add %r8, %r8, %r10
	add %r8, %r8, %r11
	rldicr %r8, %r8, 48, 15
	rldicl %r8, %r8, 16, 48
	rldicr %r0, %r8, 3, 60
	rldicl %r8, %r8, 51, 13
	or %r8, %r8, %r0
	rldicr %r8, %r8, 48, 15
	rldicl %r8, %r8, 16, 48
	and %r10, %r8, %r7
	and %r11, %r8, %r6
	xor %r11, %r6, %r11
	lwz %r12, 4(%r5)
	rlwinm %r12, %r12, 16, 16, 31
	add %r9, %r9, %r12
	add %r9, %r9, %r10
	add %r9, %r9, %r11
	rldicr %r9, %r9, 48, 15
	rldicl %r9, %r9, 16, 48
	rldicr %r0, %r9, 5, 58
	rldicl %r9, %r9, 53, 11
	or %r9, %r9, %r0
	rldicr %r9, %r9, 48, 15
	rldicl %r9, %r9, 16, 48
	subf %r11, %r3, %r5
	addi %r12, %r11, -32
	addi %r11, %r11, -80
	mulld %r11, %r11, %r12
	cmpldi %cr0, %r11, 0
	beq %cr0, 21f
	b 22f
21:
	rldicr %r10, %r9, 58, 5
	rldicl %r10, %r10, 7, 57
	li %r0, 7
	xor %r12, %r10, %r0
	rldicr %r12, %r12, 56, 7
	addi %r11, %r10, 1
	xor %r11, %r11, %r0
	rldicr %r11, %r11, 56, 7
	rldicl %r11, %r11, 56, 8
	or %r12, %r12, %r11
	mtvsrd 32, %r12
	rldicr %r12, %r10, 58, 5
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 33, %r12
	rldicr %r12, %r10, 57, 6
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 34, %r12
	li %r0, 0
	li %r12, 16
	or %r11, %r3, %r3
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v6, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v7, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v8, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v9, %v4, %v5, %v0
	addi %r11, %r11, 32
	vsel %v6, %v6, %v7, %v1
	vsel %v8, %v8, %v9, %v1
	vsel %v6, %v6, %v8, %v2
	mfvsrd %r11, 38
	rldicr %r12, %r11, 8, 55
	rldicl %r12, %r12, 8, 56
	rldicl %r11, %r11, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r11, %r11, %r12
	add %r6, %r6, %r11
	rldicr %r6, %r6, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r10, %r6, 58, 5
	rldicl %r10, %r10, 7, 57
	li %r0, 7
	xor %r12, %r10, %r0
	rldicr %r12, %r12, 56, 7
	addi %r11, %r10, 1
	xor %r11, %r11, %r0
	rldicr %r11, %r11, 56, 7
	rldicl %r11, %r11, 56, 8
	or %r12, %r12, %r11
	mtvsrd 32, %r12
	rldicr %r12, %r10, 58, 5
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 33, %r12
	rldicr %r12, %r10, 57, 6
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 34, %r12
	li %r0, 0
	li %r12, 16
	or %r11, %r3, %r3
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v6, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v7, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v8, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v9, %v4, %v5, %v0
	addi %r11, %r11, 32
	vsel %v6, %v6, %v7, %v1
	vsel %v8, %v8, %v9, %v1
	vsel %v6, %v6, %v8, %v2
	mfvsrd %r11, 38
	rldicr %r12, %r11, 8, 55
	rldicl %r12, %r12, 8, 56
	rldicl %r11, %r11, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r11, %r11, %r12
	add %r7, %r7, %r11
	rldicr %r7, %r7, 48, 15
	rldicl %r7, %r7, 16, 48
	rldicr %r10, %r7, 58, 5
	rldicl %r10, %r10, 7, 57
	li %r0, 7
	xor %r12, %r10, %r0
	rldicr %r12, %r12, 56, 7
	addi %r11, %r10, 1
	xor %r11, %r11, %r0
	rldicr %r11, %r11, 56, 7
	rldicl %r11, %r11, 56, 8
	or %r12, %r12, %r11
	mtvsrd 32, %r12
	rldicr %r12, %r10, 58, 5
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 33, %r12
	rldicr %r12, %r10, 57, 6
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 34, %r12
	li %r0, 0
	li %r12, 16
	or %r11, %r3, %r3
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v6, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v7, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v8, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v9, %v4, %v5, %v0
	addi %r11, %r11, 32
	vsel %v6, %v6, %v7, %v1
	vsel %v8, %v8, %v9, %v1
	vsel %v6, %v6, %v8, %v2
	mfvsrd %r11, 38
	rldicr %r12, %r11, 8, 55
	rldicl %r12, %r12, 8, 56
	rldicl %r11, %r11, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r11, %r11, %r12
	add %r8, %r8, %r11
	rldicr %r8, %r8, 48, 15
	rldicl %r8, %r8, 16, 48
	rldicr %r10, %r8, 58, 5
	rldicl %r10, %r10, 7, 57
	li %r0, 7
	xor %r12, %r10, %r0
	rldicr %r12, %r12, 56, 7
	addi %r11, %r10, 1
	xor %r11, %r11, %r0
	rldicr %r11, %r11, 56, 7
	rldicl %r11, %r11, 56, 8
	or %r12, %r12, %r11
	mtvsrd 32, %r12
	rldicr %r12, %r10, 58, 5
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 33, %r12
	rldicr %r12, %r10, 57, 6
	rldicl %r12, %r12, 1, 63
	li %r0, 0
	subf %r12, %r12, %r0
	mtvsrd 34, %r12
	li %r0, 0
	li %r12, 16
	or %r11, %r3, %r3
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v6, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v7, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v8, %v4, %v5, %v0
	addi %r11, %r11, 32
	lxvd2x 36, %r11, %r0
	lxvd2x 37, %r11, %r12
	vperm %v9, %v4, %v5, %v0
	addi %r11, %r11, 32
	vsel %v6, %v6, %v7, %v1
	vsel %v8, %v8, %v9, %v1
	vsel %v6, %v6, %v8, %v2
	mfvsrd %r11, 38
	rldicr %r12, %r11, 8, 55
	rldicl %r12, %r12, 8, 56
	rldicl %r11, %r11, 8, 56
	rldicr %r12, %r12, 8, 55
	or %r11, %r11, %r12
	add %r9, %r9, %r11
	rldicr %r9, %r9, 48, 15
	rldicl %r9, %r9, 16, 48
22:
	subf %r11, %r3, %r5
	addi %r11, %r11, -120
	addi %r5, %r5, 8
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
	rldicr %r11, %r7, 16, 47
	or %r11, %r11, %r6
	rldicr %r12, %r8, 32, 31
	or %r11, %r11, %r12
	rldicr %r12, %r9, 48, 15
	or %r11, %r11, %r12
	std %r11, 0(%r4)
	blr

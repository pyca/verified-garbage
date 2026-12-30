// The functions of `src/internal/vg_idea_crypt_block.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_crypt_block:
	li %r0, 0
	ori %r0, %r0, 65535
	lbz %r6, 0(%r4)
	rldicr %r6, %r6, 8, 55
	lbz %r11, 1(%r4)
	or %r6, %r6, %r11
	lbz %r7, 2(%r4)
	rldicr %r7, %r7, 8, 55
	lbz %r11, 3(%r4)
	or %r7, %r7, %r11
	lbz %r8, 4(%r4)
	rldicr %r8, %r8, 8, 55
	lbz %r11, 5(%r4)
	or %r8, %r8, %r11
	lbz %r9, 6(%r4)
	rldicr %r9, %r9, 8, 55
	lbz %r11, 7(%r4)
	or %r9, %r9, %r11
	li %r5, 8
20:
	or %r11, %r6, %r6
	lwz %r12, 0(%r3)
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r6, %r12, %r12
	or %r11, %r9, %r9
	lwz %r12, 6(%r3)
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r9, %r12, %r12
	lwz %r12, 2(%r3)
	add %r7, %r7, %r12
	and %r7, %r7, %r0
	lwz %r12, 4(%r3)
	add %r8, %r8, %r12
	and %r8, %r8, %r0
	xor %r11, %r6, %r8
	lwz %r12, 8(%r3)
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r10, %r12, %r12
	xor %r11, %r7, %r9
	add %r11, %r11, %r10
	lwz %r12, 10(%r3)
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	add %r10, %r10, %r12
	and %r10, %r10, %r0
	xor %r6, %r6, %r12
	xor %r8, %r8, %r12
	xor %r7, %r7, %r10
	xor %r9, %r9, %r10
	or %r11, %r7, %r7
	or %r7, %r8, %r8
	or %r8, %r11, %r11
	addi %r3, %r3, 12
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	or %r11, %r6, %r6
	lwz %r12, 0(%r3)
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r6, %r12, %r12
	or %r11, %r9, %r9
	lwz %r12, 4(%r3)
	rldicl %r12, %r12, 48, 16
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r9, %r12, %r12
	lwz %r12, 2(%r3)
	add %r8, %r8, %r12
	and %r8, %r8, %r0
	lwz %r12, 4(%r3)
	add %r7, %r7, %r12
	and %r7, %r7, %r0
	stb %r6, 1(%r4)
	rldicl %r11, %r6, 56, 8
	stb %r11, 0(%r4)
	stb %r8, 3(%r4)
	rldicl %r11, %r8, 56, 8
	stb %r11, 2(%r4)
	stb %r7, 5(%r4)
	rldicl %r11, %r7, 56, 8
	stb %r11, 4(%r4)
	stb %r9, 7(%r4)
	rldicl %r11, %r9, 56, 8
	stb %r11, 6(%r4)
	addi %r3, %r3, -96
	blr

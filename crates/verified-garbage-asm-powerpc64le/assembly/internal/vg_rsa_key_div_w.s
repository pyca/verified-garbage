// The functions of `src/internal/vg_rsa_key_div_w.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_key_div_w:
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 1
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
20:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
21:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 21b
	li %r10, 2
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 3
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
22:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 22b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
23:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 23b
	std %r18, 16(%r9)
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 4
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
24:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
25:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
26:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 26b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 24b
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
	blr

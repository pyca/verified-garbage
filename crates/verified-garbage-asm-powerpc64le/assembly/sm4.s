// The functions of `src/sm4.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_expand_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -432(%r1)
	addi %r5, %r1, 32
	mflr %r0
	std %r0, 384(%r5)
	bl {vg_sm4_expand_key_core}
	ld %r0, 384(%r5)
	mtlr %r0
	addi %r1, %r1, 432
	mflr %r4
	stdu %r1, -480(%r1)
	li %r5, 448
	bl {vg_clear_all}
	addi %r1, %r1, 480
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr

vg_sm4_ecb_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -448(%r1)
	addi %r6, %r1, 32
	mflr %r0
	std %r0, 400(%r6)
	std %r30, 384(%r6)
	std %r31, 392(%r6)
	or %r7, %r6, %r6
	or %r31, %r4, %r4
	or %r30, %r5, %r5
	li %r4, 0
	or %r5, %r7, %r7
	li %r6, 48
	bl {vg_sm4_prepare_keys}
	or %r5, %r30, %r30
	or %r8, %r7, %r7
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
	or %r6, %r31, %r31
	addi %r10, %r8, 0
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
	li %r4, 48
	bl {vg_sm4_crypt_prepared}
	or %r8, %r7, %r7
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 25f
	or %r12, %r5, %r5
	b 26f
25:
	li %r12, 16
26:
	addi %r6, %r8, 0
	or %r10, %r31, %r31
	or %r3, %r12, %r12
27:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 27b
	subf %r5, %r12, %r5
	addi %r31, %r31, 256
	cmpldi %cr0, %r5, 0
	bne %cr0, 21b
20:
	ld %r30, 384(%r7)
	ld %r0, 400(%r7)
	mtlr %r0
	ld %r31, 392(%r7)
	addi %r1, %r1, 448
	mflr %r4
	stdu %r1, -480(%r1)
	li %r5, 448
	bl {vg_clear_all}
	addi %r1, %r1, 480
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr

vg_sm4_ecb_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -448(%r1)
	addi %r6, %r1, 32
	mflr %r0
	std %r0, 400(%r6)
	std %r30, 384(%r6)
	std %r31, 392(%r6)
	or %r7, %r6, %r6
	or %r31, %r4, %r4
	or %r30, %r5, %r5
	li %r4, 1
	or %r5, %r7, %r7
	li %r6, 48
	bl {vg_sm4_prepare_keys}
	or %r5, %r30, %r30
	or %r8, %r7, %r7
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
	or %r6, %r31, %r31
	addi %r10, %r8, 0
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
	li %r4, 48
	bl {vg_sm4_crypt_prepared}
	or %r8, %r7, %r7
	rldicl %r9, %r5, 60, 4
	cmpldi %cr0, %r9, 0
	bne %cr0, 25f
	or %r12, %r5, %r5
	b 26f
25:
	li %r12, 16
26:
	addi %r6, %r8, 0
	or %r10, %r31, %r31
	or %r3, %r12, %r12
27:
	ld %r9, 0(%r6)
	std %r9, 0(%r10)
	ld %r9, 8(%r6)
	std %r9, 8(%r10)
	addi %r6, %r6, 16
	addi %r10, %r10, 16
	addi %r3, %r3, -1
	cmpldi %cr0, %r3, 0
	bne %cr0, 27b
	subf %r5, %r12, %r5
	addi %r31, %r31, 256
	cmpldi %cr0, %r5, 0
	bne %cr0, 21b
20:
	ld %r30, 384(%r7)
	ld %r0, 400(%r7)
	mtlr %r0
	ld %r31, 392(%r7)
	addi %r1, %r1, 448
	mflr %r4
	stdu %r1, -480(%r1)
	li %r5, 448
	bl {vg_clear_all}
	addi %r1, %r1, 480
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr

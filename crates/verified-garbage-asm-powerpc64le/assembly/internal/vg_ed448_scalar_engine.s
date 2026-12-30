// The functions of `src/internal/vg_ed448_scalar_engine.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_scalar_engine:
	li %r4, 0
	li %r5, 0
	li %r7, 0
	li %r8, 0
	li %r10, 0
	li %r11, 0
	lis %r28, -9081
	ori %r28, %r28, 15725
	rldicr %r28, %r28, 32, 31
	oris %r28, %r28, 21671
	ori %r28, %r28, 47885
	lis %r29, -8557
	ori %r29, %r29, 15757
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 29242
	ori %r29, %r29, 28842
	lis %r30, 15281
	ori %r30, %r30, 9398
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 20777
	ori %r30, %r30, 51567
	lis %r31, 0
	ori %r31, %r31, 0
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 33589
	ori %r31, %r31, 56342
20:
	addi %r15, %r15, -8
	add %r18, %r14, %r15
	ld %r19, 0(%r18)
	rldicl %r12, %r10, 2, 62
	rldicr %r11, %r11, 2, 61
	or %r12, %r12, %r11
	rldicr %r11, %r10, 2, 61
	rldicl %r11, %r11, 62, 2
	addi %r10, %r8, 0
	addi %r8, %r7, 0
	addi %r7, %r5, 0
	addi %r5, %r4, 0
	addi %r4, %r3, 0
	addi %r3, %r19, 0
	mulld %r18, %r12, %r28
	addc %r3, %r3, %r18
	mulld %r18, %r12, %r29
	adde %r4, %r4, %r18
	mulld %r18, %r12, %r30
	adde %r5, %r5, %r18
	mulld %r18, %r12, %r31
	adde %r7, %r7, %r18
	addze %r8, %r8
	addze %r10, %r10
	addze %r11, %r11
	mulhdu %r18, %r12, %r28
	addc %r4, %r4, %r18
	mulhdu %r18, %r12, %r29
	adde %r5, %r5, %r18
	mulhdu %r18, %r12, %r30
	adde %r7, %r7, %r18
	mulhdu %r18, %r12, %r31
	adde %r8, %r8, %r18
	addze %r10, %r10
	addze %r11, %r11
	addc %r3, %r3, %r28
	adde %r4, %r4, %r29
	adde %r5, %r5, %r30
	adde %r7, %r7, %r31
	addze %r8, %r8
	addze %r10, %r10
	addze %r11, %r11
	rldicl %r12, %r11, 2, 62
	addi %r12, %r12, -1
	rldicr %r11, %r11, 2, 61
	rldicl %r11, %r11, 62, 2
	and %r18, %r28, %r12
	subfc %r3, %r18, %r3
	and %r18, %r29, %r12
	subfe %r4, %r18, %r4
	and %r18, %r30, %r12
	subfe %r5, %r18, %r5
	and %r18, %r31, %r12
	subfe %r7, %r18, %r7
	li %r18, 0
	subfe %r8, %r18, %r8
	subfe %r10, %r18, %r10
	subfe %r11, %r18, %r11
	cmpldi %cr0, %r15, 0
	bne %cr0, 20b
	std %r3, 0(%r6)
	std %r4, 8(%r6)
	std %r5, 16(%r6)
	std %r7, 24(%r6)
	std %r8, 32(%r6)
	std %r10, 40(%r6)
	std %r11, 48(%r6)
	blr

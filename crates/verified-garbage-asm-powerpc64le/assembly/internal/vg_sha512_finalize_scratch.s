// The functions of `src/internal/vg_sha512_finalize_scratch.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha512_finalize_scratch:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	std %r26, 176(%r6)
	std %r27, 184(%r6)
	std %r28, 192(%r6)
	std %r29, 200(%r6)
	std %r30, 208(%r6)
	std %r31, 216(%r6)
	addi %r26, %r3, 0
	addi %r27, %r6, 0
	addi %r28, %r5, 0
	addi %r29, %r4, 0
	li %r8, 127
	and %r30, %r29, %r8
	li %r8, 128
	add %r11, %r26, %r30
	stb %r8, 64(%r11)
	addi %r30, %r30, 1
	addi %r31, %r30, 15
	rldicl %r31, %r31, 57, 7
20:
	li %r10, 128
	cmpldi %cr0, %r31, 0
	beq %cr0, 21f
	b 22f
21:
	li %r10, 112
22:
	li %r8, 0
	subf %r10, %r30, %r10
	rldicl %r12, %r10, 61, 3
	cmpldi %cr0, %r12, 0
	beq %cr0, 23f
24:
	add %r11, %r26, %r30
	std %r8, 64(%r11)
	addi %r30, %r30, 8
	addi %r10, %r10, -8
	rldicl %r12, %r10, 61, 3
	cmpldi %cr0, %r12, 0
	bne %cr0, 24b
23:
	cmpldi %cr0, %r10, 0
	beq %cr0, 25f
26:
	add %r11, %r26, %r30
	stb %r8, 64(%r11)
	addi %r30, %r30, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 26b
25:
	cmpldi %cr0, %r31, 0
	beq %cr0, 27f
	b 28f
27:
	rldicl %r8, %r29, 3, 61
	li %r11, 176
	stdbrx %r8, %r26, %r11
	add %r8, %r29, %r29
	add %r8, %r8, %r8
	add %r8, %r8, %r8
	li %r11, 184
	stdbrx %r8, %r26, %r11
28:
	addi %r4, %r26, 64
	addi %r3, %r26, 0
	li %r5, 1
	addi %r6, %r27, 0
	bl {vg_sha512_compress}
	li %r30, 0
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	beq %cr0, 20b
	ld %r8, 0(%r26)
	li %r11, 0
	stdbrx %r8, %r28, %r11
	ld %r8, 8(%r26)
	li %r11, 8
	stdbrx %r8, %r28, %r11
	ld %r8, 16(%r26)
	li %r11, 16
	stdbrx %r8, %r28, %r11
	ld %r8, 24(%r26)
	li %r11, 24
	stdbrx %r8, %r28, %r11
	ld %r8, 32(%r26)
	li %r11, 32
	stdbrx %r8, %r28, %r11
	ld %r8, 40(%r26)
	li %r11, 40
	stdbrx %r8, %r28, %r11
	ld %r8, 48(%r26)
	li %r11, 48
	stdbrx %r8, %r28, %r11
	ld %r8, 56(%r26)
	li %r11, 56
	stdbrx %r8, %r28, %r11
	ld %r26, 176(%r27)
	ld %r28, 192(%r27)
	ld %r29, 200(%r27)
	ld %r30, 208(%r27)
	ld %r31, 216(%r27)
	ld %r27, 184(%r27)
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	blr

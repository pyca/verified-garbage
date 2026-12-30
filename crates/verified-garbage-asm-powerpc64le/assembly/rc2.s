// The functions of `src/rc2.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_cbc_init:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -608(%r1)
	addi %r9, %r1, 32
	addi %r10, %r4, -1
	rldicl %r10, %r10, 57, 7
	cmpldi %cr0, %r10, 0
	bne %cr0, 20f
	addi %r10, %r5, -1
	rldicl %r10, %r10, 54, 10
	cmpldi %cr0, %r10, 0
	bne %cr0, 22f
	addi %r10, %r7, -8
	cmpldi %cr0, %r10, 0
	bne %cr0, 24f
	b 25f
24:
	li %r3, 3
25:
	b 23f
22:
	li %r3, 2
23:
	b 21f
20:
	li %r3, 1
21:
	cmpldi %cr0, %r10, 0
	bne %cr0, 26f
	mflr %r0
	std %r0, 512(%r9)
	std %r25, 520(%r9)
	addi %r25, %r9, 0
	ld %r10, 0(%r6)
	std %r10, 128(%r8)
	addi %r6, %r8, 0
	addi %r7, %r9, 0
	bl {vg_rc2_expand_key}
	li %r3, 0
	ld %r0, 512(%r25)
	mtlr %r0
	ld %r25, 520(%r25)
26:
	addi %r1, %r1, 608
	mflr %r4
	stdu %r1, -608(%r1)
	li %r5, 576
	bl {vg_clear_all}
	addi %r1, %r1, 608
	mtlr %r4
	li %r4, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	addi %r1, %r1, 32
	blr

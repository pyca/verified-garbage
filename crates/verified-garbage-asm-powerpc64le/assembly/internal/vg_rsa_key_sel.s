// The functions of `src/internal/vg_rsa_key_sel.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_key_sel:
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 20f
	addi %r8, %r29, 0
22:
	lwz %r0, 0(%r6)
	lwz %r12, 0(%r7)
	xor %r12, %r12, %r0
	and %r12, %r12, %r9
	xor %r12, %r12, %r0
	stw %r12, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	b 21f
20:
	rldicl %r8, %r29, 63, 1
23:
	ld %r0, 0(%r6)
	ld %r12, 0(%r7)
	xor %r12, %r12, %r0
	and %r12, %r12, %r9
	xor %r12, %r12, %r0
	std %r12, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
21:
	blr

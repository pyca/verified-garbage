// The functions of `src/internal/vg_rsa_key_half.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_key_half:
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 20f
	addi %r8, %r29, 0
22:
	lwz %r0, 0(%r5)
	lwz %r12, 4(%r5)
	rldicr %r12, %r12, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r12
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	b 21f
20:
	rldicl %r8, %r29, 63, 1
23:
	ld %r0, 0(%r5)
	lwz %r12, 8(%r5)
	rldicr %r12, %r12, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
21:
	blr

// The functions of `src/internal/vg_mldsa65_verify_prepared_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_verify_prepared_matrix_core:
	ld %r8, 1952(%r3)
	cmpldi %cr0, %r8, 0
	bne %cr0, 20f
	li %r3, 0
	b 21f
20:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	ld %r8, 1952(%r3)
	addi %r7, %r3, 1984
	lis %r10, 0
	ori %r10, %r10, 36864
	mulld %r8, %r8, %r10
	bl {vg_mldsa65_verify_with_rows}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
21:
	blr

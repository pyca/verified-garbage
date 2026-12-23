// The functions of `src/internal/vg_mldsa65_sign_prepared_matrix_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_sign_prepared_matrix_core:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	ld %r9, 4032(%r3)
	addi %r8, %r3, 4096
	lis %r10, 0
	ori %r10, %r10, 36864
	mulld %r9, %r9, %r10
	bl {vg_mldsa65_sign_with_rows}
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	blr

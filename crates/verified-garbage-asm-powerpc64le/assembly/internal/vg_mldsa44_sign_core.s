// The functions of `src/internal/vg_mldsa44_sign_core.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_sign_core:
	lis %r12, 0
	ori %r12, %r12, 34816
	add %r12, %r7, %r12
	mflr %r0
	std %r25, 0(%r12)
	std %r26, 8(%r12)
	std %r27, 16(%r12)
	std %r28, 24(%r12)
	std %r29, 32(%r12)
	std %r30, 40(%r12)
	std %r0, 48(%r12)
	addi %r25, %r3, 0
	addi %r26, %r4, 0
	addi %r27, %r5, 0
	addi %r28, %r6, 0
	addi %r29, %r7, 0
	addi %r30, %r12, 0
	addi %r3, %r25, 0
	addi %r4, %r30, 1024
	addi %r5, %r29, 0
	bl {vg_mldsa44_prepare_signing_key_matrix_core}
	addi %r3, %r30, 1024
	addi %r4, %r26, 0
	addi %r5, %r27, 0
	addi %r6, %r28, 0
	addi %r7, %r29, 0
	bl {vg_mldsa44_sign_prepared_matrix_core}
	ld %r0, 48(%r30)
	ld %r25, 0(%r30)
	ld %r26, 8(%r30)
	ld %r27, 16(%r30)
	ld %r28, 24(%r30)
	ld %r29, 32(%r30)
	ld %r30, 40(%r30)
	mtlr %r0
	blr

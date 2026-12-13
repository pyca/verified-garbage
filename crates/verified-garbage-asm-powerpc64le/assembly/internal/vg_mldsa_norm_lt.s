// The functions of `src/internal/vg_mldsa_norm_lt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_norm_lt:
	lis %r12, 127
	ori %r12, %r12, 57345
	mtvsrd 33, %r12
	vspltw %v1, %v1, 1
	mtvsrd 34, %r4
	vspltw %v2, %v2, 1
	lis %r12, 256
	ori %r12, %r12, 0
	mtvsrd 35, %r12
	vspltw %v3, %v3, 1
	vminuw %v2, %v2, %v3
	vspltisw %v4, 1
	vsubuwm %v2, %v2, %v4
	vspltisw %v5, 0
	li %r6, 0
	li %r7, 64
20:
	lxvd2x 38, %r3, %r6
	vsubuwm %v7, %v1, %v6
	vminuw %v6, %v6, %v7
	vsubuwm %v6, %v2, %v6
	vor %v5, %v5, %v6
	addi %r6, %r6, 16
	addi %r7, %r7, -1
	cmpldi %cr0, %r7, 0
	bne %cr0, 20b
	vsldoi %v6, %v5, %v5, 8
	vor %v5, %v5, %v6
	mfvsrd %r3, 37
	rldicr %r4, %r3, 32, 31
	or %r3, %r3, %r4
	rldicl %r3, %r3, 1, 63
	li %r4, 1
	xor %r3, %r3, %r4
	blr
	.p2align 6

// The functions of `src/internal/vg_mlkem_sub.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_sub:
	vspltisw %v0, 13
	vspltisw %v7, 8
	vrlw %v0, %v0, %v7
	vspltisw %v7, 1
	vadduwm %v0, %v0, %v7
	li %r5, 0
	li %r10, 64
20:
	lxvd2x 38, %r3, %r5
	lxvd2x 39, %r4, %r5
	vadduwm %v6, %v6, %v0
	vsubuwm %v6, %v6, %v7
	vsubuwm %v7, %v6, %v0
	vminuw %v6, %v6, %v7
	stxvd2x 38, %r3, %r5
	addi %r5, %r5, 16
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	blr
	.p2align 6

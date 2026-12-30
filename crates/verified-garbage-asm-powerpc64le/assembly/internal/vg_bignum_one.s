// The functions of `src/internal/vg_bignum_one.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_one:
	li %r12, 7
	mulld %r12, %r12, %r29
	add %r12, %r10, %r12
	rldicl %r11, %r29, 61, 3
	addi %r11, %r11, -2
	li %r0, 0
20:
	std %r0, 0(%r12)
	addi %r12, %r12, 8
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
	li %r12, 7
	mulld %r12, %r12, %r29
	add %r12, %r10, %r12
	li %r0, 1
	stw %r0, 0(%r12)
	rldicl %r11, %r29, 62, 2
	addi %r11, %r11, -4
	addi %r12, %r17, 0
	blr

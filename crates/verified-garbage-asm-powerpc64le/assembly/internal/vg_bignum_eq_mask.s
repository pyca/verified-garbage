// The functions of `src/internal/vg_bignum_eq_mask.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_eq_mask:
	mulld %r3, %r3, %r29
	add %r3, %r10, %r3
	mulld %r4, %r4, %r29
	add %r4, %r10, %r4
	rldicl %r11, %r29, 61, 3
	addi %r11, %r11, -2
	li %r12, 0
20:
	ld %r0, 0(%r3)
	ld %r15, 0(%r4)
	xor %r0, %r0, %r15
	or %r12, %r12, %r0
	addi %r3, %r3, 8
	addi %r4, %r4, 8
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 20b
	li %r0, 0
	subfc %r3, %r12, %r0
	addze %r3, %r0
	subf %r3, %r3, %r0
	rldicl %r11, %r29, 62, 2
	addi %r11, %r11, -4
	addi %r12, %r17, 0
	blr

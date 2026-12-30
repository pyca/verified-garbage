// The functions of `src/internal/vg_bignum_sub_mod.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_sub_mod:
	addi %r11, %r8, 0
	addi %r12, %r9, 0
	addi %r17, %r10, 0
	rldicl %r20, %r15, 63, 1
	subfc %r0, %r0, %r0
20:
	ld %r0, 0(%r11)
	ld %r3, 0(%r17)
	subfe %r0, %r3, %r0
	std %r0, 0(%r12)
	addi %r11, %r11, 8
	addi %r12, %r12, 8
	addi %r17, %r17, 8
	addi %r20, %r20, -1
	cmpldi %cr0, %r20, 0
	bne %cr0, 20b
	lwz %r0, 0(%r11)
	li %r3, 0
	subfe %r0, %r3, %r0
	subfe %r20, %r20, %r20
	addi %r11, %r15, 0
	addi %r12, %r16, 0
	blr

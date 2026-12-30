// The functions of `src/internal/vg_idea_inverse.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_idea_inverse:
	li %r0, 0
	ori %r0, %r0, 65535
	or %r7, %r6, %r6
	li %r5, 15
20:
	or %r11, %r7, %r7
	or %r12, %r7, %r7
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r11, %r12, %r12
	or %r12, %r6, %r6
	addi %r11, %r11, -1
	and %r11, %r11, %r0
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	and %r12, %r12, %r0
	addi %r12, %r12, 1
	mulld %r11, %r11, %r12
	and %r12, %r11, %r0
	rldicl %r11, %r11, 48, 16
	subf %r12, %r11, %r12
	rldicl %r11, %r12, 1, 63
	add %r12, %r12, %r11
	rldicr %r11, %r11, 16, 47
	add %r12, %r12, %r11
	and %r12, %r12, %r0
	or %r7, %r12, %r12
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	or %r12, %r7, %r7
	blr

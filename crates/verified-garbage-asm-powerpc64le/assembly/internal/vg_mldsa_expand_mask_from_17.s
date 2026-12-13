// The functions of `src/internal/vg_mldsa_expand_mask_from_17.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_expand_mask_from_17:
	addi %r10, %r5, 840
	addi %r11, %r4, 0
	lis %r7, 127
	ori %r7, %r7, 57345
	lis %r4, 2
	li %r12, 64
20:
	li %r8, 0
	lbz %r9, 0(%r10)
	add %r8, %r8, %r9
	lbz %r9, 1(%r10)
	rldicr %r9, %r9, 8, 55
	add %r8, %r8, %r9
	lbz %r9, 2(%r10)
	rldicr %r9, %r9, 16, 47
	add %r8, %r8, %r9
	rldicr %r9, %r8, 46, 17
	rldicl %r9, %r9, 18, 46
	rldicl %r8, %r8, 46, 18
	subf %r9, %r9, %r4
	rldicl %r0, %r9, 1, 63
	mulld %r0, %r0, %r7
	add %r9, %r9, %r0
	stw %r9, 0(%r11)
	lbz %r9, 3(%r10)
	rldicr %r9, %r9, 6, 57
	add %r8, %r8, %r9
	lbz %r9, 4(%r10)
	rldicr %r9, %r9, 14, 49
	add %r8, %r8, %r9
	rldicr %r9, %r8, 46, 17
	rldicl %r9, %r9, 18, 46
	rldicl %r8, %r8, 46, 18
	subf %r9, %r9, %r4
	rldicl %r0, %r9, 1, 63
	mulld %r0, %r0, %r7
	add %r9, %r9, %r0
	stw %r9, 4(%r11)
	lbz %r9, 5(%r10)
	rldicr %r9, %r9, 4, 59
	add %r8, %r8, %r9
	lbz %r9, 6(%r10)
	rldicr %r9, %r9, 12, 51
	add %r8, %r8, %r9
	rldicr %r9, %r8, 46, 17
	rldicl %r9, %r9, 18, 46
	rldicl %r8, %r8, 46, 18
	subf %r9, %r9, %r4
	rldicl %r0, %r9, 1, 63
	mulld %r0, %r0, %r7
	add %r9, %r9, %r0
	stw %r9, 8(%r11)
	lbz %r9, 7(%r10)
	rldicr %r9, %r9, 2, 61
	add %r8, %r8, %r9
	lbz %r9, 8(%r10)
	rldicr %r9, %r9, 10, 53
	add %r8, %r8, %r9
	rldicr %r9, %r8, 46, 17
	rldicl %r9, %r9, 18, 46
	rldicl %r8, %r8, 46, 18
	subf %r9, %r9, %r4
	rldicl %r0, %r9, 1, 63
	mulld %r0, %r0, %r7
	add %r9, %r9, %r0
	stw %r9, 12(%r11)
	addi %r10, %r10, 9
	addi %r11, %r11, 16
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	li %r3, 1
	blr
	.p2align 6

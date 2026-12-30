// The functions of `src/internal/vg_triple_des_transpose_row.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose_row:
	ld %r12, 0(%r25)
	ld %r14, 8(%r25)
	ld %r15, 16(%r25)
	ld %r16, 24(%r25)
	ld %r17, 32(%r25)
	ld %r18, 40(%r25)
	ld %r19, 48(%r25)
	ld %r20, 56(%r25)
	rldicl %r24, %r12, 60, 4
	xor %r24, %r24, %r17
	and %r24, %r24, %r27
	xor %r17, %r17, %r24
	rldicl %r24, %r24, 4, 0
	xor %r12, %r12, %r24
	rldicl %r24, %r14, 60, 4
	xor %r24, %r24, %r18
	and %r24, %r24, %r27
	xor %r18, %r18, %r24
	rldicl %r24, %r24, 4, 0
	xor %r14, %r14, %r24
	rldicl %r24, %r15, 60, 4
	xor %r24, %r24, %r19
	and %r24, %r24, %r27
	xor %r19, %r19, %r24
	rldicl %r24, %r24, 4, 0
	xor %r15, %r15, %r24
	rldicl %r24, %r16, 60, 4
	xor %r24, %r24, %r20
	and %r24, %r24, %r27
	xor %r20, %r20, %r24
	rldicl %r24, %r24, 4, 0
	xor %r16, %r16, %r24
	rldicl %r24, %r12, 62, 2
	xor %r24, %r24, %r15
	and %r24, %r24, %r28
	xor %r15, %r15, %r24
	rldicl %r24, %r24, 2, 0
	xor %r12, %r12, %r24
	rldicl %r24, %r14, 62, 2
	xor %r24, %r24, %r16
	and %r24, %r24, %r28
	xor %r16, %r16, %r24
	rldicl %r24, %r24, 2, 0
	xor %r14, %r14, %r24
	rldicl %r24, %r17, 62, 2
	xor %r24, %r24, %r19
	and %r24, %r24, %r28
	xor %r19, %r19, %r24
	rldicl %r24, %r24, 2, 0
	xor %r17, %r17, %r24
	rldicl %r24, %r18, 62, 2
	xor %r24, %r24, %r20
	and %r24, %r24, %r28
	xor %r20, %r20, %r24
	rldicl %r24, %r24, 2, 0
	xor %r18, %r18, %r24
	rldicl %r24, %r12, 63, 1
	xor %r24, %r24, %r14
	and %r24, %r24, %r29
	xor %r14, %r14, %r24
	rldicl %r24, %r24, 1, 0
	xor %r12, %r12, %r24
	rldicl %r24, %r15, 63, 1
	xor %r24, %r24, %r16
	and %r24, %r24, %r29
	xor %r16, %r16, %r24
	rldicl %r24, %r24, 1, 0
	xor %r15, %r15, %r24
	rldicl %r24, %r17, 63, 1
	xor %r24, %r24, %r18
	and %r24, %r24, %r29
	xor %r18, %r18, %r24
	rldicl %r24, %r24, 1, 0
	xor %r17, %r17, %r24
	rldicl %r24, %r19, 63, 1
	xor %r24, %r24, %r20
	and %r24, %r24, %r29
	xor %r20, %r20, %r24
	rldicl %r24, %r24, 1, 0
	xor %r19, %r19, %r24
	std %r12, 0(%r25)
	std %r14, 8(%r25)
	std %r15, 16(%r25)
	std %r16, 24(%r25)
	std %r17, 32(%r25)
	std %r18, 40(%r25)
	std %r19, 48(%r25)
	std %r20, 56(%r25)
	blr

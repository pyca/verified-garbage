// The functions of `src/internal/vg_triple_des_transpose_column.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_transpose_column:
	ld %r12, 0(%r25)
	ld %r14, 64(%r25)
	ld %r15, 128(%r25)
	ld %r16, 192(%r25)
	ld %r17, 256(%r25)
	ld %r18, 320(%r25)
	ld %r19, 384(%r25)
	ld %r20, 448(%r25)
	rldicl %r24, %r12, 32, 32
	xor %r24, %r24, %r17
	and %r24, %r24, %r21
	xor %r17, %r17, %r24
	rldicl %r24, %r24, 32, 0
	xor %r12, %r12, %r24
	rldicl %r24, %r14, 32, 32
	xor %r24, %r24, %r18
	and %r24, %r24, %r21
	xor %r18, %r18, %r24
	rldicl %r24, %r24, 32, 0
	xor %r14, %r14, %r24
	rldicl %r24, %r15, 32, 32
	xor %r24, %r24, %r19
	and %r24, %r24, %r21
	xor %r19, %r19, %r24
	rldicl %r24, %r24, 32, 0
	xor %r15, %r15, %r24
	rldicl %r24, %r16, 32, 32
	xor %r24, %r24, %r20
	and %r24, %r24, %r21
	xor %r20, %r20, %r24
	rldicl %r24, %r24, 32, 0
	xor %r16, %r16, %r24
	rldicl %r24, %r12, 48, 16
	xor %r24, %r24, %r15
	and %r24, %r24, %r22
	xor %r15, %r15, %r24
	rldicl %r24, %r24, 16, 0
	xor %r12, %r12, %r24
	rldicl %r24, %r14, 48, 16
	xor %r24, %r24, %r16
	and %r24, %r24, %r22
	xor %r16, %r16, %r24
	rldicl %r24, %r24, 16, 0
	xor %r14, %r14, %r24
	rldicl %r24, %r17, 48, 16
	xor %r24, %r24, %r19
	and %r24, %r24, %r22
	xor %r19, %r19, %r24
	rldicl %r24, %r24, 16, 0
	xor %r17, %r17, %r24
	rldicl %r24, %r18, 48, 16
	xor %r24, %r24, %r20
	and %r24, %r24, %r22
	xor %r20, %r20, %r24
	rldicl %r24, %r24, 16, 0
	xor %r18, %r18, %r24
	rldicl %r24, %r12, 56, 8
	xor %r24, %r24, %r14
	and %r24, %r24, %r23
	xor %r14, %r14, %r24
	rldicl %r24, %r24, 8, 0
	xor %r12, %r12, %r24
	rldicl %r24, %r15, 56, 8
	xor %r24, %r24, %r16
	and %r24, %r24, %r23
	xor %r16, %r16, %r24
	rldicl %r24, %r24, 8, 0
	xor %r15, %r15, %r24
	rldicl %r24, %r17, 56, 8
	xor %r24, %r24, %r18
	and %r24, %r24, %r23
	xor %r18, %r18, %r24
	rldicl %r24, %r24, 8, 0
	xor %r17, %r17, %r24
	rldicl %r24, %r19, 56, 8
	xor %r24, %r24, %r20
	and %r24, %r24, %r23
	xor %r20, %r20, %r24
	rldicl %r24, %r24, 8, 0
	xor %r19, %r19, %r24
	std %r12, 0(%r25)
	std %r14, 64(%r25)
	std %r15, 128(%r25)
	std %r16, 192(%r25)
	std %r17, 256(%r25)
	std %r18, 320(%r25)
	std %r19, 384(%r25)
	std %r20, 448(%r25)
	blr

// The functions of `src/internal/vg_camellia_from_bs.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_from_bs:
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	blr

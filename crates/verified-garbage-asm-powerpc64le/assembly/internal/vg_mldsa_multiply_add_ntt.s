// The functions of `src/internal/vg_mldsa_multiply_add_ntt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_multiply_add_ntt:
	lis %r12, 127
	ori %r12, %r12, 57345
	mtvsrd 36, %r12
	vspltw %v4, %v4, 1
	lis %r12, 896
	ori %r12, %r12, 8193
	mtvsrd 33, %r12
	vspltw %v1, %v1, 1
	lis %r12, 63
	ori %r12, %r12, 65024
	mtvsrd 34, %r12
	vspltw %v2, %v2, 1
	lis %r12, -32740
	ori %r12, %r12, 1537
	mtvsrd 35, %r12
	vspltw %v3, %v3, 1
	lis %r12, 1
	ori %r12, %r12, 515
	rldicr %r12, %r12, 32, 31
	oris %r12, %r12, 4113
	ori %r12, %r12, 4627
	lis %r11, 2057
	ori %r11, %r11, 2571
	rldicr %r11, %r11, 32, 31
	oris %r11, %r11, 6169
	ori %r11, %r11, 6683
	mtvsrd 38, %r12
	mtvsrd 39, %r11
	vsldoi %v5, %v6, %v6, 8
	vsldoi %v5, %v5, %v7, 8
	li %r6, 0
	li %r7, 64
20:
	lxvd2x 40, %r4, %r6
	lxvd2x 41, %r5, %r6
	vmuleuw %v6, %v8, %v9
	vmulouw %v7, %v8, %v9
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v8, %v9
	vmuluwm %v7, %v7, %v1
	vmuleuw %v8, %v7, %v4
	vmulouw %v9, %v7, %v4
	vperm %v8, %v8, %v9, %v5
	vsubuwm %v8, %v6, %v8
	vadduwm %v8, %v8, %v4
	vmuleuw %v6, %v8, %v3
	vmulouw %v7, %v8, %v3
	vperm %v6, %v6, %v7, %v5
	vmuluwm %v7, %v8, %v2
	vmuluwm %v6, %v6, %v4
	vsubuwm %v7, %v7, %v6
	vsubuwm %v6, %v7, %v4
	vminuw %v8, %v7, %v6
	lxvd2x 41, %r3, %r6
	vadduwm %v8, %v8, %v9
	vsubuwm %v9, %v8, %v4
	vminuw %v8, %v8, %v9
	stxvd2x 40, %r3, %r6
	addi %r6, %r6, 16
	addi %r7, %r7, -1
	cmpldi %cr0, %r7, 0
	bne %cr0, 20b
	blr
	.p2align 6

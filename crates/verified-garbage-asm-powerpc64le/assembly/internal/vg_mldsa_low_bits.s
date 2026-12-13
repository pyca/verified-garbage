// The functions of `src/internal/vg_mldsa_low_bits.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_low_bits:
	lis %r7, 3
	ori %r7, %r7, 65280
	subf %r0, %r7, %r4
	cmplwi %cr0, %r0, 0
	beq %cr0, 20f
	lis %r12, 0
	ori %r12, %r12, 127
	mtvsrd 33, %r12
	vspltw %v1, %v1, 1
	vspltisw %v2, -7
	lis %r12, 511
	ori %r12, %r12, 65535
	mtvsrd 35, %r12
	vspltw %v3, %v3, 1
	lis %r12, 0
	ori %r12, %r12, 11275
	mtvsrd 36, %r12
	vspltw %v4, %v4, 1
	lis %r12, 128
	ori %r12, %r12, 0
	mtvsrd 37, %r12
	vspltw %v5, %v5, 1
	vspltisw %v6, 8
	lis %r12, 0
	ori %r12, %r12, 255
	mtvsrd 39, %r12
	vspltw %v7, %v7, 1
	lis %r12, 0
	ori %r12, %r12, 44
	mtvsrd 40, %r12
	vspltw %v8, %v8, 1
	lis %r12, 2
	ori %r12, %r12, 59392
	mtvsrd 44, %r12
	vspltw %v12, %v12, 1
	lis %r12, 127
	ori %r12, %r12, 57345
	mtvsrd 45, %r12
	vspltw %v13, %v13, 1
	li %r6, 0
	li %r7, 64
22:
	lxvd2x 41, %r3, %r6
	lxvd2x 43, %r3, %r6
	vadduwm %v9, %v9, %v1
	vrlw %v9, %v9, %v2
	vand %v9, %v9, %v3
	vmuluwm %v9, %v9, %v4
	vadduwm %v9, %v9, %v5
	vrlw %v9, %v9, %v6
	vand %v9, %v9, %v7
	vsubuwm %v10, %v9, %v8
	vminuw %v9, %v9, %v10
	vmuluwm %v9, %v9, %v12
	vsubuwm %v9, %v11, %v9
	vadduwm %v10, %v9, %v13
	vminuw %v9, %v9, %v10
	stxvd2x 41, %r5, %r6
	addi %r6, %r6, 16
	addi %r7, %r7, -1
	cmpldi %cr0, %r7, 0
	bne %cr0, 22b
	b 21f
20:
	lis %r12, 0
	ori %r12, %r12, 127
	mtvsrd 33, %r12
	vspltw %v1, %v1, 1
	vspltisw %v2, -7
	lis %r12, 511
	ori %r12, %r12, 65535
	mtvsrd 35, %r12
	vspltw %v3, %v3, 1
	lis %r12, 0
	ori %r12, %r12, 1025
	mtvsrd 36, %r12
	vspltw %v4, %v4, 1
	lis %r12, 32
	ori %r12, %r12, 0
	mtvsrd 37, %r12
	vspltw %v5, %v5, 1
	vspltisw %v6, 10
	lis %r12, 0
	ori %r12, %r12, 1023
	mtvsrd 39, %r12
	vspltw %v7, %v7, 1
	lis %r12, 0
	ori %r12, %r12, 16
	mtvsrd 40, %r12
	vspltw %v8, %v8, 1
	lis %r12, 7
	ori %r12, %r12, 65024
	mtvsrd 44, %r12
	vspltw %v12, %v12, 1
	lis %r12, 127
	ori %r12, %r12, 57345
	mtvsrd 45, %r12
	vspltw %v13, %v13, 1
	li %r6, 0
	li %r7, 64
23:
	lxvd2x 41, %r3, %r6
	lxvd2x 43, %r3, %r6
	vadduwm %v9, %v9, %v1
	vrlw %v9, %v9, %v2
	vand %v9, %v9, %v3
	vmuluwm %v9, %v9, %v4
	vadduwm %v9, %v9, %v5
	vrlw %v9, %v9, %v6
	vand %v9, %v9, %v7
	vsubuwm %v10, %v9, %v8
	vminuw %v9, %v9, %v10
	vmuluwm %v9, %v9, %v12
	vsubuwm %v9, %v11, %v9
	vadduwm %v10, %v9, %v13
	vminuw %v9, %v9, %v10
	stxvd2x 41, %r5, %r6
	addi %r6, %r6, 16
	addi %r7, %r7, -1
	cmpldi %cr0, %r7, 0
	bne %cr0, 23b
21:
	blr
	.p2align 6

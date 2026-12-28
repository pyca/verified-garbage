// The functions of `src/internal/vg_mldsa87_sign_prepared_matrix_body_x2_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_prepared_matrix_body_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz w5, #0, lsl #0
	movk w5, #1, lsl #16
	ldr x6, [x0, #4896]
	mul x6, x6, x5
	movz x5, #4928, lsl #0
	add x5, x0, x5
	cbnz x6, 20f
	movz x0, #0, lsl #0
	b 21f
20:
	bl {vg_mldsa87_sign_with_cache_x2_sha3}
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

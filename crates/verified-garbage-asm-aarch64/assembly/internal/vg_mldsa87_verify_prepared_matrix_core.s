// The functions of `src/internal/vg_mldsa87_verify_prepared_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_verify_prepared_matrix_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz w4, #0, lsl #0
	movk w4, #1, lsl #16
	ldr x5, [x0, #2592]
	mul x5, x5, x4
	add x4, x0, #2624
	cbnz x5, 20f
	movz x0, #0, lsl #0
	b 21f
20:
	bl {vg_mldsa87_verify_with_cache}
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

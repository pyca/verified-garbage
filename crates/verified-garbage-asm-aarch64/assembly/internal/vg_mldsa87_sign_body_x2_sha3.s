// The functions of `src/internal/vg_mldsa87_sign_body_x2_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_body_x2_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x5, x0, #0
	movz x6, #0, lsl #0
	bl {vg_mldsa87_sign_with_cache_x2_sha3}
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

// The functions of `src/internal/vg_slhdsa_shake_128s_det_body.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_128s_det_body:
	str x30, [sp, #-16]!
	add x7, x6, #0
	add x6, x5, #0
	add x5, x0, #32
	bl {vg_slhdsa_shake_128s_sign_body}
	ldr x30, [sp], #16
	ret
	.p2align 6

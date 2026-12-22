// The functions of `src/internal/vg_slhdsa_shake_128f_keygen_entry.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_128f_keygen_entry:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	bl {vg_slhdsa_shake_128f_keygen_body}
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

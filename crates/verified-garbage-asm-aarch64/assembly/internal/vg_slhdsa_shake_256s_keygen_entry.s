// The functions of `src/internal/vg_slhdsa_shake_256s_keygen_entry.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen_entry:
	sub sp, sp, #16
	ldr xzr, [sp]
	str x30, [sp, #0]
	bl {vg_slhdsa_shake_256s_keygen_body}
	ldr x30, [sp, #0]
	add sp, sp, #16
	ret
	.p2align 6

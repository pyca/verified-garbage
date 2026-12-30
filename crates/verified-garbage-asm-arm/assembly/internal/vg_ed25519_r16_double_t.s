// The functions of `src/internal/vg_ed25519_r16_double_t.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_r16_double_t:
	str lr, [r0, #1628]
	movw r1, #256
	movw r2, #768
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	ldr lr, [r0, #1628]
	bx lr
	.p2align 6

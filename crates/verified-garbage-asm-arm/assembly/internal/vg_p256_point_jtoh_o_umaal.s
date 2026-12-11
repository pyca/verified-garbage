// The functions of `src/internal/vg_p256_point_jtoh_o_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_point_jtoh_o_umaal:
	mov r12, r0
	str lr, [r12, #3584]
	mov r0, r12
	movw r1, #3648
	movw r2, #3296
	movw r3, #3296
	bl {vg_p256_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3232
	movw r2, #3232
	movw r3, #3296
	bl {vg_p256_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3296
	movw r2, #3648
	movw r3, #3296
	bl {vg_p256_mul_mod_p_umaal}
	ldr lr, [r12, #3584]
	bx lr

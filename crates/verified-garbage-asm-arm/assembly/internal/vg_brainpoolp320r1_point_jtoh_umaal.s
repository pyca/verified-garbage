// The functions of `src/internal/vg_brainpoolp320r1_point_jtoh_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_point_jtoh_umaal:
	mov r12, r0
	str lr, [r12, #3472]
	mov r0, r12
	movw r1, #3536
	movw r2, #3232
	movw r3, #3232
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3152
	movw r2, #3152
	movw r3, #3232
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3232
	movw r2, #3536
	movw r3, #3232
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	ldr lr, [r12, #3472]
	bx lr

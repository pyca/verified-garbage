// The functions of `src/internal/vg_brainpoolp320r1_point_ztoh_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_point_ztoh_umaal:
	mov r12, r0
	str lr, [r12, #3472]
	mov r0, r12
	movw r1, #3152
	movw r2, #3152
	movw r3, #3112
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3192
	movw r2, #3192
	movw r3, #3232
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3232
	movw r2, #3232
	movw r3, #3112
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	ldr lr, [r12, #3472]
	bx lr
	.p2align 5

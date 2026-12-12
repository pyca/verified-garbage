// The functions of `src/internal/vg_brainpoolp256r1_point_ztoh_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_point_ztoh_umaal:
	mov r12, r0
	str lr, [r12, #3584]
	mov r0, r12
	movw r1, #3328
	movw r2, #3328
	movw r3, #3296
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3360
	movw r2, #3360
	movw r3, #3392
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3392
	movw r2, #3392
	movw r3, #3296
	bl {vg_brainpoolp256r1_mul_mod_p_umaal}
	ldr lr, [r12, #3584]
	bx lr
	.p2align 5

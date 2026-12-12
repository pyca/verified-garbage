// The functions of `src/internal/vg_p192_point_ztoh_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_point_ztoh_umaal:
	mov r12, r0
	str lr, [r12, #3696]
	mov r0, r12
	movw r1, #3504
	movw r2, #3504
	movw r3, #3480
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3528
	movw r2, #3528
	movw r3, #3552
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #3552
	movw r2, #3552
	movw r3, #3480
	bl {vg_p192_mul_mod_p_umaal}
	ldr lr, [r12, #3696]
	bx lr
	.p2align 5

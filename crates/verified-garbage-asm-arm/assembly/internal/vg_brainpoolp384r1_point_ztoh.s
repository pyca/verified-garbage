// The functions of `src/internal/vg_brainpoolp384r1_point_ztoh.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_point_ztoh:
	mov r12, r0
	str lr, [r12, #3360]
	mov r0, r12
	movw r1, #2976
	movw r2, #2976
	movw r3, #2928
	bl {vg_brainpoolp384r1_mul_mod_p}
	mov r0, r12
	movw r1, #3024
	movw r2, #3024
	movw r3, #3072
	bl {vg_brainpoolp384r1_mul_mod_p}
	mov r0, r12
	movw r1, #3072
	movw r2, #3072
	movw r3, #2928
	bl {vg_brainpoolp384r1_mul_mod_p}
	ldr lr, [r12, #3360]
	bx lr
	.p2align 5

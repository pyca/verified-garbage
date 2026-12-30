// The functions of `src/internal/vg_dsa_pow_32_57_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_pow_32_57_umaal:
	mov r12, r0
	str r4, [r12, #8]
	str r5, [r12, #12]
	str r6, [r12, #16]
	str r7, [r12, #20]
	str r8, [r12, #24]
	str r9, [r12, #28]
	str r10, [r12, #32]
	str lr, [r12, #36]
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_pow_table_32_umaal}
	mov r12, r10
	mov r0, r12
	movw r1, #1824
	bl {vg_dsa_windows_32_umaal}
	mov r12, r0
	ldr r4, [r12, #8]
	ldr r5, [r12, #12]
	ldr r6, [r12, #16]
	ldr r7, [r12, #20]
	ldr r8, [r12, #24]
	ldr r9, [r12, #28]
	ldr r10, [r12, #32]
	ldr lr, [r12, #36]
	bx lr
	.p2align 6

// The functions of `src/internal/vg_mldsa87_sign_entry.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_entry:
	ldr r12, [sp, #0]
	str r1, [r12, #0]
	str r2, [r12, #4]
	str r3, [r12, #8]
	str lr, [r12, #12]
	movw r1, #56320
	movt r1, #0
	add r1, r12, r1
	movw r2, #16
	movt r2, #0
	add r2, r12, r2
	bl {vg_mldsa87_prepare_signing_key_matrix_core}
	ldr r12, [sp, #0]
	ldr r1, [r12, #0]
	ldr r2, [r12, #4]
	ldr r3, [r12, #8]
	ldr lr, [r12, #12]
	movw r0, #56320
	movt r0, #0
	add r0, r12, r0
	push {r4, lr}
	mov r4, lr
	ldr r12, [sp, #8]
	push {r12, lr}
	bl {vg_mldsa87_sign_core}
	ldr r12, [sp], #8
	mov lr, r4
	ldr r4, [sp], #8
	bx lr
	.p2align 6

// The functions of `src/internal/vg_mldsa87_sign_message_prepared_matrix_wiped.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_sign_message_prepared_matrix_wiped:
	push {r4, r5, r6, lr}
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr r4, [sp, #12]
	bl {vg_mldsa87_sign_message_prepared_matrix_core}
	add sp, sp, #16
	mov r5, r0
	mov r6, r1
	mov r0, r4
	movw r1, #58368
	movt r1, #0
	bl {vg_zeroize_core}
	mov r0, r5
	mov r1, r6
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr lr, [sp, #12]
	ldr r4, [sp], #16
	bx lr
	.p2align 6

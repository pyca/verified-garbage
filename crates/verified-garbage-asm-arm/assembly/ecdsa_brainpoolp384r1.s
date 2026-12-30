// The functions of `src/ecdsa_brainpoolp384r1.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp384r1_verify:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #96
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #96]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp384r1_add_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_add_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_n}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_n}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_n}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_n}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	bl {vg_ecdsa_brainpoolp384r1_verify_core}
	ldr lr, [sp, #28]
	add sp, sp, #32
	add sp, sp, #96
	sub sp, sp, #128
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	add sp, sp, #128
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ecdsa_brainpoolp384r1_verify_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #96
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #8]
	ldr lr, [sp, #96]
	str lr, [r12, #0]
	add lr, sp, #12
	str lr, [r12, #4]
	ldr lr, [sp, #8]
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp384r1_add_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_add_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_n_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_n_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_n_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_n_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	bl {vg_ecdsa_brainpoolp384r1_verify_core}
	ldr lr, [sp, #28]
	add sp, sp, #32
	add sp, sp, #96
	sub sp, sp, #128
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	add sp, sp, #128
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ecdsa_brainpoolp384r1_sign:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	push {r12, lr}
	ldr r12, [sp, #8]
	ldr lr, [sp, #12]
	movw r3, #:lower16:({vg_ecdsa_brainpoolp384r1_sign_k}
	movt r3, #:upper16:({vg_ecdsa_brainpoolp384r1_sign_k}
2:
	add r3, pc
3:
	push {r12, lr}
	bl {vg_ecdsa_brainpoolp384r1_sign_rfc6979}
	ldr r12, [sp], #8
	ldr lr, [sp, #4]
	ldr r12, [sp], #8
	sub sp, sp, #568
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #17
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #568
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ecdsa_brainpoolp384r1_sign_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	push {r12, lr}
	ldr r12, [sp, #8]
	ldr lr, [sp, #12]
	movw r3, #:lower16:({vg_ecdsa_brainpoolp384r1_sign_k_umaal}
	movt r3, #:upper16:({vg_ecdsa_brainpoolp384r1_sign_k_umaal}
2:
	add r3, pc
3:
	push {r12, lr}
	bl {vg_ecdsa_brainpoolp384r1_sign_rfc6979}
	ldr r12, [sp], #8
	ldr lr, [sp, #4]
	ldr r12, [sp], #8
	sub sp, sp, #568
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #17
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #568
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

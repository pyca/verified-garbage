// The functions of `src/rsa_keygen.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_generate_init:
	str r4, [r0, #12]
	str r5, [r0, #20]
	mov r4, #0
	mov r5, #0
	cmp r3, #0
	beq 20f
21:
	ldrb r12, [r2, #0]
	orr r5, r5, r4, lsr #24
	lsl r4, r4, #8
	add r4, r4, r12
	add r2, r2, #1
	subs r3, r3, #1
	bne 21b
20:
	cmp r1, #512
	mov r3, #0
	adc r3, r3, #0
	movw r12, #8193
	cmp r1, r12
	mov r12, #0
	adc r12, r12, #0
	sub r3, r3, r12
	and r12, r4, #1
	cmp r4, #3
	mov r2, #0
	adc r2, r2, #0
	and r12, r12, r2
	subs r2, r5, #1
	mov r2, #0
	adc r2, r2, #0
	bic r12, r12, r2
	mov r5, #2
	sub r5, r5, r3
	mul r5, r5, r12
	and r12, r12, r3
	mov r3, #0
	sub r12, r3, r12
	lsr r2, r1, #7
	lsl r2, r2, #3
	str r3, [r0, #4]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #44]
	str r3, [r0, #48]
	mov r1, #4
	and r1, r1, r12
	str r1, [r0, #40]
	and r1, r2, r12
	str r1, [r0, #8]
	lsl r1, r2, #15
	add r1, r1, r2
	and r1, r1, r12
	str r1, [r0, #16]
	lsl r1, r2, #5
	and r1, r1, r12
	str r1, [r0, #24]
	rev r1, r4
	and r1, r1, r12
	str r1, [r0, #52]
	eor r1, r4, #3
	subs r1, r1, #1
	mov r1, #0
	adc r1, r1, #0
	lsl r3, r2, #3
	add r3, r3, r2, lsl #4
	mul r1, r1, r3
	lsl r3, r2, #6
	sub r3, r3, r1
	and r3, r3, r12
	str r3, [r0, #0]
	mov r1, r5
	ldr r4, [r0, #12]
	ldr r5, [r0, #20]
	mov r2, #0
	str r2, [r0, #12]
	str r2, [r0, #20]
	mov r0, r1
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_rsa_generate_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_inverse_umaal}
	movt lr, #:upper16:({vg_rsa_inverse_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_miller_rabin_round_umaal}
	movt lr, #:upper16:({vg_miller_rabin_round_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_rsa_generate_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #344
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #10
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
	add sp, sp, #344
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_generate:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_inverse}
	movt lr, #:upper16:({vg_rsa_inverse}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_miller_rabin_round}
	movt lr, #:upper16:({vg_miller_rabin_round}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_rsa_generate_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #344
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #10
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
	add sp, sp, #344
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

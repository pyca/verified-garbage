// The functions of `src/x448.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x448_exchange_umaal:
	push {r11, lr}
	add r11, sp, #0
	push {lr}
	push {r0}
	bl {vg_x448_umaal}
	ldr r1, [sp], #4
	movw r3, #0
	ldrb r2, [r1, #0]
	orr r3, r3, r2
	ldrb r2, [r1, #1]
	orr r3, r3, r2
	ldrb r2, [r1, #2]
	orr r3, r3, r2
	ldrb r2, [r1, #3]
	orr r3, r3, r2
	ldrb r2, [r1, #4]
	orr r3, r3, r2
	ldrb r2, [r1, #5]
	orr r3, r3, r2
	ldrb r2, [r1, #6]
	orr r3, r3, r2
	ldrb r2, [r1, #7]
	orr r3, r3, r2
	ldrb r2, [r1, #8]
	orr r3, r3, r2
	ldrb r2, [r1, #9]
	orr r3, r3, r2
	ldrb r2, [r1, #10]
	orr r3, r3, r2
	ldrb r2, [r1, #11]
	orr r3, r3, r2
	ldrb r2, [r1, #12]
	orr r3, r3, r2
	ldrb r2, [r1, #13]
	orr r3, r3, r2
	ldrb r2, [r1, #14]
	orr r3, r3, r2
	ldrb r2, [r1, #15]
	orr r3, r3, r2
	ldrb r2, [r1, #16]
	orr r3, r3, r2
	ldrb r2, [r1, #17]
	orr r3, r3, r2
	ldrb r2, [r1, #18]
	orr r3, r3, r2
	ldrb r2, [r1, #19]
	orr r3, r3, r2
	ldrb r2, [r1, #20]
	orr r3, r3, r2
	ldrb r2, [r1, #21]
	orr r3, r3, r2
	ldrb r2, [r1, #22]
	orr r3, r3, r2
	ldrb r2, [r1, #23]
	orr r3, r3, r2
	ldrb r2, [r1, #24]
	orr r3, r3, r2
	ldrb r2, [r1, #25]
	orr r3, r3, r2
	ldrb r2, [r1, #26]
	orr r3, r3, r2
	ldrb r2, [r1, #27]
	orr r3, r3, r2
	ldrb r2, [r1, #28]
	orr r3, r3, r2
	ldrb r2, [r1, #29]
	orr r3, r3, r2
	ldrb r2, [r1, #30]
	orr r3, r3, r2
	ldrb r2, [r1, #31]
	orr r3, r3, r2
	ldrb r2, [r1, #32]
	orr r3, r3, r2
	ldrb r2, [r1, #33]
	orr r3, r3, r2
	ldrb r2, [r1, #34]
	orr r3, r3, r2
	ldrb r2, [r1, #35]
	orr r3, r3, r2
	ldrb r2, [r1, #36]
	orr r3, r3, r2
	ldrb r2, [r1, #37]
	orr r3, r3, r2
	ldrb r2, [r1, #38]
	orr r3, r3, r2
	ldrb r2, [r1, #39]
	orr r3, r3, r2
	ldrb r2, [r1, #40]
	orr r3, r3, r2
	ldrb r2, [r1, #41]
	orr r3, r3, r2
	ldrb r2, [r1, #42]
	orr r3, r3, r2
	ldrb r2, [r1, #43]
	orr r3, r3, r2
	ldrb r2, [r1, #44]
	orr r3, r3, r2
	ldrb r2, [r1, #45]
	orr r3, r3, r2
	ldrb r2, [r1, #46]
	orr r3, r3, r2
	ldrb r2, [r1, #47]
	orr r3, r3, r2
	ldrb r2, [r1, #48]
	orr r3, r3, r2
	ldrb r2, [r1, #49]
	orr r3, r3, r2
	ldrb r2, [r1, #50]
	orr r3, r3, r2
	ldrb r2, [r1, #51]
	orr r3, r3, r2
	ldrb r2, [r1, #52]
	orr r3, r3, r2
	ldrb r2, [r1, #53]
	orr r3, r3, r2
	ldrb r2, [r1, #54]
	orr r3, r3, r2
	ldrb r2, [r1, #55]
	orr r3, r3, r2
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x448_base_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_gf448_r16_mul_umaal}
	movt lr, #:upper16:({vg_gf448_r16_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	bl {vg_x448_base_core}
	ldr lr, [sp, #12]
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x448_exchange:
	push {r11, lr}
	add r11, sp, #0
	push {lr}
	push {r0}
	bl {vg_x448}
	ldr r1, [sp], #4
	movw r3, #0
	ldrb r2, [r1, #0]
	orr r3, r3, r2
	ldrb r2, [r1, #1]
	orr r3, r3, r2
	ldrb r2, [r1, #2]
	orr r3, r3, r2
	ldrb r2, [r1, #3]
	orr r3, r3, r2
	ldrb r2, [r1, #4]
	orr r3, r3, r2
	ldrb r2, [r1, #5]
	orr r3, r3, r2
	ldrb r2, [r1, #6]
	orr r3, r3, r2
	ldrb r2, [r1, #7]
	orr r3, r3, r2
	ldrb r2, [r1, #8]
	orr r3, r3, r2
	ldrb r2, [r1, #9]
	orr r3, r3, r2
	ldrb r2, [r1, #10]
	orr r3, r3, r2
	ldrb r2, [r1, #11]
	orr r3, r3, r2
	ldrb r2, [r1, #12]
	orr r3, r3, r2
	ldrb r2, [r1, #13]
	orr r3, r3, r2
	ldrb r2, [r1, #14]
	orr r3, r3, r2
	ldrb r2, [r1, #15]
	orr r3, r3, r2
	ldrb r2, [r1, #16]
	orr r3, r3, r2
	ldrb r2, [r1, #17]
	orr r3, r3, r2
	ldrb r2, [r1, #18]
	orr r3, r3, r2
	ldrb r2, [r1, #19]
	orr r3, r3, r2
	ldrb r2, [r1, #20]
	orr r3, r3, r2
	ldrb r2, [r1, #21]
	orr r3, r3, r2
	ldrb r2, [r1, #22]
	orr r3, r3, r2
	ldrb r2, [r1, #23]
	orr r3, r3, r2
	ldrb r2, [r1, #24]
	orr r3, r3, r2
	ldrb r2, [r1, #25]
	orr r3, r3, r2
	ldrb r2, [r1, #26]
	orr r3, r3, r2
	ldrb r2, [r1, #27]
	orr r3, r3, r2
	ldrb r2, [r1, #28]
	orr r3, r3, r2
	ldrb r2, [r1, #29]
	orr r3, r3, r2
	ldrb r2, [r1, #30]
	orr r3, r3, r2
	ldrb r2, [r1, #31]
	orr r3, r3, r2
	ldrb r2, [r1, #32]
	orr r3, r3, r2
	ldrb r2, [r1, #33]
	orr r3, r3, r2
	ldrb r2, [r1, #34]
	orr r3, r3, r2
	ldrb r2, [r1, #35]
	orr r3, r3, r2
	ldrb r2, [r1, #36]
	orr r3, r3, r2
	ldrb r2, [r1, #37]
	orr r3, r3, r2
	ldrb r2, [r1, #38]
	orr r3, r3, r2
	ldrb r2, [r1, #39]
	orr r3, r3, r2
	ldrb r2, [r1, #40]
	orr r3, r3, r2
	ldrb r2, [r1, #41]
	orr r3, r3, r2
	ldrb r2, [r1, #42]
	orr r3, r3, r2
	ldrb r2, [r1, #43]
	orr r3, r3, r2
	ldrb r2, [r1, #44]
	orr r3, r3, r2
	ldrb r2, [r1, #45]
	orr r3, r3, r2
	ldrb r2, [r1, #46]
	orr r3, r3, r2
	ldrb r2, [r1, #47]
	orr r3, r3, r2
	ldrb r2, [r1, #48]
	orr r3, r3, r2
	ldrb r2, [r1, #49]
	orr r3, r3, r2
	ldrb r2, [r1, #50]
	orr r3, r3, r2
	ldrb r2, [r1, #51]
	orr r3, r3, r2
	ldrb r2, [r1, #52]
	orr r3, r3, r2
	ldrb r2, [r1, #53]
	orr r3, r3, r2
	ldrb r2, [r1, #54]
	orr r3, r3, r2
	ldrb r2, [r1, #55]
	orr r3, r3, r2
	sub r3, r3, #1
	lsr r0, r3, #31
	eor r0, r0, #1
	ldr lr, [sp], #4
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_x448_base:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_gf448_r16_mul}
	movt lr, #:upper16:({vg_gf448_r16_mul}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	bl {vg_x448_base_core}
	ldr lr, [sp, #12]
	add sp, sp, #16
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #16
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

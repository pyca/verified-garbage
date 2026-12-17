// The functions of `src/internal/vg_rsa_private_checked_precomputed_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_private_checked_precomputed_umaal:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #3328
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #64]
	str r2, [r12, #68]
	str r3, [r12, #72]
	ldr r0, [sp, #3384]
	str r0, [r12, #76]
	ldr r0, [sp, #3388]
	str r0, [r12, #80]
	ldr r0, [sp, #3392]
	str r0, [r12, #84]
	ldr r0, [sp, #3392]
	str r0, [r12, #0]
	ldr r0, [sp, #3396]
	str r0, [r12, #4]
	ldr r0, [sp, #3400]
	str r0, [r12, #8]
	ldr r0, [sp, #3404]
	str r0, [r12, #12]
	ldr r0, [sp, #3408]
	str r0, [r12, #16]
	ldr r0, [sp, #3412]
	str r0, [r12, #20]
	ldr r0, [sp, #3416]
	str r0, [r12, #24]
	ldr r0, [sp, #3420]
	str r0, [r12, #28]
	ldr r0, [sp, #3424]
	str r0, [r12, #32]
	ldr r0, [sp, #3428]
	str r0, [r12, #36]
	ldr r0, [sp, #3432]
	str r0, [r12, #40]
	ldr r0, [sp, #3436]
	str r0, [r12, #44]
	ldr r0, [sp, #3440]
	str r0, [r12, #48]
	ldr r0, [sp, #3444]
	str r0, [r12, #52]
	ldr r0, [sp, #3452]
	ldr r1, [sp, #72]
	add r1, r1, #7
	lsr r1, r1, #3
	lsl r1, r1, #1
	ldr lr, [sp, #3448]
	sub r0, r0, r1
	add lr, lr, r1, lsl #3
	str r0, [r12, #60]
	str lr, [r12, #56]
	add r0, sp, #128
	mov r1, r3
	bl {vg_rsa_private_crt_precomputed_umaal}
	add r12, sp, #0
	str r0, [r12, #88]
	ldr r0, [sp, #3440]
	str r0, [r12, #0]
	ldr r0, [sp, #3444]
	str r0, [r12, #4]
	add r0, sp, #0
	add r0, r0, #1152
	ldr r1, [sp, #72]
	add r1, r1, #7
	lsr r1, r1, #3
	lsl r1, r1, #1
	ldr r2, [sp, #68]
	ldr r3, [sp, #72]
	lsl lr, r1, #3
	ldr r1, [sp, #3448]
20:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 20b
	mov r0, #1
	add r12, sp, #0
	str r0, [r12, #92]
	ldr r0, [sp, #76]
	str r0, [r12, #0]
	ldr r0, [sp, #80]
	str r0, [r12, #4]
	add r0, sp, #128
	str r0, [r12, #8]
	ldr r0, [sp, #72]
	str r0, [r12, #12]
	ldr r0, [sp, #3440]
	str r0, [r12, #16]
	ldr r0, [sp, #3444]
	str r0, [r12, #20]
	ldr r0, [sp, #64]
	ldr r1, [sp, #72]
	add r2, sp, #0
	add r2, r2, #1152
	ldr r3, [sp, #72]
	add r3, r3, #7
	lsr r3, r3, #3
	lsl r3, r3, #1
	bl {vg_rsa_public_precomputed_checked_umaal}
	ldr r4, [sp, #88]
	and r4, r4, r0
	ldr r3, [sp, #92]
	and r4, r4, r3
	and r4, r4, #1
	ldr r0, [sp, #64]
	ldr r1, [sp, #84]
	ldr lr, [sp, #72]
	mov r2, #0
21:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 21b
	mov r3, #0
	sub r3, r3, r2
	orr r3, r3, r2
	lsr r3, r3, #31
	mov r2, #1
	sub r3, r2, r3
	and r2, r4, r3
	mov r12, #0
	sub r2, r12, r2
	sub r4, r12, r4
	mov r12, #2
	sub r3, r12, r3
	and r4, r4, r3
	ldr r0, [sp, #64]
	add r1, sp, #128
	ldr lr, [sp, #72]
	mov r12, #0
22:
	ldrb r3, [r1, #0]
	and r3, r3, r2
	strb r3, [r0, #0]
	strb r12, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 22b
	mov r0, r4
	add sp, sp, #3328
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #24]
	ldr r7, [sp, #28]
	ldr r8, [sp, #32]
	ldr r9, [sp, #36]
	ldr r10, [sp, #40]
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	bx lr
	.p2align 6

// The functions of `src/internal/vg_rsa_oaep_encrypt_precomputed_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_encrypt_precomputed_body:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #128
	ldr r12, [sp]
	mov r12, #0
	ldr r8, [sp, #232]
	ldr r8, [r8, #24]
	add r12, sp, #0
	ldr r0, [sp, #216]
	str r0, [r12, #64]
	ldr r0, [sp, #140]
	add r1, r8, r8
	add r1, r1, #2
	sub r0, r0, r1
	lsr r1, r0, #31
	ldr r2, [sp, #204]
	orr r1, r1, r2, lsr #10
	sub r3, r0, r2
	orr r1, r1, r3, lsr #31
	cmp r1, #0
	bne 20f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
22:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 22b
	ldr r8, [sp, #232]
	ldr r8, [r8, #24]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1
	add r0, r0, lr
	ldr r1, [sp, #208]
	mov lr, r8
23:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 23b
	add r12, sp, #0
	ldr r0, [sp, #232]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #192]
	ldr r7, [sp, #196]
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	movw r2, #0
	movw r3, #0
	ldr r4, [sp, #120]
	ldr r4, [r4, #4]
	push {r1, r7, r10, r12}
	blx r4
	ldr r1, [sp], #16
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #3328
	add r1, r1, lr
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	ldr r2, [sp, #196]
	movw r3, #0
	mov r12, r10
	ldr r4, [sp, #120]
	ldr r4, [r4, #8]
	push {r1, r12}
	blx r4
	ldr r1, [sp], #8
	ldr r8, [sp, #232]
	ldr r8, [r8, #24]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1
	add r0, r0, lr
	add r0, r0, r8
	ldr r1, [sp, #64]
	movw lr, #3328
	add r1, r1, lr
	mov lr, r8
24:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 24b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	ldr lr, [sp, #204]
	sub r0, r0, lr
	sub r0, r0, #1
	ldr r1, [sp, #200]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 25f
26:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 26b
25:
	ldr r8, [sp, #232]
	ldr r8, [r8, #24]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1
	add r0, r0, lr
	add r0, r0, r8
	ldr r1, [sp, #140]
	add r2, r8, #1
	sub r1, r1, r2
	ldr r2, [sp, #64]
	movw lr, #1
	add r2, r2, lr
	mov r3, r8
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #236]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
27:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #68]
	ldr r7, [sp, #72]
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	movw r2, #0
	movw r3, #0
	ldr r4, [sp, #120]
	ldr r4, [r4, #4]
	push {r1, r7, r10, r12}
	blx r4
	ldr r1, [sp], #16
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3456
	add r0, r0, lr
	ldr r1, [sp, #92]
	lsr r2, r1, #24
	strb r2, [r0, #0]
	lsr r2, r1, #16
	strb r2, [r0, #1]
	lsr r2, r1, #8
	strb r2, [r0, #2]
	strb r1, [r0, #3]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #3456
	add r1, r1, lr
	movw r7, #4
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	ldr r2, [sp, #72]
	movw r3, #0
	ldr r4, [sp, #120]
	ldr r4, [r4, #4]
	push {r1, r7, r10, r12}
	blx r4
	ldr r1, [sp], #16
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #3328
	add r1, r1, lr
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	ldr r2, [sp, #72]
	add r2, r2, #4
	movw r3, #0
	mov r12, r10
	ldr r4, [sp, #120]
	ldr r4, [r4, #8]
	push {r1, r12}
	blx r4
	ldr r1, [sp], #8
	add r12, sp, #0
	ldr r0, [sp, #76]
	ldr r2, [sp, #96]
	add r0, r0, r2
	ldr r1, [sp, #64]
	movw lr, #3328
	add r1, r1, lr
	ldr r3, [sp, #80]
	sub r3, r3, r2
	ldr r4, [sp, #124]
	sub r5, r3, r4
	lsr r5, r5, #31
	movw r6, #0
	sub r5, r6, r5
	eor r6, r3, r4
	and r6, r6, r5
	eor lr, r4, r6
28:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 28b
	add r12, sp, #0
	ldr r0, [sp, #92]
	add r0, r0, #1
	str r0, [r12, #92]
	ldr r0, [sp, #96]
	ldr r1, [sp, #124]
	add r0, r0, r1
	str r0, [r12, #96]
	ldr r1, [sp, #80]
	sub r0, r0, r1
	lsr r0, r0, #31
	cmp r0, #0
	bne 27b
	ldr r8, [sp, #232]
	ldr r8, [r8, #24]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1
	add r0, r0, lr
	mov r1, r8
	ldr r2, [sp, #64]
	movw lr, #1
	add r2, r2, lr
	add r2, r2, r8
	ldr r3, [sp, #140]
	add r4, r8, #1
	sub r3, r3, r4
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #236]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
29:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #68]
	ldr r7, [sp, #72]
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	movw r2, #0
	movw r3, #0
	ldr r4, [sp, #120]
	ldr r4, [r4, #4]
	push {r1, r7, r10, r12}
	blx r4
	ldr r1, [sp], #16
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3456
	add r0, r0, lr
	ldr r1, [sp, #92]
	lsr r2, r1, #24
	strb r2, [r0, #0]
	lsr r2, r1, #16
	strb r2, [r0, #1]
	lsr r2, r1, #8
	strb r2, [r0, #2]
	strb r1, [r0, #3]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #3456
	add r1, r1, lr
	movw r7, #4
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	ldr r2, [sp, #72]
	movw r3, #0
	ldr r4, [sp, #120]
	ldr r4, [r4, #4]
	push {r1, r7, r10, r12}
	blx r4
	ldr r1, [sp], #16
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #3072
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #3328
	add r1, r1, lr
	ldr r10, [sp, #64]
	movw lr, #3520
	add r10, r10, lr
	ldr r2, [sp, #72]
	add r2, r2, #4
	movw r3, #0
	mov r12, r10
	ldr r4, [sp, #120]
	ldr r4, [r4, #8]
	push {r1, r12}
	blx r4
	ldr r1, [sp], #8
	add r12, sp, #0
	ldr r0, [sp, #76]
	ldr r2, [sp, #96]
	add r0, r0, r2
	ldr r1, [sp, #64]
	movw lr, #3328
	add r1, r1, lr
	ldr r3, [sp, #80]
	sub r3, r3, r2
	ldr r4, [sp, #124]
	sub r5, r3, r4
	lsr r5, r5, #31
	movw r6, #0
	sub r5, r6, r5
	eor r6, r3, r4
	and r6, r6, r5
	eor lr, r4, r6
210:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 210b
	add r12, sp, #0
	ldr r0, [sp, #92]
	add r0, r0, #1
	str r0, [r12, #92]
	ldr r0, [sp, #96]
	ldr r1, [sp, #124]
	add r0, r0, r1
	str r0, [r12, #96]
	ldr r1, [sp, #80]
	sub r0, r0, r1
	lsr r0, r0, #31
	cmp r0, #0
	bne 29b
	add r12, sp, #0
	ldr r0, [sp, #184]
	str r0, [r12, #0]
	ldr r0, [sp, #188]
	str r0, [r12, #4]
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	str r0, [r12, #8]
	ldr r0, [sp, #140]
	str r0, [r12, #12]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #16]
	ldr r0, [sp, #220]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #20]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #224]
	ldr r3, [sp, #228]
	ldr r12, [sp, #168]
	blx r12
	b 21f
20:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
211:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 211b
	movw r0, #0
21:
	add sp, sp, #128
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

// The functions of `src/aes_ccm.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ccm_seal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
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
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #52]
	str lr, [r12, #20]
	ldr lr, [sp, #28]
	sub sp, sp, #2592
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #2592]
	str lr, [r12, #0]
	ldr lr, [sp, #2596]
	str lr, [r12, #4]
	ldr lr, [sp, #2600]
	str lr, [r12, #8]
	ldr lr, [sp, #2604]
	str lr, [r12, #12]
	ldr lr, [sp, #2608]
	str lr, [r12, #16]
	ldr lr, [sp, #2612]
	str lr, [r12, #20]
	add lr, sp, #32
	str lr, [r12, #24]
	ldr lr, [sp, #28]
	ldr r12, [sp, #24]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #160]
	mov r7, r12
	mov r9, r0
	mov r8, r1
	mov r0, #0
	str r0, [r7, #48]
	str r0, [r7, #52]
	str r0, [r7, #56]
	str r0, [r7, #60]
	mov r10, #14
	sub r10, r10, r3
	strb r10, [r7, #48]
	mov r1, r2
	add r2, r7, #49
20:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 20b
	ldr r0, [sp, #20]
	lsl r0, r0, #2
	sub r0, r0, #8
	add r0, r0, r10
	ldr r1, [sp, #4]
	cmp r1, #0
	beq 21f
	add r0, r0, #64
21:
	ldr r1, [r7, #48]
	eor r1, r1, r10
	orr r1, r1, r0
	str r1, [r7, #32]
	ldr r1, [r7, #52]
	str r1, [r7, #36]
	ldr r1, [r7, #56]
	str r1, [r7, #40]
	ldr r1, [r7, #60]
	ldr r2, [sp, #12]
	rev r2, r2
	orr r1, r1, r2
	str r1, [r7, #44]
	mov r0, #0
	str r0, [r7, #0]
	str r0, [r7, #4]
	str r0, [r7, #8]
	str r0, [r7, #12]
	mov r0, r9
	mov r1, r8
	add r2, r7, #0
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	cmp r5, #0
	beq 22f
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	mov r0, #65280
	cmp r5, r0
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 23f
	rev r0, r5
	lsl r1, r0, #16
	movw r2, #65279
	orr r1, r1, r2
	str r1, [r7, #32]
	lsr r0, r0, #16
	str r0, [r7, #36]
	mov r6, #6
	b 24f
23:
	rev r0, r5
	lsr r0, r0, #16
	str r0, [r7, #32]
	mov r6, #2
24:
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 25f
	b 26f
25:
	mov r3, r5
26:
	mov r1, r4
	add r2, r7, #32
	add r2, r2, r6
	add r4, r4, r3
	sub r5, r5, r3
27:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 27b
	mov r0, r9
	mov r1, r8
	add r2, r7, #0
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	beq 28f
	mov r0, r9
	mov r1, r8
	add r2, r7, #0
	add lr, r7, #384
	mov r3, r4
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
28:
	and r6, r5, #15
	cmp r6, #0
	beq 29f
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	sub r1, r5, r6
	add r1, r1, r4
	add r2, r7, #32
	mov r3, r6
210:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 210b
	mov r0, r9
	mov r1, r8
	add r2, r7, #0
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
29:
22:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	lsr r12, r5, #4
	cmp r12, #0
	beq 211f
	mov r0, r9
	mov r1, r8
	add r2, r7, #0
	add lr, r7, #384
	mov r3, r4
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
211:
	and r6, r5, #15
	cmp r6, #0
	beq 212f
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	sub r1, r5, r6
	add r1, r1, r4
	add r2, r7, #32
	mov r3, r6
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
	mov r0, r9
	mov r1, r8
	add r2, r7, #0
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
212:
	mov r0, #0
	ldr r1, [r7, #48]
	str r1, [r7, #64]
	ldr r1, [r7, #52]
	str r1, [r7, #68]
	ldr r1, [r7, #56]
	str r1, [r7, #72]
	ldr r1, [r7, #60]
	rev r0, r0
	orr r1, r1, r0
	str r1, [r7, #76]
	mov r0, r9
	mov r1, r8
	add r2, r7, #64
	add lr, r7, #384
	add r3, r7, #0
	mov r12, #1
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	lsr r12, r5, #4
	cmp r12, #0
	beq 214f
	mov r0, #1
	ldr r1, [r7, #48]
	str r1, [r7, #64]
	ldr r1, [r7, #52]
	str r1, [r7, #68]
	ldr r1, [r7, #56]
	str r1, [r7, #72]
	ldr r1, [r7, #60]
	rev r0, r0
	orr r1, r1, r0
	str r1, [r7, #76]
	mov r0, r9
	mov r1, r8
	add r2, r7, #64
	add lr, r7, #384
	mov r3, r4
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
214:
	and r6, r5, #15
	cmp r6, #0
	beq 215f
	mov r0, #0
	str r0, [r7, #80]
	str r0, [r7, #84]
	str r0, [r7, #88]
	str r0, [r7, #92]
	lsr r0, r5, #4
	add r0, r0, #1
	ldr r1, [r7, #48]
	str r1, [r7, #64]
	ldr r1, [r7, #52]
	str r1, [r7, #68]
	ldr r1, [r7, #56]
	str r1, [r7, #72]
	ldr r1, [r7, #60]
	rev r0, r0
	orr r1, r1, r0
	str r1, [r7, #76]
	mov r0, r9
	mov r1, r8
	add r2, r7, #64
	add lr, r7, #384
	add r3, r7, #80
	mov r12, #1
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r7, #80
	sub r2, r5, r6
	add r2, r2, r4
	mov r3, r6
216:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 216b
215:
	mov r1, r7
	ldr r2, [sp, #16]
	ldr r3, [sp, #20]
217:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 217b
	ldr r4, [r7, #128]
	ldr r5, [r7, #132]
	ldr r6, [r7, #136]
	ldr r8, [r7, #144]
	ldr r9, [r7, #148]
	ldr r10, [r7, #152]
	ldr lr, [r7, #160]
	ldr r7, [r7, #140]
	add sp, sp, #2592
	sub sp, sp, #2608
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
218:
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
	bne 218b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2608
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_aes_ccm_open:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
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
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #52]
	str lr, [r12, #20]
	ldr lr, [sp, #28]
	sub sp, sp, #2592
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #2592]
	str lr, [r12, #0]
	ldr lr, [sp, #2596]
	str lr, [r12, #4]
	ldr lr, [sp, #2600]
	str lr, [r12, #8]
	ldr lr, [sp, #2604]
	str lr, [r12, #12]
	ldr lr, [sp, #2608]
	str lr, [r12, #16]
	ldr lr, [sp, #2612]
	str lr, [r12, #20]
	add lr, sp, #32
	str lr, [r12, #24]
	ldr lr, [sp, #28]
	ldr r12, [sp, #24]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #160]
	mov r7, r12
	mov r9, r0
	mov r8, r1
	mov r0, #0
	str r0, [r7, #48]
	str r0, [r7, #52]
	str r0, [r7, #56]
	str r0, [r7, #60]
	mov r10, #14
	sub r10, r10, r3
	strb r10, [r7, #48]
	mov r1, r2
	add r2, r7, #49
20:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 20b
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	lsr r12, r5, #4
	cmp r12, #0
	beq 21f
	mov r0, #1
	ldr r1, [r7, #48]
	str r1, [r7, #64]
	ldr r1, [r7, #52]
	str r1, [r7, #68]
	ldr r1, [r7, #56]
	str r1, [r7, #72]
	ldr r1, [r7, #60]
	rev r0, r0
	orr r1, r1, r0
	str r1, [r7, #76]
	mov r0, r9
	mov r1, r8
	add r2, r7, #64
	add lr, r7, #384
	mov r3, r4
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
21:
	and r6, r5, #15
	cmp r6, #0
	beq 22f
	mov r0, #0
	str r0, [r7, #80]
	str r0, [r7, #84]
	str r0, [r7, #88]
	str r0, [r7, #92]
	lsr r0, r5, #4
	add r0, r0, #1
	ldr r1, [r7, #48]
	str r1, [r7, #64]
	ldr r1, [r7, #52]
	str r1, [r7, #68]
	ldr r1, [r7, #56]
	str r1, [r7, #72]
	ldr r1, [r7, #60]
	rev r0, r0
	orr r1, r1, r0
	str r1, [r7, #76]
	mov r0, r9
	mov r1, r8
	add r2, r7, #64
	add lr, r7, #384
	add r3, r7, #80
	mov r12, #1
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r7, #80
	sub r2, r5, r6
	add r2, r2, r4
	mov r3, r6
23:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 23b
22:
	ldr r0, [sp, #20]
	lsl r0, r0, #2
	sub r0, r0, #8
	add r0, r0, r10
	ldr r1, [sp, #4]
	cmp r1, #0
	beq 24f
	add r0, r0, #64
24:
	ldr r1, [r7, #48]
	eor r1, r1, r10
	orr r1, r1, r0
	str r1, [r7, #32]
	ldr r1, [r7, #52]
	str r1, [r7, #36]
	ldr r1, [r7, #56]
	str r1, [r7, #40]
	ldr r1, [r7, #60]
	ldr r2, [sp, #12]
	rev r2, r2
	orr r1, r1, r2
	str r1, [r7, #44]
	mov r0, #0
	str r0, [r7, #112]
	str r0, [r7, #116]
	str r0, [r7, #120]
	str r0, [r7, #124]
	mov r0, r9
	mov r1, r8
	add r2, r7, #112
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	cmp r5, #0
	beq 25f
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	mov r0, #65280
	cmp r5, r0
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 26f
	rev r0, r5
	lsl r1, r0, #16
	movw r2, #65279
	orr r1, r1, r2
	str r1, [r7, #32]
	lsr r0, r0, #16
	str r0, [r7, #36]
	mov r6, #6
	b 27f
26:
	rev r0, r5
	lsr r0, r0, #16
	str r0, [r7, #32]
	mov r6, #2
27:
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 28f
	b 29f
28:
	mov r3, r5
29:
	mov r1, r4
	add r2, r7, #32
	add r2, r2, r6
	add r4, r4, r3
	sub r5, r5, r3
210:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 210b
	mov r0, r9
	mov r1, r8
	add r2, r7, #112
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
	lsr r12, r5, #4
	cmp r12, #0
	beq 211f
	mov r0, r9
	mov r1, r8
	add r2, r7, #112
	add lr, r7, #384
	mov r3, r4
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
211:
	and r6, r5, #15
	cmp r6, #0
	beq 212f
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	sub r1, r5, r6
	add r1, r1, r4
	add r2, r7, #32
	mov r3, r6
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
	mov r0, r9
	mov r1, r8
	add r2, r7, #112
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
212:
25:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	lsr r12, r5, #4
	cmp r12, #0
	beq 214f
	mov r0, r9
	mov r1, r8
	add r2, r7, #112
	add lr, r7, #384
	mov r3, r4
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
214:
	and r6, r5, #15
	cmp r6, #0
	beq 215f
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	sub r1, r5, r6
	add r1, r1, r4
	add r2, r7, #32
	mov r3, r6
216:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 216b
	mov r0, r9
	mov r1, r8
	add r2, r7, #112
	add lr, r7, #384
	add r3, r7, #32
	mov r12, #1
	push {r12, lr}
	bl {vg_cmac_aes_update}
	ldr r12, [sp], #8
215:
	mov r0, #0
	ldr r1, [r7, #48]
	str r1, [r7, #64]
	ldr r1, [r7, #52]
	str r1, [r7, #68]
	ldr r1, [r7, #56]
	str r1, [r7, #72]
	ldr r1, [r7, #60]
	rev r0, r0
	orr r1, r1, r0
	str r1, [r7, #76]
	mov r0, r9
	mov r1, r8
	add r2, r7, #64
	add lr, r7, #384
	add r3, r7, #112
	mov r12, #1
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r6, [sp, #20]
	ldr r1, [sp, #16]
	mov r0, #0
	str r0, [r7, #256]
	str r0, [r7, #260]
	str r0, [r7, #264]
	str r0, [r7, #268]
	add r2, r7, #256
	mov r3, r6
217:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 217b
	mov r0, #0
	str r0, [r7, #240]
	str r0, [r7, #244]
	str r0, [r7, #248]
	str r0, [r7, #252]
	add r1, r7, #112
	add r2, r7, #240
	mov r3, r6
218:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 218b
	ldr r0, [r7, #240]
	ldr r2, [r7, #256]
	eor r0, r0, r2
	ldr r1, [r7, #244]
	ldr r2, [r7, #260]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r7, #248]
	ldr r2, [r7, #264]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r7, #252]
	ldr r2, [r7, #268]
	eor r1, r1, r2
	orr r0, r0, r1
	mov r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	mov r1, #1
	sub r0, r1, r0
	mov r6, r0
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r1, #0
	sub r1, r1, r6
	cmp r5, #0
	beq 219f
220:
	ldrb r12, [r4, #0]
	and r12, r12, r1
	strb r12, [r4, #0]
	add r4, r4, #1
	subs r5, r5, #1
	bne 220b
219:
	mov r0, r6
	ldr r4, [r7, #128]
	ldr r5, [r7, #132]
	ldr r6, [r7, #136]
	ldr r8, [r7, #144]
	ldr r9, [r7, #148]
	ldr r10, [r7, #152]
	ldr lr, [r7, #160]
	ldr r7, [r7, #140]
	add sp, sp, #2592
	sub sp, sp, #2608
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
221:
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
	bne 221b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2608
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

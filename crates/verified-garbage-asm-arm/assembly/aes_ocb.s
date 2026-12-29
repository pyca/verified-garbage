// The functions of `src/aes_ocb.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_ocb_init:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #2560
	ldr r12, [sp]
	mov r12, #0
	add r3, sp, #0
	str r4, [r3, #128]
	str r5, [r3, #132]
	str r6, [r3, #136]
	str r7, [r3, #140]
	str r8, [r3, #144]
	str r9, [r3, #148]
	str r10, [r3, #152]
	str lr, [r3, #160]
	mov r7, r3
	mov r9, r2
	lsr r8, r1, #2
	add r8, r8, #6
	add r3, r7, #512
	bl {vg_aes_expand_key_scratch}
	mov r0, #0
	str r0, [r9, #240]
	str r0, [r9, #244]
	str r0, [r9, #248]
	str r0, [r9, #252]
	str r0, [r7, #96]
	str r0, [r7, #100]
	str r0, [r7, #104]
	str r0, [r7, #108]
	mov r0, r9
	mov r1, r8
	add r2, r7, #96
	add r3, r9, #240
	mov r12, #1
	add lr, r7, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r4, [r7, #128]
	ldr r5, [r7, #132]
	ldr r6, [r7, #136]
	ldr r8, [r7, #144]
	ldr r9, [r7, #148]
	ldr r10, [r7, #152]
	ldr lr, [r7, #160]
	ldr r7, [r7, #140]
	add sp, sp, #2560
	sub sp, sp, #2576
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #80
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
	add sp, sp, #2576
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_aes_ocb_seal:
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
	mov r10, r0
	mov r9, r1
	mov r4, r2
	mov r5, r3
	ldr r0, [r10, #240]
	ldr r1, [r10, #244]
	ldr r2, [r10, #248]
	ldr r3, [r10, #252]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #64]
	str r1, [r7, #68]
	str r2, [r7, #72]
	str r3, [r7, #76]
	ldr r0, [r7, #64]
	ldr r1, [r7, #68]
	ldr r2, [r7, #72]
	ldr r3, [r7, #76]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #80]
	str r1, [r7, #84]
	str r2, [r7, #88]
	str r3, [r7, #92]
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	mov r0, #0
	str r0, [r7, #112]
	str r0, [r7, #116]
	str r0, [r7, #120]
	str r0, [r7, #124]
	add r2, r7, #127
	sub r2, r2, r5
	mov r0, #1
	strb r0, [r2, #0]
	add r2, r2, #1
	mov r1, r4
	mov r3, r5
20:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 20b
	ldr r0, [sp, #20]
	and r0, r0, #15
	lsl r0, r0, #4
	ldrb r1, [r7, #112]
	orr r1, r1, r0
	strb r1, [r7, #112]
	ldrb r1, [r7, #127]
	and r0, r1, #63
	str r0, [r7, #208]
	and r1, r1, #192
	strb r1, [r7, #127]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #112
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #112]
	ldr r1, [r7, #116]
	ldr r2, [r7, #120]
	ldr r3, [r7, #124]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsl r4, r0, #8
	orr r4, r4, r1, lsr #24
	eor r4, r4, r0
	lsl r5, r1, #8
	orr r5, r5, r2, lsr #24
	eor r5, r5, r1
	ldr r6, [r7, #208]
	and r12, r6, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #1
	orr lr, lr, r1, lsr #31
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #1
	orr lr, lr, r2, lsr #31
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #1
	orr lr, lr, r3, lsr #31
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #1
	orr lr, lr, r4, lsr #31
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #1
	orr lr, lr, r5, lsr #31
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #1
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #1
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #2
	orr lr, lr, r1, lsr #30
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #2
	orr lr, lr, r2, lsr #30
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #2
	orr lr, lr, r3, lsr #30
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #2
	orr lr, lr, r4, lsr #30
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #2
	orr lr, lr, r5, lsr #30
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #2
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #2
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #4
	orr lr, lr, r1, lsr #28
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #4
	orr lr, lr, r2, lsr #28
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #4
	orr lr, lr, r3, lsr #28
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #4
	orr lr, lr, r4, lsr #28
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #4
	orr lr, lr, r5, lsr #28
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #4
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #3
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #8
	orr lr, lr, r1, lsr #24
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #8
	orr lr, lr, r2, lsr #24
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #8
	orr lr, lr, r3, lsr #24
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #8
	orr lr, lr, r4, lsr #24
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #8
	orr lr, lr, r5, lsr #24
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #8
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #4
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #16
	orr lr, lr, r1, lsr #16
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #16
	orr lr, lr, r2, lsr #16
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #16
	orr lr, lr, r3, lsr #16
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #16
	orr lr, lr, r4, lsr #16
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #16
	orr lr, lr, r5, lsr #16
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #16
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #5
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	mov lr, r1
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	mov lr, r2
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	mov lr, r3
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	mov lr, r4
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	mov lr, r5
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	mov lr, #0
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #16]
	str r1, [r7, #20]
	str r2, [r7, #24]
	str r3, [r7, #28]
	str r0, [r7, #224]
	str r1, [r7, #228]
	str r2, [r7, #232]
	str r3, [r7, #236]
	mov r0, #0
	str r0, [r7, #48]
	str r0, [r7, #52]
	str r0, [r7, #56]
	str r0, [r7, #60]
	mov r0, #0
	str r0, [r7, #192]
	str r0, [r7, #196]
	str r0, [r7, #200]
	str r0, [r7, #204]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	lsr r5, r5, #4
	mov r6, #1
	cmp r5, #0
	beq 21f
22:
	ldr r12, [sp, #4]
	lsr r12, r12, #4
	add r12, r12, #1
	sub r12, r12, r6
	lsr lr, r12, #4
	cmp lr, #0
	beq 23f
	mov r5, #16
	b 24f
23:
	mov r5, r12
24:
	str r5, [r7, #212]
	add r8, r7, #256
25:
	ldr r0, [r7, #80]
	ldr r1, [r7, #84]
	ldr r2, [r7, #88]
	ldr r3, [r7, #92]
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	mov lr, r6
	and r12, lr, #1
	cmp r12, #0
	beq 26f
	b 27f
26:
28:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr lr, lr, #1
	and r12, lr, #1
	cmp r12, #0
	beq 28b
27:
	ldr r0, [r7, #192]
	ldr r1, [r7, #96]
	eor r0, r0, r1
	str r0, [r7, #192]
	ldr r0, [r7, #196]
	ldr r1, [r7, #100]
	eor r0, r0, r1
	str r0, [r7, #196]
	ldr r0, [r7, #200]
	ldr r1, [r7, #104]
	eor r0, r0, r1
	str r0, [r7, #200]
	ldr r0, [r7, #204]
	ldr r1, [r7, #108]
	eor r0, r0, r1
	str r0, [r7, #204]
	ldr r0, [r4, #0]
	ldr r1, [r7, #192]
	eor r0, r0, r1
	str r0, [r8, #0]
	ldr r0, [r4, #4]
	ldr r1, [r7, #196]
	eor r0, r0, r1
	str r0, [r8, #4]
	ldr r0, [r4, #8]
	ldr r1, [r7, #200]
	eor r0, r0, r1
	str r0, [r8, #8]
	ldr r0, [r4, #12]
	ldr r1, [r7, #204]
	eor r0, r0, r1
	str r0, [r8, #12]
	add r8, r8, #16
	add r4, r4, #16
	add r6, r6, #1
	subs r5, r5, #1
	bne 25b
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #256
	ldr r3, [r7, #212]
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	add r8, r7, #256
	ldr r5, [r7, #212]
29:
	ldr r0, [r7, #48]
	ldr r1, [r8, #0]
	eor r0, r0, r1
	str r0, [r7, #48]
	ldr r0, [r7, #52]
	ldr r1, [r8, #4]
	eor r0, r0, r1
	str r0, [r7, #52]
	ldr r0, [r7, #56]
	ldr r1, [r8, #8]
	eor r0, r0, r1
	str r0, [r7, #56]
	ldr r0, [r7, #60]
	ldr r1, [r8, #12]
	eor r0, r0, r1
	str r0, [r7, #60]
	add r8, r8, #16
	subs r5, r5, #1
	bne 29b
	ldr r12, [sp, #4]
	lsr r12, r12, #4
	add r12, r12, #1
	sub r12, r12, r6
	cmp r12, #0
	bne 22b
21:
	ldr r5, [sp, #4]
	and r5, r5, #15
	cmp r5, #0
	beq 210f
	ldr r0, [r7, #192]
	ldr r1, [r10, #240]
	eor r0, r0, r1
	str r0, [r7, #192]
	ldr r0, [r7, #196]
	ldr r1, [r10, #244]
	eor r0, r0, r1
	str r0, [r7, #196]
	ldr r0, [r7, #200]
	ldr r1, [r10, #248]
	eor r0, r0, r1
	str r0, [r7, #200]
	ldr r0, [r7, #204]
	ldr r1, [r10, #252]
	eor r0, r0, r1
	str r0, [r7, #204]
	mov r0, #0
	str r0, [r7, #256]
	str r0, [r7, #260]
	str r0, [r7, #264]
	str r0, [r7, #268]
	add r2, r7, #256
	mov r1, r4
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
	mov r0, #128
	strb r0, [r2, #0]
	ldr r0, [r7, #256]
	ldr r1, [r7, #192]
	eor r0, r0, r1
	str r0, [r7, #256]
	ldr r0, [r7, #260]
	ldr r1, [r7, #196]
	eor r0, r0, r1
	str r0, [r7, #260]
	ldr r0, [r7, #264]
	ldr r1, [r7, #200]
	eor r0, r0, r1
	str r0, [r7, #264]
	ldr r0, [r7, #268]
	ldr r1, [r7, #204]
	eor r0, r0, r1
	str r0, [r7, #268]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #256
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #48]
	ldr r1, [r7, #256]
	eor r0, r0, r1
	str r0, [r7, #48]
	ldr r0, [r7, #52]
	ldr r1, [r7, #260]
	eor r0, r0, r1
	str r0, [r7, #52]
	ldr r0, [r7, #56]
	ldr r1, [r7, #264]
	eor r0, r0, r1
	str r0, [r7, #56]
	ldr r0, [r7, #60]
	ldr r1, [r7, #268]
	eor r0, r0, r1
	str r0, [r7, #60]
210:
	ldr r8, [sp, #8]
	ldr r5, [sp, #12]
	lsr r5, r5, #4
	cmp r5, #0
	beq 212f
	mov r4, r8
	mov r6, #1
213:
	ldr r0, [r7, #80]
	ldr r1, [r7, #84]
	ldr r2, [r7, #88]
	ldr r3, [r7, #92]
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	mov lr, r6
	and r12, lr, #1
	cmp r12, #0
	beq 214f
	b 215f
214:
216:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr lr, lr, #1
	and r12, lr, #1
	cmp r12, #0
	beq 216b
215:
	ldr r0, [r7, #16]
	ldr r1, [r7, #96]
	eor r0, r0, r1
	str r0, [r7, #16]
	ldr r0, [r7, #20]
	ldr r1, [r7, #100]
	eor r0, r0, r1
	str r0, [r7, #20]
	ldr r0, [r7, #24]
	ldr r1, [r7, #104]
	eor r0, r0, r1
	str r0, [r7, #24]
	ldr r0, [r7, #28]
	ldr r1, [r7, #108]
	eor r0, r0, r1
	str r0, [r7, #28]
	ldr r0, [r7, #32]
	ldr r1, [r4, #0]
	eor r0, r0, r1
	str r0, [r7, #32]
	ldr r0, [r7, #36]
	ldr r1, [r4, #4]
	eor r0, r0, r1
	str r0, [r7, #36]
	ldr r0, [r7, #40]
	ldr r1, [r4, #8]
	eor r0, r0, r1
	str r0, [r7, #40]
	ldr r0, [r7, #44]
	ldr r1, [r4, #12]
	eor r0, r0, r1
	str r0, [r7, #44]
	ldr r0, [r4, #0]
	ldr r1, [r7, #16]
	eor r0, r0, r1
	str r0, [r4, #0]
	ldr r0, [r4, #4]
	ldr r1, [r7, #20]
	eor r0, r0, r1
	str r0, [r4, #4]
	ldr r0, [r4, #8]
	ldr r1, [r7, #24]
	eor r0, r0, r1
	str r0, [r4, #8]
	ldr r0, [r4, #12]
	ldr r1, [r7, #28]
	eor r0, r0, r1
	str r0, [r4, #12]
	add r4, r4, #16
	add r6, r6, #1
	subs r5, r5, #1
	bne 213b
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	mov r2, r8
	sub r3, r6, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #224]
	ldr r1, [r7, #228]
	ldr r2, [r7, #232]
	ldr r3, [r7, #236]
	str r0, [r7, #16]
	str r1, [r7, #20]
	str r2, [r7, #24]
	str r3, [r7, #28]
	sub r5, r6, #1
	mov r4, r8
	mov r6, #1
217:
	ldr r0, [r7, #80]
	ldr r1, [r7, #84]
	ldr r2, [r7, #88]
	ldr r3, [r7, #92]
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	mov lr, r6
	and r12, lr, #1
	cmp r12, #0
	beq 218f
	b 219f
218:
220:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr lr, lr, #1
	and r12, lr, #1
	cmp r12, #0
	beq 220b
219:
	ldr r0, [r7, #16]
	ldr r1, [r7, #96]
	eor r0, r0, r1
	str r0, [r7, #16]
	ldr r0, [r7, #20]
	ldr r1, [r7, #100]
	eor r0, r0, r1
	str r0, [r7, #20]
	ldr r0, [r7, #24]
	ldr r1, [r7, #104]
	eor r0, r0, r1
	str r0, [r7, #24]
	ldr r0, [r7, #28]
	ldr r1, [r7, #108]
	eor r0, r0, r1
	str r0, [r7, #28]
	ldr r0, [r4, #0]
	ldr r1, [r7, #16]
	eor r0, r0, r1
	str r0, [r4, #0]
	ldr r0, [r4, #4]
	ldr r1, [r7, #20]
	eor r0, r0, r1
	str r0, [r4, #4]
	ldr r0, [r4, #8]
	ldr r1, [r7, #24]
	eor r0, r0, r1
	str r0, [r4, #8]
	ldr r0, [r4, #12]
	ldr r1, [r7, #28]
	eor r0, r0, r1
	str r0, [r4, #12]
	add r4, r4, #16
	add r6, r6, #1
	subs r5, r5, #1
	bne 217b
212:
	ldr r5, [sp, #12]
	and r5, r5, #15
	ldr r4, [sp, #12]
	sub r4, r4, r5
	add r4, r4, r8
	cmp r5, #0
	beq 221f
	ldr r0, [r7, #16]
	ldr r1, [r10, #240]
	eor r0, r0, r1
	str r0, [r7, #16]
	ldr r0, [r7, #20]
	ldr r1, [r10, #244]
	eor r0, r0, r1
	str r0, [r7, #20]
	ldr r0, [r7, #24]
	ldr r1, [r10, #248]
	eor r0, r0, r1
	str r0, [r7, #24]
	ldr r0, [r7, #28]
	ldr r1, [r10, #252]
	eor r0, r0, r1
	str r0, [r7, #28]
	ldr r0, [r7, #16]
	ldr r1, [r7, #20]
	ldr r2, [r7, #24]
	ldr r3, [r7, #28]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #112
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	add r2, r7, #176
	mov r1, r4
	mov r3, r5
222:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 222b
	mov r0, #128
	strb r0, [r2, #0]
	ldr r0, [r7, #32]
	ldr r1, [r7, #176]
	eor r0, r0, r1
	str r0, [r7, #32]
	ldr r0, [r7, #36]
	ldr r1, [r7, #180]
	eor r0, r0, r1
	str r0, [r7, #36]
	ldr r0, [r7, #40]
	ldr r1, [r7, #184]
	eor r0, r0, r1
	str r0, [r7, #40]
	ldr r0, [r7, #44]
	ldr r1, [r7, #188]
	eor r0, r0, r1
	str r0, [r7, #44]
	add r1, r7, #112
	mov r2, r4
	mov r3, r5
223:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 223b
221:
	ldr r0, [r7, #32]
	ldr r1, [r7, #36]
	ldr r2, [r7, #40]
	ldr r3, [r7, #44]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	ldr r0, [r7, #112]
	ldr r1, [r7, #16]
	eor r0, r0, r1
	str r0, [r7, #112]
	ldr r0, [r7, #116]
	ldr r1, [r7, #20]
	eor r0, r0, r1
	str r0, [r7, #116]
	ldr r0, [r7, #120]
	ldr r1, [r7, #24]
	eor r0, r0, r1
	str r0, [r7, #120]
	ldr r0, [r7, #124]
	ldr r1, [r7, #28]
	eor r0, r0, r1
	str r0, [r7, #124]
	ldr r0, [r7, #112]
	ldr r1, [r7, #64]
	eor r0, r0, r1
	str r0, [r7, #112]
	ldr r0, [r7, #116]
	ldr r1, [r7, #68]
	eor r0, r0, r1
	str r0, [r7, #116]
	ldr r0, [r7, #120]
	ldr r1, [r7, #72]
	eor r0, r0, r1
	str r0, [r7, #120]
	ldr r0, [r7, #124]
	ldr r1, [r7, #76]
	eor r0, r0, r1
	str r0, [r7, #124]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #112
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #112]
	ldr r1, [r7, #116]
	ldr r2, [r7, #120]
	ldr r3, [r7, #124]
	str r0, [r7, #0]
	str r1, [r7, #4]
	str r2, [r7, #8]
	str r3, [r7, #12]
	ldr r0, [r7, #0]
	ldr r1, [r7, #48]
	eor r0, r0, r1
	str r0, [r7, #0]
	ldr r0, [r7, #4]
	ldr r1, [r7, #52]
	eor r0, r0, r1
	str r0, [r7, #4]
	ldr r0, [r7, #8]
	ldr r1, [r7, #56]
	eor r0, r0, r1
	str r0, [r7, #8]
	ldr r0, [r7, #12]
	ldr r1, [r7, #60]
	eor r0, r0, r1
	str r0, [r7, #12]
	ldr r2, [sp, #16]
	mov r1, r7
	ldr r3, [sp, #20]
224:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 224b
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
225:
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
	bne 225b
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

vg_aes_ocb_open:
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
	mov r10, r0
	mov r9, r1
	mov r4, r2
	mov r5, r3
	ldr r0, [r10, #240]
	ldr r1, [r10, #244]
	ldr r2, [r10, #248]
	ldr r3, [r10, #252]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #64]
	str r1, [r7, #68]
	str r2, [r7, #72]
	str r3, [r7, #76]
	ldr r0, [r7, #64]
	ldr r1, [r7, #68]
	ldr r2, [r7, #72]
	ldr r3, [r7, #76]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #80]
	str r1, [r7, #84]
	str r2, [r7, #88]
	str r3, [r7, #92]
	mov r0, #0
	str r0, [r7, #32]
	str r0, [r7, #36]
	str r0, [r7, #40]
	str r0, [r7, #44]
	mov r0, #0
	str r0, [r7, #112]
	str r0, [r7, #116]
	str r0, [r7, #120]
	str r0, [r7, #124]
	add r2, r7, #127
	sub r2, r2, r5
	mov r0, #1
	strb r0, [r2, #0]
	add r2, r2, #1
	mov r1, r4
	mov r3, r5
20:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 20b
	ldr r0, [sp, #20]
	and r0, r0, #15
	lsl r0, r0, #4
	ldrb r1, [r7, #112]
	orr r1, r1, r0
	strb r1, [r7, #112]
	ldrb r1, [r7, #127]
	and r0, r1, #63
	str r0, [r7, #208]
	and r1, r1, #192
	strb r1, [r7, #127]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #112
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #112]
	ldr r1, [r7, #116]
	ldr r2, [r7, #120]
	ldr r3, [r7, #124]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsl r4, r0, #8
	orr r4, r4, r1, lsr #24
	eor r4, r4, r0
	lsl r5, r1, #8
	orr r5, r5, r2, lsr #24
	eor r5, r5, r1
	ldr r6, [r7, #208]
	and r12, r6, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #1
	orr lr, lr, r1, lsr #31
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #1
	orr lr, lr, r2, lsr #31
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #1
	orr lr, lr, r3, lsr #31
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #1
	orr lr, lr, r4, lsr #31
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #1
	orr lr, lr, r5, lsr #31
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #1
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #1
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #2
	orr lr, lr, r1, lsr #30
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #2
	orr lr, lr, r2, lsr #30
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #2
	orr lr, lr, r3, lsr #30
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #2
	orr lr, lr, r4, lsr #30
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #2
	orr lr, lr, r5, lsr #30
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #2
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #2
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #4
	orr lr, lr, r1, lsr #28
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #4
	orr lr, lr, r2, lsr #28
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #4
	orr lr, lr, r3, lsr #28
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #4
	orr lr, lr, r4, lsr #28
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #4
	orr lr, lr, r5, lsr #28
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #4
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #3
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #8
	orr lr, lr, r1, lsr #24
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #8
	orr lr, lr, r2, lsr #24
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #8
	orr lr, lr, r3, lsr #24
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #8
	orr lr, lr, r4, lsr #24
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #8
	orr lr, lr, r5, lsr #24
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #8
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #4
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	lsl lr, r0, #16
	orr lr, lr, r1, lsr #16
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	lsl lr, r1, #16
	orr lr, lr, r2, lsr #16
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	lsl lr, r2, #16
	orr lr, lr, r3, lsr #16
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	lsl lr, r3, #16
	orr lr, lr, r4, lsr #16
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	lsl lr, r4, #16
	orr lr, lr, r5, lsr #16
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	lsl lr, r5, #16
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	lsr r12, r6, #5
	and r12, r12, #1
	mov lr, #0
	sub r12, lr, r12
	mov lr, r1
	eor lr, lr, r0
	and lr, lr, r12
	eor r0, r0, lr
	mov lr, r2
	eor lr, lr, r1
	and lr, lr, r12
	eor r1, r1, lr
	mov lr, r3
	eor lr, lr, r2
	and lr, lr, r12
	eor r2, r2, lr
	mov lr, r4
	eor lr, lr, r3
	and lr, lr, r12
	eor r3, r3, lr
	mov lr, r5
	eor lr, lr, r4
	and lr, lr, r12
	eor r4, r4, lr
	mov lr, #0
	eor lr, lr, r5
	and lr, lr, r12
	eor r5, r5, lr
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #16]
	str r1, [r7, #20]
	str r2, [r7, #24]
	str r3, [r7, #28]
	str r0, [r7, #224]
	str r1, [r7, #228]
	str r2, [r7, #232]
	str r3, [r7, #236]
	mov r0, #0
	str r0, [r7, #48]
	str r0, [r7, #52]
	str r0, [r7, #56]
	str r0, [r7, #60]
	mov r0, #0
	str r0, [r7, #192]
	str r0, [r7, #196]
	str r0, [r7, #200]
	str r0, [r7, #204]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	lsr r5, r5, #4
	mov r6, #1
	cmp r5, #0
	beq 21f
22:
	ldr r12, [sp, #4]
	lsr r12, r12, #4
	add r12, r12, #1
	sub r12, r12, r6
	lsr lr, r12, #4
	cmp lr, #0
	beq 23f
	mov r5, #16
	b 24f
23:
	mov r5, r12
24:
	str r5, [r7, #212]
	add r8, r7, #256
25:
	ldr r0, [r7, #80]
	ldr r1, [r7, #84]
	ldr r2, [r7, #88]
	ldr r3, [r7, #92]
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	mov lr, r6
	and r12, lr, #1
	cmp r12, #0
	beq 26f
	b 27f
26:
28:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr lr, lr, #1
	and r12, lr, #1
	cmp r12, #0
	beq 28b
27:
	ldr r0, [r7, #192]
	ldr r1, [r7, #96]
	eor r0, r0, r1
	str r0, [r7, #192]
	ldr r0, [r7, #196]
	ldr r1, [r7, #100]
	eor r0, r0, r1
	str r0, [r7, #196]
	ldr r0, [r7, #200]
	ldr r1, [r7, #104]
	eor r0, r0, r1
	str r0, [r7, #200]
	ldr r0, [r7, #204]
	ldr r1, [r7, #108]
	eor r0, r0, r1
	str r0, [r7, #204]
	ldr r0, [r4, #0]
	ldr r1, [r7, #192]
	eor r0, r0, r1
	str r0, [r8, #0]
	ldr r0, [r4, #4]
	ldr r1, [r7, #196]
	eor r0, r0, r1
	str r0, [r8, #4]
	ldr r0, [r4, #8]
	ldr r1, [r7, #200]
	eor r0, r0, r1
	str r0, [r8, #8]
	ldr r0, [r4, #12]
	ldr r1, [r7, #204]
	eor r0, r0, r1
	str r0, [r8, #12]
	add r8, r8, #16
	add r4, r4, #16
	add r6, r6, #1
	subs r5, r5, #1
	bne 25b
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #256
	ldr r3, [r7, #212]
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	add r8, r7, #256
	ldr r5, [r7, #212]
29:
	ldr r0, [r7, #48]
	ldr r1, [r8, #0]
	eor r0, r0, r1
	str r0, [r7, #48]
	ldr r0, [r7, #52]
	ldr r1, [r8, #4]
	eor r0, r0, r1
	str r0, [r7, #52]
	ldr r0, [r7, #56]
	ldr r1, [r8, #8]
	eor r0, r0, r1
	str r0, [r7, #56]
	ldr r0, [r7, #60]
	ldr r1, [r8, #12]
	eor r0, r0, r1
	str r0, [r7, #60]
	add r8, r8, #16
	subs r5, r5, #1
	bne 29b
	ldr r12, [sp, #4]
	lsr r12, r12, #4
	add r12, r12, #1
	sub r12, r12, r6
	cmp r12, #0
	bne 22b
21:
	ldr r5, [sp, #4]
	and r5, r5, #15
	cmp r5, #0
	beq 210f
	ldr r0, [r7, #192]
	ldr r1, [r10, #240]
	eor r0, r0, r1
	str r0, [r7, #192]
	ldr r0, [r7, #196]
	ldr r1, [r10, #244]
	eor r0, r0, r1
	str r0, [r7, #196]
	ldr r0, [r7, #200]
	ldr r1, [r10, #248]
	eor r0, r0, r1
	str r0, [r7, #200]
	ldr r0, [r7, #204]
	ldr r1, [r10, #252]
	eor r0, r0, r1
	str r0, [r7, #204]
	mov r0, #0
	str r0, [r7, #256]
	str r0, [r7, #260]
	str r0, [r7, #264]
	str r0, [r7, #268]
	add r2, r7, #256
	mov r1, r4
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
	mov r0, #128
	strb r0, [r2, #0]
	ldr r0, [r7, #256]
	ldr r1, [r7, #192]
	eor r0, r0, r1
	str r0, [r7, #256]
	ldr r0, [r7, #260]
	ldr r1, [r7, #196]
	eor r0, r0, r1
	str r0, [r7, #260]
	ldr r0, [r7, #264]
	ldr r1, [r7, #200]
	eor r0, r0, r1
	str r0, [r7, #264]
	ldr r0, [r7, #268]
	ldr r1, [r7, #204]
	eor r0, r0, r1
	str r0, [r7, #268]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #256
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #48]
	ldr r1, [r7, #256]
	eor r0, r0, r1
	str r0, [r7, #48]
	ldr r0, [r7, #52]
	ldr r1, [r7, #260]
	eor r0, r0, r1
	str r0, [r7, #52]
	ldr r0, [r7, #56]
	ldr r1, [r7, #264]
	eor r0, r0, r1
	str r0, [r7, #56]
	ldr r0, [r7, #60]
	ldr r1, [r7, #268]
	eor r0, r0, r1
	str r0, [r7, #60]
210:
	ldr r8, [sp, #8]
	ldr r5, [sp, #12]
	lsr r5, r5, #4
	cmp r5, #0
	beq 212f
	mov r4, r8
	mov r6, #1
213:
	ldr r0, [r7, #80]
	ldr r1, [r7, #84]
	ldr r2, [r7, #88]
	ldr r3, [r7, #92]
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	mov lr, r6
	and r12, lr, #1
	cmp r12, #0
	beq 214f
	b 215f
214:
216:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr lr, lr, #1
	and r12, lr, #1
	cmp r12, #0
	beq 216b
215:
	ldr r0, [r7, #16]
	ldr r1, [r7, #96]
	eor r0, r0, r1
	str r0, [r7, #16]
	ldr r0, [r7, #20]
	ldr r1, [r7, #100]
	eor r0, r0, r1
	str r0, [r7, #20]
	ldr r0, [r7, #24]
	ldr r1, [r7, #104]
	eor r0, r0, r1
	str r0, [r7, #24]
	ldr r0, [r7, #28]
	ldr r1, [r7, #108]
	eor r0, r0, r1
	str r0, [r7, #28]
	ldr r0, [r4, #0]
	ldr r1, [r7, #16]
	eor r0, r0, r1
	str r0, [r4, #0]
	ldr r0, [r4, #4]
	ldr r1, [r7, #20]
	eor r0, r0, r1
	str r0, [r4, #4]
	ldr r0, [r4, #8]
	ldr r1, [r7, #24]
	eor r0, r0, r1
	str r0, [r4, #8]
	ldr r0, [r4, #12]
	ldr r1, [r7, #28]
	eor r0, r0, r1
	str r0, [r4, #12]
	add r4, r4, #16
	add r6, r6, #1
	subs r5, r5, #1
	bne 213b
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	mov r2, r8
	sub r3, r6, #1
	push {r12, lr}
	bl {vg_aes_decrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #224]
	ldr r1, [r7, #228]
	ldr r2, [r7, #232]
	ldr r3, [r7, #236]
	str r0, [r7, #16]
	str r1, [r7, #20]
	str r2, [r7, #24]
	str r3, [r7, #28]
	sub r5, r6, #1
	mov r4, r8
	mov r6, #1
217:
	ldr r0, [r7, #80]
	ldr r1, [r7, #84]
	ldr r2, [r7, #88]
	ldr r3, [r7, #92]
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	mov lr, r6
	and r12, lr, #1
	cmp r12, #0
	beq 218f
	b 219f
218:
220:
	ldr r0, [r7, #96]
	ldr r1, [r7, #100]
	ldr r2, [r7, #104]
	ldr r3, [r7, #108]
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	lsr r12, r0, #31
	sub r12, r12, #1
	and r12, r12, #135
	eor r12, r12, #135
	lsl r0, r0, #1
	orr r0, r0, r1, lsr #31
	lsl r1, r1, #1
	orr r1, r1, r2, lsr #31
	lsl r2, r2, #1
	orr r2, r2, r3, lsr #31
	lsl r3, r3, #1
	eor r3, r3, r12
	rev r0, r0
	rev r1, r1
	rev r2, r2
	rev r3, r3
	str r0, [r7, #96]
	str r1, [r7, #100]
	str r2, [r7, #104]
	str r3, [r7, #108]
	lsr lr, lr, #1
	and r12, lr, #1
	cmp r12, #0
	beq 220b
219:
	ldr r0, [r7, #16]
	ldr r1, [r7, #96]
	eor r0, r0, r1
	str r0, [r7, #16]
	ldr r0, [r7, #20]
	ldr r1, [r7, #100]
	eor r0, r0, r1
	str r0, [r7, #20]
	ldr r0, [r7, #24]
	ldr r1, [r7, #104]
	eor r0, r0, r1
	str r0, [r7, #24]
	ldr r0, [r7, #28]
	ldr r1, [r7, #108]
	eor r0, r0, r1
	str r0, [r7, #28]
	ldr r0, [r4, #0]
	ldr r1, [r7, #16]
	eor r0, r0, r1
	str r0, [r4, #0]
	ldr r0, [r4, #4]
	ldr r1, [r7, #20]
	eor r0, r0, r1
	str r0, [r4, #4]
	ldr r0, [r4, #8]
	ldr r1, [r7, #24]
	eor r0, r0, r1
	str r0, [r4, #8]
	ldr r0, [r4, #12]
	ldr r1, [r7, #28]
	eor r0, r0, r1
	str r0, [r4, #12]
	ldr r0, [r7, #32]
	ldr r1, [r4, #0]
	eor r0, r0, r1
	str r0, [r7, #32]
	ldr r0, [r7, #36]
	ldr r1, [r4, #4]
	eor r0, r0, r1
	str r0, [r7, #36]
	ldr r0, [r7, #40]
	ldr r1, [r4, #8]
	eor r0, r0, r1
	str r0, [r7, #40]
	ldr r0, [r7, #44]
	ldr r1, [r4, #12]
	eor r0, r0, r1
	str r0, [r7, #44]
	add r4, r4, #16
	add r6, r6, #1
	subs r5, r5, #1
	bne 217b
212:
	ldr r5, [sp, #12]
	and r5, r5, #15
	ldr r4, [sp, #12]
	sub r4, r4, r5
	add r4, r4, r8
	cmp r5, #0
	beq 221f
	ldr r0, [r7, #16]
	ldr r1, [r10, #240]
	eor r0, r0, r1
	str r0, [r7, #16]
	ldr r0, [r7, #20]
	ldr r1, [r10, #244]
	eor r0, r0, r1
	str r0, [r7, #20]
	ldr r0, [r7, #24]
	ldr r1, [r10, #248]
	eor r0, r0, r1
	str r0, [r7, #24]
	ldr r0, [r7, #28]
	ldr r1, [r10, #252]
	eor r0, r0, r1
	str r0, [r7, #28]
	ldr r0, [r7, #16]
	ldr r1, [r7, #20]
	ldr r2, [r7, #24]
	ldr r3, [r7, #28]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #112
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	add r1, r7, #112
	mov r2, r4
	mov r3, r5
222:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 222b
	mov r0, #0
	str r0, [r7, #176]
	str r0, [r7, #180]
	str r0, [r7, #184]
	str r0, [r7, #188]
	add r2, r7, #176
	mov r1, r4
	mov r3, r5
223:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 223b
	mov r0, #128
	strb r0, [r2, #0]
	ldr r0, [r7, #32]
	ldr r1, [r7, #176]
	eor r0, r0, r1
	str r0, [r7, #32]
	ldr r0, [r7, #36]
	ldr r1, [r7, #180]
	eor r0, r0, r1
	str r0, [r7, #36]
	ldr r0, [r7, #40]
	ldr r1, [r7, #184]
	eor r0, r0, r1
	str r0, [r7, #40]
	ldr r0, [r7, #44]
	ldr r1, [r7, #188]
	eor r0, r0, r1
	str r0, [r7, #44]
221:
	ldr r0, [r7, #32]
	ldr r1, [r7, #36]
	ldr r2, [r7, #40]
	ldr r3, [r7, #44]
	str r0, [r7, #112]
	str r1, [r7, #116]
	str r2, [r7, #120]
	str r3, [r7, #124]
	ldr r0, [r7, #112]
	ldr r1, [r7, #16]
	eor r0, r0, r1
	str r0, [r7, #112]
	ldr r0, [r7, #116]
	ldr r1, [r7, #20]
	eor r0, r0, r1
	str r0, [r7, #116]
	ldr r0, [r7, #120]
	ldr r1, [r7, #24]
	eor r0, r0, r1
	str r0, [r7, #120]
	ldr r0, [r7, #124]
	ldr r1, [r7, #28]
	eor r0, r0, r1
	str r0, [r7, #124]
	ldr r0, [r7, #112]
	ldr r1, [r7, #64]
	eor r0, r0, r1
	str r0, [r7, #112]
	ldr r0, [r7, #116]
	ldr r1, [r7, #68]
	eor r0, r0, r1
	str r0, [r7, #116]
	ldr r0, [r7, #120]
	ldr r1, [r7, #72]
	eor r0, r0, r1
	str r0, [r7, #120]
	ldr r0, [r7, #124]
	ldr r1, [r7, #76]
	eor r0, r0, r1
	str r0, [r7, #124]
	mov r0, r10
	mov r1, r9
	add r12, r7, #512
	add r2, r7, #112
	mov r3, #1
	push {r12, lr}
	bl {vg_aes_encrypt_blocks}
	ldr r12, [sp], #8
	ldr r0, [r7, #112]
	ldr r1, [r7, #116]
	ldr r2, [r7, #120]
	ldr r3, [r7, #124]
	str r0, [r7, #176]
	str r1, [r7, #180]
	str r2, [r7, #184]
	str r3, [r7, #188]
	ldr r0, [r7, #176]
	ldr r1, [r7, #48]
	eor r0, r0, r1
	str r0, [r7, #176]
	ldr r0, [r7, #180]
	ldr r1, [r7, #52]
	eor r0, r0, r1
	str r0, [r7, #180]
	ldr r0, [r7, #184]
	ldr r1, [r7, #56]
	eor r0, r0, r1
	str r0, [r7, #184]
	ldr r0, [r7, #188]
	ldr r1, [r7, #60]
	eor r0, r0, r1
	str r0, [r7, #188]
	mov r0, #0
	str r0, [r7, #0]
	str r0, [r7, #4]
	str r0, [r7, #8]
	str r0, [r7, #12]
	ldr r1, [sp, #16]
	mov r2, r7
	ldr r3, [sp, #20]
224:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 224b
	mov r0, #0
	str r0, [r7, #240]
	str r0, [r7, #244]
	str r0, [r7, #248]
	str r0, [r7, #252]
	add r1, r7, #176
	add r2, r7, #240
	ldr r3, [sp, #20]
225:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 225b
	ldr r0, [r7, #0]
	ldr r2, [r7, #240]
	eor r0, r0, r2
	ldr r1, [r7, #4]
	ldr r2, [r7, #244]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r7, #8]
	ldr r2, [r7, #248]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r7, #12]
	ldr r2, [r7, #252]
	eor r1, r1, r2
	orr r0, r0, r1
	mov r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	mov r1, #1
	sub r0, r1, r0
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r1, #0
	sub r1, r1, r0
	cmp r5, #0
	beq 226f
227:
	ldrb r12, [r4, #0]
	and r12, r12, r1
	strb r12, [r4, #0]
	add r4, r4, #1
	subs r5, r5, #1
	bne 227b
226:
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
228:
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
	bne 228b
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

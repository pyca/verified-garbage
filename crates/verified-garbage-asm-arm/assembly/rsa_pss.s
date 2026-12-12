// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_sign_precomputed_umaal:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #128
	ldr r1, [sp, #256]
	ldr r1, [r1, #20]
	cmp r1, #0
	beq 20f
	cmp r1, #1
	beq 22f
	cmp r1, #2
	beq 24f
	cmp r1, #3
	beq 26f
	cmp r1, #4
	beq 28f
	cmp r1, #5
	beq 210f
	cmp r1, #6
	beq 212f
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #33
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 214f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
216:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 216b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #32
217:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 217b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1064
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 218f
219:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 219b
218:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #40
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
220:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
221:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 221b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
222:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
223:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 223b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 222b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
224:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 224b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 225f
226:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 226b
225:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #32
227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 227b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #32
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
228:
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
229:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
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
	bne 228b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 215f
214:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
230:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 230b
	movw r0, #0
215:
	b 213f
212:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #29
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 231f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
233:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 233b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #28
234:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 234b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1060
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 235f
236:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 236b
235:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #36
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
237:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 237b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
238:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 238b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
239:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
240:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 240b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 239b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
241:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 241b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 242f
243:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 243b
242:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #28
244:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 244b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #28
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
245:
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
246:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 246b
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
	bne 245b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 232f
231:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
247:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 247b
	movw r0, #0
232:
213:
	b 211f
210:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #65
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 248f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
250:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 250b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #64
251:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 251b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1096
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 252f
253:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 253b
252:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #72
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
254:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 254b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
255:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 255b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
256:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
257:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 257b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 256b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
258:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 258b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 259f
260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 260b
259:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #64
261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 261b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #64
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
262:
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
263:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 263b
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
	bne 262b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 249f
248:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
264:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 264b
	movw r0, #0
249:
211:
	b 29f
28:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #49
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 265f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
267:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 267b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #48
268:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 268b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1080
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 269f
270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 270b
269:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #56
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
271:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 271b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
272:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 272b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
273:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
274:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 274b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 273b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
275:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 275b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 276f
277:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 277b
276:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #48
278:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 278b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #48
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
279:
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
280:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 280b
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
	bne 279b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 266f
265:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
281:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 281b
	movw r0, #0
266:
29:
	b 27f
26:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #33
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 282f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
284:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 284b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #32
285:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 285b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1064
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 286f
287:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 287b
286:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #40
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
288:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 288b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
289:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 289b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
290:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
291:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 291b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 290b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
292:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 292b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 293f
294:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 294b
293:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #32
295:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 295b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #32
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
296:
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
297:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 297b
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
	bne 296b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 283f
282:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
298:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 298b
	movw r0, #0
283:
27:
	b 25f
24:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #29
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 299f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
2101:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2101b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #28
2102:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2102b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1060
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 2103f
2104:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2104b
2103:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #36
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
2105:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2105b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
2106:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2106b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
2107:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
2108:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2108b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 2107b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
2109:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2109b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 2110f
2111:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2111b
2110:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #28
2112:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2112b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #28
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
2113:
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
2114:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2114b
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
	bne 2113b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 2100f
299:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
2115:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2115b
	movw r0, #0
2100:
25:
	b 23f
22:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #21
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 2116f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
2118:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2118b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #20
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2119b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1052
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 2120f
2121:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2121b
2120:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #28
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
2122:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2122b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4972
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #76]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #80]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
2123:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2123b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
2124:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #20
2125:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2125b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 2124b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
2126:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2126b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 2127f
2128:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2128b
2127:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #20
2129:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2129b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #20
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
2130:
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
2131:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2131b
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
	bne 2130b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 2117f
2116:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
2132:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2132b
	movw r0, #0
2117:
23:
	b 21f
20:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #17
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 2133f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
2135:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2135b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #16
2136:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2136b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1048
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 2137f
2138:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2138b
2137:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #24
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
2139:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2139b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4976
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r4, #3
	str r9, [r0, #72]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	str r9, [r0, #76]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
2140:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2140b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
2141:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #16
2142:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2142b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 2141b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
2143:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2143b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 2144f
2145:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2145b
2144:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #16
2146:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2146b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #16
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
2147:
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
2148:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2148b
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
	bne 2147b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed_umaal}
	b 2134f
2133:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
2149:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2149b
	movw r0, #0
2134:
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
	sub sp, sp, #3680
	add r12, sp, #0
	mov r2, #0
	mov r3, #115
2150:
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
	bne 2150b
	add sp, sp, #3680
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_rsa_pss_verify_precomputed_umaal:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #128
	add r12, sp, #0
	ldr r0, [sp, #208]
	str r0, [r12, #64]
	ldr r0, [sp, #128]
	ldr r1, [sp, #132]
	ldr r2, [sp, #200]
	ldr r10, [sp, #204]
	ldr r11, [sp, #224]
	ldr r11, [r11, #24]
	add r11, r11, #1
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	movw r3, #0
	sub r3, r3, r10
	orr r3, r3, r10
	lsr r3, r3, #31
	str r3, [r12, #112]
	sub r10, r3, #1
	and r2, r2, r10
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 20f
	add r12, sp, #0
	ldr r0, [sp, #136]
	str r0, [r12, #0]
	ldr r0, [sp, #140]
	str r0, [r12, #4]
	ldr r0, [sp, #192]
	str r0, [r12, #8]
	ldr r0, [sp, #132]
	str r0, [r12, #12]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #16]
	ldr r0, [sp, #212]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #20]
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #132]
	ldr r2, [sp, #216]
	ldr r3, [sp, #220]
	bl {vg_rsa_public_precomputed_checked_umaal}
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #132]
	add r7, r0, r1
	sub r7, r7, #1
	ldr r4, [sp, #84]
	add r6, r0, r4
	ldr r5, [sp, #108]
	ldrb r8, [r7, #0]
	eor r8, r8, #188
	ldrb r9, [r0, #0]
	movw r10, #0
	sub r10, r10, r4
	and r9, r9, r10
	orr r8, r8, r9
	ldrb r9, [r6, #0]
	eor r10, r5, #255
	and r9, r9, r10
	orr r8, r8, r9
	str r8, [r12, #100]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	ldr r3, [sp, #224]
	ldr r3, [r3, #24]
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #228]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
22:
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
23:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 23b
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
	bne 22b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	movw r1, #0
	movw r4, #0
	movw r5, #0
	movw r7, #0
	sub r6, r7, #1
24:
	ldrb r2, [r0, #0]
	sub r3, r2, #1
	lsr r3, r3, #31
	sub r8, r3, #1
	and r8, r8, r6
	and r9, r1, r8
	orr r4, r4, r9
	and r9, r2, r8
	orr r5, r5, r9
	sub r9, r7, r3
	and r6, r6, r9
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 24b
	add r12, sp, #0
	ldr r1, [sp, #100]
	ldr r2, [sp, #88]
	ldr r3, [sp, #200]
	ldr r8, [sp, #112]
	eor r5, r5, #1
	orr r5, r5, r6, lsr #31
	orr r1, r1, r5
	str r4, [r12, #104]
	sub r2, r2, r4
	sub r2, r2, #1
	eor r2, r2, r3
	sub r8, r8, #1
	and r2, r2, r8
	orr r1, r1, r2
	str r1, [r12, #100]
	add r12, sp, #0
	ldr r0, [sp, #112]
	cmp r0, #0
	beq 25f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
27:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 27b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #184]
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
28:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 28b
	add r12, sp, #0
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr lr, [sp, #88]
	ldr r2, [sp, #224]
	ldr r2, [r2, #24]
	add r0, r0, r2
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
	add r12, sp, #0
	ldr r0, [sp, #104]
	add r0, r0, #1
	str r0, [r12, #108]
	movw r0, #1
	str r0, [r12, #112]
	movw r0, #10
	str r0, [r12, #116]
210:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #112]
	ldr r2, [sp, #108]
	and r2, r2, #1
	movw r3, #0
	sub r2, r3, r2
	ldr lr, [sp, #88]
	ldr r3, [sp, #224]
	ldr r3, [r3, #24]
	add r0, r0, r3
	add r1, r0, r1
211:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r4, r4, r3
	and r4, r4, r2
	eor r3, r3, r4
	strb r3, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 211b
	add r12, sp, #0
	ldr r0, [sp, #108]
	lsr r0, r0, #1
	str r0, [r12, #108]
	ldr r0, [sp, #112]
	add r0, r0, r0
	str r0, [r12, #112]
	ldr r0, [sp, #116]
	sub r0, r0, #1
	str r0, [r12, #116]
	cmp r0, #0
	bne 210b
	add r12, sp, #0
	ldr r1, [sp, #224]
	ldr r1, [r1, #20]
	cmp r1, #0
	beq 212f
	cmp r1, #1
	beq 214f
	sub r2, r1, #2
	lsr r2, r2, #1
	cmp r2, #0
	beq 216f
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #23
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
218:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 218b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
219:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 219b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
220:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
221:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 221b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 220b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	b 217f
216:
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #15
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
222:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 222b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
223:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 223b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
224:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
225:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 225b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 224b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
217:
	b 215f
214:
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #15
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
226:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 226b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4972
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #76]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #80]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
227:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 227b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
228:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #20
229:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 228b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
215:
	b 213f
212:
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #15
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
230:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 230b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4976
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r4, #3
	str r9, [r0, #72]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	str r9, [r0, #76]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
231:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 231b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
232:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #16
233:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 233b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 232b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
213:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr lr, [sp, #88]
	add r1, r1, lr
	movw r2, #0
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
234:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 234b
	add r12, sp, #0
	ldr r0, [sp, #100]
	orr r0, r0, r2
	movw r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	eor r0, r0, #1
	b 26f
25:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
235:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 235b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #184]
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
236:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 236b
	add r12, sp, #0
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr lr, [sp, #88]
	add r1, r1, lr
	ldr r2, [sp, #200]
	sub r1, r1, r2
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr lr, [sp, #200]
	ldr r2, [sp, #224]
	ldr r2, [r2, #24]
	add r0, r0, r2
	cmp lr, #0
	beq 237f
238:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 238b
237:
	add r12, sp, #0
	ldr r1, [sp, #224]
	ldr r1, [r1, #20]
	cmp r1, #0
	beq 239f
	cmp r1, #1
	beq 241f
	sub r2, r1, #2
	lsr r2, r2, #1
	cmp r2, #0
	beq 243f
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
245:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 245b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
246:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 246b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
247:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
248:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 248b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 247b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	b 244f
243:
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
249:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 249b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
250:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 250b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
251:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
252:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 252b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 251b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
244:
	b 242f
241:
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
253:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 253b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4972
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #76]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #80]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
254:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 254b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
255:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #20
256:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 256b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 255b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
242:
	b 240f
239:
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
257:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 257b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4976
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r4, #3
	str r9, [r0, #72]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	str r9, [r0, #76]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
258:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 258b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
259:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #16
260:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 260b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 259b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
240:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr lr, [sp, #88]
	add r1, r1, lr
	movw r2, #0
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
261:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 261b
	add r12, sp, #0
	ldr r0, [sp, #100]
	orr r0, r0, r2
	movw r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	eor r0, r0, #1
26:
	b 21f
20:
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
	sub sp, sp, #288
	add r12, sp, #0
	mov r2, #0
	mov r3, #9
262:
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
	bne 262b
	add sp, sp, #288
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_rsa_pss_sign_precomputed:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #128
	ldr r1, [sp, #256]
	ldr r1, [r1, #20]
	cmp r1, #0
	beq 20f
	cmp r1, #1
	beq 22f
	cmp r1, #2
	beq 24f
	cmp r1, #3
	beq 26f
	cmp r1, #4
	beq 28f
	cmp r1, #5
	beq 210f
	cmp r1, #6
	beq 212f
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #33
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 214f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
216:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 216b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #32
217:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 217b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1064
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 218f
219:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 219b
218:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #40
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
220:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
221:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 221b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
222:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
223:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 223b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 222b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
224:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 224b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 225f
226:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 226b
225:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #32
227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 227b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #32
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
228:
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
229:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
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
	bne 228b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 215f
214:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
230:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 230b
	movw r0, #0
215:
	b 213f
212:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #29
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 231f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
233:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 233b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #28
234:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 234b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1060
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 235f
236:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 236b
235:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #36
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
237:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 237b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
238:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 238b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
239:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
240:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 240b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 239b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
241:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 241b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 242f
243:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 243b
242:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #28
244:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 244b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #28
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
245:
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
246:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 246b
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
	bne 245b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 232f
231:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
247:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 247b
	movw r0, #0
232:
213:
	b 211f
210:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #65
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 248f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
250:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 250b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #64
251:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 251b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1096
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 252f
253:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 253b
252:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #72
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
254:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 254b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
255:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 255b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
256:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
257:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 257b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 256b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
258:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 258b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 259f
260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 260b
259:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #64
261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 261b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #64
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
262:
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
263:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 263b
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
	bne 262b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 249f
248:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
264:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 264b
	movw r0, #0
249:
211:
	b 29f
28:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #49
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 265f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
267:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 267b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #48
268:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 268b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1080
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 269f
270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 270b
269:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #56
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
271:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 271b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
272:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 272b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
273:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
274:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 274b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 273b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
275:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 275b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 276f
277:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 277b
276:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #48
278:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 278b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #48
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
279:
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
280:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 280b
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
	bne 279b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 266f
265:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
281:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 281b
	movw r0, #0
266:
29:
	b 27f
26:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #33
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 282f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
284:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 284b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #32
285:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 285b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1064
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 286f
287:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 287b
286:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #40
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
288:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 288b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
289:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 289b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
290:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
291:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 291b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 290b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
292:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 292b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 293f
294:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 294b
293:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #32
295:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 295b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #32
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
296:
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
297:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 297b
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
	bne 296b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 283f
282:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
298:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 298b
	movw r0, #0
283:
27:
	b 25f
24:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #29
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 299f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
2101:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2101b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #28
2102:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2102b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1060
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 2103f
2104:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2104b
2103:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #36
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
2105:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2105b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
2106:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2106b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
2107:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
2108:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2108b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 2107b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
2109:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2109b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 2110f
2111:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2111b
2110:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #28
2112:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2112b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #28
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
2113:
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
2114:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2114b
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
	bne 2113b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 2100f
299:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
2115:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2115b
	movw r0, #0
2100:
25:
	b 23f
22:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #21
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 2116f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
2118:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2118b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #20
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2119b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1052
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 2120f
2121:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2121b
2120:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #28
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
2122:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2122b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4972
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #76]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #80]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
2123:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2123b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
2124:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #20
2125:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2125b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 2124b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
2126:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2126b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 2127f
2128:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2128b
2127:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #20
2129:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2129b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #20
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
2130:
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
2131:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2131b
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
	bne 2130b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 2117f
2116:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
2132:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2132b
	movw r0, #0
2117:
23:
	b 21f
20:
	add r12, sp, #0
	ldr r0, [sp, #248]
	str r0, [r12, #64]
	ldr r0, [sp, #136]
	ldr r1, [sp, #140]
	ldr r2, [sp, #244]
	movw r11, #17
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 2133f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
2135:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2135b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #232]
	movw lr, #16
2136:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2136b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1048
	add r0, r0, lr
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	cmp lr, #0
	beq 2137f
2138:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2138b
2137:
	add r12, sp, #0
	ldr r0, [sp, #244]
	movw r1, #24
	add r0, r0, r1
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #256]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
2139:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2139b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4976
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r4, #3
	str r9, [r0, #72]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	str r9, [r0, #76]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
2140:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2140b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
2141:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #16
2142:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2142b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 2141b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	movw r2, #0
	ldr lr, [sp, #140]
2143:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2143b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #244]
	sub r0, r0, r1
	sub r0, r0, #1
	ldr r1, [sp, #240]
	ldr lr, [sp, #244]
	movw r2, #1
	strb r2, [r0, #0]
	add r0, r0, #1
	cmp lr, #0
	beq 2144f
2145:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2145b
2144:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	movw lr, #16
2146:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2146b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #140]
	add r0, r0, r1
	sub r0, r0, #1
	movw r1, #188
	strb r1, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	movw r3, #16
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #260]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
2147:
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
2148:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2148b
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
	bne 2147b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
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
	ldr r0, [sp, #192]
	str r0, [r12, #16]
	ldr r0, [sp, #196]
	str r0, [r12, #20]
	ldr r0, [sp, #200]
	str r0, [r12, #24]
	ldr r0, [sp, #204]
	str r0, [r12, #28]
	ldr r0, [sp, #208]
	str r0, [r12, #32]
	ldr r0, [sp, #196]
	str r0, [r12, #36]
	ldr r0, [sp, #216]
	str r0, [r12, #40]
	ldr r0, [sp, #204]
	str r0, [r12, #44]
	ldr r0, [sp, #224]
	str r0, [r12, #48]
	ldr r0, [sp, #196]
	str r0, [r12, #52]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #56]
	ldr r0, [sp, #252]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #60]
	ldr r0, [sp, #128]
	ldr r1, [sp, #140]
	ldr r2, [sp, #136]
	ldr r3, [sp, #140]
	add r12, sp, #0
	ldr r4, [sp, #264]
	str r4, [r12, #64]
	ldr r4, [sp, #268]
	str r4, [r12, #68]
	bl {vg_rsa_private_checked_precomputed}
	b 2134f
2133:
	add r12, sp, #0
	ldr r0, [sp, #128]
	ldr lr, [sp, #140]
	movw r2, #0
2149:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2149b
	movw r0, #0
2134:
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
	sub sp, sp, #3680
	add r12, sp, #0
	mov r2, #0
	mov r3, #115
2150:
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
	bne 2150b
	add sp, sp, #3680
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

vg_rsa_pss_verify_precomputed:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #128
	add r12, sp, #0
	ldr r0, [sp, #208]
	str r0, [r12, #64]
	ldr r0, [sp, #128]
	ldr r1, [sp, #132]
	ldr r2, [sp, #200]
	ldr r10, [sp, #204]
	ldr r11, [sp, #224]
	ldr r11, [r11, #24]
	add r11, r11, #1
	ldrb r3, [r0, #0]
	lsr r4, r3, #1
	orr r4, r4, r4, lsr #1
	orr r4, r4, r4, lsr #2
	orr r4, r4, r4, lsr #4
	sub r5, r4, #1
	lsr r5, r5, #31
	movw r6, #0
	sub r6, r6, r5
	and r6, r6, #255
	orr r4, r4, r6
	sub r6, r1, r5
	sub r7, r6, r11
	str r4, [r12, #108]
	str r5, [r12, #84]
	str r7, [r12, #88]
	sub r8, r3, #1
	lsr r8, r8, #31
	sub r9, r7, #1
	orr r8, r8, r9, lsr #31
	movw r3, #0
	sub r3, r3, r10
	orr r3, r3, r10
	lsr r3, r3, #31
	str r3, [r12, #112]
	sub r10, r3, #1
	and r2, r2, r10
	sub r9, r9, r2
	orr r8, r8, r9, lsr #31
	orr r8, r8, r2, lsr #31
	cmp r8, #0
	bne 20f
	add r12, sp, #0
	ldr r0, [sp, #136]
	str r0, [r12, #0]
	ldr r0, [sp, #140]
	str r0, [r12, #4]
	ldr r0, [sp, #192]
	str r0, [r12, #8]
	ldr r0, [sp, #132]
	str r0, [r12, #12]
	ldr r0, [sp, #64]
	movw lr, #8192
	add r0, r0, lr
	str r0, [r12, #16]
	ldr r0, [sp, #212]
	movw r1, #1024
	sub r0, r0, r1
	str r0, [r12, #20]
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #132]
	ldr r2, [sp, #216]
	ldr r3, [sp, #220]
	bl {vg_rsa_public_precomputed_checked}
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr r1, [sp, #132]
	add r7, r0, r1
	sub r7, r7, #1
	ldr r4, [sp, #84]
	add r6, r0, r4
	ldr r5, [sp, #108]
	ldrb r8, [r7, #0]
	eor r8, r8, #188
	ldrb r9, [r0, #0]
	movw r10, #0
	sub r10, r10, r4
	and r9, r9, r10
	orr r8, r8, r9
	ldrb r9, [r6, #0]
	eor r10, r5, #255
	and r9, r9, r10
	orr r8, r8, r9
	str r8, [r12, #100]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #88]
	add r2, r0, r1
	ldr r3, [sp, #224]
	ldr r3, [r3, #24]
	str r0, [r12, #76]
	str r1, [r12, #80]
	str r2, [r12, #68]
	str r3, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #228]
	str r0, [r12, #120]
	ldr r0, [r0, #24]
	str r0, [r12, #124]
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #92]
	str r0, [r12, #96]
22:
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
23:
	ldrb r2, [r0, #0]
	ldrb r3, [r1, #0]
	eor r2, r2, r3
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 23b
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
	bne 22b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr r1, [sp, #108]
	ldrb r2, [r0, #0]
	and r2, r2, r1
	strb r2, [r0, #0]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #0
	add r0, r0, lr
	ldr lr, [sp, #84]
	add r0, r0, lr
	ldr lr, [sp, #88]
	movw r1, #0
	movw r4, #0
	movw r5, #0
	movw r7, #0
	sub r6, r7, #1
24:
	ldrb r2, [r0, #0]
	sub r3, r2, #1
	lsr r3, r3, #31
	sub r8, r3, #1
	and r8, r8, r6
	and r9, r1, r8
	orr r4, r4, r9
	and r9, r2, r8
	orr r5, r5, r9
	sub r9, r7, r3
	and r6, r6, r9
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 24b
	add r12, sp, #0
	ldr r1, [sp, #100]
	ldr r2, [sp, #88]
	ldr r3, [sp, #200]
	ldr r8, [sp, #112]
	eor r5, r5, #1
	orr r5, r5, r6, lsr #31
	orr r1, r1, r5
	str r4, [r12, #104]
	sub r2, r2, r4
	sub r2, r2, #1
	eor r2, r2, r3
	sub r8, r8, #1
	and r2, r2, r8
	orr r1, r1, r2
	str r1, [r12, #100]
	add r12, sp, #0
	ldr r0, [sp, #112]
	cmp r0, #0
	beq 25f
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
27:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 27b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #184]
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
28:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 28b
	add r12, sp, #0
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr lr, [sp, #88]
	ldr r2, [sp, #224]
	ldr r2, [r2, #24]
	add r0, r0, r2
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
	add r12, sp, #0
	ldr r0, [sp, #104]
	add r0, r0, #1
	str r0, [r12, #108]
	movw r0, #1
	str r0, [r12, #112]
	movw r0, #10
	str r0, [r12, #116]
210:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #112]
	ldr r2, [sp, #108]
	and r2, r2, #1
	movw r3, #0
	sub r2, r3, r2
	ldr lr, [sp, #88]
	ldr r3, [sp, #224]
	ldr r3, [r3, #24]
	add r0, r0, r3
	add r1, r0, r1
211:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r4, r4, r3
	and r4, r4, r2
	eor r3, r3, r4
	strb r3, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 211b
	add r12, sp, #0
	ldr r0, [sp, #108]
	lsr r0, r0, #1
	str r0, [r12, #108]
	ldr r0, [sp, #112]
	add r0, r0, r0
	str r0, [r12, #112]
	ldr r0, [sp, #116]
	sub r0, r0, #1
	str r0, [r12, #116]
	cmp r0, #0
	bne 210b
	add r12, sp, #0
	ldr r1, [sp, #224]
	ldr r1, [r1, #20]
	cmp r1, #0
	beq 212f
	cmp r1, #1
	beq 214f
	sub r2, r1, #2
	lsr r2, r2, #1
	cmp r2, #0
	beq 216f
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #23
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
218:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 218b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
219:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 219b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
220:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
221:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 221b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 220b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	b 217f
216:
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #15
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
222:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 222b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
223:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 223b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
224:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
225:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 225b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 224b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
217:
	b 215f
214:
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #15
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
226:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 226b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4972
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #76]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #80]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
227:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 227b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
228:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #20
229:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 228b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
215:
	b 213f
212:
	add r12, sp, #0
	ldr r0, [sp, #88]
	ldr r2, [sp, #104]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	sub r2, r0, r2
	add r2, r2, r1
	add r2, r2, #7
	add r0, r0, r1
	add r12, sp, #0
	str r2, [r12, #68]
	movw r1, #15
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
230:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 230b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4976
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r4, #3
	str r9, [r0, #72]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	str r9, [r0, #76]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
231:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 231b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
232:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #16
233:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 233b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 232b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
213:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr lr, [sp, #88]
	add r1, r1, lr
	movw r2, #0
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
234:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 234b
	add r12, sp, #0
	ldr r0, [sp, #100]
	orr r0, r0, r2
	movw r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	eor r0, r0, #1
	b 26f
25:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	movw r2, #0
	movw lr, #2048
235:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 235b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr r1, [sp, #184]
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
236:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 236b
	add r12, sp, #0
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr lr, [sp, #88]
	add r1, r1, lr
	ldr r2, [sp, #200]
	sub r1, r1, r2
	ldr r0, [sp, #64]
	movw lr, #1032
	add r0, r0, lr
	ldr lr, [sp, #200]
	ldr r2, [sp, #224]
	ldr r2, [r2, #24]
	add r0, r0, r2
	cmp lr, #0
	beq 237f
238:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 238b
237:
	add r12, sp, #0
	ldr r1, [sp, #224]
	ldr r1, [r1, #20]
	cmp r1, #0
	beq 239f
	cmp r1, #1
	beq 241f
	sub r2, r1, #2
	lsr r2, r2, #1
	cmp r2, #0
	beq 243f
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #16
	add r0, r0, r1
	lsr r0, r0, #7
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #128
245:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 245b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #16
	add r5, r4, r5
	lsr r5, r5, #7
	movw r7, #0
	movw r9, #127
	ldr lr, [sp, #72]
	lsl lr, lr, #7
246:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #7
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 246b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
247:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #7
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #7
	ldr r3, [sp, #68]
	movw r4, #16
	add r3, r3, r4
	lsr r3, r3, #7
	lsl r3, r3, #7
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #64
248:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 248b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 247b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
	b 244f
243:
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
249:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 249b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4960
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #88]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #92]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
250:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 250b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
251:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #32
252:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 252b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 251b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
244:
	b 242f
241:
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
253:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 253b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4972
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #76]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #80]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
254:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 254b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
255:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #20
256:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 256b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 255b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
242:
	b 240f
239:
	add r12, sp, #0
	ldr r0, [sp, #200]
	ldr r1, [sp, #224]
	ldr r1, [r1, #24]
	add r0, r0, r1
	add r0, r0, #8
	add r12, sp, #0
	str r0, [r12, #68]
	movw r1, #8
	add r0, r0, r1
	lsr r0, r0, #6
	add r0, r0, #1
	str r0, [r12, #72]
	add r12, sp, #0
	ldr r0, [sp, #224]
	str r0, [r12, #120]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #0]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4992
	add r0, r0, lr
	movw r2, #0
	movw lr, #64
257:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 257b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4976
	add r0, r0, lr
	ldr r4, [sp, #68]
	movw r5, #0
	lsl r9, r4, #3
	str r9, [r0, #72]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	str r9, [r0, #76]
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #1024
	add r0, r0, lr
	ldr r6, [sp, #64]
	movw lr, #4992
	add r6, r6, lr
	movw r1, #0
	ldr r4, [sp, #68]
	movw r5, #8
	add r5, r4, r5
	lsr r5, r5, #6
	movw r7, #0
	movw r9, #63
	ldr lr, [sp, #72]
	lsl lr, lr, #6
258:
	ldrb r2, [r0, #0]
	eor r3, r1, r4
	sub r3, r3, #1
	lsr r3, r3, #31
	orr r2, r2, r3, lsl #7
	lsr r3, r1, #6
	eor r3, r3, r5
	sub r3, r3, #1
	lsr r3, r3, #31
	sub r3, r7, r3
	and r8, r1, r9
	add r8, r8, r6
	ldrb r8, [r8, #0]
	and r8, r8, r3
	orr r2, r2, r8
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 258b
	add r12, sp, #0
	movw r0, #0
	str r0, [r12, #76]
259:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r3, [sp, #64]
	movw lr, #4096
	add r3, r3, lr
	ldr r6, [sp, #64]
	movw lr, #1024
	add r6, r6, lr
	ldr r1, [sp, #76]
	lsl r1, r1, #6
	add r6, r6, r1
	mov r1, r6
	mov r2, #1
	ldr r4, [sp, #120]
	ldr r4, [r4, #12]
	blx r4
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4608
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4864
	add r1, r1, lr
	ldr r2, [sp, #76]
	lsl r2, r2, #6
	ldr r3, [sp, #68]
	movw r4, #8
	add r3, r3, r4
	lsr r3, r3, #6
	lsl r3, r3, #6
	eor r2, r2, r3
	sub r2, r2, #1
	lsr r2, r2, #31
	movw r3, #0
	sub r2, r3, r2
	movw lr, #16
260:
	ldrb r3, [r0, #0]
	ldrb r4, [r1, #0]
	eor r3, r3, r4
	and r3, r3, r2
	eor r4, r4, r3
	strb r4, [r1, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 260b
	add r12, sp, #0
	ldr r0, [sp, #76]
	add r0, r0, #1
	str r0, [r12, #76]
	ldr r1, [sp, #72]
	cmp r0, r1
	bne 259b
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4864
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #4928
	add r1, r1, lr
	ldr r4, [sp, #120]
	ldr r4, [r4, #16]
	blx r4
240:
	add r12, sp, #0
	ldr r0, [sp, #64]
	movw lr, #4928
	add r0, r0, lr
	ldr r1, [sp, #64]
	movw lr, #0
	add r1, r1, lr
	ldr lr, [sp, #84]
	add r1, r1, lr
	ldr lr, [sp, #88]
	add r1, r1, lr
	movw r2, #0
	ldr lr, [sp, #224]
	ldr lr, [lr, #24]
261:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 261b
	add r12, sp, #0
	ldr r0, [sp, #100]
	orr r0, r0, r2
	movw r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	eor r0, r0, #1
26:
	b 21f
20:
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
	sub sp, sp, #288
	add r12, sp, #0
	mov r2, #0
	mov r3, #9
262:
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
	bne 262b
	add sp, sp, #288
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 5

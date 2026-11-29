// The functions of `src/gcm.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_init:
	sub sp, sp, #2560
	add r3, sp, #0
	str r4, [r3, #128]
	str r5, [r3, #132]
	str r6, [r3, #136]
	str r7, [r3, #140]
	str r8, [r3, #144]
	str r9, [r3, #148]
	str r10, [r3, #152]
	str r11, [r3, #156]
	str lr, [r3, #160]
	mov r11, r3
	mov r9, r2
	lsr r8, r1, #2
	add r8, r8, #6
	add r3, r11, #512
	bl {vg_aes_expand_key_scratch}
	mov r0, #0
	str r0, [r9, #240]
	str r0, [r9, #244]
	str r0, [r9, #248]
	str r0, [r9, #252]
	str r0, [r11, #96]
	str r0, [r11, #100]
	str r0, [r11, #104]
	str r0, [r11, #108]
	mov r0, r9
	mov r1, r8
	add r2, r11, #96
	add r3, r9, #240
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2560
	sub sp, sp, #2576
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
	bx lr

vg_aes_gcm_seal:
	sub sp, sp, #2592
	add r12, sp, #0
	str lr, [r12, #24]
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
	add lr, sp, #28
	str lr, [r12, #20]
	ldr lr, [sp, #24]
	ldr r12, [sp, #20]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	add r10, r11, #16
	mov r9, r0
	mov r8, r1
	mov r4, r2
	mov r5, r3
	cmp r5, #12
	beq 20f
	mov r0, #0
	str r0, [r10, #0]
	str r0, [r10, #4]
	str r0, [r10, #8]
	str r0, [r10, #12]
	mov r7, r5
	mov r6, #0
	cmp r5, #0
	beq 22f
	cmp r6, #0
	beq 23f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 24f
	b 25f
24:
	mov r3, r5
25:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
26:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 26b
	cmp r6, #16
	beq 27f
	b 28f
27:
	add r0, r9, #240
	add r1, r10, #0
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
28:
23:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 29f
	add r0, r9, #240
	add r1, r10, #0
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
29:
	cmp r5, #0
	beq 210f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
210:
22:
	and r6, r7, #15
	cmp r6, #0
	beq 212f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
212:
	mov r4, #0
	mov r5, #0
	mov r6, r7
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	b 21f
20:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r4, #8]
	mov r3, #16777216
	str r0, [r10, #0]
	str r1, [r10, #4]
	str r2, [r10, #8]
	str r3, [r10, #12]
21:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	ldr r3, [r10, #12]
	rev r3, r3
	add r3, r3, #1
	rev r3, r3
	str r0, [r10, #48]
	str r1, [r10, #52]
	str r2, [r10, #56]
	str r3, [r10, #60]
	mov r0, #0
	str r0, [r10, #16]
	str r0, [r10, #20]
	str r0, [r10, #24]
	str r0, [r10, #28]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	mov r6, #0
	cmp r5, #0
	beq 214f
	cmp r6, #0
	beq 215f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 216f
	b 217f
216:
	mov r3, r5
217:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
218:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 218b
	cmp r6, #16
	beq 219f
	b 220f
219:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
220:
215:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 221f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
221:
	cmp r5, #0
	beq 222f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
223:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 223b
222:
214:
	ldr r6, [sp, #4]
	and r6, r6, #15
	cmp r6, #0
	beq 224f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
225:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 225b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
224:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 226f
	cmp r6, #0
	beq 227f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 228f
	b 229f
228:
	mov r3, r5
229:
	add r1, r10, #64
	add r1, r1, r6
	mov r2, r4
	add r4, r4, r3
	sub r5, r5, r3
230:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 230b
227:
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 231f
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add lr, r11, #512
	mov r6, r3
	push {r12, lr}
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #8
231:
	cmp r5, #0
	beq 232f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
	mov r2, r4
	mov r3, r5
233:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 233b
232:
226:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 234f
	cmp r6, #0
	beq 235f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 236f
	b 237f
236:
	mov r3, r5
237:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
238:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 238b
	cmp r6, #16
	beq 239f
	b 240f
239:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
240:
235:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 241f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
241:
	cmp r5, #0
	beq 242f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
243:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 243b
242:
234:
	ldr r6, [sp, #12]
	and r6, r6, #15
	cmp r6, #0
	beq 244f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
245:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 245b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
244:
	ldr r4, [sp, #4]
	mov r5, #0
	ldr r6, [sp, #12]
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #0]
	ldr r0, [r10, #20]
	str r0, [r11, #4]
	ldr r0, [r10, #24]
	str r0, [r11, #8]
	ldr r0, [r10, #28]
	str r0, [r11, #12]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #0
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r1, [sp, #16]
	ldr r0, [r11, #0]
	str r0, [r1, #0]
	ldr r0, [r11, #4]
	str r0, [r1, #4]
	ldr r0, [r11, #8]
	str r0, [r1, #8]
	ldr r0, [r11, #12]
	str r0, [r1, #12]
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
246:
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
	bne 246b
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
	bx lr

vg_aes_gcm_seal_contiguous:
	sub sp, sp, #2592
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #2592]
	str lr, [r12, #0]
	ldr lr, [sp, #2596]
	str lr, [r12, #4]
	ldr lr, [sp, #2604]
	str lr, [r12, #8]
	ldr lr, [sp, #2608]
	str lr, [r12, #12]
	ldr lr, [sp, #2612]
	str lr, [r12, #16]
	ldr lr, [sp, #2600]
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
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	add r10, r11, #16
	mov r9, r0
	mov r8, r1
	mov r4, r2
	mov r5, r3
	cmp r5, #12
	beq 20f
	mov r0, #0
	str r0, [r10, #0]
	str r0, [r10, #4]
	str r0, [r10, #8]
	str r0, [r10, #12]
	mov r7, r5
	mov r6, #0
	cmp r5, #0
	beq 22f
	cmp r6, #0
	beq 23f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 24f
	b 25f
24:
	mov r3, r5
25:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
26:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 26b
	cmp r6, #16
	beq 27f
	b 28f
27:
	add r0, r9, #240
	add r1, r10, #0
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
28:
23:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 29f
	add r0, r9, #240
	add r1, r10, #0
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
29:
	cmp r5, #0
	beq 210f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
210:
22:
	and r6, r7, #15
	cmp r6, #0
	beq 212f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
212:
	mov r4, #0
	mov r5, #0
	mov r6, r7
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	b 21f
20:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r4, #8]
	mov r3, #16777216
	str r0, [r10, #0]
	str r1, [r10, #4]
	str r2, [r10, #8]
	str r3, [r10, #12]
21:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	ldr r3, [r10, #12]
	rev r3, r3
	add r3, r3, #1
	rev r3, r3
	str r0, [r10, #48]
	str r1, [r10, #52]
	str r2, [r10, #56]
	str r3, [r10, #60]
	mov r0, #0
	str r0, [r10, #16]
	str r0, [r10, #20]
	str r0, [r10, #24]
	str r0, [r10, #28]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	mov r6, #0
	cmp r5, #0
	beq 214f
	cmp r6, #0
	beq 215f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 216f
	b 217f
216:
	mov r3, r5
217:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
218:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 218b
	cmp r6, #16
	beq 219f
	b 220f
219:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
220:
215:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 221f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
221:
	cmp r5, #0
	beq 222f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
223:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 223b
222:
214:
	ldr r6, [sp, #4]
	and r6, r6, #15
	cmp r6, #0
	beq 224f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
225:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 225b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
224:
	ldr r4, [sp, #20]
	ldr r5, [sp, #12]
	ldr r6, [sp, #8]
	cmp r5, #0
	beq 226f
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 227f
	mov r2, r6
	mov r0, r12
	add r1, r11, #512
	push {r0, r1, r2}
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #12
	add r6, r6, r12, lsl #4
227:
	cmp r5, #0
	beq 228f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
	mov r2, r6
	mov r3, r5
229:
	ldrb r12, [r4, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	add r4, r4, #1
	subs r3, r3, #1
	bne 229b
228:
226:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 230f
	cmp r6, #0
	beq 231f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 232f
	b 233f
232:
	mov r3, r5
233:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
234:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 234b
	cmp r6, #16
	beq 235f
	b 236f
235:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
236:
231:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 237f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
237:
	cmp r5, #0
	beq 238f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
239:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 239b
238:
230:
	ldr r6, [sp, #12]
	and r6, r6, #15
	cmp r6, #0
	beq 240f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
241:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 241b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
240:
	ldr r4, [sp, #4]
	mov r5, #0
	ldr r6, [sp, #12]
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #0]
	ldr r0, [r10, #20]
	str r0, [r11, #4]
	ldr r0, [r10, #24]
	str r0, [r11, #8]
	ldr r0, [r10, #28]
	str r0, [r11, #12]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #0
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r1, [sp, #16]
	ldr r0, [r11, #0]
	str r0, [r1, #0]
	ldr r0, [r11, #4]
	str r0, [r1, #4]
	ldr r0, [r11, #8]
	str r0, [r1, #8]
	ldr r0, [r11, #12]
	str r0, [r1, #12]
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
242:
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
	bne 242b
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
	bx lr

vg_aes_gcm_open:
	sub sp, sp, #2592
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
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	add r10, r11, #16
	mov r9, r0
	mov r8, r1
	mov r4, r2
	mov r5, r3
	ldr r6, [sp, #20]
	sub r0, r6, #4
	cmp r0, #13
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #1
	beq 20f
	cmp r5, #12
	beq 22f
	mov r0, #0
	str r0, [r10, #0]
	str r0, [r10, #4]
	str r0, [r10, #8]
	str r0, [r10, #12]
	mov r7, r5
	mov r6, #0
	cmp r5, #0
	beq 24f
	cmp r6, #0
	beq 25f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 26f
	b 27f
26:
	mov r3, r5
27:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
28:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 28b
	cmp r6, #16
	beq 29f
	b 210f
29:
	add r0, r9, #240
	add r1, r10, #0
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
210:
25:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 211f
	add r0, r9, #240
	add r1, r10, #0
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
211:
	cmp r5, #0
	beq 212f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
212:
24:
	and r6, r7, #15
	cmp r6, #0
	beq 214f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
215:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 215b
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
214:
	mov r4, #0
	mov r5, #0
	mov r6, r7
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	b 23f
22:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r4, #8]
	mov r3, #16777216
	str r0, [r10, #0]
	str r1, [r10, #4]
	str r2, [r10, #8]
	str r3, [r10, #12]
23:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	ldr r3, [r10, #12]
	rev r3, r3
	add r3, r3, #1
	rev r3, r3
	str r0, [r10, #48]
	str r1, [r10, #52]
	str r2, [r10, #56]
	str r3, [r10, #60]
	mov r0, #0
	str r0, [r10, #16]
	str r0, [r10, #20]
	str r0, [r10, #24]
	str r0, [r10, #28]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	mov r6, #0
	cmp r5, #0
	beq 216f
	cmp r6, #0
	beq 217f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 218f
	b 219f
218:
	mov r3, r5
219:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
220:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 220b
	cmp r6, #16
	beq 221f
	b 222f
221:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
222:
217:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 223f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
223:
	cmp r5, #0
	beq 224f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
225:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 225b
224:
216:
	ldr r6, [sp, #4]
	and r6, r6, #15
	cmp r6, #0
	beq 226f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
227:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 227b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
226:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 228f
	cmp r6, #0
	beq 229f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 230f
	b 231f
230:
	mov r3, r5
231:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
232:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 232b
	cmp r6, #16
	beq 233f
	b 234f
233:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
234:
229:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 235f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
235:
	cmp r5, #0
	beq 236f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
237:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 237b
236:
228:
	ldr r6, [sp, #12]
	and r6, r6, #15
	cmp r6, #0
	beq 238f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
239:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 239b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
238:
	ldr r4, [sp, #4]
	mov r5, #0
	ldr r6, [sp, #12]
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #112]
	ldr r0, [r10, #20]
	str r0, [r11, #116]
	ldr r0, [r10, #24]
	str r0, [r11, #120]
	ldr r0, [r10, #28]
	str r0, [r11, #124]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #112
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r6, [sp, #20]
	ldr r1, [sp, #16]
	mov r0, #0
	str r0, [r11, #256]
	str r0, [r11, #260]
	str r0, [r11, #264]
	str r0, [r11, #268]
	add r2, r11, #256
	mov r3, r6
240:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 240b
	mov r0, #0
	str r0, [r11, #240]
	str r0, [r11, #244]
	str r0, [r11, #248]
	str r0, [r11, #252]
	add r1, r11, #112
	add r2, r11, #240
	mov r3, r6
241:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 241b
	ldr r0, [r11, #240]
	ldr r2, [r11, #256]
	eor r0, r0, r2
	ldr r1, [r11, #244]
	ldr r2, [r11, #260]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r11, #248]
	ldr r2, [r11, #264]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r11, #252]
	ldr r2, [r11, #268]
	eor r1, r1, r2
	orr r0, r0, r1
	mov r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	mov r1, #1
	sub r0, r1, r0
	mov r7, r0
	cmp r0, #0
	beq 242f
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 243f
	cmp r6, #0
	beq 244f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 245f
	b 246f
245:
	mov r3, r5
246:
	add r1, r10, #64
	add r1, r1, r6
	mov r2, r4
	add r4, r4, r3
	sub r5, r5, r3
247:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 247b
244:
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 248f
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add lr, r11, #512
	mov r6, r3
	push {r12, lr}
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #8
248:
	cmp r5, #0
	beq 249f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
	mov r2, r4
	mov r3, r5
250:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 250b
249:
243:
242:
	mov r0, r7
	b 21f
20:
	mov r0, #0
21:
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
251:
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
	bne 251b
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
	bx lr

vg_aes_gcm_stream_init:
	sub sp, sp, #2576
	add r12, sp, #0
	str lr, [r12, #4]
	add lr, sp, #8
	str lr, [r12, #0]
	ldr lr, [sp, #4]
	ldr r12, [sp, #0]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	mov r10, r3
	mov r9, r0
	mov r4, r1
	mov r5, r2
	cmp r5, #12
	beq 20f
	mov r0, #0
	str r0, [r10, #0]
	str r0, [r10, #4]
	str r0, [r10, #8]
	str r0, [r10, #12]
	mov r7, r5
	mov r6, #0
	cmp r5, #0
	beq 22f
	cmp r6, #0
	beq 23f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 24f
	b 25f
24:
	mov r3, r5
25:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
26:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 26b
	cmp r6, #16
	beq 27f
	b 28f
27:
	add r0, r9, #240
	add r1, r10, #0
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
28:
23:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 29f
	add r0, r9, #240
	add r1, r10, #0
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
29:
	cmp r5, #0
	beq 210f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
210:
22:
	and r6, r7, #15
	cmp r6, #0
	beq 212f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
212:
	mov r4, #0
	mov r5, #0
	mov r6, r7
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	b 21f
20:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r4, #8]
	mov r3, #16777216
	str r0, [r10, #0]
	str r1, [r10, #4]
	str r2, [r10, #8]
	str r3, [r10, #12]
21:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	ldr r3, [r10, #12]
	rev r3, r3
	add r3, r3, #1
	rev r3, r3
	str r0, [r10, #48]
	str r1, [r10, #52]
	str r2, [r10, #56]
	str r3, [r10, #60]
	mov r0, #0
	str r0, [r10, #16]
	str r0, [r10, #20]
	str r0, [r10, #24]
	str r0, [r10, #28]
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2576
	sub sp, sp, #2592
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
214:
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
	bne 214b
	add sp, sp, #2592
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_aes_gcm_stream_aad:
	sub sp, sp, #2576
	add r12, sp, #0
	str lr, [r12, #12]
	ldr lr, [sp, #2576]
	str lr, [r12, #0]
	ldr lr, [sp, #2580]
	str lr, [r12, #4]
	add lr, sp, #16
	str lr, [r12, #8]
	ldr lr, [sp, #12]
	ldr r12, [sp, #8]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	mov r10, r1
	mov r9, r0
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	and r6, r2, #15
	cmp r5, #0
	beq 20f
	cmp r6, #0
	beq 21f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 22f
	b 23f
22:
	mov r3, r5
23:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
24:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 24b
	cmp r6, #16
	beq 25f
	b 26f
25:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
26:
21:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 27f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
27:
	cmp r5, #0
	beq 28f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
29:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 29b
28:
20:
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2576
	sub sp, sp, #2592
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
210:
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
	bne 210b
	add sp, sp, #2592
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_aes_gcm_stream_encrypt:
	sub sp, sp, #2592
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
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	mov r10, r2
	mov r9, r0
	mov r8, r1
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #8]
	and r6, r6, #15
	cmp r5, #0
	beq 20f
	cmp r6, #0
	beq 21f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 22f
	b 23f
22:
	mov r3, r5
23:
	add r1, r10, #64
	add r1, r1, r6
	mov r2, r4
	add r4, r4, r3
	sub r5, r5, r3
24:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 24b
21:
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 25f
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add lr, r11, #512
	mov r6, r3
	push {r12, lr}
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #8
25:
	cmp r5, #0
	beq 26f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
	mov r2, r4
	mov r3, r5
27:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 27b
26:
20:
	ldr r5, [sp, #20]
	cmp r5, #0
	beq 28f
	ldr r0, [sp, #8]
	ldr r1, [sp, #12]
	orr r0, r0, r1
	cmp r0, #0
	beq 29f
	b 210f
29:
	ldr r6, [sp, #0]
	and r6, r6, #15
	cmp r6, #0
	beq 211f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
212:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 212b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
211:
210:
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #8]
	and r6, r6, #15
	cmp r5, #0
	beq 213f
	cmp r6, #0
	beq 214f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 215f
	b 216f
215:
	mov r3, r5
216:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
217:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 217b
	cmp r6, #16
	beq 218f
	b 219f
218:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
219:
214:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 220f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
220:
	cmp r5, #0
	beq 221f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
222:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 222b
221:
213:
28:
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
223:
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
	bne 223b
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
	bx lr

vg_aes_gcm_stream_decrypt:
	sub sp, sp, #2592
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
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	mov r10, r2
	mov r9, r0
	mov r8, r1
	ldr r5, [sp, #20]
	cmp r5, #0
	beq 20f
	ldr r0, [sp, #8]
	ldr r1, [sp, #12]
	orr r0, r0, r1
	cmp r0, #0
	beq 21f
	b 22f
21:
	ldr r6, [sp, #0]
	and r6, r6, #15
	cmp r6, #0
	beq 23f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
24:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 24b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
23:
22:
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #8]
	and r6, r6, #15
	cmp r5, #0
	beq 25f
	cmp r6, #0
	beq 26f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 27f
	b 28f
27:
	mov r3, r5
28:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
29:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 29b
	cmp r6, #16
	beq 210f
	b 211f
210:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
211:
26:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 212f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
212:
	cmp r5, #0
	beq 213f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
214:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 214b
213:
25:
20:
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #8]
	and r6, r6, #15
	cmp r5, #0
	beq 215f
	cmp r6, #0
	beq 216f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 217f
	b 218f
217:
	mov r3, r5
218:
	add r1, r10, #64
	add r1, r1, r6
	mov r2, r4
	add r4, r4, r3
	sub r5, r5, r3
219:
	ldrb r12, [r2, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 219b
216:
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 220f
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add lr, r11, #512
	mov r6, r3
	push {r12, lr}
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #8
220:
	cmp r5, #0
	beq 221f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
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
221:
215:
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
223:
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
	bne 223b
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
	bx lr

vg_aes_gcm_stream_finish:
	sub sp, sp, #2592
	add r12, sp, #0
	str lr, [r12, #24]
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
	add lr, sp, #28
	str lr, [r12, #20]
	ldr lr, [sp, #24]
	ldr r12, [sp, #20]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	mov r10, r2
	mov r9, r0
	mov r8, r1
	ldr r0, [sp, #8]
	ldr r1, [sp, #12]
	orr r0, r0, r1
	cmp r0, #0
	beq 20f
	ldr r6, [sp, #8]
	b 21f
20:
	ldr r6, [sp, #0]
21:
	and r6, r6, #15
	cmp r6, #0
	beq 22f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
23:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 23b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
22:
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #0]
	ldr r0, [r10, #20]
	str r0, [r11, #4]
	ldr r0, [r10, #24]
	str r0, [r11, #8]
	ldr r0, [r10, #28]
	str r0, [r11, #12]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #0
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r1, [sp, #16]
	ldr r0, [r11, #0]
	str r0, [r1, #0]
	ldr r0, [r11, #4]
	str r0, [r1, #4]
	ldr r0, [r11, #8]
	str r0, [r1, #8]
	ldr r0, [r11, #12]
	str r0, [r1, #12]
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
24:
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
	bne 24b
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
	bx lr

vg_aes_gcm_stream_verify:
	sub sp, sp, #2592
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
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	mov r10, r2
	mov r9, r0
	mov r8, r1
	ldr r6, [sp, #20]
	sub r0, r6, #4
	cmp r0, #13
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #1
	beq 20f
	ldr r1, [sp, #16]
	mov r0, #0
	str r0, [r11, #256]
	str r0, [r11, #260]
	str r0, [r11, #264]
	str r0, [r11, #268]
	add r2, r11, #256
	mov r3, r6
22:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 22b
	ldr r0, [sp, #8]
	ldr r1, [sp, #12]
	orr r0, r0, r1
	cmp r0, #0
	beq 23f
	ldr r6, [sp, #8]
	b 24f
23:
	ldr r6, [sp, #0]
24:
	and r6, r6, #15
	cmp r6, #0
	beq 25f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
26:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 26b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
25:
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #0]
	ldr r0, [r10, #20]
	str r0, [r11, #4]
	ldr r0, [r10, #24]
	str r0, [r11, #8]
	ldr r0, [r10, #28]
	str r0, [r11, #12]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #0
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r6, [sp, #20]
	mov r0, #0
	str r0, [r11, #240]
	str r0, [r11, #244]
	str r0, [r11, #248]
	str r0, [r11, #252]
	add r1, r11, #0
	add r2, r11, #240
	mov r3, r6
27:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 27b
	ldr r0, [r11, #240]
	ldr r2, [r11, #256]
	eor r0, r0, r2
	ldr r1, [r11, #244]
	ldr r2, [r11, #260]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r11, #248]
	ldr r2, [r11, #264]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r11, #252]
	ldr r2, [r11, #268]
	eor r1, r1, r2
	orr r0, r0, r1
	mov r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	mov r1, #1
	sub r0, r1, r0
	b 21f
20:
	mov r0, #0
21:
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2592
	sub sp, sp, #2608
	add r12, sp, #0
	mov r2, #0
	mov r3, #81
28:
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
	bne 28b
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
	bx lr

vg_aes_gcm_seal_gather:
	sub sp, sp, #2608
	add r12, sp, #0
	str lr, [r12, #32]
	ldr lr, [sp, #2608]
	str lr, [r12, #0]
	ldr lr, [sp, #2612]
	str lr, [r12, #4]
	ldr lr, [sp, #2624]
	str lr, [r12, #8]
	ldr lr, [sp, #2628]
	str lr, [r12, #12]
	ldr lr, [sp, #2632]
	str lr, [r12, #16]
	ldr lr, [sp, #2616]
	str lr, [r12, #20]
	ldr lr, [sp, #2620]
	str lr, [r12, #24]
	add lr, sp, #36
	str lr, [r12, #28]
	ldr lr, [sp, #32]
	ldr r12, [sp, #28]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	add r10, r11, #16
	mov r9, r0
	mov r8, r1
	mov r4, r2
	mov r5, r3
	cmp r5, #12
	beq 20f
	mov r0, #0
	str r0, [r10, #0]
	str r0, [r10, #4]
	str r0, [r10, #8]
	str r0, [r10, #12]
	mov r7, r5
	mov r6, #0
	cmp r5, #0
	beq 22f
	cmp r6, #0
	beq 23f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 24f
	b 25f
24:
	mov r3, r5
25:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
26:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 26b
	cmp r6, #16
	beq 27f
	b 28f
27:
	add r0, r9, #240
	add r1, r10, #0
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
28:
23:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 29f
	add r0, r9, #240
	add r1, r10, #0
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
29:
	cmp r5, #0
	beq 210f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
211:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 211b
210:
22:
	and r6, r7, #15
	cmp r6, #0
	beq 212f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
212:
	mov r4, #0
	mov r5, #0
	mov r6, r7
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	b 21f
20:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r4, #8]
	mov r3, #16777216
	str r0, [r10, #0]
	str r1, [r10, #4]
	str r2, [r10, #8]
	str r3, [r10, #12]
21:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	ldr r3, [r10, #12]
	rev r3, r3
	add r3, r3, #1
	rev r3, r3
	str r0, [r10, #48]
	str r1, [r10, #52]
	str r2, [r10, #56]
	str r3, [r10, #60]
	mov r0, #0
	str r0, [r10, #16]
	str r0, [r10, #20]
	str r0, [r10, #24]
	str r0, [r10, #28]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	mov r6, #0
	cmp r5, #0
	beq 214f
	cmp r6, #0
	beq 215f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 216f
	b 217f
216:
	mov r3, r5
217:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
218:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 218b
	cmp r6, #16
	beq 219f
	b 220f
219:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
220:
215:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 221f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
221:
	cmp r5, #0
	beq 222f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
223:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 223b
222:
214:
	ldr r6, [sp, #4]
	and r6, r6, #15
	cmp r6, #0
	beq 224f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
225:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 225b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
224:
	ldr r7, [sp, #20]
	ldr r0, [sp, #24]
	str r0, [r11, #256]
	mov r0, #0
	str r0, [r11, #260]
	ldr r0, [r11, #256]
	cmp r0, #0
	beq 226f
227:
	ldr r4, [r7, #0]
	ldr r5, [r7, #4]
	add r7, r7, #8
	ldr r0, [r11, #260]
	ldr r2, [sp, #8]
	add r2, r2, r0
	and r6, r0, #15
	add r0, r0, r5
	str r0, [r11, #260]
	cmp r5, #0
	beq 228f
	cmp r6, #0
	beq 229f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 230f
	b 231f
230:
	mov r3, r5
231:
	cmp r3, #0
	beq 232f
	add r1, r10, #64
	add r1, r1, r6
	sub r5, r5, r3
233:
	ldrb r12, [r4, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	add r4, r4, #1
	subs r3, r3, #1
	bne 233b
232:
229:
	mov r6, r2
	cmp r5, #0
	beq 234f
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 235f
	mov r2, r6
	mov r0, r12
	add r1, r11, #512
	push {r0, r1, r2}
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #12
	add r6, r6, r12, lsl #4
235:
	cmp r5, #0
	beq 236f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
	mov r2, r6
	mov r3, r5
237:
	ldrb r12, [r4, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	add r4, r4, #1
	subs r3, r3, #1
	bne 237b
236:
234:
228:
	ldr r0, [r11, #256]
	subs r0, r0, #1
	str r0, [r11, #256]
	bne 227b
226:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 238f
	cmp r6, #0
	beq 239f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 240f
	b 241f
240:
	mov r3, r5
241:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
242:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 242b
	cmp r6, #16
	beq 243f
	b 244f
243:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
244:
239:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 245f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
245:
	cmp r5, #0
	beq 246f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
247:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 247b
246:
238:
	ldr r6, [sp, #12]
	and r6, r6, #15
	cmp r6, #0
	beq 248f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
249:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 249b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
248:
	ldr r4, [sp, #4]
	mov r5, #0
	ldr r6, [sp, #12]
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #0]
	ldr r0, [r10, #20]
	str r0, [r11, #4]
	ldr r0, [r10, #24]
	str r0, [r11, #8]
	ldr r0, [r10, #28]
	str r0, [r11, #12]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #0
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r1, [sp, #16]
	ldr r0, [r11, #0]
	str r0, [r1, #0]
	ldr r0, [r11, #4]
	str r0, [r1, #4]
	ldr r0, [r11, #8]
	str r0, [r1, #8]
	ldr r0, [r11, #12]
	str r0, [r1, #12]
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	add sp, sp, #2608
	sub sp, sp, #2640
	add r12, sp, #0
	mov r2, #0
	mov r3, #82
250:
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
	bne 250b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2640
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_aes_gcm_open_to:
	sub sp, sp, #2608
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #2608]
	str lr, [r12, #0]
	ldr lr, [sp, #2612]
	str lr, [r12, #4]
	ldr lr, [sp, #2616]
	str lr, [r12, #8]
	ldr lr, [sp, #2620]
	str lr, [r12, #12]
	ldr lr, [sp, #2624]
	str lr, [r12, #16]
	ldr lr, [sp, #2628]
	str lr, [r12, #20]
	ldr lr, [sp, #2632]
	str lr, [r12, #24]
	ldr lr, [sp, #2636]
	str lr, [r12, #28]
	add lr, sp, #40
	str lr, [r12, #32]
	ldr lr, [sp, #36]
	ldr r12, [sp, #32]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	mov r11, r12
	add r10, r11, #16
	mov r9, r0
	mov r8, r1
	mov r4, r2
	mov r5, r3
	ldr r6, [sp, #28]
	sub r0, r6, #4
	cmp r0, #13
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #1
	beq 20f
	cmp r5, #12
	beq 22f
	mov r0, #0
	str r0, [r10, #0]
	str r0, [r10, #4]
	str r0, [r10, #8]
	str r0, [r10, #12]
	mov r7, r5
	mov r6, #0
	cmp r5, #0
	beq 24f
	cmp r6, #0
	beq 25f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 26f
	b 27f
26:
	mov r3, r5
27:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
28:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 28b
	cmp r6, #16
	beq 29f
	b 210f
29:
	add r0, r9, #240
	add r1, r10, #0
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
210:
25:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 211f
	add r0, r9, #240
	add r1, r10, #0
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
211:
	cmp r5, #0
	beq 212f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
213:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 213b
212:
24:
	and r6, r7, #15
	cmp r6, #0
	beq 214f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
215:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 215b
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
214:
	mov r4, #0
	mov r5, #0
	mov r6, r7
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #0
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	b 23f
22:
	ldr r0, [r4, #0]
	ldr r1, [r4, #4]
	ldr r2, [r4, #8]
	mov r3, #16777216
	str r0, [r10, #0]
	str r1, [r10, #4]
	str r2, [r10, #8]
	str r3, [r10, #12]
23:
	ldr r0, [r10, #0]
	ldr r1, [r10, #4]
	ldr r2, [r10, #8]
	ldr r3, [r10, #12]
	rev r3, r3
	add r3, r3, #1
	rev r3, r3
	str r0, [r10, #48]
	str r1, [r10, #52]
	str r2, [r10, #56]
	str r3, [r10, #60]
	mov r0, #0
	str r0, [r10, #16]
	str r0, [r10, #20]
	str r0, [r10, #24]
	str r0, [r10, #28]
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	mov r6, #0
	cmp r5, #0
	beq 216f
	cmp r6, #0
	beq 217f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 218f
	b 219f
218:
	mov r3, r5
219:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
220:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 220b
	cmp r6, #16
	beq 221f
	b 222f
221:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
222:
217:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 223f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
223:
	cmp r5, #0
	beq 224f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
225:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 225b
224:
216:
	ldr r6, [sp, #4]
	and r6, r6, #15
	cmp r6, #0
	beq 226f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
227:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 227b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
226:
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	mov r6, #0
	cmp r5, #0
	beq 228f
	cmp r6, #0
	beq 229f
	mov r3, #16
	sub r3, r3, r6
	cmp r5, r3
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 230f
	b 231f
230:
	mov r3, r5
231:
	add r2, r10, #32
	add r2, r2, r6
	mov r1, r4
	add r4, r4, r3
	sub r5, r5, r3
	add r6, r6, r3
232:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 232b
	cmp r6, #16
	beq 233f
	b 234f
233:
	add r0, r9, #240
	add r1, r10, #16
	add r2, r10, #32
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
234:
229:
	mov r2, r4
	lsr r3, r5, #4
	and r12, r5, #15
	sub r0, r5, r12
	add r4, r4, r0
	mov r5, r12
	cmp r3, #0
	beq 235f
	add r0, r9, #240
	add r1, r10, #16
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
235:
	cmp r5, #0
	beq 236f
	mov r1, r4
	add r2, r10, #32
	mov r3, r5
237:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 237b
236:
228:
	ldr r6, [sp, #12]
	and r6, r6, #15
	cmp r6, #0
	beq 238f
	mov r12, #0
	str r12, [r11, #96]
	str r12, [r11, #100]
	str r12, [r11, #104]
	str r12, [r11, #108]
	add r1, r10, #32
	add r2, r11, #96
	mov r3, r6
239:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 239b
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
238:
	ldr r4, [sp, #4]
	mov r5, #0
	ldr r6, [sp, #12]
	mov r7, #0
	lsl r0, r5, #3
	orr r0, r0, r4, lsr #29
	rev r0, r0
	str r0, [r11, #96]
	lsl r0, r4, #3
	rev r0, r0
	str r0, [r11, #100]
	lsl r0, r7, #3
	orr r0, r0, r6, lsr #29
	rev r0, r0
	str r0, [r11, #104]
	lsl r0, r6, #3
	rev r0, r0
	str r0, [r11, #108]
	add r0, r9, #240
	add r1, r10, #16
	add r2, r11, #96
	mov r3, #1
	add r12, r11, #512
	push {r12, lr}
	bl {vg_ghash}
	ldr r12, [sp], #8
	ldr r0, [r10, #16]
	str r0, [r11, #112]
	ldr r0, [r10, #20]
	str r0, [r11, #116]
	ldr r0, [r10, #24]
	str r0, [r11, #120]
	ldr r0, [r10, #28]
	str r0, [r11, #124]
	mov r0, r9
	mov r1, r8
	mov r2, r10
	add r3, r11, #112
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	ldr r6, [sp, #28]
	ldr r1, [sp, #24]
	mov r0, #0
	str r0, [r11, #256]
	str r0, [r11, #260]
	str r0, [r11, #264]
	str r0, [r11, #268]
	add r2, r11, #256
	mov r3, r6
240:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 240b
	mov r0, #0
	str r0, [r11, #240]
	str r0, [r11, #244]
	str r0, [r11, #248]
	str r0, [r11, #252]
	add r1, r11, #112
	add r2, r11, #240
	mov r3, r6
241:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 241b
	ldr r0, [r11, #240]
	ldr r2, [r11, #256]
	eor r0, r0, r2
	ldr r1, [r11, #244]
	ldr r2, [r11, #260]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r11, #248]
	ldr r2, [r11, #264]
	eor r1, r1, r2
	orr r0, r0, r1
	ldr r1, [r11, #252]
	ldr r2, [r11, #268]
	eor r1, r1, r2
	orr r0, r0, r1
	mov r1, #0
	sub r1, r1, r0
	orr r0, r0, r1
	lsr r0, r0, #31
	mov r1, #1
	sub r0, r1, r0
	mov r7, r0
	cmp r0, #0
	beq 242f
	ldr r4, [sp, #8]
	ldr r5, [sp, #12]
	ldr r6, [sp, #16]
	cmp r5, #0
	beq 243f
	mov r3, r4
	lsr r12, r5, #4
	and r0, r5, #15
	sub r1, r5, r0
	add r4, r4, r1
	mov r5, r0
	cmp r12, #0
	beq 244f
	mov r2, r6
	mov r0, r12
	add r1, r11, #512
	push {r0, r1, r2}
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	bl {vg_aes_ctr32_to}
	ldr r12, [sp], #12
	add r6, r6, r12, lsl #4
244:
	cmp r5, #0
	beq 245f
	mov r12, #0
	str r12, [r10, #64]
	str r12, [r10, #68]
	str r12, [r10, #72]
	str r12, [r10, #76]
	mov r0, r9
	mov r1, r8
	add r2, r10, #48
	add r3, r10, #64
	mov r12, #1
	add lr, r11, #512
	push {r12, lr}
	bl {vg_aes_ctr32}
	ldr r12, [sp], #8
	add r1, r10, #64
	mov r2, r6
	mov r3, r5
246:
	ldrb r12, [r4, #0]
	ldrb r0, [r1, #0]
	eor r12, r12, r0
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	add r4, r4, #1
	subs r3, r3, #1
	bne 246b
245:
243:
242:
	mov r0, r7
	b 21f
20:
	mov r0, #0
21:
	ldr r4, [r11, #128]
	ldr r5, [r11, #132]
	ldr r6, [r11, #136]
	ldr r7, [r11, #140]
	ldr r8, [r11, #144]
	ldr r9, [r11, #148]
	ldr r10, [r11, #152]
	ldr lr, [r11, #160]
	ldr r11, [r11, #156]
	cmp r0, #0
	beq 247f
	b 248f
247:
	ldr r1, [sp, #16]
	ldr r2, [sp, #12]
	mov r3, #0
	cmp r2, #0
	beq 249f
250:
	strb r3, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 250b
249:
248:
	add sp, sp, #2608
	sub sp, sp, #2624
	add r12, sp, #0
	mov r2, #0
	mov r3, #82
251:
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
	bne 251b
	add sp, sp, #2624
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

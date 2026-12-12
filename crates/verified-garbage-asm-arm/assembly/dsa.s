// The functions of `src/dsa.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_init:
	cmp r1, #128
	beq 20f
	cmp r1, #256
	beq 22f
	cmp r1, #384
	beq 24f
	mov r12, #0
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	mov r0, #0
	b 25f
24:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
25:
	b 23f
22:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
23:
	b 21f
20:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_sign_random_prevalidated_umaal:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	mov r0, #8
	str r0, [r11, #40]
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
20:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 21f
	b 22f
21:
	cmp r0, #0
	bne 23f
	b 24f
23:
	mov r3, r2
	mov r4, r0
24:
22:
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 25f
	b 26f
25:
	mov r5, #127
26:
	lsr r0, r4, #6
	cmp r0, #0
	beq 27f
	b 28f
27:
	mov r5, #63
28:
	lsr r0, r4, #5
	cmp r0, #0
	beq 29f
	b 210f
29:
	mov r5, #31
210:
	lsr r0, r4, #4
	cmp r0, #0
	beq 211f
	b 212f
211:
	mov r5, #15
212:
	lsr r0, r4, #3
	cmp r0, #0
	beq 213f
	b 214f
213:
	mov r5, #7
214:
	lsr r0, r4, #2
	cmp r0, #0
	beq 215f
	b 216f
215:
	mov r5, #3
216:
	lsr r0, r4, #1
	cmp r0, #0
	beq 217f
	b 218f
217:
	mov r5, #1
218:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 219f
	mov r0, #1
	b 220f
219:
	mov r0, #0
220:
	cmp r0, #0
	beq 221f
223:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
224:
	ldr r0, [r11, #136]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r11, #132]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227f
	b 228f
227:
229:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 229b
228:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
230:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 230b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 231f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 233f
	b 234f
233:
	str r0, [r11, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r11, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r11, #60]
226:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #124]
	ldr r8, [r11, #128]
	ldr r9, [r11, #140]
	ldr r10, [r11, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated_umaal}
	ldr r4, [sp], #32
	str r0, [r11, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r11, #40]
	subs r0, r0, #1
	str r0, [r11, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r11, #60]
240:
238:
236:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r11, #60]
222:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
244:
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
	bne 244b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_validate_private_key_umaal:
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
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	str r2, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #80]
	str r4, [r12, #88]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 224b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
226:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
227:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 227b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
230:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 230b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
232:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
233:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 233b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
235:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
236:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 236b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
239:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
241:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
243:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 244b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
245:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
247:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
249:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
250:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
252:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
253:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 253b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
254:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 254b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
257:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 257b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
261:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 261b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
262:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 262b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
266:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
267:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
269:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
270:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 270b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 272f
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
275:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 275b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
276:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 276b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
277:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
278:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
279:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 279b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
280:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
282:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 282b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
283:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
284:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
285:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 285b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
286:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
287:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 287b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r8, #3784
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
288:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 288b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
289:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
290:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
291:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 291b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
293:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
295:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
296:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 296b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
297:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
298:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 298b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
299:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 299b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
2100:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2100b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
2101:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2101b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2102:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2102b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2103:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2103b
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
2104:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2104b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2105:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2105b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
2106:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2106b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2107:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2107b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2108:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2108b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2109:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2109b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2110:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2110b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2111:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2111b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2112:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2112b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2113:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2113b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2114:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2114b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
2115:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2115b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2116:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2116b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
2117:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2117b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
2118:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2118b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2119:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2119b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2120:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2120b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
2121:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2121b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2122:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2122b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
2123:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2123b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 273f
272:
	mov r0, #0
273:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2124f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2126:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2126b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2127:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2127b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2128:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2128b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2129:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2129b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2130:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2130b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2131:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2131b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2132:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2132b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2133:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2133b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2134:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2134b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2135:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2135b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2136:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2136b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2137:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2137b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2138:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2138b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2139:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2139b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2140:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2140b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2141:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2141b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2142:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2142b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2143:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2143b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2144:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2144b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2145:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2145b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2146:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2147:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2147b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2148:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2148b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2149:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2149b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2150:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2150b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2151:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2151b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2152:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2152b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2153:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2154:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2155:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2156:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2156b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2157:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2157b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2158:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2158b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2159:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2161:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2161b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2162:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2162b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2163:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2165:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2165b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2166:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2167:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2169:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2170:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2171:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2172:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
2173:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2174:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2174b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2175:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2175b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2125f
2124:
	mov r0, #0
2125:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2176f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2179:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2179b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2180:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2180b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2181:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2182:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2183:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2183b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2185:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2186:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2186b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2187:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2188:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2189:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2189b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2190:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2191:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2192:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2192b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2193:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2194:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2195:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2196:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2197:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2198:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2199:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2200:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2200b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2201:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2202:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2203:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2204:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2205:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2206:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2208:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2209:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2209b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2210:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2210b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #80]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2213:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2213b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2214:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2215:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2217:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2217b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2218:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2219:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	ldr r11, [r12, #80]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2222:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2223:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2226:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2226b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2227:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2227b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2177f
2176:
	mov r0, #0
2177:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2228f
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2232:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2232b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2233:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2234:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2235:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2235b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2237b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2238:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2238b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2239:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2239b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2240:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2240b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2241:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2241b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2242b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2243:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2243b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r8, #1480
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2244b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2245:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2245b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2246b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2247b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2248b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2249:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2249b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2250b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
2251:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2251b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
2252:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2252b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2253:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2253b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2254:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2254b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2255b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2256b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2257:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2257b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2258b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2259b
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
	mov r7, #0
2260:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2260b
	movw r10, #1752
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2261:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2261b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #1752
	add r10, r12, r10
	movw r1, #1344
	add r1, r12, r1
	movw r9, #1880
	add r9, r12, r9
2262:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2262b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2263b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2264b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2265:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2265b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2266:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2266b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2267b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2268b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2269:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2269b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2270:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2270b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2271:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2271b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2272:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2272b
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2273b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2274:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2274b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2275:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2275b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2276:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2276b
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
2277:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2277b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2278:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2278b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #1752
	add r10, r12, r10
	movw r1, #1344
	add r1, r12, r1
	movw r9, #1880
	add r9, r12, r9
2279:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2279b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2229f
2228:
	mov r0, #0
2229:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_derive_key_umaal:
	ldr r12, [sp, #12]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	str r0, [r12, #96]
	str r2, [r12, #64]
	ldr r4, [sp, #0]
	str r4, [r12, #100]
	ldr r4, [sp, #4]
	str r4, [r12, #88]
	ldr r4, [sp, #8]
	str r4, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 224b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
226:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
227:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 227b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
229:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
230:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 230b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
233:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
235:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
239:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
240:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
242:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
243:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 243b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 244b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
247:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 247b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
248:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
252:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
253:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
254:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
256:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 256b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
257:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
258:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
259:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 259b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #532
260:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 260b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
261:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 261b
	mov r1, r4
	movw r2, #20
262:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 262b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	ldr r11, [r12, #96]
	movw r4, #808
	add lr, r11, r4
	mov r4, #0
263:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 263b
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 264f
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
268:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 268b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
269:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
270:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
272:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
273:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 273b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r8, #3784
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
274:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 274b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
275:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 275b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
276:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 276b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
277:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
278:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
279:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 279b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
280:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
282:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 282b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
283:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
284:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
285:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 285b
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
286:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
287:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 287b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
288:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 288b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
289:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
290:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
291:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 291b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
292:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
293:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
295:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
296:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 296b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
297:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
298:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 298b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
299:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 299b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2100:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2100b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2101:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2101b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
2102:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2102b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2103:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2103b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #800
2104:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2104b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #384
2105:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2105b
	mov r1, r4
	movw r2, #32
2106:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2106b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 265f
264:
	ldr r11, [r12, #96]
	movw r4, #1216
	add lr, r11, r4
	mov r4, #0
2107:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2107b
	mov r0, #0
265:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2108f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2110:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2110b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2111:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2111b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2112:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2112b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2113:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2113b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2114:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2114b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2115:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2115b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2116:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2116b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2117:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2117b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2118:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2118b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2119:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2119b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2120:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2120b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2121:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2121b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2122:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2122b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2123:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2123b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2124:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2124b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2125:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2125b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2126:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2126b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2127:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2127b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2128:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2128b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2129:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2129b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2130:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2130b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2131:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2131b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2132:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2132b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2133:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2133b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2134:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2134b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2135:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2135b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2136:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2136b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2137:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2137b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2138:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2138b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2139:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2139b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2140:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2140b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2141:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2141b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2142:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2142b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2143:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2143b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2144:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2144b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2145:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2145b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2146:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2147:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2147b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #544
2148:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2148b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
2149:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2149b
	mov r1, r4
	movw r2, #32
2150:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2150b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2109f
2108:
	ldr r11, [r12, #96]
	movw r4, #832
	add lr, r11, r4
	mov r4, #0
2151:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2151b
	mov r0, #0
2109:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2152f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2154:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2155:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2156:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2156b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2157:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2157b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2158:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2158b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2159:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2159b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2161:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2161b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2162:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2162b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2163:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2165:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2166:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2167:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2169:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2170:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2171:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2172:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2173:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2174:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2175:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2175b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2176:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2176b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2177:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2177b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2179:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2179b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2180:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2181:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2183:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2184:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2185:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2186:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2187:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2188:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2188b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2189:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2189b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2190:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2191:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2191b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #540
2192:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2192b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
2193:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2193b
	mov r1, r4
	movw r2, #28
2194:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2194b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2153f
2152:
	ldr r11, [r12, #96]
	movw r4, #824
	add lr, r11, r4
	mov r4, #0
2195:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2195b
	mov r0, #0
2153:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2196f
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2198:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2199:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2200:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2200b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2201:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2202:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2203:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2203b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2204:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2205:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r8, #1480
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2206:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2206b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2207:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2208:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2209:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2211:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2213:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2214:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2215:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2216:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2217:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
	mov r7, #0
2218:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	movw r10, #1752
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2219:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2219b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #1752
	add r10, r12, r10
	movw r1, #1344
	add r1, r12, r1
	movw r9, #1880
	add r9, r12, r9
2220:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2220b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2223:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2223b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2224:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2226b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2227b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2228:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2228b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5_umaal}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2229:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2229b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2232:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2232b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2233:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2234:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2235:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2235b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #276
2236:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2236b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #128
2237:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2237b
	mov r1, r4
	movw r2, #20
2238:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2238b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2197f
2196:
	ldr r11, [r12, #96]
	movw r4, #424
	add lr, r11, r4
	mov r4, #0
2239:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2239b
	mov r0, #0
2197:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_generate_key_umaal:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	str r0, [r11, #60]
	ldr r0, [r11, #108]
	ldr r1, [r11, #112]
	ldr r2, [r11, #116]
	ldr r3, [r11, #120]
	ldr r4, [r11, #132]
	ldr r5, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
21:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 22f
	b 23f
22:
	cmp r0, #0
	bne 24f
	b 25f
24:
	mov r3, r2
	mov r4, r0
25:
23:
	add r1, r1, #1
	subs r2, r2, #1
	bne 21b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 26f
	b 27f
26:
	mov r5, #127
27:
	lsr r0, r4, #6
	cmp r0, #0
	beq 28f
	b 29f
28:
	mov r5, #63
29:
	lsr r0, r4, #5
	cmp r0, #0
	beq 210f
	b 211f
210:
	mov r5, #31
211:
	lsr r0, r4, #4
	cmp r0, #0
	beq 212f
	b 213f
212:
	mov r5, #15
213:
	lsr r0, r4, #3
	cmp r0, #0
	beq 214f
	b 215f
214:
	mov r5, #7
215:
	lsr r0, r4, #2
	cmp r0, #0
	beq 216f
	b 217f
216:
	mov r5, #3
217:
	lsr r0, r4, #1
	cmp r0, #0
	beq 218f
	b 219f
218:
	mov r5, #1
219:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 220f
	mov r0, #1
	b 221f
220:
	mov r0, #0
221:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
222:
	ldr r0, [r11, #128]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r11, #124]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 225f
	b 226f
225:
227:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227b
226:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
228:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 228b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 229f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 231f
	b 232f
231:
	str r0, [r11, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r11, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r11, #60]
224:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #132]
	ldr r8, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked_umaal}
	ldr r4, [sp], #32
	str r0, [r11, #60]
234:
20:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
238:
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
	bne 238b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_validate_public_key_umaal:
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
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	str r2, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #788
	bl {vg_dsa_public_validate_256_20_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 222f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #1184
	bl {vg_dsa_public_validate_384_32_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 223f
222:
	mov r0, #0
223:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 224f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #800
	bl {vg_dsa_public_validate_256_32_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 225f
224:
	mov r0, #0
225:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 226f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #796
	bl {vg_dsa_public_validate_256_28_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 227f
226:
	mov r0, #0
227:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 228f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #404
	bl {vg_dsa_public_validate_128_20_umaal}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 229f
228:
	mov r0, #0
229:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_verify_prevalidated_umaal:
	ldr r12, [sp, #16]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #84]
	ldr r4, [sp, #8]
	str r4, [r12, #92]
	ldr r4, [sp, #12]
	str r4, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
223:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 224b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
228:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 228b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
229:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
232:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 232b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
233:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
239:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
243:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
250:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
254:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r11
	movw lr, #48
255:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 255b
	mov r11, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
256:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
261:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 261b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #608
	add r10, r12, r10
	movw r1, #512
	add r1, r12, r1
	movw r9, #632
	add r9, r12, r9
262:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 262b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 263f
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
266:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
267:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 267b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
268:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
269:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
270:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
272:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 273b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
275:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 275b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
276:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 276b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
277:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
278:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	movw r11, #14912
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
279:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 279b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
280:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
282:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 282b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
283:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	movw r11, #14880
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
284:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
285:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 285b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
286:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
287:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 287b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
288:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 288b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
289:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
290:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
291:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 291b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
293:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
295:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
296:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 296b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
297:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48_umaal}
	mov r12, r4
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
298:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 298b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
299:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 299b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #4960
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2100:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2100b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2101:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2101b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2102b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #5352
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2103:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2103b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
2104:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2104b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
2105:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2105b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #6528
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2106b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2107:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2107b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2108b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #5744
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2109b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2110b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2111b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #6136
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2112b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2113b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2114b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #6920
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2115b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2116b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2117b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #7312
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2118:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2118b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2119:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2119b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2120:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2120b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #7704
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2121:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2121b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2122:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2122b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2123:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2123b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #8096
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2124:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2124b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2125:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2125b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2126:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2126b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #8488
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2127:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2127b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2128:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2128b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2129:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2129b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #8880
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2130:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2130b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2131:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2131b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2132:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2132b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #9272
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2133:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2133b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2134:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2134b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2135:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2135b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #9664
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2136:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2136b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2137:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2137b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2138:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2138b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #10056
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2139:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2139b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2140:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2140b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2141:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2141b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #10448
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2142:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2142b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2143:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2143b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2144:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2144b
	mov r11, r12
	bl {vg_dsa_mul_48_umaal}
	movw r11, #10840
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2145:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2145b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2146:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3000
	add r1, r12, r1
2147:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2148:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2148b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2149:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2149b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #3384
	add r9, r12, r9
	cmp r1, r9
	bne 2147b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2150:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2150b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2151:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2151b
	movw lr, #128
2152:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2153:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2154:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2155:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2155b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2156:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2156b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2154b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2157:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2157b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2158:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2158b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2159:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2160:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2161:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2161b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2162:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2162b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2160b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2163:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2163b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2164:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2164b
	movw r1, #11624
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #4568
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #4960
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2165:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2165b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5352
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2166:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2166b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5744
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2167:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2167b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6136
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2168:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2168b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6528
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2169:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2169b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6920
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2170:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2170b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7312
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2171:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2171b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7704
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2172:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2172b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8096
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2173:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2173b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8488
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2174:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2174b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8880
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2175:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2175b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9272
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2176:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2176b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9664
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2177:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2177b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10056
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2178:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2178b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10448
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2179:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2179b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10840
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2180:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2180b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2181:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2182:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2183:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2183b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2184:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2184b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2182b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2185:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2185b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2186:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2186b
	subs lr, lr, #1
	bne 2152b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2187:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2188:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2189:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2189b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2190:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2190b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2188b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2191:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2191b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2192:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2192b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2193:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2194:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2195:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2196:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2197:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2198:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2198b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #696
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r9, #728
	add r9, r12, r9
2199:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2199b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 264f
263:
	mov r0, #0
264:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2200f
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2202:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2203:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2204:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2204b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2205:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2206:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2208:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2208b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2209:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2212:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2212b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2213:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2214:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2215:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	movw r11, #14912
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2217:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2218:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2219:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	movw r11, #14880
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2223:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2226b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2227:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2227b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2228b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2229b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2230:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2232b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2234:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r11
	mov r11, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2235:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2235b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2237b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2238b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2239b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2240:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2240b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #696
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r9, #728
	add r9, r12, r9
2241:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2241b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2201f
2200:
	mov r0, #0
2201:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2242f
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2244b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2245:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2245b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2246:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2246b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2247b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2248b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2249b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2250:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2250b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2251:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2251b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2252b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2253b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2254:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2254b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2255:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2255b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2256b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2257b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2258:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2258b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2259:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2259b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2260b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2261:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2261b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2262:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2262b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2263b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2264b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2265:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2265b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2266b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2267b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2268b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2269:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2269b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2270:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2270b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2271:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2271b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2272:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2272b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2273b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2274b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2275:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2275b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2276:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2276b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r11
	movw lr, #16
2277:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 2277b
	mov r11, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2278:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2278b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2279:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2279b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2280:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2280b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2281b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2282:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2282b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2283:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2283b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #696
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r9, #728
	add r9, r12, r9
2284:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2284b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2243f
2242:
	mov r0, #0
2243:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2285f
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2287:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2287b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
2288:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2288b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
2289:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2289b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2290:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2290b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2291:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2291b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2292b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2293:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2293b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2294:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2294b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2295:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2295b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2296:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2296b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2297:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2297b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2298:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2298b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2299:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2299b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2300:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2300b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2301:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2301b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2302:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2302b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2303:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2303b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2304:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2304b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2305:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2305b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2306:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2306b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2307:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2307b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2308:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2308b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2309:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2309b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2310:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2310b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2311:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2311b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2312:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2312b
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2313:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2313b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2314:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2314b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2315:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2315b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2316:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2316b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2317:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2317b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2318:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2318b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2319:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2319b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16_umaal}
	mov r12, r4
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2320:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2320b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2321:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2321b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #1888
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2322:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2322b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2323:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2323b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2324:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2324b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2024
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2325:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2325b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2326:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2326b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2327:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2327b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2432
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2328:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2328b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2329:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2329b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2330:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2330b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2160
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2331:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2331b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2332:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2332b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2333:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2333b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2296
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2334:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2334b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2335:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2335b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2336:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2336b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2568
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2337:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2337b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2338:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2338b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2339:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2339b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2704
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2340:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2340b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2341:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2341b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2342:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2342b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2840
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2343:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2343b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2344:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2344b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2345:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2345b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #2976
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2346:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2346b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2347:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2347b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2348:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2348b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3112
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2349:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2349b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2350:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2350b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2351:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2351b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3248
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2352:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2352b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2353:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2353b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2354:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2354b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3384
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2355:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2355b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2356:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2356b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2357:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2357b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3520
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2358:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2358b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2359:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2359b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2360:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2360b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3656
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2361:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2361b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2362:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2362b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2363:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2363b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3792
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2364:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2364b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2365:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2365b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2366:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2366b
	mov r11, r12
	bl {vg_dsa_mul_16_umaal}
	movw r11, #3928
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2367:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2367b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2368:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2368b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1208
	add r1, r12, r1
2369:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2370:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2370b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2371:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2371b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1336
	add r9, r12, r9
	cmp r1, r9
	bne 2369b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2372:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2372b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2373:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2373b
	movw lr, #80
2374:
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2375:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2375b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2376:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2377:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2377b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2378:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2378b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2376b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2379:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2379b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2380:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2380b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2381:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2381b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2382:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2383:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2383b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2384:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2384b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2382b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2385:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2385b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2386:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2386b
	movw r1, #4200
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	lsl r6, r2, #2
	movw r1, #1752
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #1888
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2387:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2387b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2024
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2388:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2388b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2160
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2389:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2389b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2296
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2390:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2390b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2432
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2391:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2391b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2568
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2392:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2392b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2704
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2393:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2393b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2840
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2394:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2394b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2976
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2395:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2395b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3112
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2396:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2396b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3248
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2397:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2397b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3384
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2398:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2398b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3520
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2399:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2399b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3656
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2400:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2400b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3792
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2401:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2401b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3928
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2402:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2402b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2403:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2403b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2404:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2405:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2405b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2406:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2406b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2404b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2407:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2407b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2408:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2408b
	subs lr, lr, #1
	bne 2374b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2409:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2409b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2410:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2411:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2411b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2412:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2412b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2410b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2413:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2413b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2414:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2414b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2415:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2415b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2416:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2416b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2417:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2417b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2418:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2418b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2419:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2419b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2420:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2420b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #608
	add r10, r12, r10
	movw r1, #512
	add r1, r12, r1
	movw r9, #632
	add r9, r12, r9
2421:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2421b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2286f
2285:
	mov r0, #0
2286:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_sign_random_prevalidated:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	mov r0, #8
	str r0, [r11, #40]
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
20:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 21f
	b 22f
21:
	cmp r0, #0
	bne 23f
	b 24f
23:
	mov r3, r2
	mov r4, r0
24:
22:
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 25f
	b 26f
25:
	mov r5, #127
26:
	lsr r0, r4, #6
	cmp r0, #0
	beq 27f
	b 28f
27:
	mov r5, #63
28:
	lsr r0, r4, #5
	cmp r0, #0
	beq 29f
	b 210f
29:
	mov r5, #31
210:
	lsr r0, r4, #4
	cmp r0, #0
	beq 211f
	b 212f
211:
	mov r5, #15
212:
	lsr r0, r4, #3
	cmp r0, #0
	beq 213f
	b 214f
213:
	mov r5, #7
214:
	lsr r0, r4, #2
	cmp r0, #0
	beq 215f
	b 216f
215:
	mov r5, #3
216:
	lsr r0, r4, #1
	cmp r0, #0
	beq 217f
	b 218f
217:
	mov r5, #1
218:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 219f
	mov r0, #1
	b 220f
219:
	mov r0, #0
220:
	cmp r0, #0
	beq 221f
223:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
224:
	ldr r0, [r11, #136]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r11, #132]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227f
	b 228f
227:
229:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 229b
228:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
230:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 230b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 231f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 233f
	b 234f
233:
	str r0, [r11, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r11, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r11, #60]
226:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #124]
	ldr r8, [r11, #128]
	ldr r9, [r11, #140]
	ldr r10, [r11, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated}
	ldr r4, [sp], #32
	str r0, [r11, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r11, #40]
	subs r0, r0, #1
	str r0, [r11, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r11, #60]
240:
238:
236:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r11, #60]
222:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
244:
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
	bne 244b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_validate_private_key:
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
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	str r2, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #80]
	str r4, [r12, #88]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 224b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
226:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
227:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 227b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
230:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 230b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
232:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
233:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 233b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
235:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
236:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 236b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
239:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
241:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
243:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 244b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
245:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
247:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
249:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
250:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
252:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
253:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 253b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
254:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 254b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
257:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 257b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
261:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 261b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
262:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 262b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
266:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
267:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
269:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
270:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 270b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 272f
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
275:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 275b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
276:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 276b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
277:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
278:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
279:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 279b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
280:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
282:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 282b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
283:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
284:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
285:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 285b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
286:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
287:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 287b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r8, #3784
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
288:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 288b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
289:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
290:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
291:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 291b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
293:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
295:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
296:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 296b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
297:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
298:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 298b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
299:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 299b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
2100:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2100b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
2101:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2101b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2102:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2102b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2103:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2103b
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
2104:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2104b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2105:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2105b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
2106:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2106b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2107:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2107b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2108:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2108b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2109:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2109b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2110:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2110b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2111:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2111b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2112:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2112b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2113:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2113b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2114:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2114b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
2115:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2115b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2116:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2116b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
2117:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2117b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
2118:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2118b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2119:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2119b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2120:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2120b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
2121:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2121b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2122:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2122b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
2123:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2123b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 273f
272:
	mov r0, #0
273:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2124f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2126:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2126b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2127:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2127b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2128:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2128b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2129:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2129b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2130:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2130b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2131:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2131b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2132:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2132b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2133:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2133b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2134:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2134b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2135:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2135b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2136:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2136b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2137:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2137b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2138:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2138b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2139:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2139b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2140:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2140b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2141:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2141b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2142:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2142b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2143:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2143b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2144:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2144b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2145:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2145b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2146:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2147:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2147b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2148:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2148b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2149:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2149b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2150:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2150b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2151:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2151b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2152:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2152b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2153:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2154:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2155:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2156:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2156b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2157:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2157b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2158:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2158b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2159:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2161:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2161b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2162:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2162b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2163:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2165:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2165b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2166:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2167:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	ldr r11, [r12, #80]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2169:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2170:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2171:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2172:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
2173:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2174:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2174b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2175:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2175b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2125f
2124:
	mov r0, #0
2125:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2176f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2179:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2179b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2180:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2180b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2181:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2182:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2183:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2183b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2185:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2186:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2186b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2187:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2188:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2189:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2189b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2190:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2191:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2192:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2192b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2193:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2194:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2195:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2196:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2197:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2198:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2199:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2200:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2200b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2201:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2202:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2203:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2204:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2205:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2206:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2208:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2209:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2209b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2210:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2210b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #80]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2213:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2213b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2214:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2215:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2217:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2217b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2218:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2219:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	ldr r11, [r12, #80]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2222:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2223:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2226:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2226b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2227:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2227b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2177f
2176:
	mov r0, #0
2177:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2228f
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2232:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2232b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2233:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2234:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2235:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2235b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2237b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2238:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2238b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2239:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2239b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2240:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2240b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2241:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2241b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2242b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2243:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2243b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r8, #1480
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2244b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2245:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2245b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2246b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2247b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2248b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2249:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2249b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2250b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
2251:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2251b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
2252:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2252b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2253:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2253b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2254:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2254b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2255b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2256b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2257:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2257b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2258b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2259b
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
	mov r7, #0
2260:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2260b
	movw r10, #1752
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2261:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2261b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #1752
	add r10, r12, r10
	movw r1, #1344
	add r1, r12, r1
	movw r9, #1880
	add r9, r12, r9
2262:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2262b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2263b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2264b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2265:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2265b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2266:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2266b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2267b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2268b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2269:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2269b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2270:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2270b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2271:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2271b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2272:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2272b
	ldr r11, [r12, #80]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2273b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2274:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2274b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2275:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2275b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2276:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2276b
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
2277:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2277b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2278:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2278b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #1752
	add r10, r12, r10
	movw r1, #1344
	add r1, r12, r1
	movw r9, #1880
	add r9, r12, r9
2279:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2279b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2229f
2228:
	mov r0, #0
2229:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_derive_key:
	ldr r12, [sp, #12]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	str r0, [r12, #96]
	str r2, [r12, #64]
	ldr r4, [sp, #0]
	str r4, [r12, #100]
	ldr r4, [sp, #4]
	str r4, [r12, #88]
	ldr r4, [sp, #8]
	str r4, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 224b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
226:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
227:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 227b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
229:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
230:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 230b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
233:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
235:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
239:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
240:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
242:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
243:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 243b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
244:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 244b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
247:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 247b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
248:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
252:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_5}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
253:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
254:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
256:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 256b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
257:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
258:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
259:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 259b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #532
260:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 260b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
261:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 261b
	mov r1, r4
	movw r2, #20
262:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 262b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	ldr r11, [r12, #96]
	movw r4, #808
	add lr, r11, r4
	mov r4, #0
263:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 263b
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 264f
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
268:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 268b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
269:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
270:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
272:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
273:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 273b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r8, #3784
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
274:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 274b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
275:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 275b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
276:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 276b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
277:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
278:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
279:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 279b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
280:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
282:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 282b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
283:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
284:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
285:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 285b
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
	mov r7, #0
286:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	movw r10, #4568
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
287:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 287b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
288:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 288b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
289:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
290:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
291:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 291b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
292:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
293:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
295:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
296:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 296b
	mov r11, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_pow_48_8}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
297:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
298:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 298b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
299:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 299b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2100:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2100b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2101:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2101b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #4176
	add r10, r12, r10
	movw r9, #4560
	add r9, r12, r9
	mov r7, #0
2102:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2102b
	movw r10, #4176
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4176
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
2103:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2103b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #800
2104:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2104b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #384
2105:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2105b
	mov r1, r4
	movw r2, #32
2106:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2106b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 265f
264:
	ldr r11, [r12, #96]
	movw r4, #1216
	add lr, r11, r4
	mov r4, #0
2107:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2107b
	mov r0, #0
265:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2108f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2110:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2110b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2111:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2111b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2112:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2112b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2113:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2113b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2114:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2114b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2115:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2115b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2116:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2116b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2117:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2117b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2118:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2118b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2119:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2119b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2120:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2120b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2121:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2121b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2122:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2122b
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2123:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2123b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2124:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2124b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2125:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2125b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2126:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2126b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2127:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2127b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2128:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2128b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2129:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2129b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2130:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2130b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2131:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2131b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2132:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2132b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2133:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2133b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2134:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2134b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2135:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2135b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2136:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2136b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2137:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2137b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2138:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2138b
	ldr r11, [r12, #88]
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2139:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2139b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2140:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2140b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2141:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2141b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2142:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2142b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2143:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2143b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2144:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2144b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2145:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2145b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2146:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2147:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2147b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #544
2148:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2148b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
2149:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2149b
	mov r1, r4
	movw r2, #32
2150:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2150b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2109f
2108:
	ldr r11, [r12, #96]
	movw r4, #832
	add lr, r11, r4
	mov r4, #0
2151:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2151b
	mov r0, #0
2109:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2152f
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2154:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2155:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2156:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2156b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2157:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2157b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2158:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2158b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2159:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2159b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2161:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2161b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r8, #2632
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
2162:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2162b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2163:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2165:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2166:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2167:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2169:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2170:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2171:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2172:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2173:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3416
	add r9, r12, r9
	mov r7, #0
2174:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	movw r10, #3160
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #3160
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2175:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2175b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #3160
	add r10, r12, r10
	movw r1, #2368
	add r1, r12, r1
	movw r9, #3416
	add r9, r12, r9
2176:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2176b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2177:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2177b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2179:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2179b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2180:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2181:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	ldr r11, [r12, #88]
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2183:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2184:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2185:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2186:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2187:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2188:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2188b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2189:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2189b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #2896
	add r10, r12, r10
	movw r9, #3152
	add r9, r12, r9
	mov r7, #0
2190:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	movw r10, #2896
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #2368
	add r10, r12, r10
	movw r1, #2896
	add r1, r12, r1
	movw r9, #2624
	add r9, r12, r9
2191:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2191b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #540
2192:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2192b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #256
2193:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2193b
	mov r1, r4
	movw r2, #28
2194:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2194b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2153f
2152:
	ldr r11, [r12, #96]
	movw r4, #824
	add lr, r11, r4
	mov r4, #0
2195:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2195b
	mov r0, #0
2153:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2196f
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2198:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2199:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2200:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2200b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2201:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2202:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2203:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2203b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2204:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2205:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r8, #1480
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2206:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2206b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2207:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2208:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2209:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2211:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2213:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2214:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2215:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2216:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	movw r11, #14944
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2217:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1880
	add r9, r12, r9
	mov r7, #0
2218:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	movw r10, #1752
	add r10, r12, r10
	movw r4, #1
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1752
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2219:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2219b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #1752
	add r10, r12, r10
	movw r1, #1344
	add r1, r12, r1
	movw r9, #1880
	add r9, r12, r9
2220:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2220b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2223:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2223b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2224:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2226b
	ldr r11, [r12, #88]
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2227b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2228:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2228b
	mov r11, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_pow_16_5}
	mov r12, r11
	movw r11, #15328
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2229:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2229b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	movw r11, #15328
	add r11, r12, r11
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2232:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2232b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2233:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	movw r10, #1616
	add r10, r12, r10
	movw r9, #1744
	add r9, r12, r9
	mov r7, #0
2234:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	movw r10, #1616
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #1344
	add r10, r12, r10
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1472
	add r9, r12, r9
2235:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2235b
	sub r2, r3, #1
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r3, [r12, #116]
	ldr r10, [r12, #96]
	ldr r1, [r12, #64]
	ldr r4, [r12, #88]
	movw r2, #276
2236:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2236b
	movw r1, #15328
	add r1, r12, r1
	movw r2, #128
2237:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2237b
	mov r1, r4
	movw r2, #20
2238:
	ldrb r0, [r1, #0]
	and r0, r0, r3
	strb r0, [r10, #0]
	add r1, r1, #1
	add r10, r10, #1
	subs r2, r2, #1
	bne 2238b
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2197f
2196:
	ldr r11, [r12, #96]
	movw r4, #424
	add lr, r11, r4
	mov r4, #0
2239:
	strb r4, [r11, #0]
	add r11, r11, #1
	cmp r11, lr
	bne 2239b
	mov r0, #0
2197:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_generate_key:
	sub sp, sp, #112
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r11, r12
	str r0, [r11, #96]
	str r1, [r11, #100]
	str r2, [r11, #104]
	str r3, [r11, #108]
	mov r0, #0
	str r0, [r11, #36]
	str r0, [r11, #60]
	ldr r0, [r11, #108]
	ldr r1, [r11, #112]
	ldr r2, [r11, #116]
	ldr r3, [r11, #120]
	ldr r4, [r11, #132]
	ldr r5, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r2, [r11, #120]
	mov r3, #0
	mov r4, #0
21:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 22f
	b 23f
22:
	cmp r0, #0
	bne 24f
	b 25f
24:
	mov r3, r2
	mov r4, r0
25:
23:
	add r1, r1, #1
	subs r2, r2, #1
	bne 21b
	ldr r1, [r11, #108]
	ldr r0, [r11, #116]
	add r1, r1, r0
	ldr r0, [r11, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r11, #48]
	str r3, [r11, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 26f
	b 27f
26:
	mov r5, #127
27:
	lsr r0, r4, #6
	cmp r0, #0
	beq 28f
	b 29f
28:
	mov r5, #63
29:
	lsr r0, r4, #5
	cmp r0, #0
	beq 210f
	b 211f
210:
	mov r5, #31
211:
	lsr r0, r4, #4
	cmp r0, #0
	beq 212f
	b 213f
212:
	mov r5, #15
213:
	lsr r0, r4, #3
	cmp r0, #0
	beq 214f
	b 215f
214:
	mov r5, #7
215:
	lsr r0, r4, #2
	cmp r0, #0
	beq 216f
	b 217f
216:
	mov r5, #3
217:
	lsr r0, r4, #1
	cmp r0, #0
	beq 218f
	b 219f
218:
	mov r5, #1
219:
	str r5, [r11, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 220f
	mov r0, #1
	b 221f
220:
	mov r0, #0
221:
	mov r0, #128
	str r0, [r11, #44]
	mov r0, #4
	str r0, [r11, #60]
222:
	ldr r0, [r11, #128]
	ldr r7, [r11, #36]
	sub r0, r0, r7
	ldr r7, [r11, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r11, #124]
	ldr r0, [r11, #36]
	add r1, r1, r0
	ldr r2, [r11, #52]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r11, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 225f
	b 226f
225:
227:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227b
226:
	ldr r0, [r11, #36]
	ldr r7, [r11, #52]
	add r0, r0, r7
	str r0, [r11, #36]
	add r4, r11, #64
	ldr r0, [r11, #120]
	add r4, r4, r0
	ldr r1, [r11, #48]
	ldr r2, [r11, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
228:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 228b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 229f
	ldr r0, [r11, #44]
	subs r0, r0, #1
	str r0, [r11, #44]
	beq 231f
	b 232f
231:
	str r0, [r11, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r11, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r11, #60]
224:
	ldr r0, [r11, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r11, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r11, #96]
	ldr r1, [r11, #100]
	ldr r2, [r11, #108]
	ldr r3, [r11, #112]
	ldr r4, [r11, #116]
	add r5, r11, #64
	ldr r6, [r11, #120]
	ldr r7, [r11, #132]
	ldr r8, [r11, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked}
	ldr r4, [sp], #32
	str r0, [r11, #60]
234:
20:
	ldr r0, [r11, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r11, #96]
	ldr r2, [r11, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r11, #64]
	str r0, [r11, #68]
	str r0, [r11, #72]
	str r0, [r11, #76]
	str r0, [r11, #80]
	str r0, [r11, #84]
	str r0, [r11, #88]
	str r0, [r11, #92]
	ldr r4, [r11, #104]
	ldr r0, [r11, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r11, #60]
	ldr r4, [r11, #0]
	ldr r5, [r11, #4]
	ldr r6, [r11, #8]
	ldr r7, [r11, #12]
	ldr r8, [r11, #16]
	ldr r9, [r11, #20]
	ldr r10, [r11, #24]
	ldr lr, [r11, #32]
	ldr r11, [r11, #28]
	add sp, sp, #112
	sub sp, sp, #144
	add r12, sp, #0
	mov r2, #0
	mov r3, #4
238:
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
	bne 238b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #144
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_validate_public_key:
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
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	str r2, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #788
	bl {vg_dsa_public_validate_256_20}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 222f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #1184
	bl {vg_dsa_public_validate_384_32}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 223f
222:
	mov r0, #0
223:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 224f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #800
	bl {vg_dsa_public_validate_256_32}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 225f
224:
	mov r0, #0
225:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 226f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #796
	bl {vg_dsa_public_validate_256_28}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 227f
226:
	mov r0, #0
227:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 228f
	mov r11, r12
	mov r0, r12
	movw r1, #2048
	ldr r2, [r12, #64]
	movw r3, #404
	bl {vg_dsa_public_validate_128_20}
	mov r12, r11
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 229f
228:
	mov r0, #0
229:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_verify_prevalidated:
	ldr r12, [sp, #16]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str r11, [r12, #156]
	str lr, [r12, #160]
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #84]
	ldr r4, [sp, #8]
	str r4, [r12, #92]
	ldr r4, [sp, #12]
	str r4, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
223:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
224:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 224b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
227:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
228:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 228b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
229:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
232:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 232b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
233:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
239:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
243:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 243b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
244:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 247b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 248b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
250:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
252:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
254:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r11
	movw lr, #48
255:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 255b
	mov r11, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
256:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
261:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 261b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #608
	add r10, r12, r10
	movw r1, #512
	add r1, r12, r1
	movw r9, #632
	add r9, r12, r9
262:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 262b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 263f
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
265:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
266:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
267:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 267b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
268:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
269:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
270:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 270b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
271:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 271b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
272:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 272b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 273b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 274b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
275:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 275b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
276:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 276b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
277:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 277b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
278:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 278b
	movw r11, #14912
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
279:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 279b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
280:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 280b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 281b
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
282:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 282b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
283:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 283b
	movw r11, #14880
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
284:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 284b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
285:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 285b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
286:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 286b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
287:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 287b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
288:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 288b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
289:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 289b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
290:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 290b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
291:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 291b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 292b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
293:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 293b
	ldr r11, [r12, #64]
	movw r8, #380
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
294:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 294b
	ldr r11, [r12, #72]
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
295:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 295b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
296:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 296b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
297:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 297b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48}
	mov r12, r4
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
298:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 298b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
299:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 299b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #4960
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2100:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2100b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
2101:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2101b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2102b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #5352
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2103:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2103b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
2104:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2104b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
2105:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2105b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #6528
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2106b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2107:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2107b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2108b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #5744
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2109b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2110b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2111b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #6136
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2112b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2113b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2114b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #6920
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2115b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2116b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2117b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #7312
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2118:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2118b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2119:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2119b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2120:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2120b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #7704
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2121:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2121b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2122:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2122b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2123:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2123b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #8096
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2124:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2124b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2125:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2125b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2126:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2126b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #8488
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2127:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2127b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2128:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2128b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2129:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2129b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #8880
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2130:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2130b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2131:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2131b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2132:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2132b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #9272
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2133:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2133b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2134:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2134b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2135:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2135b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #9664
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2136:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2136b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2137:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2137b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2138:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2138b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #10056
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2139:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2139b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2140:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2140b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2141:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2141b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #10448
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2142:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2142b
	movw r11, #3784
	add r11, r12, r11
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2143:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2143b
	movw r11, #4176
	add r11, r12, r11
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2144:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2144b
	mov r11, r12
	bl {vg_dsa_mul_48}
	movw r11, #10840
	add r11, r12, r11
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2145:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2145b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2146:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3000
	add r1, r12, r1
2147:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2148:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2148b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2149:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2149b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2150:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2150b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2151:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2151b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #3384
	add r9, r12, r9
	cmp r1, r9
	bne 2147b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2152:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2152b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2153:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2153b
	movw lr, #128
2154:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2155:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2156:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2157:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2157b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2158:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2158b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2159:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2159b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2160:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2160b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2156b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2161:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2161b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2162:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2162b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2163:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2164:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2165:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2165b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2166:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2166b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2167:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2167b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2168:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2168b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2164b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2169:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2169b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2170:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2170b
	movw r1, #11624
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #4568
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #4960
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2171:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2171b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5352
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2172:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2172b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #5744
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2173:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2173b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6136
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2174:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2174b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6528
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2175:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2175b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #6920
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2176:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2176b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7312
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2177:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2177b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #7704
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2178:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2178b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8096
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2179:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2179b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8488
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2180:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2180b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #8880
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2181:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2181b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9272
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2182:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2182b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #9664
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2183:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2183b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10056
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2184:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2184b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10448
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2185:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2185b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #4176
	add r10, r12, r10
	movw r8, #10840
	add r8, r12, r8
	movw r1, #4176
	add r1, r12, r1
	movw r9, #4560
	add r9, r12, r9
2186:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2186b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2187:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2188:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2189:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2189b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2190:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2190b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2191:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2191b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2192:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2192b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2188b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2193:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2193b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2194:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2194b
	subs lr, lr, #1
	bne 2154b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2195:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2196:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2197:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2197b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2198:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2198b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #2608
	add r8, r12, r8
	movw r9, #2992
	add r9, r12, r9
2199:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2199b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2200:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2200b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2196b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2201:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2201b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2202:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2202b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r11, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2203:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2204:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #384
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2205:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2206:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2208:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2208b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #696
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r9, #728
	add r9, r12, r9
2209:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2209b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 264f
263:
	mov r0, #0
264:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2210f
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2213:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2214:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2214b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2215:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2217:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2218:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2218b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2219:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2221:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2222:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2222b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2223:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2225:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	movw r11, #14912
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2226b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2227:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2227b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2228b
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2229:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2229b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2230b
	movw r11, #14880
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2231:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2231b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2232b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2233:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2233b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2234b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2235:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2235b
	movw r11, #14784
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2236b
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2237:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2237b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2238:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2238b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2239b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2240:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2240b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2241b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2242:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2242b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2243:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2243b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2244:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2244b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r11
	mov r11, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2245:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2245b
	ldr r11, [r12, #68]
	movw r8, #28
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2246:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2246b
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2247:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2247b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2248:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2248b
	ldr r11, [r12, #84]
	movw r8, #28
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2249b
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2250:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2250b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #696
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r9, #728
	add r9, r12, r9
2251:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2251b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2211f
2210:
	mov r0, #0
2211:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2252f
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2254:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2254b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #656
	add r10, r12, r10
	movw r9, #688
	add r9, r12, r9
	mov r7, #0
2255:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2255b
	movw r10, #656
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #656
	add r1, r12, r1
	movw r8, #616
	add r8, r12, r8
	movw r9, #288
	add r9, r12, r9
2256:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2256b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2257:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2257b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2258:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2258b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2259b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2260:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2260b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2261:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2261b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2262:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2262b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2263b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2264:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2264b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2265:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2265b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2266b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2267b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2268b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2269:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2269b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2270:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2270b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2271:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2271b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2272:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2272b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2273:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2273b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2274:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2274b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2275:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2275b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2276:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2276b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2277:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2277b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2278:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2278b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2279:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2279b
	ldr r11, [r12, #76]
	movw r8, #252
	add r8, r11, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2280:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2280b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2281:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2281b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2282:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2282b
	ldr r11, [r12, #64]
	movw r8, #252
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2283:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2283b
	ldr r11, [r12, #72]
	movw r8, #252
	add r8, r11, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2284:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2284b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2285:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2285b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2286:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2286b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r11, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r11
	movw lr, #16
2287:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 2287b
	mov r11, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8}
	mov r12, r11
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r11, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2288:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2288b
	ldr r11, [r12, #68]
	movw r8, #24
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2289:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2289b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r11, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2290:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2290b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #24
	add r8, r11, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2291:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2291b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #24
	add r8, r11, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2292b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #576
	add r10, r12, r10
	movw r1, #696
	add r1, r12, r1
	movw r9, #608
	add r9, r12, r9
2293:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2293b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #696
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r9, #728
	add r9, r12, r9
2294:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2294b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2253f
2252:
	mov r0, #0
2253:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2295f
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2297:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2297b
	mov r4, #0
	str r4, [r10, #0]
	movw r1, #256
	add r1, r12, r1
	ldr r5, [r1, #0]
	movw r6, #65535
	and r5, r5, r6
	mov r7, r5
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mul r4, r5, r7
	movw r2, #2
	sub r4, r2, r4
	mul r7, r7, r4
	mov r4, #0
	sub r4, r4, r7
	and r4, r4, r6
	str r4, [r12, #0]
	movw r10, #576
	add r10, r12, r10
	movw r9, #600
	add r9, r12, r9
	mov r7, #0
2298:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2298b
	movw r10, #576
	add r10, r12, r10
	movw r4, #2
	movt r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #256
	add r10, r12, r10
	movw r1, #576
	add r1, r12, r1
	movw r8, #544
	add r8, r12, r8
	movw r9, #280
	add r9, r12, r9
2299:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	and r2, r4, r6
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	orr r2, r2, r4, lsl #16
	str r2, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r10, r9
	bne 2299b
	movw r11, #14912
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2300:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2300b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2301:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2301b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2302:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2302b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2303:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2303b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2304:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2304b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2305:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2305b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2306:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2306b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2307:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2307b
	sub r2, r3, #1
	mov r8, r2
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
2308:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 2308b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	and r2, r2, r8
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2309:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2309b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2310:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2310b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2311:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2311b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2312:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2312b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2313:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2313b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2314:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2314b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2315:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2315b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2316:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2316b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2317:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2317b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2318:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2318b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2319:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2319b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2320:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2320b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2321:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2321b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2322:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2322b
	ldr r11, [r12, #76]
	movw r8, #124
	add r8, r11, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2323:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2323b
	movw r11, #14848
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2324:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2324b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2325:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2325b
	ldr r11, [r12, #64]
	movw r8, #124
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2326:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2326b
	ldr r11, [r12, #72]
	movw r8, #124
	add r8, r11, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2327:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2327b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2328:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2328b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2329:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2329b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16}
	mov r12, r4
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2330:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2330b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2331:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2331b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #1888
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2332:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2332b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2333:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2333b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2334:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2334b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2024
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2335:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2335b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2336:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2336b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2337:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2337b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2432
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2338:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2338b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2339:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2339b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2340:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2340b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2160
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2341:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2341b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2342:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2342b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2343:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2343b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2296
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2344:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2344b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2345:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2345b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2346:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2346b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2568
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2347:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2347b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2348:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2348b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2349:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2349b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2704
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2350:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2350b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2351:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2351b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2352:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2352b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2840
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2353:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2353b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2354:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2354b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2355:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2355b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #2976
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2356:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2356b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2357:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2357b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2358:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2358b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3112
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2359:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2359b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2360:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2360b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2361:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2361b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3248
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2362:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2362b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2363:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2363b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2364:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2364b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3384
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2365:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2365b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2366:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2366b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2367:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2367b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3520
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2368:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2368b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2369:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2369b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2370:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2370b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3656
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2371:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2371b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2372:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2372b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2373:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2373b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3792
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2374:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2374b
	movw r11, #1480
	add r11, r12, r11
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2375:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2375b
	movw r11, #1616
	add r11, r12, r11
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2376:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2376b
	mov r11, r12
	bl {vg_dsa_mul_16}
	movw r11, #3928
	add r11, r12, r11
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2377:
	ldr r5, [r10, #0]
	str r5, [r11, #0]
	add r10, r10, #4
	add r11, r11, #4
	cmp r10, r9
	bne 2377b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2378:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2378b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1208
	add r1, r12, r1
2379:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2380:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2380b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2381:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2381b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2382:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2382b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2383:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2383b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1336
	add r9, r12, r9
	cmp r1, r9
	bne 2379b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2384:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2384b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2385:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2385b
	movw lr, #80
2386:
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2387:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2387b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2388:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2389:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2389b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2390:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2390b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2391:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2391b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2392:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2392b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2388b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2393:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2393b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2394:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2394b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2395:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2395b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2396:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2397:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2397b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2398:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2398b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2399:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2399b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2400:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2400b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2396b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2401:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2401b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2402:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2402b
	movw r1, #4200
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	lsl r6, r2, #2
	movw r1, #1752
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	orr r2, r2, r6
	eor r3, r2, #0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #1888
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2403:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2403b
	eor r3, r2, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2024
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2404:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2404b
	eor r3, r2, #2
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2160
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2405:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2405b
	eor r3, r2, #3
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2296
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2406:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2406b
	eor r3, r2, #4
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2432
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2407:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2407b
	eor r3, r2, #5
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2568
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2408:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2408b
	eor r3, r2, #6
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2704
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2409:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2409b
	eor r3, r2, #7
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2840
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2410:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2410b
	eor r3, r2, #8
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #2976
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2411:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2411b
	eor r3, r2, #9
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3112
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2412:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2412b
	eor r3, r2, #10
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3248
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2413:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2413b
	eor r3, r2, #11
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3384
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2414:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2414b
	eor r3, r2, #12
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3520
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2415:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2415b
	eor r3, r2, #13
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3656
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2416:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2416b
	eor r3, r2, #14
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3792
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2417:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2417b
	eor r3, r2, #15
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1616
	add r10, r12, r10
	movw r8, #3928
	add r8, r12, r8
	movw r1, #1616
	add r1, r12, r1
	movw r9, #1744
	add r9, r12, r9
2418:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2418b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2419:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2419b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2420:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2421:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2421b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2422:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2422b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2423:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2423b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2424:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2424b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2420b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2425:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2425b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2426:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2426b
	subs lr, lr, #1
	bne 2386b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2427:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2427b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2428:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2429:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2429b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2430:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2430b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1072
	add r8, r12, r8
	movw r9, #1200
	add r9, r12, r9
2431:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2431b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2432:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2432b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2428b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2433:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2433b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2434:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2434b
	movw r11, #14944
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r11, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2435:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2435b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2436:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2436b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14944
	add r11, r12, r11
	movw lr, #128
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2437:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2437b
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2438:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2438b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2439:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2439b
	mov r4, #0
	str r4, [r10, #0]
	movw r6, #65535
	mov r3, #1
	movw r10, #512
	add r10, r12, r10
	movw r1, #608
	add r1, r12, r1
	movw r9, #536
	add r9, r12, r9
2440:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2440b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #608
	add r10, r12, r10
	movw r1, #512
	add r1, r12, r1
	movw r9, #632
	add r9, r12, r9
2441:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2441b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2296f
2295:
	mov r0, #0
2296:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr r11, [r12, #156]
	ldr lr, [r12, #160]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_parameter_search_umaal:
	sub sp, sp, #128
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	str r0, [r12, #40]
	str r2, [r12, #44]
	str r3, [r12, #96]
	ldr r1, [sp, #128]
	str r1, [r12, #100]
	ldr r1, [sp, #132]
	str r1, [r12, #84]
	ldr r1, [sp, #140]
	str r1, [r12, #68]
	mov r1, #0
	str r1, [r12, #116]
	str r1, [r12, #80]
	ldr r1, [sp, #140]
	ldr r2, [r1, #8]
	ldr r1, [r1, #0]
	add r12, sp, #0
	str r1, [r12, #52]
	cmp r2, #128
	beq 20f
	cmp r2, #256
	beq 22f
	ldr r8, [sp, #84]
	movw r12, #53888
	add r8, r8, r12
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #53888
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
24:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 25f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 27f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53760
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	movw r12, #53760
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #32
210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 210b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 211f
	b 212f
211:
	ldr r2, [sp, #96]
212:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 213f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
213:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 214f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 216f
	b 217f
216:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
218:
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
219:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 219b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #0
	mov r2, #32
220:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 220b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53344
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
221:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 221b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #1
	mov r2, #32
222:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 222b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53376
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
223:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 223b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #2
	mov r2, #32
224:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 224b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53408
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
225:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 225b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #3
	mov r2, #32
226:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 226b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53440
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 227b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #4
	mov r2, #32
228:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 228b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53472
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
229:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #5
	mov r2, #32
230:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 230b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53504
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
231:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 231b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #6
	mov r2, #32
232:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 232b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53536
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
233:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 233b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #7
	mov r2, #32
234:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 234b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53568
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
235:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 235b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #8
	mov r2, #32
236:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 236b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53600
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
237:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 237b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #9
	mov r2, #32
238:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 238b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53632
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
239:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 239b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #10
	mov r2, #32
240:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 240b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53664
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
241:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 241b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #11
	mov r2, #32
242:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 242b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53696
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	movw r12, #53696
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
243:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 243b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
244:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 244b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
245:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 245b
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
246:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 246b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
247:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 247b
	movw r12, #53760
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
248:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 248b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
249:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 249b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
250:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 250b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
251:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
252:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 252b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
253:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 253b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
254:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 254b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
255:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 255b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 251b
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
256:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 256b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
257:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 257b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
258:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 258b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
259:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 259b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
260:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 260b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #53312
	sub r0, r8, r12
	movw lr, #384
261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 261b
	movw r12, #53312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 262f
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #384
263:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 263b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #3072
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 264f
	b 265f
264:
	ldr r2, [sp, #96]
265:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 266f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
266:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 267f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 269f
	b 270f
269:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
270:
	b 268f
267:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
268:
262:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 271f
	b 272f
271:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #12
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #12288
	cmp r1, r2
	beq 273f
	b 274f
273:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
274:
272:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 218b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 275f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 277f
	b 278f
277:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 279f
	add r12, sp, #0
	str r1, [r12, #124]
	b 280f
279:
	add r12, sp, #0
	str r0, [r12, #124]
280:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
281:
	ldr r0, [sp, #76]
	movw r1, #384
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 282f
	ldr r4, [sp, #72]
	movw r6, #384
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
284:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 284b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
285:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 285b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
286:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 286b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
287:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 287b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 288f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #49536
	sub r0, r8, r12
	movw lr, #384
289:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 289b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #46400
	sub r0, r8, r12
	movw lr, #384
290:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 290b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #45224
	sub r0, r8, r12
	movw lr, #356
291:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 291b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	bl {vg_dsa_pow_48_89_umaal}
	movw r12, #46008
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #384
292:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 292b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
293:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 293b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 294f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #52160
	sub r0, r8, r12
	movw lr, #384
295:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 295b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
294:
288:
	ldr r1, [sp, #72]
	movw r2, #384
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 283f
282:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
283:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 281b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 296f
	ldr r0, [sp, #124]
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 298f
	b 299f
298:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
299:
	b 297f
296:
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #51776
	sub r0, r8, r12
	movw lr, #384
2100:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2100b
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #51392
	sub r0, r8, r12
	movw lr, #32
2101:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2101b
	movw r12, #52160
	sub r1, r8, r12
	movw r12, #51360
	sub r0, r8, r12
	movw lr, #384
2102:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2102b
	movw r12, #51776
	sub r0, r8, r12
	movw r1, #800
	movw r2, #384
	mov r3, #32
	movw r12, #49792
	sub r4, r8, r12
	movw r5, #6224
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2103f
	b 2104f
2103:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2104:
297:
278:
	b 276f
275:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
276:
217:
	b 215f
214:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
215:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2105f
	b 2106f
2105:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2106:
	b 28f
27:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
28:
	b 26f
25:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
26:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 24b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2107f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2109f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2110f
2109:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2111f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2112f
2111:
	movw r1, #32768
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2113f
	b 2114f
2113:
	mov r0, r1
2114:
	add r0, r0, r0
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2115f
	mov r0, r1
2115:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2112:
2110:
	b 2108f
2107:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2108:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2116f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #800
2118:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2118b
	b 2117f
2116:
	ldr r0, [sp, #40]
	movw r12, #51776
	sub r1, r8, r12
	movw lr, #800
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2119b
2117:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
	b 23f
22:
	ldr r8, [sp, #84]
	movw r12, #37504
	add r8, r8, r12
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #37504
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
2120:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2121f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2123f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2125:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2125b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37376
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	movw r12, #37376
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #32
2126:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2126b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2127f
	b 2128f
2127:
	ldr r2, [sp, #96]
2128:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2129f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2129:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2130f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2132f
	b 2133f
2132:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2134:
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2135:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2135b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #0
	mov r2, #32
2136:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2136b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37088
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2137:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2137b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #1
	mov r2, #32
2138:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2138b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37120
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2139:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2139b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #2
	mov r2, #32
2140:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2140b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37152
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2141:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2141b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #3
	mov r2, #32
2142:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2142b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37184
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2143:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2143b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #4
	mov r2, #32
2144:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2144b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37216
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2145:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2145b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #5
	mov r2, #32
2146:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2146b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37248
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2147:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2147b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #6
	mov r2, #32
2148:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2148b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37280
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2149:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2149b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #7
	mov r2, #32
2150:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2150b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37312
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	movw r12, #37312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2151:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2151b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2152:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2152b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2153:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2153b
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2154:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2154b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2155:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2155b
	movw r12, #37376
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2156:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2156b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2157:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2157b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2158:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2158b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2159:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2160:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2160b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2161:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2161b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2162:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2162b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2163:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2163b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2159b
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2164:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2164b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2165:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2165b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2166:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2166b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2167:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2167b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2168:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2168b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #36928
	sub r0, r8, r12
	movw lr, #256
2169:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2169b
	movw r12, #36928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2170f
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #256
2171:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2171b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #2048
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2172f
	b 2173f
2172:
	ldr r2, [sp, #96]
2173:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2174f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2174:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2175f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2177f
	b 2178f
2177:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2178:
	b 2176f
2175:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2176:
2170:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2179f
	b 2180f
2179:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #8
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #8192
	cmp r1, r2
	beq 2181f
	b 2182f
2181:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2182:
2180:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2134b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2183f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2185f
	b 2186f
2185:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2187f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2188f
2187:
	add r12, sp, #0
	str r0, [r12, #124]
2188:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2189:
	ldr r0, [sp, #76]
	movw r1, #256
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2190f
	ldr r4, [sp, #72]
	movw r6, #256
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2192:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2192b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2193:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2193b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2194:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2194b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2195:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2195b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2196f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #33152
	sub r0, r8, r12
	movw lr, #256
2197:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2197b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #31040
	sub r0, r8, r12
	movw lr, #256
2198:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2198b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #30248
	sub r0, r8, r12
	movw lr, #228
2199:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2199b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	bl {vg_dsa_pow_32_57_umaal}
	movw r12, #30776
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #256
2200:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2200b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2201:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2201b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2202f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #35776
	sub r0, r8, r12
	movw lr, #256
2203:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2203b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2202:
2196:
	ldr r1, [sp, #72]
	movw r2, #256
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2191f
2190:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2191:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2189b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2204f
	ldr r0, [sp, #124]
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2206f
	b 2207f
2206:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2207:
	b 2205f
2204:
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #35392
	sub r0, r8, r12
	movw lr, #256
2208:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2208b
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #35136
	sub r0, r8, r12
	movw lr, #32
2209:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2209b
	movw r12, #35776
	sub r1, r8, r12
	movw r12, #35104
	sub r0, r8, r12
	movw lr, #256
2210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2210b
	movw r12, #35392
	sub r0, r8, r12
	movw r1, #544
	movw r2, #256
	mov r3, #32
	movw r12, #33408
	sub r4, r8, r12
	movw r5, #4176
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2211f
	b 2212f
2211:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2212:
2205:
2186:
	b 2184f
2183:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2184:
2133:
	b 2131f
2130:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2131:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2213f
	b 2214f
2213:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2214:
	b 2124f
2123:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2124:
	b 2122f
2121:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2122:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2120b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2215f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2217f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2218f
2217:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2219f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2220f
2219:
	movw r1, #0
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2221f
	b 2222f
2221:
	mov r0, r1
2222:
	add r0, r0, r0
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2223f
	mov r0, r1
2223:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2220:
2218:
	b 2216f
2215:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2216:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2224f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #544
2226:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2226b
	b 2225f
2224:
	ldr r0, [sp, #40]
	movw r12, #35392
	sub r1, r8, r12
	movw lr, #544
2227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2227b
2225:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
23:
	b 21f
20:
	ldr r8, [sp, #84]
	movw r12, #21120
	add r8, r8, r12
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #21120
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #20]
	mov r1, #0
	strb r1, [r0, #62]
	mov r1, #160
	strb r1, [r0, #63]
2228:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2229f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #20
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2231f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #20
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2233:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2233b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20992
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	movw r12, #20992
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #19]
	orr r1, r1, #1
	strb r1, [r0, #19]
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #20
2234:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2234b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #160
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2235f
	b 2236f
2235:
	ldr r2, [sp, #96]
2236:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2237f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2237:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2238f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2240f
	b 2241f
2240:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2242:
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2243:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2243b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #0
	mov r2, #20
2244:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2244b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20820
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2245:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2245b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #1
	mov r2, #20
2246:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2246b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20840
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2247:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2247b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #2
	mov r2, #20
2248:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2248b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20860
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2249:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2249b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #3
	mov r2, #20
2250:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2250b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20880
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2251:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2251b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #4
	mov r2, #20
2252:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2252b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20900
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2253:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2253b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #5
	mov r2, #20
2254:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2254b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20920
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2255:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2255b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #6
	mov r2, #20
2256:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2256b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20940
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	movw r12, #20928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2257:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2257b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2258:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2258b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2259:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2259b
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2260:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2260b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2261b
	movw r12, #20992
	sub r4, r8, r12
	movw r6, #20
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2262:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2262b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2263:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2263b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2264:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2264b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2265:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2266:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2266b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2267:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2267b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2268:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2268b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2269:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2269b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2265b
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2270:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2270b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2271:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2271b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2272:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2272b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2273:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2273b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2274:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2274b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #20544
	sub r0, r8, r12
	movw lr, #128
2275:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2275b
	movw r12, #20544
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2276f
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #128
2277:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2277b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #1024
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2278f
	b 2279f
2278:
	ldr r2, [sp, #96]
2279:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime_umaal}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2280f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2280:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2281f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2283f
	b 2284f
2283:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2284:
	b 2282f
2281:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2282:
2276:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2285f
	b 2286f
2285:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #7
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #4096
	cmp r1, r2
	beq 2287f
	b 2288f
2287:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2288:
2286:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2242b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2289f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2291f
	b 2292f
2291:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2293f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2294f
2293:
	add r12, sp, #0
	str r0, [r12, #124]
2294:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2295:
	ldr r0, [sp, #76]
	movw r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2296f
	ldr r4, [sp, #72]
	movw r6, #128
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2298:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2298b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2299:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2299b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2300:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2300b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2301:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2301b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2302f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #16768
	sub r0, r8, r12
	movw lr, #128
2303:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2303b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15680
	sub r0, r8, r12
	movw lr, #128
2304:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2304b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15272
	sub r0, r8, r12
	movw lr, #112
2305:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2305b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	bl {vg_dsa_pow_16_28_umaal}
	movw r12, #15544
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #128
2306:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2306b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2307:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2307b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2308f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #19392
	sub r0, r8, r12
	movw lr, #128
2309:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2309b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2308:
2302:
	ldr r1, [sp, #72]
	movw r2, #128
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2297f
2296:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2297:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2295b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2310f
	ldr r0, [sp, #124]
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2312f
	b 2313f
2312:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2313:
	b 2311f
2310:
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #19008
	sub r0, r8, r12
	movw lr, #128
2314:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2314b
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #18880
	sub r0, r8, r12
	movw lr, #20
2315:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2315b
	movw r12, #19392
	sub r1, r8, r12
	movw r12, #18860
	sub r0, r8, r12
	movw lr, #128
2316:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2316b
	movw r12, #19008
	sub r0, r8, r12
	movw r1, #276
	movw r2, #128
	mov r3, #20
	movw r12, #17024
	sub r4, r8, r12
	movw r5, #2128
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters_umaal}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2317f
	b 2318f
2317:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2318:
2311:
2292:
	b 2290f
2289:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2290:
2241:
	b 2239f
2238:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2239:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2319f
	b 2320f
2319:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2320:
	b 2232f
2231:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2232:
	b 2230f
2229:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2230:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2228b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2321f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2323f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2324f
2323:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2325f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2326f
2325:
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2327f
	b 2328f
2327:
	mov r0, r1
2328:
	add r0, r0, r0
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2329f
	mov r0, r1
2329:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2326:
2324:
	b 2322f
2321:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2322:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2330f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #276
2332:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2332b
	b 2331f
2330:
	ldr r0, [sp, #40]
	movw r12, #19008
	sub r1, r8, r12
	movw lr, #276
2333:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2333b
2331:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
21:
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	ldr r8, [sp, #16]
	ldr r9, [sp, #20]
	ldr r10, [sp, #24]
	ldr r11, [sp, #28]
	ldr lr, [sp, #32]
	add sp, sp, #128
	sub sp, sp, #352
	add r12, sp, #0
	mov r2, #0
	mov r3, #11
2334:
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
	bne 2334b
	add sp, sp, #352
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

vg_dsa_parameter_search:
	sub sp, sp, #128
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	str r0, [r12, #40]
	str r2, [r12, #44]
	str r3, [r12, #96]
	ldr r1, [sp, #128]
	str r1, [r12, #100]
	ldr r1, [sp, #132]
	str r1, [r12, #84]
	ldr r1, [sp, #140]
	str r1, [r12, #68]
	mov r1, #0
	str r1, [r12, #116]
	str r1, [r12, #80]
	ldr r1, [sp, #140]
	ldr r2, [r1, #8]
	ldr r1, [r1, #0]
	add r12, sp, #0
	str r1, [r12, #52]
	cmp r2, #128
	beq 20f
	cmp r2, #256
	beq 22f
	ldr r8, [sp, #84]
	movw r12, #53888
	add r8, r8, r12
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #53888
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
24:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 25f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 27f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53760
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	movw r12, #53760
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #32
210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 210b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 211f
	b 212f
211:
	ldr r2, [sp, #96]
212:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 213f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
213:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 214f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 216f
	b 217f
216:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
218:
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
219:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 219b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #0
	mov r2, #32
220:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 220b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53344
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
221:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 221b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #1
	mov r2, #32
222:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 222b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53376
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
223:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 223b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #2
	mov r2, #32
224:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 224b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53408
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
225:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 225b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #3
	mov r2, #32
226:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 226b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53440
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 227b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #4
	mov r2, #32
228:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 228b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53472
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
229:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 229b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #5
	mov r2, #32
230:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 230b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53504
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
231:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 231b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #6
	mov r2, #32
232:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 232b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53536
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
233:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 233b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #7
	mov r2, #32
234:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 234b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53568
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
235:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 235b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #8
	mov r2, #32
236:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 236b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53600
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
237:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 237b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #9
	mov r2, #32
238:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 238b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53632
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
239:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 239b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #10
	mov r2, #32
240:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 240b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53664
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
241:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 241b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #11
	mov r2, #32
242:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 242b
	movw r12, #53824
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #53888
	sub r1, r8, r12
	movw r12, #49792
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #53696
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #96
	movw r12, #53696
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
243:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 243b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
244:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 244b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
245:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 245b
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
246:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 246b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
247:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 247b
	movw r12, #53760
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
248:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 248b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
249:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 249b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
250:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 250b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
251:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
252:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 252b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
253:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 253b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
254:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 254b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
255:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 255b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 251b
	mov r9, #96
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
256:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 256b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
257:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 257b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
258:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 258b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
259:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 259b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
260:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 260b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #53312
	sub r0, r8, r12
	movw lr, #384
261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 261b
	movw r12, #53312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 262f
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #384
263:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 263b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	movw r5, #3072
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 264f
	b 265f
264:
	ldr r2, [sp, #96]
265:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 266f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
266:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 267f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 269f
	b 270f
269:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
270:
	b 268f
267:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
268:
262:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 271f
	b 272f
271:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #12
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #12288
	cmp r1, r2
	beq 273f
	b 274f
273:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
274:
272:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 218b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 275f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 277f
	b 278f
277:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 279f
	add r12, sp, #0
	str r1, [r12, #124]
	b 280f
279:
	add r12, sp, #0
	str r0, [r12, #124]
280:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
281:
	ldr r0, [sp, #76]
	movw r1, #384
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 282f
	ldr r4, [sp, #72]
	movw r6, #384
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
284:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 284b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
285:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 285b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
286:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 286b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
287:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 287b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 288f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #49536
	sub r0, r8, r12
	movw lr, #384
289:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 289b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #46400
	sub r0, r8, r12
	movw lr, #384
290:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 290b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #45224
	sub r0, r8, r12
	movw lr, #356
291:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 291b
	movw r12, #49792
	sub r0, r8, r12
	movw r1, #6224
	bl {vg_dsa_pow_48_89}
	movw r12, #46008
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #384
292:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 292b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
293:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 293b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 294f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #52160
	sub r0, r8, r12
	movw lr, #384
295:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 295b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
294:
288:
	ldr r1, [sp, #72]
	movw r2, #384
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 283f
282:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
283:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 281b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 296f
	ldr r0, [sp, #124]
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 298f
	b 299f
298:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
299:
	b 297f
296:
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #51776
	sub r0, r8, r12
	movw lr, #384
2100:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2100b
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #51392
	sub r0, r8, r12
	movw lr, #32
2101:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2101b
	movw r12, #52160
	sub r1, r8, r12
	movw r12, #51360
	sub r0, r8, r12
	movw lr, #384
2102:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2102b
	movw r12, #51776
	sub r0, r8, r12
	movw r1, #800
	movw r2, #384
	mov r3, #32
	movw r12, #49792
	sub r4, r8, r12
	movw r5, #6224
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2103f
	b 2104f
2103:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2104:
297:
278:
	b 276f
275:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
276:
217:
	b 215f
214:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
215:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2105f
	b 2106f
2105:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2106:
	b 28f
27:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
28:
	b 26f
25:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
26:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 24b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2107f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2109f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2110f
2109:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2111f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2112f
2111:
	movw r1, #32768
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2113f
	b 2114f
2113:
	mov r0, r1
2114:
	add r0, r0, r0
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2115f
	mov r0, r1
2115:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2112:
2110:
	b 2108f
2107:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2108:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2116f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #800
2118:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2118b
	b 2117f
2116:
	ldr r0, [sp, #40]
	movw r12, #51776
	sub r1, r8, r12
	movw lr, #800
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2119b
2117:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
	b 23f
22:
	ldr r8, [sp, #84]
	movw r12, #37504
	add r8, r8, r12
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #37504
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #32]
	mov r1, #1
	strb r1, [r0, #62]
	mov r1, #0
	strb r1, [r0, #63]
2120:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2121f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2123f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #32
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2125:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2125b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37376
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	movw r12, #37376
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #31]
	orr r1, r1, #1
	strb r1, [r0, #31]
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #32
2126:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2126b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #256
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2127f
	b 2128f
2127:
	ldr r2, [sp, #96]
2128:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2129f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2129:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2130f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2132f
	b 2133f
2132:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2134:
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2135:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2135b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #0
	mov r2, #32
2136:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2136b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37088
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2137:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2137b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #1
	mov r2, #32
2138:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2138b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37120
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2139:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2139b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #2
	mov r2, #32
2140:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2140b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37152
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2141:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2141b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #3
	mov r2, #32
2142:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2142b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37184
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2143:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2143b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #4
	mov r2, #32
2144:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2144b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37216
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2145:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2145b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #5
	mov r2, #32
2146:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2146b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37248
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2147:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2147b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #6
	mov r2, #32
2148:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2148b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37280
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2149:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2149b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #7
	mov r2, #32
2150:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2150b
	movw r12, #37440
	sub r0, r8, r12
	movw r1, #58983
	movt r1, #27145
	str r1, [r0, #0]
	movw r1, #44677
	movt r1, #47975
	str r1, [r0, #4]
	movw r1, #62322
	movt r1, #15470
	str r1, [r0, #8]
	movw r1, #62778
	movt r1, #42319
	str r1, [r0, #12]
	movw r1, #21119
	movt r1, #20750
	str r1, [r0, #16]
	movw r1, #26764
	movt r1, #39685
	str r1, [r0, #20]
	movw r1, #55723
	movt r1, #8067
	str r1, [r0, #24]
	movw r1, #52505
	movt r1, #23520
	str r1, [r0, #28]
	movw r12, #37504
	sub r1, r8, r12
	movw r12, #33408
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha256_compress}
	movw r12, #37312
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	ldr r9, [r0, #20]
	rev r9, r9
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	rev r9, r9
	str r9, [r6, #24]
	ldr r9, [r0, #28]
	rev r9, r9
	str r9, [r6, #28]
	mov r9, #64
	movw r12, #37312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2151:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2151b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2152:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2152b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2153:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2153b
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2154:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2154b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2155:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2155b
	movw r12, #37376
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2156:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2156b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2157:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2157b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2158:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2158b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2159:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2160:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2160b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2161:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2161b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2162:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2162b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2163:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2163b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2159b
	mov r9, #64
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2164:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2164b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2165:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2165b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2166:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2166b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2167:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2167b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2168:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2168b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #36928
	sub r0, r8, r12
	movw lr, #256
2169:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2169b
	movw r12, #36928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2170f
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #256
2171:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2171b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	movw r5, #2048
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2172f
	b 2173f
2172:
	ldr r2, [sp, #96]
2173:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2174f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2174:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2175f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2177f
	b 2178f
2177:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2178:
	b 2176f
2175:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2176:
2170:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2179f
	b 2180f
2179:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #8
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #8192
	cmp r1, r2
	beq 2181f
	b 2182f
2181:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2182:
2180:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2134b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2183f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2185f
	b 2186f
2185:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2187f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2188f
2187:
	add r12, sp, #0
	str r0, [r12, #124]
2188:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2189:
	ldr r0, [sp, #76]
	movw r1, #256
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2190f
	ldr r4, [sp, #72]
	movw r6, #256
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2192:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2192b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2193:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2193b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2194:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2194b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2195:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2195b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2196f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #33152
	sub r0, r8, r12
	movw lr, #256
2197:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2197b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #31040
	sub r0, r8, r12
	movw lr, #256
2198:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2198b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #30248
	sub r0, r8, r12
	movw lr, #228
2199:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2199b
	movw r12, #33408
	sub r0, r8, r12
	movw r1, #4176
	bl {vg_dsa_pow_32_57}
	movw r12, #30776
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #256
2200:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2200b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2201:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2201b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2202f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #35776
	sub r0, r8, r12
	movw lr, #256
2203:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2203b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2202:
2196:
	ldr r1, [sp, #72]
	movw r2, #256
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2191f
2190:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2191:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2189b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2204f
	ldr r0, [sp, #124]
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2206f
	b 2207f
2206:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2207:
	b 2205f
2204:
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #35392
	sub r0, r8, r12
	movw lr, #256
2208:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2208b
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #35136
	sub r0, r8, r12
	movw lr, #32
2209:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2209b
	movw r12, #35776
	sub r1, r8, r12
	movw r12, #35104
	sub r0, r8, r12
	movw lr, #256
2210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2210b
	movw r12, #35392
	sub r0, r8, r12
	movw r1, #544
	movw r2, #256
	mov r3, #32
	movw r12, #33408
	sub r4, r8, r12
	movw r5, #4176
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2211f
	b 2212f
2211:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2212:
2205:
2186:
	b 2184f
2183:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2184:
2133:
	b 2131f
2130:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2131:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2213f
	b 2214f
2213:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2214:
	b 2124f
2123:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2124:
	b 2122f
2121:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2122:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2120b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2215f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2217f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2218f
2217:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2219f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2220f
2219:
	movw r1, #0
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2221f
	b 2222f
2221:
	mov r0, r1
2222:
	add r0, r0, r0
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2223f
	mov r0, r1
2223:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2220:
2218:
	b 2216f
2215:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2216:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2224f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #544
2226:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2226b
	b 2225f
2224:
	ldr r0, [sp, #40]
	movw r12, #35392
	sub r1, r8, r12
	movw lr, #544
2227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2227b
2225:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
23:
	b 21f
20:
	ldr r8, [sp, #84]
	movw r12, #21120
	add r8, r8, r12
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	movw r12, #21120
	sub r0, r8, r12
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	str r3, [r0, #32]
	str r3, [r0, #36]
	str r3, [r0, #40]
	str r3, [r0, #44]
	str r3, [r0, #48]
	str r3, [r0, #52]
	str r3, [r0, #56]
	str r3, [r0, #60]
	mov r1, #128
	strb r1, [r0, #20]
	mov r1, #0
	strb r1, [r0, #62]
	mov r1, #160
	strb r1, [r0, #63]
2228:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2229f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #20
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2231f
	ldr r0, [sp, #96]
	ldr r1, [sp, #116]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #48]
	add r1, r1, #20
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2233:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2233b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20992
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	movw r12, #20992
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	ldrb r1, [r0, #19]
	orr r1, r1, #1
	strb r1, [r0, #19]
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #20
2234:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2234b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #160
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2235f
	b 2236f
2235:
	ldr r2, [sp, #96]
2236:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2237f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2237:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2238f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2240f
	b 2241f
2240:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2242:
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2243:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2243b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #0
	mov r2, #20
2244:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2244b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20820
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2245:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2245b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #1
	mov r2, #20
2246:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2246b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20840
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2247:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2247b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #2
	mov r2, #20
2248:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2248b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20860
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2249:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2249b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #3
	mov r2, #20
2250:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2250b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20880
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2251:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2251b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #4
	mov r2, #20
2252:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2252b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20900
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2253:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2253b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #5
	mov r2, #20
2254:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2254b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20920
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2255:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2255b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	add r1, r1, #6
	mov r2, #20
2256:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2256b
	movw r12, #21056
	sub r0, r8, r12
	movw r1, #8961
	movt r1, #26437
	str r1, [r0, #0]
	movw r1, #43913
	movt r1, #61389
	str r1, [r0, #4]
	movw r1, #56574
	movt r1, #39098
	str r1, [r0, #8]
	movw r1, #21622
	movt r1, #4146
	str r1, [r0, #12]
	movw r1, #57840
	movt r1, #50130
	str r1, [r0, #16]
	movw r12, #21120
	sub r1, r8, r12
	movw r12, #17024
	sub r3, r8, r12
	mov r2, #1
	bl {vg_sha1_compress}
	movw r12, #20940
	sub r6, r8, r12
	ldr r9, [r0, #0]
	rev r9, r9
	str r9, [r6, #0]
	ldr r9, [r0, #4]
	rev r9, r9
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	rev r9, r9
	str r9, [r6, #8]
	ldr r9, [r0, #12]
	rev r9, r9
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	rev r9, r9
	str r9, [r6, #16]
	mov r9, #32
	movw r12, #20928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	orr r1, r1, #128
	strb r1, [r0, #0]
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #15
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
2257:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2257b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	add r0, r8, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2258:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2258b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2259:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2259b
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2260:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2260b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2261b
	movw r12, #20992
	sub r4, r8, r12
	movw r6, #20
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2262:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2262b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2263:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2263b
	add r1, r8, #160
	str r1, [r8, #0]
	add r1, r8, r7
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #2
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #3
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
2264:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2264b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2265:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
2266:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2266b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2267:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2267b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
2268:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2268b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2269:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2269b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2265b
	mov r9, #32
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2270:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2270b
	add r0, r8, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #6
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #13
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #120]
	mov r4, #0
	sub r4, r4, r11
2271:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	eor r3, r1, r2
	and r3, r3, r4
	eor r3, r3, r1
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2271b
	mov r0, #7
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2272:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2272b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2273:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2273b
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2274:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2274b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #20544
	sub r0, r8, r12
	movw lr, #128
2275:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2275b
	movw r12, #20544
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2276f
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #128
2277:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2277b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	movw r5, #1024
	ldr r4, [sp, #56]
	ldr r2, [sp, #96]
	ldr r3, [sp, #100]
	add r2, r2, r4
	sub r3, r3, r4
	add r4, sp, #88
	cmp r3, #0
	beq 2278f
	b 2279f
2278:
	ldr r2, [sp, #96]
2279:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2280f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2280:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2281f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2283f
	b 2284f
2283:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2284:
	b 2282f
2281:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2282:
2276:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2285f
	b 2286f
2285:
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	ldr r2, [sp, #64]
	add r2, r2, #7
	add r12, sp, #0
	str r2, [r12, #64]
	movw r2, #4096
	cmp r1, r2
	beq 2287f
	b 2288f
2287:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2288:
2286:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2242b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2289f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2291f
	b 2292f
2291:
	ldr r1, [sp, #56]
	ldr r0, [sp, #96]
	add r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #120]
	ldr r0, [sp, #100]
	sub r0, r0, r1
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2293f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2294f
2293:
	add r12, sp, #0
	str r0, [r12, #124]
2294:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2295:
	ldr r0, [sp, #76]
	movw r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2296f
	ldr r4, [sp, #72]
	movw r6, #128
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2298:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2298b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2299:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2299b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2300:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2300b
	str r11, [r8, #124]
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #7
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2301:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2301b
	str r11, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2302f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #16768
	sub r0, r8, r12
	movw lr, #128
2303:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2303b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15680
	sub r0, r8, r12
	movw lr, #128
2304:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2304b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15272
	sub r0, r8, r12
	movw lr, #112
2305:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2305b
	movw r12, #17024
	sub r0, r8, r12
	movw r1, #2128
	bl {vg_dsa_pow_16_28}
	movw r12, #15544
	sub r1, r8, r12
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	movw lr, #128
2306:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2306b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #12
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2307:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r11
	adc r4, r4, #0
	eor r11, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2307b
	str r11, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2308f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #19392
	sub r0, r8, r12
	movw lr, #128
2309:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2309b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2308:
2302:
	ldr r1, [sp, #72]
	movw r2, #128
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2297f
2296:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2297:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2295b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2310f
	ldr r0, [sp, #124]
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2312f
	b 2313f
2312:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2313:
	b 2311f
2310:
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #19008
	sub r0, r8, r12
	movw lr, #128
2314:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2314b
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #18880
	sub r0, r8, r12
	movw lr, #20
2315:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2315b
	movw r12, #19392
	sub r1, r8, r12
	movw r12, #18860
	sub r0, r8, r12
	movw lr, #128
2316:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2316b
	movw r12, #19008
	sub r0, r8, r12
	movw r1, #276
	movw r2, #128
	mov r3, #20
	movw r12, #17024
	sub r4, r8, r12
	movw r5, #2128
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #1
	beq 2317f
	b 2318f
2317:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2318:
2311:
2292:
	b 2290f
2289:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2290:
2241:
	b 2239f
2238:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2239:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2319f
	b 2320f
2319:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2320:
	b 2232f
2231:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2232:
	b 2230f
2229:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2230:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2228b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2321f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2323f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2324f
2323:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2325f
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
	b 2326f
2325:
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2327f
	b 2328f
2327:
	mov r0, r1
2328:
	add r0, r0, r0
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2329f
	mov r0, r1
2329:
	mov r3, r0
	ldr r2, [sp, #52]
	ldr r0, [sp, #116]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2326:
2324:
	b 2322f
2321:
	mov r2, #0
	mov r3, #0
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	add r12, sp, #0
	str r2, [r12, #108]
	add r12, sp, #0
	str r3, [r12, #112]
2322:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2330f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #276
2332:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2332b
	b 2331f
2330:
	ldr r0, [sp, #40]
	movw r12, #19008
	sub r1, r8, r12
	movw lr, #276
2333:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2333b
2331:
	ldr r1, [sp, #68]
	ldr r0, [sp, #108]
	mov r2, #0
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #112]
	str r0, [r1, #24]
	str r2, [r1, #28]
	ldr r1, [sp, #44]
	ldr r0, [sp, #60]
	str r0, [r1, #0]
	str r2, [r1, #4]
	ldr r0, [sp, #64]
21:
	ldr r4, [sp, #0]
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	ldr r8, [sp, #16]
	ldr r9, [sp, #20]
	ldr r10, [sp, #24]
	ldr r11, [sp, #28]
	ldr lr, [sp, #32]
	add sp, sp, #128
	sub sp, sp, #352
	add r12, sp, #0
	mov r2, #0
	mov r3, #11
2334:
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
	bne 2334b
	add sp, sp, #352
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr

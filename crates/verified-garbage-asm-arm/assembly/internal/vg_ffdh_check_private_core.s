// The functions of `src/internal/vg_ffdh_check_private_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_check_private_core:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #24]
	str r1, [r12, #28]
	str r2, [r12, #32]
	str r3, [r12, #36]
	ldr r3, [sp, #132]
	str r3, [r12, #40]
	ldr r3, [sp, #136]
	str r3, [r12, #44]
	ldr r0, [sp, #140]
	str r0, [r12, #0]
	ldr r4, [sp, #24]
	ldr r6, [sp, #32]
	add r12, sp, #0
	str r4, [r12, #8]
	str r6, [r12, #12]
	add r3, r4, r6
	str r3, [r12, #56]
	add r3, r3, r6
	str r3, [r12, #60]
	ldrb r1, [r4, #0]
	add r2, r4, r6
	sub r2, r2, #1
	ldrb r2, [r2, #0]
	sub r7, r1, #1
	lsr r7, r7, #31
	sub r9, r6, #64
	lsl r9, r9, #8
	add r9, r9, r1
	sub r9, r9, #128
	lsr r9, r9, #31
	and r2, r2, #1
	eor r2, r2, #1
	orr r7, r7, r2
	orr r7, r7, r9
	subs r7, r7, #0
	beq 20f
	mov r0, #0
	b 21f
20:
	ldr r4, [sp, #24]
	ldr r6, [sp, #32]
	add r12, sp, #0
	str r4, [r12, #8]
	str r6, [r12, #12]
	add r7, r6, #7
	lsr r7, r7, #3
	mov r3, #0
	str r7, [r0, #48]
	str r3, [r0, #52]
	mov r8, r0
	add r5, r7, #2
	lsl r5, r5, #3
	add r4, r0, #256
	add r0, r0, #64
	mov lr, #8
22:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 22b
	mov r0, r8
	ldr r4, [sp, #8]
	ldr r6, [sp, #12]
	mov r2, #0
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
23:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 23b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
24:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 24b
	ldr r0, [sp, #0]
	bl {vg_bignum_precompute_inverse}
	mov r2, #4
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
25:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 25b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #2
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
26:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 26b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
27:
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #7
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #160]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 27b
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #4
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #4
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #4
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #4
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #4
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #4
	mov r3, #4
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #40]
	ldr r6, [sp, #44]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
28:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 28b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
29:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 29b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
210:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 210b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #72]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
211:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 211b
	ldr r0, [sp, #0]
	eor r5, r5, #1
	str r5, [r0, #136]
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 212f
	mov r5, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
214:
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
	bne 214b
	ldr r0, [sp, #0]
	ldr r4, [r0, #120]
	ldr r3, [r4, #0]
	orr r3, r3, #1
	str r3, [r4, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
215:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 215b
	ldr r0, [sp, #0]
	b 213f
212:
	ldr r4, [sp, #60]
	ldr r6, [sp, #32]
	mov r2, #6
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
216:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 216b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
217:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 217b
	ldr r0, [sp, #0]
	ldr r10, [r0, #72]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
218:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 218b
	ldr r0, [sp, #0]
213:
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 219f
	mov r0, #2
	b 220f
219:
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
221:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 221b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
222:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 222b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
223:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 223b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
224:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 224b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
225:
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
	bne 225b
	ldr r0, [sp, #0]
	ldr r4, [r0, #120]
	ldr r3, [r4, #0]
	orr r3, r3, #1
	str r3, [r4, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
226:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 226b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 227f
	mov r0, #0
	b 228f
227:
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 229f
	ldr r4, [sp, #56]
	ldr r6, [sp, #32]
	ldr r1, [sp, #40]
	ldr r2, [sp, #44]
	str r1, [r0, #128]
	str r2, [r0, #132]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
231:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
232:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 232b
	ldr r0, [sp, #0]
	ldr r12, [sp, #156]
	blx r12
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
233:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 233b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
234:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 234b
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
235:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 235b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #72]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
236:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 236b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	mov r0, r5
	b 230f
229:
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
	ldr r1, [sp, #60]
	ldr r2, [sp, #32]
	mov r8, r4
	mov r9, r6
	mov r4, r1
	mov r6, r2
237:
	ldrb r3, [r4, #0]
	cmp r3, #0
	beq 238f
	mov r12, #0
	cmp r12, #0
	b 239f
238:
	cmp r6, #1
	bne 240f
	mov r12, #0
	cmp r12, #0
	b 241f
240:
	add r4, r4, #1
	sub r6, r6, #1
	mov r12, #1
	cmp r12, #0
241:
239:
	bne 237b
	mov r1, r4
	mov r2, r6
	mov r4, r8
	mov r6, r9
	str r1, [r0, #128]
	str r2, [r0, #132]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
242:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 242b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
243:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 243b
	ldr r0, [sp, #0]
	ldr r12, [sp, #156]
	blx r12
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
244:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 244b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
245:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 245b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
246:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 246b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	cmp r5, #0
	bne 247f
	mov r0, #0
	b 248f
247:
	ldr r4, [sp, #56]
	ldr r6, [sp, #32]
	ldr r1, [sp, #40]
	ldr r2, [sp, #44]
	str r1, [r0, #128]
	str r2, [r0, #132]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
249:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 249b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
250:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 250b
	ldr r0, [sp, #0]
	ldr r12, [sp, #156]
	blx r12
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
251:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 251b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
252:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 252b
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
253:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 253b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #72]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
254:
	ldr r1, [r10, #0]
	ldr r2, [r12, #0]
	subs r3, r1, r2
	mov r4, #1
	adc r4, r4, #0
	subs r3, r3, r5
	adc r4, r4, #0
	eor r5, r4, #3
	str r3, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 254b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	mov r0, r5
248:
230:
228:
220:
21:
	add sp, sp, #72
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #24]
	ldr r7, [sp, #28]
	ldr r8, [sp, #32]
	ldr r9, [sp, #36]
	ldr r10, [sp, #40]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	bx lr
	.p2align 6

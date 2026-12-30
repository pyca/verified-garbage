// The functions of `src/internal/vg_ffdh_generate_key_precompute_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_precompute_core:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #4]
	str r2, [r12, #24]
	str r3, [r12, #28]
	ldr r3, [sp, #128]
	str r3, [r12, #32]
	ldr r0, [sp, #132]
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
20:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 20b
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
21:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 21b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
22:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 22b
	ldr r0, [sp, #0]
	bl {vg_bignum_precompute_inverse}
	mov r2, #4
	mov r5, #0
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
23:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 23b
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
24:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 24b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r2, r1, r1, lsl #2
	lsl r2, r2, #3
	add r2, r2, #312
	add r2, r0, r2
	mov r3, #1
	str r3, [r2, #0]
	ldr r1, [r0, #48]
	add r1, r1, #64
	str r1, [r0, #208]
25:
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
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 25b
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
	ldr r12, [sp, #148]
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
	ldr r12, [sp, #148]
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
	ldr r12, [sp, #148]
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
	ldr r12, [sp, #148]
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
	ldr r12, [sp, #148]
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
	ldr r12, [sp, #148]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r8, r0
	ldr r9, [sp, #24]
	ldr r10, [sp, #28]
	ldr r6, [sp, #32]
	movw r4, #:lower16:({VG_FFDH_VETTED_GROUPS}
	movt r4, #:upper16:({VG_FFDH_VETTED_GROUPS}
2:
	add r4, pc
3:
	mov r7, #10
26:
	ldr r5, [r4, #0]
	cmp r5, r6
	add r5, r5, r5, lsl #1
	mov r2, #1
	beq 27f
	b 28f
27:
	mov r0, r9
	add r1, r4, #8
	mov lr, r10
	mov r2, #0
29:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 29b
28:
	cmp r2, #0
	beq 210f
	add r4, r4, r5
	add r4, r4, #8
	mov r5, #0
	subs r7, r7, #1
	b 211f
210:
	ldr r5, [r4, #4]
	mov r7, #0
211:
	cmp r7, #0
	bne 26b
	mov r0, r8
	cmp r5, #0
	bne 212f
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 214f
	ldr r4, [sp, #24]
	b 215f
214:
	ldr r4, [sp, #60]
215:
	ldr r6, [sp, #32]
216:
	ldrb r3, [r4, #0]
	cmp r3, #0
	beq 217f
	mov r12, #0
	cmp r12, #0
	b 218f
217:
	cmp r6, #1
	bne 219f
	mov r12, #0
	cmp r12, #0
	b 220f
219:
	add r4, r4, #1
	sub r6, r6, #1
	mov r12, #1
	cmp r12, #0
220:
218:
	bne 216b
	lsr r12, r3, #1
	orr r3, r3, r12
	lsr r12, r3, #2
	orr r3, r3, r12
	lsr r12, r3, #4
	orr r3, r3, r12
	add r12, sp, #0
	str r6, [r12, #20]
	str r3, [r12, #68]
	b 213f
212:
	ldr r6, [sp, #20]
	ldr r3, [sp, #68]
	movw r12, #225
	cmp r5, r12
	beq 221f
	movw r12, #275
	cmp r5, r12
	beq 223f
	movw r12, #325
	cmp r5, r12
	beq 225f
	movw r12, #375
	cmp r5, r12
	beq 227f
	movw r12, #400
	cmp r5, r12
	beq 229f
	b 230f
229:
	movw r6, #50
	movw r3, #255
230:
	b 228f
227:
	movw r6, #47
	movw r3, #127
228:
	b 226f
225:
	movw r6, #41
	movw r3, #31
226:
	b 224f
223:
	movw r6, #35
	movw r3, #7
224:
	b 222f
221:
	movw r6, #29
	movw r3, #1
222:
	add r12, sp, #0
	str r6, [r12, #20]
	str r3, [r12, #68]
213:
	ldr r3, [sp, #68]
	mov r1, #0
231:
	add r1, r1, #1
	lsr r3, r3, #1
	cmp r3, #0
	bne 231b
	ldr r6, [sp, #20]
	sub r6, r6, #1
	lsl r6, r6, #3
	add r1, r1, r6
	add r12, sp, #0
	str r1, [r12, #16]
	add r3, r1, #4
	mov r6, #0
	mov r2, #0
232:
	sub r3, r3, #5
	add r6, r6, #1
	cmp r3, #5
	adc r7, r2, #0
	cmp r7, #0
	bne 232b
	add r12, sp, #0
	str r6, [r12, #44]
	ldr r4, [sp, #4]
	mov r2, #0
	ldr r1, [sp, #16]
	str r1, [r4, #0]
	str r2, [r4, #4]
	ldr r1, [sp, #20]
	str r1, [r4, #8]
	str r2, [r4, #12]
	ldr r1, [sp, #44]
	str r1, [r4, #16]
	str r2, [r4, #20]
	ldr r4, [sp, #4]
	add r4, r4, #24
	mov r2, #0
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
233:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 233b
	mov r0, r5
	ldr r1, [r0, #48]
	lsl r1, r1, #3
	add r4, r4, r1
	mov r2, #4
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
234:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 234b
	mov r0, r5
	mov r0, #1
	ldr r0, [sp, #0]
	ldr r4, [sp, #56]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
235:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 235b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
236:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 236b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
237:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 237b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #6
	mov r3, #4
	mov lr, #7
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #148]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #5
	mov r3, #1
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #148]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r3, #0
	ldr r4, [sp, #4]
	ldr r1, [r0, #48]
	lsl r1, r1, #3
	add r3, r3, #2
	mul r3, r3, r1
	add r4, r4, r3
	add r4, r4, #24
	mov r2, #6
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
238:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 238b
	mov r0, r5
	mov r3, #1
	ldr r4, [sp, #4]
	ldr r1, [r0, #48]
	lsl r1, r1, #3
	add r3, r3, #2
	mul r3, r3, r1
	add r4, r4, r3
	add r4, r4, #24
	mov r2, #5
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
239:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 239b
	mov r0, r5
	mov r3, #2
	add r12, sp, #0
	str r3, [r12, #36]
240:
	ldr r3, [sp, #44]
	add r12, sp, #0
	str r3, [r12, #68]
241:
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #5
	mov r3, #5
	mov lr, #5
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #148]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r3, [sp, #68]
	subs r3, r3, #1
	add r12, sp, #0
	str r3, [r12, #68]
	bne 241b
	ldr r3, [sp, #36]
	ldr r4, [sp, #4]
	ldr r1, [r0, #48]
	lsl r1, r1, #3
	add r3, r3, #2
	mul r3, r3, r1
	add r4, r4, r3
	add r4, r4, #24
	mov r2, #5
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
242:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 242b
	mov r0, r5
	mov r3, #1
	add r12, sp, #0
	str r3, [r12, #40]
243:
	ldr r3, [sp, #40]
	ldr r4, [sp, #4]
	ldr r1, [r0, #48]
	lsl r1, r1, #3
	add r3, r3, #2
	mul r3, r3, r1
	add r4, r4, r3
	add r4, r4, #24
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
	mov r2, r0
	mov r0, r1
	mov r1, r2
244:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 244b
	mov r0, r5
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #6
	mov r3, #1
	mov lr, #5
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #148]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r3, [sp, #36]
	ldr r2, [sp, #40]
	add r3, r3, r2
	ldr r4, [sp, #4]
	ldr r1, [r0, #48]
	lsl r1, r1, #3
	add r3, r3, #2
	mul r3, r3, r1
	add r4, r4, r3
	add r4, r4, #24
	mov r2, #6
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	ldr lr, [r0, #48]
	lsl lr, lr, #3
	mov r0, r4
245:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 245b
	mov r0, r5
	ldr r3, [sp, #40]
	add r3, r3, #1
	add r12, sp, #0
	str r3, [r12, #40]
	ldr r2, [sp, #36]
	cmp r3, r2
	bne 243b
	ldr r3, [sp, #36]
	add r3, r3, r3
	add r12, sp, #0
	str r3, [r12, #36]
	cmp r3, #32
	bne 240b
	mov r0, #1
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

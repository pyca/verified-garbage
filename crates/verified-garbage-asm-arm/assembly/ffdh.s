// The functions of `src/ffdh.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_precompute_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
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
	bl {vg_rsa_mont_double_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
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
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_key_search_cached_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #48
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #56]
	str lr, [r12, #0]
	ldr lr, [sp, #60]
	str lr, [r12, #4]
	ldr lr, [sp, #64]
	str lr, [r12, #8]
	ldr lr, [sp, #68]
	str lr, [r12, #12]
	ldr lr, [sp, #72]
	str lr, [r12, #16]
	ldr lr, [sp, #76]
	str lr, [r12, #20]
	ldr lr, [sp, #80]
	str lr, [r12, #24]
	ldr lr, [sp, #84]
	str lr, [r12, #28]
	ldr lr, [sp, #88]
	str lr, [r12, #32]
	ldr lr, [sp, #92]
	str lr, [r12, #36]
	ldr lr, [sp, #96]
	str lr, [r12, #40]
	ldr lr, [sp, #52]
	push {r4, r9, r10, r11, r12, lr}
	ldr r4, [sp, #56]
	str r0, [r4, #40]
	str r2, [r4, #48]
	ldr r3, [sp, #24]
	str r3, [r4, #120]
	ldr r3, [sp, #28]
	str r3, [r4, #56]
	ldr r3, [sp, #32]
	str r3, [r4, #64]
	ldr r3, [sp, #40]
	str r3, [r4, #72]
	ldr r3, [sp, #44]
	str r3, [r4, #80]
	ldr r3, [sp, #48]
	str r3, [r4, #96]
	ldr r3, [sp, #52]
	str r3, [r4, #104]
	mov r3, #0
	str r3, [r4, #88]
	ldr r3, [sp, #60]
	str r3, [r4, #32]
	ldr r3, [sp, #64]
	str r3, [r4, #36]
20:
	ldr r9, [r4, #0]
	cmp r9, #0
	beq 21f
	ldr r9, [r4, #8]
	cmp r9, #0
	beq 23f
	ldr r9, [r4, #80]
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 25f
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	ldr r0, [r4, #40]
	ldr r1, [r4, #16]
	ldr r2, [r4, #48]
	ldr r3, [r4, #16]
	add r12, sp, #0
	ldr r9, [r4, #56]
	str r9, [r12, #0]
	ldr r9, [r4, #64]
	str r9, [r12, #4]
	str r1, [r12, #8]
	ldr r9, [r4, #72]
	str r9, [r12, #12]
	str r1, [r12, #16]
	ldr r9, [r4, #96]
	str r9, [r12, #20]
	ldr r9, [r4, #104]
	str r9, [r12, #24]
	ldr r9, [r4, #32]
	str r9, [r12, #28]
	ldr r9, [r4, #36]
	str r9, [r12, #32]
	bl {vg_ffdh_generate_key_cached_umaal}
	add sp, sp, #40
	mov r9, r0
	ldr r10, [r4, #16]
	ldr lr, [r4, #72]
	ldr r12, [r4, #80]
	ldr r3, [r4, #88]
	add lr, lr, r10
	sub r12, r12, r10
	add r3, r3, r10
	str lr, [r4, #72]
	str r12, [r4, #80]
	str r3, [r4, #88]
	cmp r9, #1
	beq 27f
	cmp r9, #2
	beq 29f
	cmp r9, #3
	beq 211f
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
213:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 213b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
214:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 214b
	b 212f
211:
	ldr r10, [r4, #0]
	sub r10, r10, #1
	mov lr, #128
	mov r12, #4
	str r10, [r4, #0]
	str lr, [r4, #8]
	str r12, [r4, #112]
212:
	b 210f
29:
	ldr r10, [r4, #8]
	sub r10, r10, #1
	mov lr, #4
	str r10, [r4, #8]
	str lr, [r4, #112]
210:
	b 28f
27:
	mov r10, #0
	mov lr, #1
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
28:
	b 26f
25:
	ldr r10, [r4, #16]
	mov lr, #0
	str r10, [r4, #24]
	str lr, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
215:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
216:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 216b
26:
	b 24f
23:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
217:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 217b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
218:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 218b
24:
	b 22f
21:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
220:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
22:
	ldr r9, [r4, #112]
	cmp r9, #4
	beq 20b
	ldr r1, [r4, #120]
	ldr r2, [r4, #88]
	ldr r0, [r4, #112]
	mov r3, #0
	str r2, [r1, #0]
	str r3, [r1, #4]
	ldr r9, [sp, #4]
	ldr r10, [sp, #8]
	ldr r11, [sp, #12]
	ldr lr, [sp, #20]
	ldr r4, [sp], #24
	sub sp, sp, #240
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #7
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
	add sp, sp, #240
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #48
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_key_precompute:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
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
	bl {vg_rsa_mont_double}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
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
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_key_search_cached:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #48
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #56]
	str lr, [r12, #0]
	ldr lr, [sp, #60]
	str lr, [r12, #4]
	ldr lr, [sp, #64]
	str lr, [r12, #8]
	ldr lr, [sp, #68]
	str lr, [r12, #12]
	ldr lr, [sp, #72]
	str lr, [r12, #16]
	ldr lr, [sp, #76]
	str lr, [r12, #20]
	ldr lr, [sp, #80]
	str lr, [r12, #24]
	ldr lr, [sp, #84]
	str lr, [r12, #28]
	ldr lr, [sp, #88]
	str lr, [r12, #32]
	ldr lr, [sp, #92]
	str lr, [r12, #36]
	ldr lr, [sp, #96]
	str lr, [r12, #40]
	ldr lr, [sp, #52]
	push {r4, r9, r10, r11, r12, lr}
	ldr r4, [sp, #56]
	str r0, [r4, #40]
	str r2, [r4, #48]
	ldr r3, [sp, #24]
	str r3, [r4, #120]
	ldr r3, [sp, #28]
	str r3, [r4, #56]
	ldr r3, [sp, #32]
	str r3, [r4, #64]
	ldr r3, [sp, #40]
	str r3, [r4, #72]
	ldr r3, [sp, #44]
	str r3, [r4, #80]
	ldr r3, [sp, #48]
	str r3, [r4, #96]
	ldr r3, [sp, #52]
	str r3, [r4, #104]
	mov r3, #0
	str r3, [r4, #88]
	ldr r3, [sp, #60]
	str r3, [r4, #32]
	ldr r3, [sp, #64]
	str r3, [r4, #36]
20:
	ldr r9, [r4, #0]
	cmp r9, #0
	beq 21f
	ldr r9, [r4, #8]
	cmp r9, #0
	beq 23f
	ldr r9, [r4, #80]
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 25f
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	ldr r0, [r4, #40]
	ldr r1, [r4, #16]
	ldr r2, [r4, #48]
	ldr r3, [r4, #16]
	add r12, sp, #0
	ldr r9, [r4, #56]
	str r9, [r12, #0]
	ldr r9, [r4, #64]
	str r9, [r12, #4]
	str r1, [r12, #8]
	ldr r9, [r4, #72]
	str r9, [r12, #12]
	str r1, [r12, #16]
	ldr r9, [r4, #96]
	str r9, [r12, #20]
	ldr r9, [r4, #104]
	str r9, [r12, #24]
	ldr r9, [r4, #32]
	str r9, [r12, #28]
	ldr r9, [r4, #36]
	str r9, [r12, #32]
	bl {vg_ffdh_generate_key_cached}
	add sp, sp, #40
	mov r9, r0
	ldr r10, [r4, #16]
	ldr lr, [r4, #72]
	ldr r12, [r4, #80]
	ldr r3, [r4, #88]
	add lr, lr, r10
	sub r12, r12, r10
	add r3, r3, r10
	str lr, [r4, #72]
	str r12, [r4, #80]
	str r3, [r4, #88]
	cmp r9, #1
	beq 27f
	cmp r9, #2
	beq 29f
	cmp r9, #3
	beq 211f
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
213:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 213b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
214:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 214b
	b 212f
211:
	ldr r10, [r4, #0]
	sub r10, r10, #1
	mov lr, #128
	mov r12, #4
	str r10, [r4, #0]
	str lr, [r4, #8]
	str r12, [r4, #112]
212:
	b 210f
29:
	ldr r10, [r4, #8]
	sub r10, r10, #1
	mov lr, #4
	str r10, [r4, #8]
	str lr, [r4, #112]
210:
	b 28f
27:
	mov r10, #0
	mov lr, #1
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
28:
	b 26f
25:
	ldr r10, [r4, #16]
	mov lr, #0
	str r10, [r4, #24]
	str lr, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
215:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
216:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 216b
26:
	b 24f
23:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
217:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 217b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
218:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 218b
24:
	b 22f
21:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #8]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #112]
	ldr r0, [r4, #40]
	ldr lr, [r4, #16]
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
	ldr r0, [r4, #48]
	ldr lr, [r4, #16]
	mov r2, #0
220:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
22:
	ldr r9, [r4, #112]
	cmp r9, #4
	beq 20b
	ldr r1, [r4, #120]
	ldr r2, [r4, #88]
	ldr r0, [r4, #112]
	mov r3, #0
	str r2, [r1, #0]
	str r3, [r1, #4]
	ldr r9, [sp, #4]
	ldr r10, [sp, #8]
	ldr r11, [sp, #12]
	ldr lr, [sp, #20]
	ldr r4, [sp], #24
	sub sp, sp, #240
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #7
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
	add sp, sp, #240
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #48
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_derive_public_umaal:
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
	ldr lr, [sp, #28]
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
	mov r5, #0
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
	add r2, r1, r1, lsl #2
	lsl r2, r2, #3
	add r2, r2, #312
	add r2, r0, r2
	mov r3, #1
	str r3, [r2, #0]
	ldr r1, [r0, #48]
	add r1, r1, #64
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
	bl {vg_rsa_mont_double_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	add r12, sp, #0
	str r5, [r12, #64]
	ldr r0, [sp, #4]
	ldr lr, [sp, #32]
	ldr r2, [sp, #64]
	mov r3, #0
	sub r2, r3, r2
221:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 221b
	ldr r0, [sp, #64]
	mov r0, #2
	b 220f
219:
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
222:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 222b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
223:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 223b
	ldr r0, [sp, #0]
	bl {vg_rsa_window_exp_umaal}
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
224:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 224b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
225:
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
	bne 225b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #112]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
226:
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
	bne 226b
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
227:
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
	bne 227b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	add r12, sp, #0
	str r5, [r12, #64]
	mov r2, #6
	ldr r4, [sp, #4]
	ldr r6, [sp, #32]
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	mov lr, r6
	add r1, r1, r6
	sub r1, r1, #1
	mov r0, r4
228:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 228b
	mov r0, r5
	ldr r0, [sp, #4]
	ldr lr, [sp, #32]
	ldr r2, [sp, #64]
	mov r3, #0
	sub r2, r3, r2
229:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 229b
	ldr r0, [sp, #64]
	add r0, r0, r0
	mov r3, #3
	sub r0, r3, r0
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
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
230:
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
	bne 230b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_derive_public:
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
	ldr lr, [sp, #28]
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
	mov r5, #0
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
	add r2, r1, r1, lsl #2
	lsl r2, r2, #3
	add r2, r2, #312
	add r2, r0, r2
	mov r3, #1
	str r3, [r2, #0]
	ldr r1, [r0, #48]
	add r1, r1, #64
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
	bl {vg_rsa_mont_double}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	add r12, sp, #0
	str r5, [r12, #64]
	ldr r0, [sp, #4]
	ldr lr, [sp, #32]
	ldr r2, [sp, #64]
	mov r3, #0
	sub r2, r3, r2
221:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 221b
	ldr r0, [sp, #64]
	mov r0, #2
	b 220f
219:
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
222:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 222b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
223:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 223b
	ldr r0, [sp, #0]
	bl {vg_rsa_window_exp}
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
224:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 224b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
225:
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
	bne 225b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #112]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
226:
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
	bne 226b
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
227:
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
	bne 227b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	add r12, sp, #0
	str r5, [r12, #64]
	mov r2, #6
	ldr r4, [sp, #4]
	ldr r6, [sp, #32]
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	mov lr, r6
	add r1, r1, r6
	sub r1, r1, #1
	mov r0, r4
228:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 228b
	mov r0, r5
	ldr r0, [sp, #4]
	ldr lr, [sp, #32]
	ldr r2, [sp, #64]
	mov r3, #0
	sub r2, r3, r2
229:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 229b
	ldr r0, [sp, #64]
	add r0, r0, r0
	mov r3, #3
	sub r0, r3, r0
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
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
230:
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
	bne 230b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_domain_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #24]
	str r1, [r12, #28]
	str r2, [r12, #32]
	mov r0, r3
	str r0, [r12, #0]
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
20:
	ldr r5, [r4, #0]
	cmp r5, r6
	add r5, r5, r5, lsl #1
	mov r2, #1
	beq 21f
	b 22f
21:
	mov r0, r9
	add r1, r4, #8
	mov lr, r10
	mov r2, #0
23:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 23b
22:
	cmp r2, #0
	beq 24f
	add r4, r4, r5
	add r4, r4, #8
	mov r5, #0
	subs r7, r7, #1
	b 25f
24:
	ldr r5, [r4, #4]
	mov r7, #0
25:
	cmp r7, #0
	bne 20b
	mov r0, r8
	cmp r5, #0
	bne 26f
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
	beq 28f
	mov r0, #0
	b 29f
28:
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
210:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 210b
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
211:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 211b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
212:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 212b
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
213:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 213b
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
214:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 214b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
215:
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
	bl {vg_rsa_mont_double_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 215b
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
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
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
218:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 218b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
219:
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
	bne 219b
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
220:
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
	bne 220b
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
221:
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
	bne 221b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 222f
	mov r0, #0
	b 223f
222:
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 224f
	mov r0, #1
	b 225f
224:
	ldr r4, [sp, #60]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
226:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 226b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 227b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
228:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 228b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
229:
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
	bne 229b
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
230:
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
	bne 230b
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
231:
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
	bne 231b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	str r5, [r0, #136]
	ldr r4, [r0, #72]
	ldrb r5, [r4, #0]
	and r5, r5, #1
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 232f
	mov r0, #0
	b 233f
232:
	ldr r4, [sp, #60]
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
234:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 234b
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
	bl {vg_bignum_precompute_inverse}
	mov r2, #4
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
	mov r2, #7
	mov r5, #2
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
238:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 238b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
239:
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
	bl {vg_rsa_mont_double_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 239b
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #24]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
240:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 240b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
241:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 241b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
242:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 242b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #1
	mov r3, #1
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #1
	mov r3, #1
	mov lr, #7
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
243:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 243b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #72]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
244:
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
	bne 244b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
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
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	cmp r5, #0
	bne 246f
	mov r0, #0
	b 247f
246:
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
248:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 248b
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
	bl {vg_bignum_precompute_inverse}
	mov r2, #4
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
251:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 251b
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
252:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 252b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
253:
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
	bl {vg_rsa_mont_double_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 253b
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #56]
	ldr r6, [sp, #32]
	ldr r1, [sp, #60]
	ldr r2, [sp, #32]
	mov r8, r4
	mov r9, r6
	mov r4, r1
	mov r6, r2
254:
	ldrb r3, [r4, #0]
	cmp r3, #0
	beq 255f
	mov r12, #0
	cmp r12, #0
	b 256f
255:
	cmp r6, #1
	bne 257f
	mov r12, #0
	cmp r12, #0
	b 258f
257:
	add r4, r4, #1
	sub r6, r6, #1
	mov r12, #1
	cmp r12, #0
258:
256:
	bne 254b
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
259:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 259b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 260b
	ldr r0, [sp, #0]
	bl {vg_rsa_window_exp_umaal}
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
261:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 261b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
262:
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
	bne 262b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
263:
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
	bne 263b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	mov r0, r5
247:
233:
225:
223:
29:
	b 27f
26:
	mov r0, #1
27:
	add sp, sp, #72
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
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
264:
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
	bne 264b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_private_umaal:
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
	ldr lr, [sp, #28]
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
	bl {vg_rsa_mont_double_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_window_exp_umaal}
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
	bl {vg_rsa_window_exp_umaal}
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
	bl {vg_rsa_window_exp_umaal}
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
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
255:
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
	bne 255b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_public_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #24]
	str r1, [r12, #28]
	str r2, [r12, #32]
	str r3, [r12, #36]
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
	bl {vg_rsa_mont_double_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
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
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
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
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
212:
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
	bne 212b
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
213:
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
	bne 213b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 214f
	mov r0, #0
	b 215f
214:
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 216f
	mov r0, #1
	b 217f
216:
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
	ldr r1, [sp, #60]
	ldr r2, [sp, #32]
	mov r8, r4
	mov r9, r6
	mov r4, r1
	mov r6, r2
218:
	ldrb r3, [r4, #0]
	cmp r3, #0
	beq 219f
	mov r12, #0
	cmp r12, #0
	b 220f
219:
	cmp r6, #1
	bne 221f
	mov r12, #0
	cmp r12, #0
	b 222f
221:
	add r4, r4, #1
	sub r6, r6, #1
	mov r12, #1
	cmp r12, #0
222:
220:
	bne 218b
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
223:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 223b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
224:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 224b
	ldr r0, [sp, #0]
	bl {vg_rsa_window_exp_umaal}
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
225:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 225b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #120]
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
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
227:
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
	bne 227b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	mov r0, r5
217:
215:
21:
	add sp, sp, #72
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
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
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
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_domain:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #24]
	str r1, [r12, #28]
	str r2, [r12, #32]
	mov r0, r3
	str r0, [r12, #0]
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
20:
	ldr r5, [r4, #0]
	cmp r5, r6
	add r5, r5, r5, lsl #1
	mov r2, #1
	beq 21f
	b 22f
21:
	mov r0, r9
	add r1, r4, #8
	mov lr, r10
	mov r2, #0
23:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 23b
22:
	cmp r2, #0
	beq 24f
	add r4, r4, r5
	add r4, r4, #8
	mov r5, #0
	subs r7, r7, #1
	b 25f
24:
	ldr r5, [r4, #4]
	mov r7, #0
25:
	cmp r7, #0
	bne 20b
	mov r0, r8
	cmp r5, #0
	bne 26f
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
	beq 28f
	mov r0, #0
	b 29f
28:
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
210:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 210b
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
211:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 211b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
212:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 212b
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
213:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 213b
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
214:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 214b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
215:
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
	bl {vg_rsa_mont_double}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 215b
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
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
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
218:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 218b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
219:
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
	bne 219b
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
220:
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
	bne 220b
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
221:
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
	bne 221b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 222f
	mov r0, #0
	b 223f
222:
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 224f
	mov r0, #1
	b 225f
224:
	ldr r4, [sp, #60]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
226:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 226b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
227:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 227b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
228:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 228b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
229:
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
	bne 229b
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
230:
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
	bne 230b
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
231:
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
	bne 231b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	str r5, [r0, #136]
	ldr r4, [r0, #72]
	ldrb r5, [r4, #0]
	and r5, r5, #1
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 232f
	mov r0, #0
	b 233f
232:
	ldr r4, [sp, #60]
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
234:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 234b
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
	bl {vg_bignum_precompute_inverse}
	mov r2, #4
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
	mov r2, #7
	mov r5, #2
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
238:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 238b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
239:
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
	bl {vg_rsa_mont_double}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 239b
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #24]
	ldr r6, [sp, #32]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
240:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 240b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
241:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 241b
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
242:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 242b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #1
	mov r3, #1
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	mov r2, #1
	mov r3, #1
	mov lr, #7
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
243:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 243b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #72]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
244:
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
	bne 244b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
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
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	cmp r5, #0
	bne 246f
	mov r0, #0
	b 247f
246:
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
248:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 248b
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
	bl {vg_bignum_precompute_inverse}
	mov r2, #4
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
251:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 251b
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
252:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 252b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
253:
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
	bl {vg_rsa_mont_double}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 253b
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #56]
	ldr r6, [sp, #32]
	ldr r1, [sp, #60]
	ldr r2, [sp, #32]
	mov r8, r4
	mov r9, r6
	mov r4, r1
	mov r6, r2
254:
	ldrb r3, [r4, #0]
	cmp r3, #0
	beq 255f
	mov r12, #0
	cmp r12, #0
	b 256f
255:
	cmp r6, #1
	bne 257f
	mov r12, #0
	cmp r12, #0
	b 258f
257:
	add r4, r4, #1
	sub r6, r6, #1
	mov r12, #1
	cmp r12, #0
258:
256:
	bne 254b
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
259:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 259b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 260b
	ldr r0, [sp, #0]
	bl {vg_rsa_window_exp}
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
261:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 261b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
262:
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
	bne 262b
	ldr r0, [sp, #0]
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
263:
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
	bne 263b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	mov r0, r5
247:
233:
225:
223:
29:
	b 27f
26:
	mov r0, #1
27:
	add sp, sp, #72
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
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
264:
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
	bne 264b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_private:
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
	ldr lr, [sp, #28]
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
	bl {vg_rsa_mont_double}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_window_exp}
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
	bl {vg_rsa_window_exp}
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
	bl {vg_rsa_window_exp}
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
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
255:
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
	bne 255b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_public:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r0, [r12, #24]
	str r1, [r12, #28]
	str r2, [r12, #32]
	str r3, [r12, #36]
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
	bl {vg_rsa_mont_double}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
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
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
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
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
212:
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
	bne 212b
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
213:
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
	bne 213b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	cmp r5, #0
	bne 214f
	mov r0, #0
	b 215f
214:
	ldr r3, [sp, #28]
	ldr r4, [sp, #32]
	sub r3, r3, r4
	sub r3, r3, r4
	cmp r3, #0
	bne 216f
	mov r0, #1
	b 217f
216:
	ldr r4, [sp, #36]
	ldr r6, [sp, #32]
	ldr r1, [sp, #60]
	ldr r2, [sp, #32]
	mov r8, r4
	mov r9, r6
	mov r4, r1
	mov r6, r2
218:
	ldrb r3, [r4, #0]
	cmp r3, #0
	beq 219f
	mov r12, #0
	cmp r12, #0
	b 220f
219:
	cmp r6, #1
	bne 221f
	mov r12, #0
	cmp r12, #0
	b 222f
221:
	add r4, r4, #1
	sub r6, r6, #1
	mov r12, #1
	cmp r12, #0
222:
220:
	bne 218b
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
223:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 223b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
224:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 224b
	ldr r0, [sp, #0]
	bl {vg_rsa_window_exp}
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
225:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 225b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #120]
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
	str r5, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r5, #0
227:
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
	bne 227b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r5, r5, r3
	eor r5, r5, #1
	mov r0, r5
217:
215:
21:
	add sp, sp, #72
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
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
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
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_exchange_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	ldr lr, [sp, #64]
	str lr, [r12, #24]
	ldr lr, [sp, #36]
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
	ldr r3, [sp, #132]
	str r3, [r12, #40]
	ldr r3, [sp, #136]
	str r3, [r12, #44]
	ldr r3, [sp, #140]
	str r3, [r12, #36]
	ldr r0, [sp, #148]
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
	mov r5, #0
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
	add r2, r1, r1, lsl #2
	lsl r2, r2, #3
	add r2, r2, #312
	add r2, r0, r2
	mov r3, #1
	str r3, [r2, #0]
	ldr r1, [r0, #48]
	add r1, r1, #64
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
	bl {vg_rsa_mont_double_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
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
	bl {vg_rsa_mont_mul_umaal}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #36]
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
	bl {vg_rsa_window_exp_umaal}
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
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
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
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #112]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
212:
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
	bne 212b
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
213:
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
	bne 213b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	add r12, sp, #0
	str r5, [r12, #64]
	mov r2, #6
	ldr r4, [sp, #4]
	ldr r6, [sp, #32]
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	mov lr, r6
	add r1, r1, r6
	sub r1, r1, #1
	mov r0, r4
214:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 214b
	mov r0, r5
	ldr r0, [sp, #4]
	ldr lr, [sp, #32]
	ldr r2, [sp, #64]
	mov r3, #0
	sub r2, r3, r2
215:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r0, [sp, #64]
21:
	add sp, sp, #72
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
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
216:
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
	bne 216b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #32
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_exchange:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	ldr lr, [sp, #64]
	str lr, [r12, #24]
	ldr lr, [sp, #36]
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
	ldr r3, [sp, #132]
	str r3, [r12, #40]
	ldr r3, [sp, #136]
	str r3, [r12, #44]
	ldr r3, [sp, #140]
	str r3, [r12, #36]
	ldr r0, [sp, #148]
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
	mov r5, #0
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
	add r2, r1, r1, lsl #2
	lsl r2, r2, #3
	add r2, r2, #312
	add r2, r0, r2
	mov r3, #1
	str r3, [r2, #0]
	ldr r1, [r0, #48]
	add r1, r1, #64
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
	bl {vg_rsa_mont_double}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r4, [sp, #36]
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
	bl {vg_rsa_window_exp}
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
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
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
	str r5, [r0, #136]
	mov r5, #0
	ldr r10, [r0, #112]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r5
212:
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
	bne 212b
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
213:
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
	bne 213b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r5, r5, r3
	add r12, sp, #0
	str r5, [r12, #64]
	mov r2, #6
	ldr r4, [sp, #4]
	ldr r6, [sp, #32]
	add r2, r0, r2, lsl #3
	ldr r1, [r2, #64]
	mov r5, r0
	mov lr, r6
	add r1, r1, r6
	sub r1, r1, #1
	mov r0, r4
214:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 214b
	mov r0, r5
	ldr r0, [sp, #4]
	ldr lr, [sp, #32]
	ldr r2, [sp, #64]
	mov r3, #0
	sub r2, r3, r2
215:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r0, [sp, #64]
21:
	add sp, sp, #72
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
	sub sp, sp, #176
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #5
216:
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
	bne 216b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #176
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #32
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_key_generation_init:
	mov r12, #0
	movw r3, #64
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	beq 20f
	mov r12, #0
	movw r3, #1025
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	bne 22f
	mov r3, #128
	mov r12, #0
	str r3, [r0, #0]
	str r12, [r0, #4]
	str r3, [r0, #8]
	str r12, [r0, #12]
	str r1, [r0, #16]
	str r12, [r0, #20]
	str r1, [r0, #24]
	str r12, [r0, #28]
	mov r0, #1
	b 23f
22:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
23:
	b 21f
20:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_ffdh_parameter_generation_init:
	mov r12, #0
	movw r3, #512
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	beq 20f
	mov r12, #0
	movw r3, #8193
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	bne 22f
	cmp r2, #2
	beq 24f
	cmp r2, #5
	beq 26f
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
	b 27f
26:
	mul r3, r1, r1
	lsr r12, r3, #26
	lsl r3, r3, #6
	str r3, [r0, #0]
	str r12, [r0, #4]
	mov r2, #0
	add r3, r1, #7
	lsr r3, r3, #3
	str r3, [r0, #8]
	str r2, [r0, #12]
	add r12, r3, r3, lsl #15
	str r12, [r0, #16]
	str r2, [r0, #20]
	lsl r12, r3, #9
	str r12, [r0, #24]
	str r2, [r0, #28]
	mov r0, #1
27:
	b 25f
24:
	mul r3, r1, r1
	lsr r12, r3, #26
	lsl r3, r3, #6
	str r3, [r0, #0]
	str r12, [r0, #4]
	mov r2, #0
	add r3, r1, #7
	lsr r3, r3, #3
	str r3, [r0, #8]
	str r2, [r0, #12]
	add r12, r3, r3, lsl #15
	str r12, [r0, #16]
	str r2, [r0, #20]
	lsl r12, r3, #9
	str r12, [r0, #24]
	str r2, [r0, #28]
	mov r0, #1
25:
	b 23f
22:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
23:
	b 21f
20:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_ffdh_generate_parameters_umaal:
	.p2align 5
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
	push {r4, r9, r10, r11, r12, lr}
	ldr r4, [sp, #44]
	str r0, [r4, #40]
	str r2, [r4, #48]
	str r3, [r4, #56]
	ldr r3, [sp, #24]
	str r3, [r4, #64]
	ldr r3, [sp, #28]
	str r3, [r4, #72]
	ldr r3, [sp, #32]
	str r3, [r4, #80]
	ldr r3, [sp, #36]
	str r3, [r4, #88]
	ldr r3, [sp, #40]
	str r3, [r4, #96]
	mov r3, #0
	str r3, [r4, #32]
20:
	ldr r9, [r4, #0]
	ldr r10, [r4, #4]
	orr r9, r9, r10
	cmp r9, #0
	beq 21f
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 23f
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	ldr r0, [r4, #40]
	ldr r1, [r4, #8]
	add r2, r4, #112
	ldr r3, [r4, #56]
	add r12, sp, #0
	ldr r9, [r4, #64]
	str r9, [r12, #0]
	ldr r9, [r4, #72]
	str r9, [r12, #4]
	ldr r9, [r4, #80]
	str r9, [r12, #8]
	ldr r9, [r4, #88]
	str r9, [r12, #12]
	ldr r9, [r4, #96]
	str r9, [r12, #16]
	bl {vg_ffdh_parameter_candidate_sieved_umaal}
	add sp, sp, #24
	cmp r0, #1
	beq 25f
	cmp r0, #2
	beq 27f
	ldr r9, [r4, #80]
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 29f
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
211:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 211b
	b 210f
29:
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	lsl r10, r10, #8
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 212f
	b 213f
212:
	mov r9, r10
213:
	add r9, r9, r9
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 214f
	mov r9, r10
214:
	str r9, [r4, #24]
	mov lr, #0
	str lr, [r4, #28]
	str lr, [r4, #104]
210:
	b 28f
27:
	ldr r9, [r4, #112]
	ldr r10, [r4, #32]
	ldr lr, [r4, #72]
	ldr r12, [r4, #80]
	add r10, r10, r9
	add lr, lr, r9
	sub r12, r12, r9
	str r10, [r4, #32]
	str lr, [r4, #72]
	str r12, [r4, #80]
	ldr r9, [r4, #0]
	ldr r10, [r4, #4]
	subs r9, r9, #1
	mov r12, #0
	adc r12, r12, #0
	sub r10, r10, #1
	add r10, r10, r12
	str r9, [r4, #0]
	str r10, [r4, #4]
	mov lr, #4
	str lr, [r4, #104]
28:
	b 26f
25:
	ldr r9, [r4, #112]
	ldr r10, [r4, #32]
	add r10, r10, r9
	str r10, [r4, #32]
	mov r10, #0
	mov lr, #1
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
26:
	b 24f
23:
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
215:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	lsl r10, r10, #8
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 216f
	b 217f
216:
	mov r9, r10
217:
	add r9, r9, r9
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 218f
	mov r9, r10
218:
	str r9, [r4, #24]
	mov lr, #0
	str lr, [r4, #28]
	str lr, [r4, #104]
24:
	b 22f
21:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
22:
	ldr r9, [r4, #104]
	cmp r9, #4
	beq 20b
	ldr r1, [r4, #48]
	ldr r2, [r4, #32]
	ldr r0, [r4, #104]
	mov r3, #0
	str r2, [r1, #0]
	str r3, [r1, #4]
	ldr r9, [sp, #4]
	ldr r10, [sp, #8]
	ldr r11, [sp, #12]
	ldr lr, [sp, #20]
	ldr r4, [sp], #24
	sub sp, sp, #280
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #8
220:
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
	bne 220b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #280
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_parameters:
	.p2align 5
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
	push {r4, r9, r10, r11, r12, lr}
	ldr r4, [sp, #44]
	str r0, [r4, #40]
	str r2, [r4, #48]
	str r3, [r4, #56]
	ldr r3, [sp, #24]
	str r3, [r4, #64]
	ldr r3, [sp, #28]
	str r3, [r4, #72]
	ldr r3, [sp, #32]
	str r3, [r4, #80]
	ldr r3, [sp, #36]
	str r3, [r4, #88]
	ldr r3, [sp, #40]
	str r3, [r4, #96]
	mov r3, #0
	str r3, [r4, #32]
20:
	ldr r9, [r4, #0]
	ldr r10, [r4, #4]
	orr r9, r9, r10
	cmp r9, #0
	beq 21f
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 23f
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	ldr r0, [r4, #40]
	ldr r1, [r4, #8]
	add r2, r4, #112
	ldr r3, [r4, #56]
	add r12, sp, #0
	ldr r9, [r4, #64]
	str r9, [r12, #0]
	ldr r9, [r4, #72]
	str r9, [r12, #4]
	ldr r9, [r4, #80]
	str r9, [r12, #8]
	ldr r9, [r4, #88]
	str r9, [r12, #12]
	ldr r9, [r4, #96]
	str r9, [r12, #16]
	bl {vg_ffdh_parameter_candidate_sieved}
	add sp, sp, #24
	cmp r0, #1
	beq 25f
	cmp r0, #2
	beq 27f
	ldr r9, [r4, #80]
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 29f
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
211:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 211b
	b 210f
29:
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	lsl r10, r10, #8
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 212f
	b 213f
212:
	mov r9, r10
213:
	add r9, r9, r9
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 214f
	mov r9, r10
214:
	str r9, [r4, #24]
	mov lr, #0
	str lr, [r4, #28]
	str lr, [r4, #104]
210:
	b 28f
27:
	ldr r9, [r4, #112]
	ldr r10, [r4, #32]
	ldr lr, [r4, #72]
	ldr r12, [r4, #80]
	add r10, r10, r9
	add lr, lr, r9
	sub r12, r12, r9
	str r10, [r4, #32]
	str lr, [r4, #72]
	str r12, [r4, #80]
	ldr r9, [r4, #0]
	ldr r10, [r4, #4]
	subs r9, r9, #1
	mov r12, #0
	adc r12, r12, #0
	sub r10, r10, #1
	add r10, r10, r12
	str r9, [r4, #0]
	str r10, [r4, #4]
	mov lr, #4
	str lr, [r4, #104]
28:
	b 26f
25:
	ldr r9, [r4, #112]
	ldr r10, [r4, #32]
	add r10, r10, r9
	str r10, [r4, #32]
	mov r10, #0
	mov lr, #1
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
26:
	b 24f
23:
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
215:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	lsl r10, r10, #8
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 216f
	b 217f
216:
	mov r9, r10
217:
	add r9, r9, r9
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 218f
	mov r9, r10
218:
	str r9, [r4, #24]
	mov lr, #0
	str lr, [r4, #28]
	str lr, [r4, #104]
24:
	b 22f
21:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
22:
	ldr r9, [r4, #104]
	cmp r9, #4
	beq 20b
	ldr r1, [r4, #48]
	ldr r2, [r4, #32]
	ldr r0, [r4, #104]
	mov r3, #0
	str r2, [r1, #0]
	str r3, [r1, #4]
	ldr r9, [sp, #4]
	ldr r10, [sp, #8]
	ldr r11, [sp, #12]
	ldr lr, [sp, #20]
	ldr r4, [sp], #24
	sub sp, sp, #280
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #8
220:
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
	bne 220b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #280
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

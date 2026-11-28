// The functions of `src/internal/vg_rsa_keygen_candidate_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_candidate_umaal:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	add r12, sp, #0
	str r0, [r12, #48]
	ldr r1, [sp, #72]
	ldr r2, [sp, #4]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 20f
	ldr r8, [sp, #76]
	ldr r9, [sp, #4]
	lsr r9, r9, #2
	add r9, r9, #2
	add r7, r9, #2
	lsl r7, r7, #2
	str r9, [r8, #16]
	add r0, r8, #160
	mov lr, #65
	mul lr, lr, r7
	lsr lr, lr, #2
	mov r3, #0
22:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 22b
	ldr r4, [sp, #68]
	ldr r6, [sp, #4]
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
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
	ldr r1, [sp, #4]
	str r1, [r8, #20]
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #12
	ldr r1, [r0, #0]
	orr r1, r1, #3221225472
	str r1, [r0, #0]
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #56
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	mov r0, #57
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #2
	str r1, [r0, #0]
	ldr r1, [sp, #64]
	cmp r1, #0
	beq 25f
	ldr r4, [sp, #60]
	ldr r6, [sp, #64]
	mov r0, #50
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
27:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 27b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
28:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 28b
	mov r0, #51
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #50
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
29:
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
	bne 29b
	str r11, [r8, #28]
	mov r0, #52
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #50
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
210:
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
	bne 210b
	mov r0, #53
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #51
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #52
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #28]
	mov r4, #0
	sub r4, r4, r11
211:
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
	bne 211b
	mov r0, #54
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #24
	mov r1, #268435456
	str r1, [r0, #0]
	mov r0, #55
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #54
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #53
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
212:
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
	bne 212b
	str r11, [r8, #24]
	ldr r1, [r8, #24]
	eor r1, r1, #1
	str r1, [r8, #24]
	b 26f
25:
	mov r1, #0
	str r1, [r8, #24]
26:
	ldr r1, [r8, #24]
	cmp r1, #1
	beq 213f
	subs r1, r9, #35
	mov r1, #0
	adc r1, r1, #0
	lsl lr, r1, #8
	add lr, lr, #256
	mov r11, #0
	movw r12, #:lower16:({VG_RSA_KEYGEN_TRIAL_PRIMES}
	movt r12, #:upper16:({VG_RSA_KEYGEN_TRIAL_PRIMES}
2:
	add r12, pc
3:
215:
	ldr r10, [r12, #0]
	add r12, r12, #4
	lsl r3, r10, #16
	lsr r3, r3, #16
	mov r4, r3
	mul r5, r3, r4
	mov r6, #2
	sub r5, r6, r5
	mul r4, r4, r5
	mul r5, r3, r4
	mov r6, #2
	sub r5, r6, r5
	mul r4, r4, r5
	mul r5, r3, r4
	mov r6, #2
	sub r5, r6, r5
	mul r4, r4, r5
	mov r5, #0
	sub r4, r5, r4
	lsl r4, r4, #16
	lsr r4, r4, #16
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	sub r1, r9, #2
	mov r2, #0
216:
	ldr r5, [r0, #0]
	lsl r5, r5, #16
	lsr r5, r5, #16
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mul r6, r6, r3
	add r6, r6, r5
	lsr r2, r6, #16
	ldr r5, [r0, #0]
	lsr r5, r5, #16
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mul r6, r6, r3
	add r6, r6, r5
	lsr r2, r6, #16
	add r0, r0, #4
	subs r1, r1, #1
	bne 216b
	sub r5, r2, #1
	lsr r5, r5, #31
	eor r6, r2, r3
	sub r6, r6, #1
	lsr r6, r6, #31
	orr r5, r5, r6
	orr r11, r11, r5
	lsr r3, r10, #16
	mov r4, r3
	mul r5, r3, r4
	mov r6, #2
	sub r5, r6, r5
	mul r4, r4, r5
	mul r5, r3, r4
	mov r6, #2
	sub r5, r6, r5
	mul r4, r4, r5
	mul r5, r3, r4
	mov r6, #2
	sub r5, r6, r5
	mul r4, r4, r5
	mov r5, #0
	sub r4, r5, r4
	lsl r4, r4, #16
	lsr r4, r4, #16
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	sub r1, r9, #2
	mov r2, #0
217:
	ldr r5, [r0, #0]
	lsl r5, r5, #16
	lsr r5, r5, #16
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mul r6, r6, r3
	add r6, r6, r5
	lsr r2, r6, #16
	ldr r5, [r0, #0]
	lsr r5, r5, #16
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mul r6, r6, r3
	add r6, r6, r5
	lsr r2, r6, #16
	add r0, r0, #4
	subs r1, r1, #1
	bne 217b
	sub r5, r2, #1
	lsr r5, r5, #31
	eor r6, r2, r3
	sub r6, r6, #1
	lsr r6, r6, #31
	orr r5, r5, r6
	orr r11, r11, r5
	subs lr, lr, #1
	bne 215b
	str r11, [r8, #32]
	cmp r11, #0
	beq 218f
	ldr r0, [sp, #48]
	ldr lr, [sp, #4]
	mov r2, #0
220:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
	ldr r3, [r8, #20]
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #3
	b 219f
218:
	mov r0, #58
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #56
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
221:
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
	bne 221b
	ldr r4, [sp, #12]
	ldr r6, [sp, #56]
	mov r0, #49
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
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
	mov r0, #49
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #36]
	mov r0, #49
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #56
	mla r1, r1, r7, r8
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
224:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 224b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #40]
	ldr r1, [r8, #36]
	cmp r1, #1
	beq 225f
	mov r1, #0
	str r1, [r8, #44]
	b 226f
225:
	ldr r1, [r8, #40]
	cmp r1, #1
	beq 227f
	mov r0, #8
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #49
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #49
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
229:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 229b
	add r0, r8, #160
	mov r10, #58
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #58
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
230:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 230b
	add r0, r8, r7
	add r0, r0, #160
	mov r10, #8
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #8
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
231:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 231b
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #56
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #56
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
232:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 232b
	mov r0, #3
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
233:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 233b
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #8
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
234:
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
	bne 234b
	bl {vg_rsa_inverse}
	add r0, r8, r7
	add r0, r0, #160
	mov r1, #56
	mla r1, r1, r7, r8
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
235:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 235b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #44]
	b 228f
227:
	mov r1, #1
	str r1, [r8, #44]
228:
226:
	ldr r1, [r8, #44]
	cmp r1, #1
	beq 236f
	ldr r0, [sp, #48]
	ldr lr, [sp, #4]
	mov r2, #0
238:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 238b
	ldr r3, [r8, #20]
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #3
	b 237f
236:
	mov r0, #63
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #58
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #58
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
239:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 239b
	mov r1, #0
	str r1, [r8, #68]
	ldr r1, [sp, #4]
	lsl r1, r1, #3
	str r1, [r8, #76]
240:
	mov r0, #61
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #63
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #63
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
241:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 241b
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #63
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #63
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
242:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 242b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
243:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 243b
	mov r0, #63
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #72]
	ldr r1, [r8, #72]
	eor r1, r1, #1
	str r1, [r8, #72]
	ldr r2, [r8, #68]
	add r2, r2, r1
	str r2, [r8, #68]
	mov r0, #63
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #61
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #62
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #72]
	mov r4, #0
	sub r4, r4, r11
244:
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
	bne 244b
	ldr r1, [r8, #76]
	subs r1, r1, #1
	str r1, [r8, #76]
	bne 240b
	ldr r1, [r8, #68]
	and r1, r1, #3
	sub r2, r1, #1
	lsr r2, r2, #31
	eor r3, r1, #1
	sub r3, r3, #1
	lsr r3, r3, #31
	eor r4, r1, #3
	sub r4, r4, #1
	lsr r4, r4, #31
	eor r3, r3, #1
	str r3, [r8, #80]
	orr r4, r4, r2
	str r4, [r8, #84]
	str r2, [r8, #88]
	ldr r1, [r8, #68]
	and r1, r1, #63
	mov r2, #1
	and r3, r1, #1
	mov r4, #0
	sub r3, r4, r3
	lsl r4, r2, #1
	eor r4, r4, r2
	and r4, r4, r3
	eor r2, r2, r4
	lsr r3, r1, #1
	and r3, r3, #1
	mov r4, #0
	sub r3, r4, r3
	lsl r4, r2, #2
	eor r4, r4, r2
	and r4, r4, r3
	eor r2, r2, r4
	lsr r3, r1, #2
	and r3, r3, #1
	mov r4, #0
	sub r3, r4, r3
	lsl r4, r2, #4
	eor r4, r4, r2
	and r4, r4, r3
	eor r2, r2, r4
	lsr r3, r1, #3
	and r3, r3, #1
	mov r4, #0
	sub r3, r4, r3
	lsl r4, r2, #8
	eor r4, r4, r2
	and r4, r4, r3
	eor r2, r2, r4
	lsr r3, r1, #4
	and r3, r3, #1
	mov r4, #0
	sub r3, r4, r3
	lsl r4, r2, #16
	eor r4, r4, r2
	and r4, r4, r3
	eor r2, r2, r4
	lsr r3, r1, #5
	and r3, r3, #1
	mov r4, #0
	sub r3, r4, r3
	and r3, r2, r3
	eor r2, r2, r3
	str r2, [r8, #92]
	str r3, [r8, #96]
	mov r0, #64
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
245:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 245b
	mov r11, #0
	mov r0, #64
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
246:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 246b
	mov r0, #61
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
247:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 247b
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
248:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 248b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
249:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 249b
	mov r0, #64
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #61
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #62
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #80]
	mov r4, #0
	sub r4, r4, r11
250:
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
	bne 250b
	mov r0, #61
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
251:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 251b
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
252:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 252b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
253:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 253b
	mov r0, #64
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #61
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #62
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #84]
	mov r4, #0
	sub r4, r4, r11
254:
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
	bne 254b
	mov r0, #61
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
255:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 255b
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
256:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 256b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
257:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 257b
	mov r0, #64
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #61
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #62
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #88]
	mov r4, #0
	sub r4, r4, r11
258:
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
	bne 258b
	mov r0, #48
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #64
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #64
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
	mov r0, #48
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	ldr r1, [r8, #92]
	str r1, [r0, #0]
	ldr r1, [r8, #96]
	str r1, [r0, #4]
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	sub r0, r0, #256
	add r12, sp, #0
	str r0, [r12, #0]
	ldr r7, [sp, #4]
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
260:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 260b
	mov r0, r8
	mov r12, r0
	ldr r0, [r0, #64]
	ldr r2, [r0, #0]
	ldr r11, [r0, #4]
	mov r1, r2
	mov r10, r11
	ldr r2, [r0, #0]
	ldr r11, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r5, #0
	adc r5, r5, #0
	eor r5, r5, #1
	mov r11, #0
	sub r11, r11, r4
	sub r11, r11, r5
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r11, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r5, #0
	adc r5, r5, #0
	eor r5, r5, #1
	mov r11, #0
	sub r11, r11, r4
	sub r11, r11, r5
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r11, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r5, #0
	adc r5, r5, #0
	eor r5, r5, #1
	mov r11, #0
	sub r11, r11, r4
	sub r11, r11, r5
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r11, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r5, #0
	adc r5, r5, #0
	eor r5, r5, #1
	mov r11, #0
	sub r11, r11, r4
	sub r11, r11, r5
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r11, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r5, #0
	adc r5, r5, #0
	eor r5, r5, #1
	mov r11, #0
	sub r11, r11, r4
	sub r11, r11, r5
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r5, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r5
	mul r8, r4, r5
	add r8, r8, r7, lsr #16
	and r5, r8, r9
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	mul r3, r3, r6
	add r3, r3, r5
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r5, r1, r11
	mul r6, r2, r10
	add r4, r4, r5
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	mov r3, r1
	mov r4, r10
	mov r6, #0
	subs r2, r6, r3
	mov r5, #0
	adc r5, r5, #0
	eor r5, r5, #1
	mov r11, #0
	sub r11, r11, r4
	sub r11, r11, r5
	str r2, [r12, #56]
	str r11, [r12, #60]
	mov r0, r12
	mov r2, #4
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
	mov r2, #7
	mov r5, #2
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
262:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 262b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
263:
	sub sp, sp, #8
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
	bne 263b
	mov r1, #6
	str r1, [r0, #208]
264:
	sub sp, sp, #8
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
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 264b
	ldr r8, [sp, #76]
	ldr r9, [r8, #16]
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	ldr r0, [sp, #0]
	mov r1, #0
	str r7, [r0, #224]
	str r1, [r0, #228]
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #56
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #56
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
265:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 265b
	ldr r0, [sp, #0]
	sub sp, sp, #8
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
	ldr r8, [sp, #76]
	ldr r9, [r8, #16]
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	mov r0, #30
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #22
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
266:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 266b
	mov r0, #31
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #30
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
267:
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
	bne 267b
	mov r1, #1
	str r1, [r8, #48]
	mov r1, #0
	str r1, [r8, #52]
	mov r1, #3
	sub r2, r9, #120
	lsr r2, r2, #31
	add r1, r1, r2
	sub r2, r9, #46
	lsr r2, r2, #31
	add r1, r1, r2
	sub r2, r9, #18
	lsr r2, r2, #31
	add r1, r1, r2
	sub r2, r9, #16
	lsr r2, r2, #31
	add r1, r1, r2
	sub r2, r9, #14
	lsr r2, r2, #31
	add r1, r1, r2
	sub r2, r9, #12
	lsr r2, r2, #31
	mov r3, #19
	mul r2, r2, r3
	add r1, r1, r2
	str r1, [r8, #124]
268:
	ldr r1, [sp, #72]
	ldr r2, [r8, #20]
	sub r1, r1, r2
	ldr r2, [sp, #4]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 269f
	ldr r4, [sp, #68]
	ldr r1, [r8, #20]
	add r4, r4, r1
	ldr r6, [sp, #4]
	add r1, r1, r6
	str r1, [r8, #20]
	mov r0, #59
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
271:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 271b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
272:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 272b
	mov r0, #55
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #59
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #57
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
273:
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
	bne 273b
	str r11, [r8, #60]
	mov r0, #55
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #59
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #58
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
274:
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
	bne 274b
	str r11, [r8, #64]
	ldr r1, [r8, #60]
	eor r1, r1, #1
	ldr r2, [r8, #64]
	and r1, r1, r2
	str r1, [r8, #56]
	mov r0, #60
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #59
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #59
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
275:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 275b
	mov r0, #60
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #2
	str r1, [r0, #0]
	mov r0, #60
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #12
	ldr r1, [r0, #0]
	lsl r1, r1, #1
	lsr r1, r1, #1
	str r1, [r0, #0]
	mov r0, #61
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #60
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #59
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #56]
	mov r4, #0
	sub r4, r4, r11
276:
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
	bne 276b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #61
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #61
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
277:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 277b
	ldr r0, [sp, #0]
	sub sp, sp, #8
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
	ldr r0, [sp, #0]
	ldr r1, [sp, #80]
	ldr r2, [sp, #4]
	lsr r2, r2, #3
	mov r3, #21
	mul r2, r2, r3
	add r2, r2, #30
	sub r1, r1, r2
	bl {vg_miller_rabin_round_umaal}
	ldr r8, [sp, #76]
	ldr r9, [r8, #16]
	add r7, r9, #2
	lsl r7, r7, #2
	str r0, [r8, #116]
	ldr r1, [r8, #116]
	cmp r1, #1
	beq 278f
	mov r1, #3
	str r1, [r8, #120]
	b 279f
278:
	ldr r1, [r8, #48]
	add r1, r1, #1
	str r1, [r8, #48]
	ldr r2, [r8, #56]
	ldr r3, [r8, #52]
	add r3, r3, r2
	str r3, [r8, #52]
	ldr r1, [r8, #48]
	sub r1, r1, #17
	lsr r1, r1, #31
	ldr r2, [r8, #52]
	ldr r3, [r8, #124]
	sub r2, r2, r3
	lsr r2, r2, #31
	orr r1, r1, r2
	add r1, r1, r1, lsl #1
	add r1, r1, #1
	str r1, [r8, #120]
279:
	b 270f
269:
	mov r1, #0
	str r1, [r8, #120]
270:
	ldr r1, [r8, #120]
	cmp r1, #4
	beq 268b
	ldr r1, [r8, #120]
	cmp r1, #0
	beq 280f
	ldr r1, [r8, #120]
	cmp r1, #1
	beq 282f
	ldr r0, [sp, #48]
	ldr lr, [sp, #4]
	mov r2, #0
284:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 284b
	ldr r3, [r8, #20]
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #3
	b 283f
282:
	mov r1, #1
	str r1, [r8, #132]
	ldr r10, [sp, #48]
	ldr r11, [sp, #4]
	mov r1, #21
	mla r1, r1, r7, r8
	add r1, r1, #160
	add r1, r1, r11
	sub r1, r1, #1
	mov r0, r10
	mov lr, r11
285:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 285b
	mov r0, r10
	mov lr, r11
	ldr r1, [r8, #132]
	mov r2, #0
	sub r2, r2, r1
286:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 286b
	ldr r3, [r8, #20]
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
283:
	b 281f
280:
	ldr r0, [sp, #48]
	ldr lr, [sp, #4]
	mov r2, #0
287:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 287b
	mov r3, #0
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
281:
237:
219:
	b 214f
213:
	ldr r0, [sp, #48]
	ldr lr, [sp, #4]
	mov r2, #0
288:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 288b
	ldr r3, [r8, #20]
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
214:
	b 21f
20:
	ldr r0, [sp, #48]
	ldr lr, [sp, #4]
	mov r2, #0
289:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 289b
	mov r3, #0
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
21:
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

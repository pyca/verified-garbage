// The functions of `src/internal/vg_dsa_probable_prime_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_umaal:
	sub sp, sp, #32
	add r12, sp, #0
	str r2, [r12, #12]
	str r3, [r12, #16]
	str r0, [r12, #4]
	add r3, r0, #384
	str r3, [r12, #20]
	ldr r2, [r12, #36]
	add r1, r2, #255
	lsr r1, r1, #8
	lsl r1, r1, #5
	lsl r3, r1, #4
	add r3, r3, #32
	str r3, [r12, #24]
	lsr r3, r2, #3
	str r3, [r12, #0]
	add r3, r2, #63
	lsr r3, r3, #6
	lsl r3, r3, #3
	str r3, [r12, #8]
	sub r3, r2, #1
	lsr r3, r3, #11
	lsl r3, r3, #6
	add r3, r3, #64
	str r3, [r12, #28]
	ldr r2, [r12, #32]
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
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
20:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 20b
	ldr r4, [sp, #60]
	ldr r6, [sp, #56]
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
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
	mov r1, #0
	str r1, [r8, #20]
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
23:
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
24:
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
	bne 24b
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
25:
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
	bne 25b
	sub r5, r2, #1
	lsr r5, r5, #31
	eor r6, r2, r3
	sub r6, r6, #1
	lsr r6, r6, #31
	orr r5, r5, r6
	orr r11, r11, r5
	subs lr, lr, #1
	bne 23b
	str r11, [r8, #32]
	cmp r11, #0
	beq 26f
	mov r3, #0
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 27f
26:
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
28:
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
	bne 28b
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
29:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 29b
	mov r1, #0
	str r1, [r8, #68]
	ldr r1, [sp, #4]
	lsl r1, r1, #3
	str r1, [r8, #76]
210:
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
211:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 211b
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
212:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 212b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
213:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 213b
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
	ldr r1, [r8, #76]
	subs r1, r1, #1
	str r1, [r8, #76]
	bne 210b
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
215:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 215b
	mov r11, #0
	mov r0, #64
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
216:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 216b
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
217:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 217b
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
218:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 218b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
219:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 219b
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
221:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 221b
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
222:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 222b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
223:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 223b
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
224:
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
	bne 224b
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
225:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 225b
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
226:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 226b
	mov r11, #0
	mov r0, #62
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
227:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 227b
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
228:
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
	bne 228b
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
229:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 229b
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
230:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 230b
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
231:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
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
232:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 232b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
233:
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
	bne 233b
	mov r1, #6
	str r1, [r0, #208]
234:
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
	bne 234b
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
235:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 235b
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
236:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 236b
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
237:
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
	bne 237b
	mov r1, #1
	str r1, [r8, #48]
	mov r1, #0
	str r1, [r8, #52]
	ldr r1, [sp, #84]
	str r1, [r8, #124]
238:
	ldr r1, [sp, #72]
	ldr r2, [r8, #20]
	sub r1, r1, r2
	ldr r2, [sp, #64]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 239f
	ldr r4, [sp, #68]
	ldr r1, [r8, #20]
	add r4, r4, r1
	ldr r6, [sp, #64]
	add r4, r4, r6
	add r1, r1, r6
	str r1, [r8, #20]
	ldr r6, [sp, #56]
	sub r4, r4, r6
	mov r0, #59
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
241:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 241b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
242:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 242b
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
243:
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
	bne 243b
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
244:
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
	bne 244b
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
245:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 245b
	mov r0, #60
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #2
	str r1, [r0, #0]
	ldr r2, [sp, #56]
	mov r0, #60
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r2
	sub r0, r0, #4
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
246:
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
	bne 246b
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
247:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 247b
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
	beq 248f
	mov r1, #3
	str r1, [r8, #120]
	b 249f
248:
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
249:
	b 240f
239:
	mov r1, #0
	str r1, [r8, #120]
240:
	ldr r1, [r8, #120]
	cmp r1, #4
	beq 238b
	ldr r1, [r8, #120]
	cmp r1, #0
	beq 250f
	ldr r3, [r8, #20]
	ldr r1, [r8, #120]
	cmp r1, #1
	beq 252f
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 253f
252:
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
253:
	b 251f
250:
	mov r3, #0
	ldr r2, [sp, #8]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
251:
27:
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
	add sp, sp, #32
	bx lr

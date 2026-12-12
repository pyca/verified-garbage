// The functions of `src/internal/vg_ffdh_parameter_candidate_sieved.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_parameter_candidate_sieved:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	add r12, sp, #0
	str r0, [r12, #4]
	str r0, [r12, #8]
	str r1, [r12, #12]
	str r2, [r12, #32]
	str r3, [r12, #24]
	ldr r0, [sp, #128]
	str r0, [r12, #28]
	ldr r0, [sp, #132]
	str r0, [r12, #16]
	ldr r0, [sp, #136]
	str r0, [r12, #20]
	ldr r0, [sp, #140]
	str r0, [r12, #0]
	ldr r0, [sp, #144]
	str r0, [r12, #36]
	mov r0, #0
	str r0, [r12, #40]
	ldr r1, [sp, #20]
	ldr r2, [sp, #12]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 20f
	ldr r1, [sp, #12]
	add r12, sp, #0
	str r1, [r12, #40]
	ldr r0, [sp, #4]
	ldr r1, [sp, #16]
	ldr lr, [sp, #12]
22:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 22b
	ldr r6, [sp, #24]
	sub r6, r6, #1
	and r6, r6, #7
	add r6, r6, #1
	mov r7, #0
23:
	add r7, r7, r7
	add r7, r7, #1
	subs r6, r6, #1
	bne 23b
	ldr r4, [sp, #4]
	ldrb r3, [r4, #0]
	and r3, r3, r7
	lsr r9, r7, #1
	add r9, r9, #1
	orr r3, r3, r9
	strb r3, [r4, #0]
	ldr r5, [sp, #12]
	add r4, r4, r5
	sub r4, r4, #1
	ldrb r3, [r4, #0]
	orr r3, r3, #1
	strb r3, [r4, #0]
	ldr r1, [sp, #28]
	cmp r1, #2
	beq 24f
	mov r7, #5
	mov r3, r7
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
	ldr r0, [sp, #4]
	ldr r1, [sp, #12]
	add r0, r0, r1
	mov r2, #0
26:
	sub r0, r0, #1
	ldrb r5, [r0, #0]
	subs r1, r1, #1
	beq 27f
	sub r0, r0, #1
	ldrb r7, [r0, #0]
	orr r5, r5, r7, lsl #8
	sub r1, r1, #1
27:
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mla r6, r6, r3, r5
	lsr r2, r6, #16
	cmp r1, #0
	bne 26b
	cmp r2, #0
	beq 28f
	cmp r2, r3
28:
	cmp r2, #2
	beq 29f
	cmp r2, #3
	beq 210f
	cmp r2, #7
	beq 211f
	cmp r2, #8
211:
210:
29:
	b 25f
24:
	ldr r4, [sp, #4]
	ldr r5, [sp, #12]
	add r4, r4, r5
	sub r4, r4, #1
	ldrb r2, [r4, #0]
	and r2, r2, #7
	cmp r2, #3
	beq 212f
	b 213f
212:
	mov r7, #3
	mov r3, r7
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
	ldr r0, [sp, #4]
	ldr r1, [sp, #12]
	add r0, r0, r1
	mov r2, #0
214:
	sub r0, r0, #1
	ldrb r5, [r0, #0]
	subs r1, r1, #1
	beq 215f
	sub r0, r0, #1
	ldrb r7, [r0, #0]
	orr r5, r5, r7, lsl #8
	sub r1, r1, #1
215:
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mla r6, r6, r3, r5
	lsr r2, r6, #16
	cmp r1, #0
	bne 214b
	cmp r2, #0
	beq 216f
	cmp r2, r3
216:
	cmp r2, #2
	beq 217f
	cmp r2, #5
217:
213:
25:
	beq 218f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
220:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 219f
218:
	ldr r4, [sp, #4]
	ldr r5, [sp, #12]
	add r4, r4, r5
	sub r4, r4, #1
	ldrb r2, [r4, #0]
	and r2, r2, #3
	cmp r2, #3
	beq 221f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
223:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 223b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 222f
221:
	movw r11, #:lower16:({VG_FFDH_TRIAL_PRIMES}
	movt r11, #:upper16:({VG_FFDH_TRIAL_PRIMES}
2:
	add r11, pc
3:
	mov r11, r11
	mov r11, r11
	mov r11, r11
	mov r11, r11
	mov r11, r11
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	add r11, r11, #0
	mov r10, r11
	ldr r11, [sp, #12]
	subs r11, r11, #129
	mov r11, #0
	adc r11, r11, #0
	lsl r11, r11, #9
	add r11, r11, #512
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #64]
224:
	ldr r1, [sp, #64]
	cmp r1, #0
	beq 225f
	add r10, r10, r11, lsl #2
	subs r11, r11, r11
	b 226f
225:
	ldr r7, [r10, #0]
	mov r3, r7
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
	ldr r0, [sp, #4]
	ldr r1, [sp, #12]
	add r0, r0, r1
	mov r2, #0
	sub r8, r3, #1
227:
	sub r0, r0, #1
	ldrb r5, [r0, #0]
	subs r1, r1, #1
	beq 228f
	sub r0, r0, #1
	ldrb r7, [r0, #0]
	orr r5, r5, r7, lsl #8
	sub r1, r1, #1
228:
	mov r7, r5
	add r5, r5, r2
	mul r6, r5, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mla r6, r6, r3, r5
	lsr r2, r6, #16
	add r7, r7, r8
	mul r6, r7, r4
	lsl r6, r6, #16
	lsr r6, r6, #16
	mla r6, r6, r3, r7
	lsr r8, r6, #16
	cmp r1, #0
	bne 227b
	cmp r2, #0
	beq 229f
	cmp r2, r3
229:
	beq 230f
	mov r2, r8
	cmp r2, #0
	beq 231f
	cmp r2, r3
231:
230:
	beq 232f
	b 233f
232:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
233:
	add r10, r10, #4
	subs r11, r11, #1
226:
	bne 224b
	ldr r1, [sp, #64]
	cmp r1, #0
	beq 234f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
236:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 236b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 235f
234:
	ldr r0, [sp, #4]
	ldr r1, [sp, #16]
	ldr lr, [sp, #12]
237:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 237b
	ldr r6, [sp, #24]
	sub r6, r6, #1
	and r6, r6, #7
	add r6, r6, #1
	mov r7, #0
238:
	add r7, r7, r7
	add r7, r7, #1
	subs r6, r6, #1
	bne 238b
	ldr r4, [sp, #4]
	ldrb r3, [r4, #0]
	and r3, r3, r7
	lsr r9, r7, #1
	add r9, r9, #1
	orr r3, r3, r9
	strb r3, [r4, #0]
	ldr r5, [sp, #12]
	add r4, r4, r5
	sub r4, r4, #1
	ldrb r3, [r4, #0]
	orr r3, r3, #1
	strb r3, [r4, #0]
	ldr r3, [sp, #24]
	add r12, sp, #0
	str r3, [r12, #44]
	add r4, r3, #7
	lsr r4, r4, #3
	add r12, sp, #0
	str r4, [r12, #48]
	sub r3, r3, #1
	subs r3, r3, #2048
	mov r5, #0
	adc r5, r5, #0
	lsl r5, r5, #6
	add r5, r5, #64
	add r12, sp, #0
	str r5, [r12, #52]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #56]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #52]
	ldr r0, [sp, #0]
	ldr r6, [sp, #12]
	and r1, r6, #7
	cmp r1, #1
	beq 239f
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
241:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 241b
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
	mov r5, #0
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
	mov r2, #7
	mov r5, #2
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
245:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 245b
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
246:
	mov r2, #4
	mov r3, #7
	mov r12, #4
	add r2, r0, r2, lsl #3
	ldr r10, [r2, #64]
	add r3, r0, r3, lsl #3
	ldr r8, [r3, #64]
	add r12, r0, r12, lsl #3
	ldr r9, [r12, #64]
	ldr r5, [r0, #88]
	ldr r6, [r0, #80]
	ldr r7, [r0, #48]
	add r7, r7, r7
	ldr r11, [r0, #64]
	ldr r12, [r0, #56]
	str r7, [r5, #0]
	str r9, [r5, #4]
	str r11, [r5, #8]
	str r12, [r5, #12]
	str r8, [r5, #16]
	str r7, [r5, #20]
	str r10, [r5, #24]
	str r6, [r5, #28]
	mov r0, r6
	mov lr, r7
	add lr, lr, #2
	mov r3, #0
247:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 247b
	mov r0, r5
	ldr r1, [r0, #16]
	ldr r1, [r1, #0]
	ldr lr, [r0, #0]
	ldr r12, [r0, #4]
	ldr r0, [r0, #28]
	mov r11, #0
	movw r9, #65535
	lsr r10, r1, #16
	and r1, r1, r9
	and r2, lr, #1
	cmp r2, #0
	bne 248f
	b 249f
248:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
249:
	cmp lr, #0
	bne 250f
	b 251f
250:
252:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	ldr r2, [r12, #4]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #4]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #4]
	add r0, r0, #8
	add r12, r12, #8
	subs lr, lr, #2
	bne 252b
251:
	orr r1, r1, r10, lsl #16
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	adds r3, r3, r11
	adc r4, r4, #0
	str r3, [r0, #0]
	str r4, [r0, #4]
	add r0, r0, #16
	ldr r7, [r0, #0]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	ldr r12, [r0, #8]
	mov lr, r7
	mov r11, #0
253:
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
	bne 253b
	ldr r1, [r10, #0]
	mov r2, r11
	subs r3, r1, r2
	mov r11, #0
	adc r11, r11, #0
	eor r11, r11, #1
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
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
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 246b
	sub sp, sp, #8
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
	b 240f
239:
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
255:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 255b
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
256:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 256b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
257:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 257b
	ldr r0, [sp, #0]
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
258:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 258b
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
259:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 259b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
260:
	mov r2, #4
	mov r3, #7
	mov r12, #4
	add r2, r0, r2, lsl #3
	ldr r10, [r2, #64]
	add r3, r0, r3, lsl #3
	ldr r8, [r3, #64]
	add r12, r0, r12, lsl #3
	ldr r9, [r12, #64]
	ldr r5, [r0, #88]
	ldr r6, [r0, #80]
	ldr r7, [r0, #48]
	add r7, r7, r7
	ldr r11, [r0, #64]
	ldr r12, [r0, #56]
	str r7, [r5, #0]
	str r9, [r5, #4]
	str r11, [r5, #8]
	str r12, [r5, #12]
	str r8, [r5, #16]
	str r7, [r5, #20]
	str r10, [r5, #24]
	str r6, [r5, #28]
	mov r0, r6
	mov lr, r7
	add lr, lr, #2
	mov r3, #0
261:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 261b
	mov r0, r5
	ldr r1, [r0, #16]
	ldr r1, [r1, #0]
	ldr lr, [r0, #0]
	ldr r12, [r0, #4]
	ldr r0, [r0, #28]
	mov r11, #0
	movw r9, #65535
	lsr r10, r1, #16
	and r1, r1, r9
	and r2, lr, #1
	cmp r2, #0
	bne 262f
	b 263f
262:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
263:
	cmp lr, #0
	bne 264f
	b 265f
264:
266:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	ldr r2, [r12, #4]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #4]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #4]
	add r0, r0, #8
	add r12, r12, #8
	subs lr, lr, #2
	bne 266b
265:
	orr r1, r1, r10, lsl #16
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	adds r3, r3, r11
	adc r4, r4, #0
	str r3, [r0, #0]
	str r4, [r0, #4]
	add r0, r0, #16
	ldr r7, [r0, #0]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	ldr r12, [r0, #8]
	mov lr, r7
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
	ldr r1, [r10, #0]
	mov r2, r11
	subs r3, r1, r2
	mov r11, #0
	adc r11, r11, #0
	eor r11, r11, #1
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
268:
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
	bne 268b
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 260b
	sub sp, sp, #8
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
240:
	mov r2, #1
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
269:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 269b
	str r5, [r4, #0]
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r0, [sp, #0]
	add r8, r0, #96
	ldr r9, [r0, #48]
	lsl r9, r9, #1
	add r9, r9, #2
	add r7, r9, #2
	lsl r7, r7, #2
	str r7, [r0, #224]
	mov r1, #0
	str r1, [r0, #228]
	add r0, r8, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	add r0, r8, r7
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, r7
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
270:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 270b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #9
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
271:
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
	bne 271b
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
272:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 272b
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
273:
	mov r11, #0
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
274:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 274b
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	cmp r1, #0
	beq 273b
	ldr r1, [sp, #60]
	and r1, r1, #3
	cmp r1, #0
	beq 275f
	b 276f
275:
	mov r1, #4
276:
	add r12, sp, #0
	str r1, [r12, #64]
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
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
278:
	mov r11, #0
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
279:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 279b
	ldr r1, [sp, #64]
	subs r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	bne 278b
	ldr r1, [sp, #60]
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
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	str r2, [r0, #0]
	str r3, [r0, #4]
280:
	ldr r1, [sp, #20]
	ldr r2, [sp, #40]
	sub r1, r1, r2
	ldr r2, [sp, #48]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 281f
	ldr r0, [sp, #0]
	ldr r4, [sp, #16]
	ldr r1, [sp, #40]
	ldr r6, [sp, #48]
	add r4, r4, r1
	add r1, r1, r6
	add r12, sp, #0
	str r1, [r12, #40]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
283:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 283b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
284:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 284b
	ldr r0, [sp, #0]
	ldr r6, [sp, #44]
	sub r6, r6, #1
	lsr r5, r6, #5
	and r6, r6, #31
	add r6, r6, #1
	mov r1, r6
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
	sub r7, r2, #1
	ldr r0, [sp, #0]
	ldr r4, [r0, #72]
	add r4, r4, r5, lsl #2
	ldr r3, [r4, #0]
	and r3, r3, r7
	str r3, [r4, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
285:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 285b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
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
	ldr r0, [sp, #0]
	str r11, [r0, #136]
	mov r11, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r11
287:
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
	bne 287b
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
	mov r11, #0
288:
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
	bne 288b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r11, r11, r3
	cmp r11, #0
	beq 289f
	sub sp, sp, #8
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
	ldr r0, [sp, #0]
	ldr r1, [sp, #36]
	bl {vg_miller_rabin_round}
	cmp r0, #0
	beq 291f
	ldr r1, [sp, #56]
	add r1, r1, #1
	ldr r2, [sp, #52]
	cmp r1, r2
	beq 293f
	mov r3, #4
	b 294f
293:
	mov r3, #1
294:
	add r12, sp, #0
	str r1, [r12, #56]
	cmp r3, #4
	b 292f
291:
	mov r3, #2
	cmp r3, #4
292:
	b 290f
289:
	mov r3, #4
	cmp r3, #4
290:
	b 282f
281:
	mov r3, #0
	cmp r3, #4
282:
	beq 280b
	cmp r3, #1
	beq 295f
	cmp r3, #0
	beq 297f
	cmp r3, #1
	beq 299f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2101:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2101b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 2100f
299:
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
2100:
	b 298f
297:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2102:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2102b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
298:
	b 296f
295:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2103:
	ldrb r3, [r0, #0]
	lsr r1, r3, #1
	orr r1, r1, r2
	and r2, r3, #1
	lsl r2, r2, #7
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2103b
	and r1, r1, #1
	cmp r1, #0
	ldr r3, [sp, #24]
	sub r3, r3, #1
	add r12, sp, #0
	str r3, [r12, #44]
	add r4, r3, #7
	lsr r4, r4, #3
	add r12, sp, #0
	str r4, [r12, #48]
	sub r3, r3, #1
	subs r3, r3, #2048
	mov r5, #0
	adc r5, r5, #0
	lsl r5, r5, #6
	add r5, r5, #64
	add r12, sp, #0
	str r5, [r12, #52]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r0, [sp, #0]
	ldr r6, [sp, #12]
	and r1, r6, #7
	cmp r1, #1
	beq 2104f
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
2106:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 2106b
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
2107:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2107b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2108:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2108b
	ldr r0, [sp, #0]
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
	mov r5, #0
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
2109:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2109b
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
2110:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2110b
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
2111:
	mov r2, #4
	mov r3, #7
	mov r12, #4
	add r2, r0, r2, lsl #3
	ldr r10, [r2, #64]
	add r3, r0, r3, lsl #3
	ldr r8, [r3, #64]
	add r12, r0, r12, lsl #3
	ldr r9, [r12, #64]
	ldr r5, [r0, #88]
	ldr r6, [r0, #80]
	ldr r7, [r0, #48]
	add r7, r7, r7
	ldr r11, [r0, #64]
	ldr r12, [r0, #56]
	str r7, [r5, #0]
	str r9, [r5, #4]
	str r11, [r5, #8]
	str r12, [r5, #12]
	str r8, [r5, #16]
	str r7, [r5, #20]
	str r10, [r5, #24]
	str r6, [r5, #28]
	mov r0, r6
	mov lr, r7
	add lr, lr, #2
	mov r3, #0
2112:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2112b
	mov r0, r5
	ldr r1, [r0, #16]
	ldr r1, [r1, #0]
	ldr lr, [r0, #0]
	ldr r12, [r0, #4]
	ldr r0, [r0, #28]
	mov r11, #0
	movw r9, #65535
	lsr r10, r1, #16
	and r1, r1, r9
	and r2, lr, #1
	cmp r2, #0
	bne 2113f
	b 2114f
2113:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
2114:
	cmp lr, #0
	bne 2115f
	b 2116f
2115:
2117:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	ldr r2, [r12, #4]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #4]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #4]
	add r0, r0, #8
	add r12, r12, #8
	subs lr, lr, #2
	bne 2117b
2116:
	orr r1, r1, r10, lsl #16
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	adds r3, r3, r11
	adc r4, r4, #0
	str r3, [r0, #0]
	str r4, [r0, #4]
	add r0, r0, #16
	ldr r7, [r0, #0]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	ldr r12, [r0, #8]
	mov lr, r7
	mov r11, #0
2118:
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
	bne 2118b
	ldr r1, [r10, #0]
	mov r2, r11
	subs r3, r1, r2
	mov r11, #0
	adc r11, r11, #0
	eor r11, r11, #1
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2119:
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
	bne 2119b
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 2111b
	sub sp, sp, #8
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
	b 2105f
2104:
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
2120:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 2120b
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
2121:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2121b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2122:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2122b
	ldr r0, [sp, #0]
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
2123:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2123b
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
2124:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2124b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
2125:
	mov r2, #4
	mov r3, #7
	mov r12, #4
	add r2, r0, r2, lsl #3
	ldr r10, [r2, #64]
	add r3, r0, r3, lsl #3
	ldr r8, [r3, #64]
	add r12, r0, r12, lsl #3
	ldr r9, [r12, #64]
	ldr r5, [r0, #88]
	ldr r6, [r0, #80]
	ldr r7, [r0, #48]
	add r7, r7, r7
	ldr r11, [r0, #64]
	ldr r12, [r0, #56]
	str r7, [r5, #0]
	str r9, [r5, #4]
	str r11, [r5, #8]
	str r12, [r5, #12]
	str r8, [r5, #16]
	str r7, [r5, #20]
	str r10, [r5, #24]
	str r6, [r5, #28]
	mov r0, r6
	mov lr, r7
	add lr, lr, #2
	mov r3, #0
2126:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2126b
	mov r0, r5
	ldr r1, [r0, #16]
	ldr r1, [r1, #0]
	ldr lr, [r0, #0]
	ldr r12, [r0, #4]
	ldr r0, [r0, #28]
	mov r11, #0
	movw r9, #65535
	lsr r10, r1, #16
	and r1, r1, r9
	and r2, lr, #1
	cmp r2, #0
	bne 2127f
	b 2128f
2127:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
2128:
	cmp lr, #0
	bne 2129f
	b 2130f
2129:
2131:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	ldr r2, [r12, #4]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #4]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #4]
	add r0, r0, #8
	add r12, r12, #8
	subs lr, lr, #2
	bne 2131b
2130:
	orr r1, r1, r10, lsl #16
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	adds r3, r3, r11
	adc r4, r4, #0
	str r3, [r0, #0]
	str r4, [r0, #4]
	add r0, r0, #16
	ldr r7, [r0, #0]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	ldr r12, [r0, #8]
	mov lr, r7
	mov r11, #0
2132:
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
	bne 2132b
	ldr r1, [r10, #0]
	mov r2, r11
	subs r3, r1, r2
	mov r11, #0
	adc r11, r11, #0
	eor r11, r11, #1
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2133:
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
	bne 2133b
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 2125b
	sub sp, sp, #8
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
2105:
	mov r2, #1
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
2134:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2134b
	str r5, [r4, #0]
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r0, [sp, #0]
	add r8, r0, #96
	ldr r9, [r0, #48]
	lsl r9, r9, #1
	add r9, r9, #2
	add r7, r9, #2
	lsl r7, r7, #2
	str r7, [r0, #224]
	mov r1, #0
	str r1, [r0, #228]
	add r0, r8, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	add r0, r8, r7
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, r7
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2135:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2135b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #9
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2136:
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
	bne 2136b
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2137:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2137b
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
2138:
	mov r11, #0
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
2139:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2139b
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	cmp r1, #0
	beq 2138b
	ldr r1, [sp, #60]
	and r1, r1, #3
	cmp r1, #0
	beq 2140f
	b 2141f
2140:
	mov r1, #4
2141:
	add r12, sp, #0
	str r1, [r12, #64]
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2142:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2142b
2143:
	mov r11, #0
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
2144:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2144b
	ldr r1, [sp, #64]
	subs r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	bne 2143b
	ldr r1, [sp, #60]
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
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	str r2, [r0, #0]
	str r3, [r0, #4]
2145:
	ldr r1, [sp, #20]
	ldr r2, [sp, #40]
	sub r1, r1, r2
	ldr r2, [sp, #48]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 2146f
	ldr r0, [sp, #0]
	ldr r4, [sp, #16]
	ldr r1, [sp, #40]
	ldr r6, [sp, #48]
	add r4, r4, r1
	add r1, r1, r6
	add r12, sp, #0
	str r1, [r12, #40]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
2148:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2148b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2149:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2149b
	ldr r0, [sp, #0]
	ldr r6, [sp, #44]
	sub r6, r6, #1
	lsr r5, r6, #5
	and r6, r6, #31
	add r6, r6, #1
	mov r1, r6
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
	sub r7, r2, #1
	ldr r0, [sp, #0]
	ldr r4, [r0, #72]
	add r4, r4, r5, lsl #2
	ldr r3, [r4, #0]
	and r3, r3, r7
	str r3, [r4, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
2150:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2150b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r11, #0
2151:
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
	bne 2151b
	ldr r0, [sp, #0]
	str r11, [r0, #136]
	mov r11, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r11
2152:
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
	bne 2152b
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
	mov r11, #0
2153:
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
	bne 2153b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r11, r11, r3
	cmp r11, #0
	beq 2154f
	sub sp, sp, #8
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
	ldr r0, [sp, #0]
	ldr r1, [sp, #36]
	bl {vg_miller_rabin_round}
	cmp r0, #0
	beq 2156f
	ldr r1, [sp, #56]
	add r1, r1, #1
	ldr r2, [sp, #52]
	cmp r1, r2
	beq 2158f
	mov r3, #4
	b 2159f
2158:
	mov r3, #1
2159:
	add r12, sp, #0
	str r1, [r12, #56]
	cmp r3, #4
	b 2157f
2156:
	mov r3, #2
	cmp r3, #4
2157:
	b 2155f
2154:
	mov r3, #4
	cmp r3, #4
2155:
	b 2147f
2146:
	mov r3, #0
	cmp r3, #4
2147:
	beq 2145b
	cmp r3, #1
	beq 2160f
	cmp r3, #0
	beq 2162f
	cmp r3, #1
	beq 2164f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2166:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2166b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 2165f
2164:
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
2165:
	b 2163f
2162:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2167:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2167b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
2163:
	b 2161f
2160:
	ldr r0, [sp, #4]
	ldr r1, [sp, #16]
	ldr lr, [sp, #12]
2168:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2168b
	ldr r6, [sp, #24]
	sub r6, r6, #1
	and r6, r6, #7
	add r6, r6, #1
	mov r7, #0
2169:
	add r7, r7, r7
	add r7, r7, #1
	subs r6, r6, #1
	bne 2169b
	ldr r4, [sp, #4]
	ldrb r3, [r4, #0]
	and r3, r3, r7
	lsr r9, r7, #1
	add r9, r9, #1
	orr r3, r3, r9
	strb r3, [r4, #0]
	ldr r5, [sp, #12]
	add r4, r4, r5
	sub r4, r4, #1
	ldrb r3, [r4, #0]
	orr r3, r3, #1
	strb r3, [r4, #0]
	ldr r3, [sp, #24]
	add r12, sp, #0
	str r3, [r12, #44]
	add r4, r3, #7
	lsr r4, r4, #3
	add r12, sp, #0
	str r4, [r12, #48]
	sub r3, r3, #1
	subs r3, r3, #2048
	mov r5, #0
	adc r5, r5, #0
	lsl r5, r5, #6
	add r5, r5, #64
	add r12, sp, #0
	str r5, [r12, #52]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #56]
	ldr r1, [sp, #52]
	sub r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #52]
	ldr r0, [sp, #0]
	ldr r6, [sp, #12]
	and r1, r6, #7
	cmp r1, #1
	beq 2170f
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
2172:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 2172b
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
2173:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2173b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2174:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2174b
	ldr r0, [sp, #0]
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
	mov r5, #0
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
2175:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2175b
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
2176:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2176b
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
2177:
	mov r2, #4
	mov r3, #7
	mov r12, #4
	add r2, r0, r2, lsl #3
	ldr r10, [r2, #64]
	add r3, r0, r3, lsl #3
	ldr r8, [r3, #64]
	add r12, r0, r12, lsl #3
	ldr r9, [r12, #64]
	ldr r5, [r0, #88]
	ldr r6, [r0, #80]
	ldr r7, [r0, #48]
	add r7, r7, r7
	ldr r11, [r0, #64]
	ldr r12, [r0, #56]
	str r7, [r5, #0]
	str r9, [r5, #4]
	str r11, [r5, #8]
	str r12, [r5, #12]
	str r8, [r5, #16]
	str r7, [r5, #20]
	str r10, [r5, #24]
	str r6, [r5, #28]
	mov r0, r6
	mov lr, r7
	add lr, lr, #2
	mov r3, #0
2178:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2178b
	mov r0, r5
	ldr r1, [r0, #16]
	ldr r1, [r1, #0]
	ldr lr, [r0, #0]
	ldr r12, [r0, #4]
	ldr r0, [r0, #28]
	mov r11, #0
	movw r9, #65535
	lsr r10, r1, #16
	and r1, r1, r9
	and r2, lr, #1
	cmp r2, #0
	bne 2179f
	b 2180f
2179:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
2180:
	cmp lr, #0
	bne 2181f
	b 2182f
2181:
2183:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	ldr r2, [r12, #4]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #4]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #4]
	add r0, r0, #8
	add r12, r12, #8
	subs lr, lr, #2
	bne 2183b
2182:
	orr r1, r1, r10, lsl #16
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	adds r3, r3, r11
	adc r4, r4, #0
	str r3, [r0, #0]
	str r4, [r0, #4]
	add r0, r0, #16
	ldr r7, [r0, #0]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	ldr r12, [r0, #8]
	mov lr, r7
	mov r11, #0
2184:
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
	bne 2184b
	ldr r1, [r10, #0]
	mov r2, r11
	subs r3, r1, r2
	mov r11, #0
	adc r11, r11, #0
	eor r11, r11, #1
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2185:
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
	bne 2185b
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 2177b
	sub sp, sp, #8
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
	b 2171f
2170:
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
2186:
	str r4, [r0, #0]
	str r3, [r0, #4]
	add r0, r0, #8
	add r4, r4, r5
	subs lr, lr, #1
	bne 2186b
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
2187:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2187b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2188:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2188b
	ldr r0, [sp, #0]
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
2189:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2189b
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
2190:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2190b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r1, [r0, #48]
	add r1, r1, r1, lsl #6
	str r1, [r0, #208]
2191:
	mov r2, #4
	mov r3, #7
	mov r12, #4
	add r2, r0, r2, lsl #3
	ldr r10, [r2, #64]
	add r3, r0, r3, lsl #3
	ldr r8, [r3, #64]
	add r12, r0, r12, lsl #3
	ldr r9, [r12, #64]
	ldr r5, [r0, #88]
	ldr r6, [r0, #80]
	ldr r7, [r0, #48]
	add r7, r7, r7
	ldr r11, [r0, #64]
	ldr r12, [r0, #56]
	str r7, [r5, #0]
	str r9, [r5, #4]
	str r11, [r5, #8]
	str r12, [r5, #12]
	str r8, [r5, #16]
	str r7, [r5, #20]
	str r10, [r5, #24]
	str r6, [r5, #28]
	mov r0, r6
	mov lr, r7
	add lr, lr, #2
	mov r3, #0
2192:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2192b
	mov r0, r5
	ldr r1, [r0, #16]
	ldr r1, [r1, #0]
	ldr lr, [r0, #0]
	ldr r12, [r0, #4]
	ldr r0, [r0, #28]
	mov r11, #0
	movw r9, #65535
	lsr r10, r1, #16
	and r1, r1, r9
	and r2, lr, #1
	cmp r2, #0
	bne 2193f
	b 2194f
2193:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
2194:
	cmp lr, #0
	bne 2195f
	b 2196f
2195:
2197:
	ldr r2, [r12, #0]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #0]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #0]
	ldr r2, [r12, #4]
	lsr r6, r2, #16
	and r2, r2, r9
	mul r3, r1, r2
	mul r5, r10, r2
	mul r7, r1, r6
	mul r4, r10, r6
	adds r3, r3, r5, lsl #16
	adc r4, r4, r5, lsr #16
	adds r3, r3, r7, lsl #16
	adc r4, r4, r7, lsr #16
	ldr r5, [r0, #4]
	adds r3, r3, r5
	adc r4, r4, #0
	adds r3, r3, r11
	adc r11, r4, #0
	str r3, [r0, #4]
	add r0, r0, #8
	add r12, r12, #8
	subs lr, lr, #2
	bne 2197b
2196:
	orr r1, r1, r10, lsl #16
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	adds r3, r3, r11
	adc r4, r4, #0
	str r3, [r0, #0]
	str r4, [r0, #4]
	add r0, r0, #16
	ldr r7, [r0, #0]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	ldr r12, [r0, #8]
	mov lr, r7
	mov r11, #0
2198:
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
	bne 2198b
	ldr r1, [r10, #0]
	mov r2, r11
	subs r3, r1, r2
	mov r11, #0
	adc r11, r11, #0
	eor r11, r11, #1
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
2199:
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
	bne 2199b
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 2191b
	sub sp, sp, #8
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
2171:
	mov r2, #1
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
2200:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2200b
	str r5, [r4, #0]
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
	bl {vg_rsa_mont_mul}
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r0, [sp, #0]
	add r8, r0, #96
	ldr r9, [r0, #48]
	lsl r9, r9, #1
	add r9, r9, #2
	add r7, r9, #2
	lsl r7, r7, #2
	str r7, [r0, #224]
	mov r1, #0
	str r1, [r0, #228]
	add r0, r8, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	add r0, r8, r7
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	mov r1, #0
	str r1, [r0, #0]
	str r1, [r0, #4]
	mov r0, #9
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, r7
	add r10, r10, #160
	add r12, r8, r7
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2201:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2201b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #9
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
2202:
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
	bne 2202b
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2203:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2203b
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
2204:
	mov r11, #0
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
2205:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2205b
	ldr r1, [sp, #60]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #60]
	mov r0, #29
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	cmp r1, #0
	beq 2204b
	ldr r1, [sp, #60]
	and r1, r1, #3
	cmp r1, #0
	beq 2206f
	b 2207f
2206:
	mov r1, #4
2207:
	add r12, sp, #0
	str r1, [r12, #64]
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
2208:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2208b
2209:
	mov r11, #0
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
2210:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2210b
	ldr r1, [sp, #64]
	subs r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	bne 2209b
	ldr r1, [sp, #60]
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
	mov r0, #27
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r0, r0, r9, lsl #2
	sub r0, r0, #8
	str r2, [r0, #0]
	str r3, [r0, #4]
2211:
	ldr r1, [sp, #20]
	ldr r2, [sp, #40]
	sub r1, r1, r2
	ldr r2, [sp, #48]
	subs r3, r1, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 2212f
	ldr r0, [sp, #0]
	ldr r4, [sp, #16]
	ldr r1, [sp, #40]
	ldr r6, [sp, #48]
	add r4, r4, r1
	add r1, r1, r6
	add r12, sp, #0
	str r1, [r12, #40]
	mov r2, #1
	add r2, r0, r2, lsl #3
	ldr r5, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r5
2214:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2214b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2215:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2215b
	ldr r0, [sp, #0]
	ldr r6, [sp, #44]
	sub r6, r6, #1
	lsr r5, r6, #5
	and r6, r6, #31
	add r6, r6, #1
	mov r1, r6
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
	sub r7, r2, #1
	ldr r0, [sp, #0]
	ldr r4, [r0, #72]
	add r4, r4, r5, lsl #2
	ldr r3, [r4, #0]
	and r3, r3, r7
	str r3, [r4, #0]
	mov r2, #7
	mov r5, #1
	add r2, r0, r2, lsl #3
	ldr r4, [r2, #64]
	ldr lr, [r0, #48]
	add lr, lr, lr
	mov r3, #0
	mov r0, r4
2216:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2216b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #120]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r11, #0
2217:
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
	bne 2217b
	ldr r0, [sp, #0]
	str r11, [r0, #136]
	mov r11, #0
	ldr r10, [r0, #72]
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #120]
	mov r4, #0
	sub r4, r4, r11
2218:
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
	bne 2218b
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
	mov r11, #0
2219:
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
	bne 2219b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r11, r11, r3
	cmp r11, #0
	beq 2220f
	sub sp, sp, #8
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
	ldr r0, [sp, #0]
	ldr r1, [sp, #36]
	bl {vg_miller_rabin_round}
	cmp r0, #0
	beq 2222f
	ldr r1, [sp, #56]
	add r1, r1, #1
	ldr r2, [sp, #52]
	cmp r1, r2
	beq 2224f
	mov r3, #4
	b 2225f
2224:
	mov r3, #1
2225:
	add r12, sp, #0
	str r1, [r12, #56]
	cmp r3, #4
	b 2223f
2222:
	mov r3, #2
	cmp r3, #4
2223:
	b 2221f
2220:
	mov r3, #4
	cmp r3, #4
2221:
	b 2213f
2212:
	mov r3, #0
	cmp r3, #4
2213:
	beq 2211b
	cmp r3, #0
	beq 2226f
	cmp r3, #1
	beq 2228f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2230:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2230b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 2229f
2228:
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
2229:
	b 2227f
2226:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2231:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2231b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
2227:
2161:
296:
235:
222:
219:
	b 21f
20:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
2232:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2232b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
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
	bx lr
	.p2align 5

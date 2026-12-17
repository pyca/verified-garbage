// The functions of `src/internal/vg_ffdh_parameter_candidate_sieved_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_parameter_candidate_sieved_umaal:
	.p2align 5
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
	ldr r12, [sp]
	mov r12, #0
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
	bl {vg_ffdh_phase_run_umaal}
	cmp r3, #1
	beq 239f
	cmp r3, #0
	beq 241f
	cmp r3, #1
	beq 243f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
245:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 245b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 244f
243:
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
244:
	b 242f
241:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
246:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 246b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
242:
	b 240f
239:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
247:
	ldrb r3, [r0, #0]
	lsr r1, r3, #1
	orr r1, r1, r2
	and r2, r3, #1
	lsl r2, r2, #7
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 247b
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
	bl {vg_ffdh_phase_run_umaal}
	cmp r3, #1
	beq 248f
	cmp r3, #0
	beq 250f
	cmp r3, #1
	beq 252f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
254:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 254b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 253f
252:
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
253:
	b 251f
250:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
255:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 255b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
251:
	b 249f
248:
	ldr r0, [sp, #4]
	ldr r1, [sp, #16]
	ldr lr, [sp, #12]
256:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 256b
	ldr r6, [sp, #24]
	sub r6, r6, #1
	and r6, r6, #7
	add r6, r6, #1
	mov r7, #0
257:
	add r7, r7, r7
	add r7, r7, #1
	subs r6, r6, #1
	bne 257b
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
	bl {vg_ffdh_phase_run_umaal}
	cmp r3, #0
	beq 258f
	cmp r3, #1
	beq 260f
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
262:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 262b
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #2
	b 261f
260:
	ldr r3, [sp, #40]
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #1
261:
	b 259f
258:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
263:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 263b
	mov r3, #0
	ldr r2, [sp, #32]
	str r3, [r2, #0]
	mov r1, #0
	str r1, [r2, #4]
	mov r0, #0
259:
249:
240:
235:
222:
219:
	b 21f
20:
	ldr r0, [sp, #4]
	ldr lr, [sp, #12]
	mov r2, #0
264:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 264b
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
	.p2align 6

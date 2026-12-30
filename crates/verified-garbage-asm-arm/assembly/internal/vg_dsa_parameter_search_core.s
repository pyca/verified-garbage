// The functions of `src/internal/vg_dsa_parameter_search_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_core:
	sub sp, sp, #128
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str lr, [r12, #28]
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
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #53344
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
219:
	ldr r1, [sp, #48]
	movw r12, #53888
	sub r0, r8, r12
	movw lr, #32
220:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 220b
	movw r12, #53857
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #32
221:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 221b
	ldr r6, [sp, #76]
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
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #32
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #12
	bne 219b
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
222:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 222b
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
	movw r12, #53696
	sub r4, r8, r12
	movw r6, #384
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
225:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 225b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
226:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 226b
	movw r12, #53760
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
227:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 227b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
228:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 228b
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
229:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 229b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
230:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r5, #0
231:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 231b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
232:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 232b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r5, #0
233:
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
	bne 233b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r5
234:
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
	bne 234b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r5, r5, #1
	add r3, r3, r5
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 230b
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
236:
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
	bne 236b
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
	mov r5, #0
237:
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
	bne 237b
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
238:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 238b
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
239:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 239b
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
240:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 240b
	movw r12, #53312
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 241f
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #49792
	sub r0, r8, r12
	movw lr, #384
242:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 242b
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
	beq 243f
	b 244f
243:
	ldr r2, [sp, #96]
244:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 245f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
245:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 246f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 248f
	b 249f
248:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
249:
	b 247f
246:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
247:
241:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 250f
	b 251f
250:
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
	beq 252f
	b 253f
252:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
253:
251:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 218b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 254f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 256f
	b 257f
256:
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
	beq 258f
	add r12, sp, #0
	str r1, [r12, #124]
	b 259f
258:
	add r12, sp, #0
	str r0, [r12, #124]
259:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
260:
	ldr r0, [sp, #76]
	movw r1, #384
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 261f
	ldr r4, [sp, #72]
	movw r6, #384
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
263:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 263b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
264:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 264b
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
	mov r5, #0
265:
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
	bne 265b
	str r5, [r8, #124]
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
	mov r5, #0
266:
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
	bne 266b
	str r5, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 267f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #49536
	sub r0, r8, r12
	movw lr, #384
268:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 268b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #46400
	sub r0, r8, r12
	movw lr, #384
269:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 269b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #45224
	sub r0, r8, r12
	movw lr, #356
270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 270b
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
271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 271b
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
	mov r5, #0
272:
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
	bne 272b
	str r5, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 273f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #383
	add r1, r1, r2
	movw r12, #52160
	sub r0, r8, r12
	movw lr, #384
274:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 274b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
273:
267:
	ldr r1, [sp, #72]
	movw r2, #384
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 262f
261:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
262:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 260b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 275f
	ldr r0, [sp, #124]
	movw r1, #49152
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 277f
	b 278f
277:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
278:
	b 276f
275:
	movw r12, #53312
	sub r1, r8, r12
	movw r12, #51776
	sub r0, r8, r12
	movw lr, #384
279:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 279b
	movw r12, #53760
	sub r1, r8, r12
	movw r12, #51392
	sub r0, r8, r12
	movw lr, #32
280:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 280b
	movw r12, #52160
	sub r1, r8, r12
	movw r12, #51360
	sub r0, r8, r12
	movw lr, #384
281:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 281b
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
	beq 282f
	b 283f
282:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
283:
276:
257:
	b 255f
254:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
255:
217:
	b 215f
214:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
215:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 284f
	b 285f
284:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
285:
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
	beq 286f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 288f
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
	b 289f
288:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 290f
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
	b 291f
290:
	movw r1, #32768
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 292f
	b 293f
292:
	mov r0, r1
293:
	add r0, r0, r0
	movw r1, #384
	movt r1, #192
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 294f
	mov r0, r1
294:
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
291:
289:
	b 287f
286:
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
287:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 295f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #800
297:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 297b
	b 296f
295:
	ldr r0, [sp, #40]
	movw r12, #51776
	sub r1, r8, r12
	movw lr, #800
298:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 298b
296:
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
299:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2100f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #32
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2102f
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
2104:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2104b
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
2105:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2105b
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
	beq 2106f
	b 2107f
2106:
	ldr r2, [sp, #96]
2107:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2108f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2108:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2109f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2111f
	b 2112f
2111:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2113:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #37088
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
2114:
	ldr r1, [sp, #48]
	movw r12, #37504
	sub r0, r8, r12
	movw lr, #32
2115:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2115b
	movw r12, #37473
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #32
2116:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2116b
	ldr r6, [sp, #76]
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
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #32
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #8
	bne 2114b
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
2117:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2117b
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
2118:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2118b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2119:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2119b
	movw r12, #37312
	sub r4, r8, r12
	movw r6, #256
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2120:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2120b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2121:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2121b
	movw r12, #37376
	sub r4, r8, r12
	movw r6, #32
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2122:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2122b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2123:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2123b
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
2124:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2124b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2125:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r5, #0
2126:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2126b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2127:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2127b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r5, #0
2128:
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
	bne 2128b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r5
2129:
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
	bne 2129b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r5, r5, #1
	add r3, r3, r5
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2125b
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
	mov r5, #0
2130:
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
	bne 2130b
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
2131:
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
	bne 2131b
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
	mov r5, #0
2132:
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
	bne 2132b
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
2133:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2133b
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
2134:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2134b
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
2135:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2135b
	movw r12, #36928
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2136f
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #33408
	sub r0, r8, r12
	movw lr, #256
2137:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2137b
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
	beq 2138f
	b 2139f
2138:
	ldr r2, [sp, #96]
2139:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2140f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2140:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2141f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2143f
	b 2144f
2143:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2144:
	b 2142f
2141:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2142:
2136:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2145f
	b 2146f
2145:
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
	beq 2147f
	b 2148f
2147:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2148:
2146:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2113b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2149f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2151f
	b 2152f
2151:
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
	beq 2153f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2154f
2153:
	add r12, sp, #0
	str r0, [r12, #124]
2154:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2155:
	ldr r0, [sp, #76]
	movw r1, #256
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2156f
	ldr r4, [sp, #72]
	movw r6, #256
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2158:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2158b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2159:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2159b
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
	mov r5, #0
2160:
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
	bne 2160b
	str r5, [r8, #124]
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
	mov r5, #0
2161:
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
	bne 2161b
	str r5, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2162f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #33152
	sub r0, r8, r12
	movw lr, #256
2163:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2163b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #31040
	sub r0, r8, r12
	movw lr, #256
2164:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2164b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #30248
	sub r0, r8, r12
	movw lr, #228
2165:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2165b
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
2166:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2166b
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
	mov r5, #0
2167:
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
	bne 2167b
	str r5, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2168f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #255
	add r1, r1, r2
	movw r12, #35776
	sub r0, r8, r12
	movw lr, #256
2169:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2169b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2168:
2162:
	ldr r1, [sp, #72]
	movw r2, #256
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2157f
2156:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2157:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2155b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2170f
	ldr r0, [sp, #124]
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2172f
	b 2173f
2172:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2173:
	b 2171f
2170:
	movw r12, #36928
	sub r1, r8, r12
	movw r12, #35392
	sub r0, r8, r12
	movw lr, #256
2174:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2174b
	movw r12, #37376
	sub r1, r8, r12
	movw r12, #35136
	sub r0, r8, r12
	movw lr, #32
2175:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2175b
	movw r12, #35776
	sub r1, r8, r12
	movw r12, #35104
	sub r0, r8, r12
	movw lr, #256
2176:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2176b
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
	beq 2177f
	b 2178f
2177:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2178:
2171:
2152:
	b 2150f
2149:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2150:
2112:
	b 2110f
2109:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2110:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2179f
	b 2180f
2179:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2180:
	b 2103f
2102:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2103:
	b 2101f
2100:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2101:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 299b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2181f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2183f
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
	b 2184f
2183:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2185f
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
	b 2186f
2185:
	movw r1, #0
	movt r1, #1
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2187f
	b 2188f
2187:
	mov r0, r1
2188:
	add r0, r0, r0
	movw r1, #256
	movt r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2189f
	mov r0, r1
2189:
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
2186:
2184:
	b 2182f
2181:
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
2182:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2190f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #544
2192:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2192b
	b 2191f
2190:
	ldr r0, [sp, #40]
	movw r12, #35392
	sub r1, r8, r12
	movw lr, #544
2193:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2193b
2191:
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
2194:
	ldr r0, [sp, #52]
	cmp r0, #0
	beq 2195f
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #20
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2197f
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
2199:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2199b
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
2200:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2200b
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
	beq 2201f
	b 2202f
2201:
	ldr r2, [sp, #96]
2202:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2203f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2203:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2204f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2206f
	b 2207f
2206:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #60]
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #64]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #108]
2208:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #72]
	movw r12, #20820
	sub r0, r8, r12
	add r12, sp, #0
	str r0, [r12, #76]
2209:
	ldr r1, [sp, #48]
	movw r12, #21120
	sub r0, r8, r12
	movw lr, #20
2210:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2210b
	movw r12, #21101
	sub r0, r8, r12
	ldr r1, [sp, #64]
	ldr r2, [sp, #72]
	add r1, r1, r2
	mov r2, #20
2211:
	ldrb r3, [r0, #0]
	add r3, r3, r1
	strb r3, [r0, #0]
	lsr r1, r3, #8
	sub r0, r0, #1
	subs r2, r2, #1
	bne 2211b
	ldr r6, [sp, #76]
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
	ldr r1, [sp, #72]
	add r1, r1, #1
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r0, [sp, #76]
	sub r0, r0, #20
	add r12, sp, #0
	str r0, [r12, #76]
	cmp r1, #7
	bne 2209b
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
2212:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2212b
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
2213:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2213b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2214:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2214b
	movw r12, #20928
	sub r4, r8, r12
	movw r6, #128
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2215:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2215b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2216:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2216b
	movw r12, #20992
	sub r4, r8, r12
	movw r6, #20
	mov r0, #2
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2217:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2217b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2218:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2218b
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
2219:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2219b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
2220:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r5, #0
2221:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2221b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
2222:
	ldr r4, [r0, #0]
	orr r3, r5, r4, lsl #1
	lsr r5, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2222b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r5, #0
2223:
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
	bne 2223b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r5
2224:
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
	bne 2224b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r5, r5, #1
	add r3, r3, r5
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 2220b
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
	mov r5, #0
2225:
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
	bne 2225b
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
	ldr r5, [r8, #120]
	mov r4, #0
	sub r4, r4, r5
2226:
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
	bne 2226b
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
	mov r5, #0
2227:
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
	bne 2227b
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
2228:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2228b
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
	mov r5, #0
	mov r4, #0
	sub r4, r4, r5
2229:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 2229b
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
2230:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2230b
	movw r12, #20544
	sub r0, r8, r12
	ldrb r1, [r0, #0]
	and r1, r1, #128
	cmp r1, #0
	beq 2231f
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #17024
	sub r0, r8, r12
	movw lr, #128
2232:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2232b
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
	beq 2233f
	b 2234f
2233:
	ldr r2, [sp, #96]
2234:
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_probable_prime}
	ldr r4, [sp], #32
	add r12, sp, #0
	str r0, [r12, #104]
	cmp r0, #0
	beq 2235f
	ldr r1, [sp, #88]
	ldr r2, [sp, #56]
	add r2, r2, r1
	add r12, sp, #0
	str r2, [r12, #56]
2235:
	ldr r0, [sp, #104]
	cmp r0, #0
	beq 2236f
	ldr r0, [sp, #104]
	cmp r0, #1
	beq 2238f
	b 2239f
2238:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #108]
2239:
	b 2237f
2236:
	mov r1, #0
	add r12, sp, #0
	str r1, [r12, #108]
2237:
2231:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2240f
	b 2241f
2240:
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
	beq 2242f
	b 2243f
2242:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #108]
2243:
2241:
	ldr r0, [sp, #108]
	cmp r0, #4
	beq 2208b
	ldr r0, [sp, #108]
	cmp r0, #0
	beq 2244f
	ldr r0, [sp, #108]
	cmp r0, #1
	beq 2246f
	b 2247f
2246:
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
	beq 2248f
	add r12, sp, #0
	str r1, [r12, #124]
	b 2249f
2248:
	add r12, sp, #0
	str r0, [r12, #124]
2249:
	ldr r1, [sp, #120]
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #124]
	add r12, sp, #0
	str r1, [r12, #76]
	mov r1, #4
	add r12, sp, #0
	str r1, [r12, #112]
2250:
	ldr r0, [sp, #76]
	movw r1, #128
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2251f
	ldr r4, [sp, #72]
	movw r6, #128
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r5, r0
	add lr, r9, #2
	mov r3, #0
2253:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 2253b
	mov r0, r5
	add r1, r4, r6
	sub r1, r1, #1
	mov lr, r6
2254:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2254b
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
	mov r5, #0
2255:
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
	bne 2255b
	str r5, [r8, #124]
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
	mov r5, #0
2256:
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
	bne 2256b
	str r5, [r8, #128]
	ldr r1, [r8, #124]
	ldr r2, [r8, #128]
	and r1, r1, r2
	str r1, [r8, #124]
	ldr r1, [r8, #124]
	cmp r1, #0
	beq 2257f
	mov r1, #8
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #16768
	sub r0, r8, r12
	movw lr, #128
2258:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2258b
	mov r1, #10
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15680
	sub r0, r8, r12
	movw lr, #128
2259:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2259b
	mov r1, #9
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r12, #15272
	sub r0, r8, r12
	movw lr, #112
2260:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2260b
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
2261:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2261b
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
	mov r5, #0
2262:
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
	bne 2262b
	str r5, [r8, #136]
	ldr r1, [r8, #136]
	cmp r1, #0
	beq 2263f
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	movw r2, #127
	add r1, r1, r2
	movw r12, #19392
	sub r0, r8, r12
	movw lr, #128
2264:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	sub r1, r1, #1
	subs lr, lr, #1
	bne 2264b
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #112]
2263:
2257:
	ldr r1, [sp, #72]
	movw r2, #128
	add r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #72]
	ldr r1, [sp, #76]
	sub r1, r1, r2
	add r12, sp, #0
	str r1, [r12, #76]
	b 2252f
2251:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #112]
2252:
	ldr r0, [sp, #112]
	cmp r0, #4
	beq 2250b
	ldr r0, [sp, #72]
	ldr r1, [sp, #96]
	sub r0, r0, r1
	add r12, sp, #0
	str r0, [r12, #56]
	ldr r0, [sp, #112]
	cmp r0, #1
	beq 2265f
	ldr r0, [sp, #124]
	movw r1, #16384
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2267f
	b 2268f
2267:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2268:
	b 2266f
2265:
	movw r12, #20544
	sub r1, r8, r12
	movw r12, #19008
	sub r0, r8, r12
	movw lr, #128
2269:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2269b
	movw r12, #20992
	sub r1, r8, r12
	movw r12, #18880
	sub r0, r8, r12
	movw lr, #20
2270:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2270b
	movw r12, #19392
	sub r1, r8, r12
	movw r12, #18860
	sub r0, r8, r12
	movw lr, #128
2271:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2271b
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
	beq 2272f
	b 2273f
2272:
	mov r1, #1
	add r12, sp, #0
	str r1, [r12, #80]
2273:
2266:
2247:
	b 2245f
2244:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2245:
2207:
	b 2205f
2204:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2205:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2274f
	b 2275f
2274:
	ldr r0, [sp, #56]
	add r12, sp, #0
	str r0, [r12, #116]
	ldr r0, [sp, #52]
	sub r0, r0, #1
	add r12, sp, #0
	str r0, [r12, #52]
2275:
	b 2198f
2197:
	mov r1, #2
	add r12, sp, #0
	str r1, [r12, #80]
2198:
	b 2196f
2195:
	mov r1, #3
	add r12, sp, #0
	str r1, [r12, #80]
2196:
	ldr r0, [sp, #80]
	cmp r0, #0
	beq 2194b
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2276f
	ldr r0, [sp, #80]
	cmp r0, #2
	beq 2278f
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
	b 2279f
2278:
	ldr r0, [sp, #100]
	ldr r1, [sp, #116]
	sub r0, r0, r1
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2280f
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
	b 2281f
2280:
	movw r1, #32768
	movt r1, #0
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2282f
	b 2283f
2282:
	mov r0, r1
2283:
	add r0, r0, r0
	movw r1, #128
	movt r1, #64
	subs r12, r0, r1
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 2284f
	mov r0, r1
2284:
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
2281:
2279:
	b 2277f
2276:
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
2277:
	ldr r0, [sp, #80]
	cmp r0, #1
	beq 2285f
	ldr r0, [sp, #40]
	mov r3, #0
	movw lr, #276
2287:
	strb r3, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 2287b
	b 2286f
2285:
	ldr r0, [sp, #40]
	movw r12, #19008
	sub r1, r8, r12
	movw lr, #276
2288:
	ldrb r2, [r1, #0]
	strb r2, [r0, #0]
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 2288b
2286:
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
	ldr lr, [sp, #28]
	add sp, sp, #128
	bx lr
	.p2align 6

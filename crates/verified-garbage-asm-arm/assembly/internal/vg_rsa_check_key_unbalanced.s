// The functions of `src/internal/vg_rsa_check_key_unbalanced.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_check_key_unbalanced:
	mov r5, lr
	add r9, r11, #3
	lsr r9, r9, #2
	add r7, r9, #2
	lsl r7, r7, #2
	add r0, r8, r7
	add r0, r0, #160
	mov r1, #1
	str r1, [r0, #0]
	mov r0, #4
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #120]
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #2
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
20:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 20b
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #4
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
21:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 21b
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #0]
	mov r1, #13
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #14
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #15
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
22:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 22b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
23:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
24:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 24b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
25:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 25b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
26:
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
	bne 26b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
27:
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
	bne 27b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 23b
	ldr r9, [r8, #16]
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #5
	mla r1, r1, r7, r8
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
28:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 28b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #13
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r8, #160
	mov lr, r9
	mov r2, #0
29:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 29b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #4
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #4
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
210:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 210b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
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
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	orr r1, r1, #1
	eor r1, r1, #1
	str r1, [r0, #0]
	mov r0, #23
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #6
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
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
	str r11, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #3
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #3
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
213:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 213b
	mov r0, #17
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #6
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #6
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
214:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 214b
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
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
	mov r6, #33
216:
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #104]
	mov r0, #19
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #17
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #104]
	mov r4, #0
	sub r4, r4, r11
217:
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
	bne 217b
	mov r0, #20
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #19
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
218:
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
	bne 218b
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #18
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #20
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
219:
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
	bne 219b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
220:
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
	bne 220b
	str r11, [r8, #108]
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #108]
	mov r4, #0
	sub r4, r4, r11
221:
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
	bne 221b
	mov r0, #20
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #17
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
222:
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
	bne 222b
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #17
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #20
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
223:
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
	bne 223b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
224:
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
	bne 224b
	str r11, [r8, #108]
	mov r0, #17
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #108]
	mov r4, #0
	sub r4, r4, r11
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
	mov r11, #0
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
226:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 226b
	subs r6, r6, #1
	bne 216b
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r8, r7
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
227:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 227b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #23
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #7
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
228:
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
	bne 228b
	str r11, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #3
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #3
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
	mov r0, #17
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
230:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 230b
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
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
	mov r6, #33
232:
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #104]
	mov r0, #19
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #17
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #104]
	mov r4, #0
	sub r4, r4, r11
233:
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
	bne 233b
	mov r0, #20
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #19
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
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #18
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #20
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
235:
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
	bne 235b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
236:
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
	bne 236b
	str r11, [r8, #108]
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #108]
	mov r4, #0
	sub r4, r4, r11
237:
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
	bne 237b
	mov r0, #20
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #17
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
238:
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
	bne 238b
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #17
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #20
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
239:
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
	bne 239b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
240:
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
	bne 240b
	str r11, [r8, #108]
	mov r0, #17
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #108]
	mov r4, #0
	sub r4, r4, r11
241:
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
	bne 241b
	mov r11, #0
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
242:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 242b
	subs r6, r6, #1
	bne 232b
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r8, r7
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
243:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 243b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #23
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #8
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #4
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
	str r11, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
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
	mov r0, #17
	mla r0, r0, r7, r8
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
246:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 246b
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	add r12, r8, #160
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
	lsl r6, r9, #5
248:
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r0, #0]
	and r1, r1, #1
	str r1, [r8, #104]
	mov r0, #19
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #17
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #104]
	mov r4, #0
	sub r4, r4, r11
249:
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
	bne 249b
	mov r0, #20
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #19
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
250:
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
	bne 250b
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #18
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #20
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
251:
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
	bne 251b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #4
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
252:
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
	bne 252b
	str r11, [r8, #108]
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #108]
	mov r4, #0
	sub r4, r4, r11
253:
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
	bne 253b
	mov r0, #20
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r10, r8, #160
	mov r12, #17
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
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
	mov r0, #21
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #17
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #20
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
255:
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
	bne 255b
	mov r0, #22
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #21
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #4
	mla r12, r12, r7, r8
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
	str r11, [r8, #108]
	mov r0, #17
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #22
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #21
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #108]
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
	mov r11, #0
	mov r0, #16
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r0, r9, lsl #2
	str r11, [r1, #0]
	mov lr, r9
258:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 258b
	subs r6, r6, #1
	bne 248b
	mov r0, #18
	mla r0, r0, r7, r8
	add r0, r0, #160
	add r1, r8, r7
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
259:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 259b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #23
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #9
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #2
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
260:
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
	bne 260b
	str r11, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #9
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #9
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
261:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 261b
	mov r0, #14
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
262:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 262b
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #0]
	mov r1, #13
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #14
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #15
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
263:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 263b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
264:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
265:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 265b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
266:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 266b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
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
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 264b
	ldr r9, [r8, #16]
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #13
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #6
	mla r1, r1, r7, r8
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
269:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 269b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov r0, #12
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #9
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #9
	mla r12, r12, r7, r8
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
	mov r0, #14
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #11
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
271:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 271b
	mov r1, #12
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #0]
	mov r1, #13
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #4]
	mov r1, #14
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #8]
	mov r1, #15
	mla r1, r1, r7, r8
	add r1, r1, #160
	str r1, [r8, #12]
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
	mov r3, #0
272:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 272b
	ldr r6, [r8, #16]
	lsl r6, r6, #5
273:
	ldr r0, [r8, #0]
	ldr lr, [r8, #16]
	mov r11, #0
274:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 274b
	ldr r0, [r8, #4]
	ldr lr, [r8, #16]
	add lr, lr, #1
275:
	ldr r4, [r0, #0]
	orr r3, r11, r4, lsl #1
	lsr r11, r4, #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 275b
	ldr r0, [r8, #12]
	ldr r10, [r8, #4]
	ldr r12, [r8, #8]
	mov r9, r10
	ldr r7, [r8, #16]
	add r7, r7, #1
	mov lr, r7
	mov r11, #0
276:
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
	bne 276b
	mov r12, r10
	mov r10, r0
	sub r12, r12, r7, lsl #2
	sub r10, r10, r7, lsl #2
	mov r0, r9
	mov lr, r7
	mov r4, #0
	sub r4, r4, r11
277:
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
	bne 277b
	ldr r0, [r8, #0]
	ldr r3, [r0, #0]
	eor r11, r11, #1
	add r3, r3, r11
	str r3, [r0, #0]
	subs r6, r6, #1
	bne 273b
	ldr r9, [r8, #16]
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #13
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #7
	mla r1, r1, r7, r8
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
278:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 278b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #116]
	ldr r1, [r8, #120]
	ldr r2, [r8, #116]
	and r1, r1, r2
	str r1, [r8, #120]
	mov lr, r5
	bx lr
	.p2align 6

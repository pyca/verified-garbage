// The functions of `src/internal/vg_rsa_recover_det_root.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_det_root:
	mov r5, lr
	mov r0, #19
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r1, #14
	mla r1, r1, r7, r8
	add r1, r1, #160
	mov lr, r9
	mov r2, #0
20:
	ldr r3, [r0, #0]
	ldr r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #4
	add r1, r1, #4
	subs lr, lr, #1
	bne 20b
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	eor r1, r1, #1
	str r1, [r8, #76]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #14
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #14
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
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #14
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #14
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
22:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 22b
	ldr r1, [r8, #92]
	lsr r1, r1, #1
	str r1, [r8, #136]
	lsr r1, r1, #5
	str r1, [r8, #120]
	mov r1, #4
	str r1, [r8, #116]
	ldr r1, [r8, #136]
	and r1, r1, #1
	str r1, [r8, #148]
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
23:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 23b
	mov r11, #0
	str r11, [r8, #80]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	lsr lr, r9, #1
	add r1, r0, lr, lsl #2
	str r11, [r1, #0]
24:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #1
	add r3, r3, r4, lsl #31
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 24b
	lsr lr, r9, #1
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
25:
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
	bne 25b
	lsr lr, r9, #1
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
26:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 26b
	ldr r1, [r8, #136]
	lsr r1, r1, #1
	and r1, r1, #1
	str r1, [r8, #148]
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
27:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 27b
	mov r11, #0
	str r11, [r8, #80]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	lsr lr, r9, #1
	add r1, r0, lr, lsl #2
	str r11, [r1, #0]
28:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #2
	add r3, r3, r4, lsl #30
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 28b
	lsr lr, r9, #1
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
29:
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
	bne 29b
	lsr lr, r9, #1
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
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
	ldr r1, [r8, #136]
	lsr r1, r1, #2
	and r1, r1, #1
	str r1, [r8, #148]
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
	mla r12, r12, r7, r8
	add r12, r12, #160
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
	mov r11, #0
	str r11, [r8, #80]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	lsr lr, r9, #1
	add r1, r0, lr, lsl #2
	str r11, [r1, #0]
212:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #4
	add r3, r3, r4, lsl #28
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 212b
	lsr lr, r9, #1
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
213:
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
	bne 213b
	lsr lr, r9, #1
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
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
	ldr r1, [r8, #136]
	lsr r1, r1, #3
	and r1, r1, #1
	str r1, [r8, #148]
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
	mla r12, r12, r7, r8
	add r12, r12, #160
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
	str r11, [r8, #80]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	lsr lr, r9, #1
	add r1, r0, lr, lsl #2
	str r11, [r1, #0]
216:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #8
	add r3, r3, r4, lsl #24
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 216b
	lsr lr, r9, #1
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #148]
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
	lsr lr, r9, #1
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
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
	ldr r1, [r8, #136]
	lsr r1, r1, #4
	and r1, r1, #1
	str r1, [r8, #148]
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #5
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
219:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 219b
	mov r11, #0
	str r11, [r8, #80]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	lsr lr, r9, #1
	add r1, r0, lr, lsl #2
	str r11, [r1, #0]
220:
	ldr r3, [r0, #0]
	ldr r4, [r0, #4]
	lsr r3, r3, #16
	add r3, r3, r4, lsl #16
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 220b
	lsr lr, r9, #1
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #148]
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
	lsr lr, r9, #1
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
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
223:
	ldr r1, [r8, #120]
	and r1, r1, #1
	str r1, [r8, #148]
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #14
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #14
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
224:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 224b
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	ldr r1, [r8, #116]
	add r10, r10, r1
	mov r12, r10
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	lsr lr, r9, #1
	sub lr, lr, r1, lsr #2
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
	lsr lr, r9, #1
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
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
	lsr lr, r9, #1
	mov r0, #5
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #10
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #10
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
227:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 227b
	ldr r1, [r8, #120]
	lsr r1, r1, #1
	str r1, [r8, #120]
	ldr r1, [r8, #116]
	lsl r1, r1, #1
	str r1, [r8, #116]
	sub r1, r1, r9, lsl #1
	lsr r1, r1, #31
	cmp r1, #0
	bne 223b
	lsr lr, r9, #1
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #5
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #14
	mla r12, r12, r7, r8
	add r12, r12, #160
	ldr r11, [r8, #32]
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
	sub r9, r9, #2
	lsr r9, r9, #1
	add r7, r9, #2
	lsl r7, r7, #2
	mov r0, #7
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
229:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 229b
	mov lr, r5
	bx lr
	.p2align 6

// The functions of `src/internal/vg_rsa_recover_det_norm.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_recover_det_norm:
	mov r5, lr
	ldr r1, [r8, #92]
	lsr r1, r1, #1
	and r1, r1, #1
	str r1, [r8, #148]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #19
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
	mov r11, #0
	str r11, [r8, #80]
	mov lr, r9
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
21:
	ldr r4, [r0, #0]
	add r3, r11, r4, lsl #2
	lsr r11, r4, #30
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 21b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
22:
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
	bne 22b
	mov r0, #19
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
23:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 23b
	ldr r1, [r8, #92]
	lsr r1, r1, #2
	and r1, r1, #1
	str r1, [r8, #148]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #19
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
24:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 24b
	mov r11, #0
	str r11, [r8, #80]
	mov lr, r9
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
25:
	ldr r4, [r0, #0]
	add r3, r11, r4, lsl #4
	lsr r11, r4, #28
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 25b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
26:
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
	bne 26b
	mov r0, #19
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
27:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 27b
	ldr r1, [r8, #92]
	lsr r1, r1, #3
	and r1, r1, #1
	str r1, [r8, #148]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #19
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	mov r11, #0
	mov r4, #0
	sub r4, r4, r11
28:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 28b
	mov r11, #0
	str r11, [r8, #80]
	mov lr, r9
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
29:
	ldr r4, [r0, #0]
	add r3, r11, r4, lsl #8
	lsr r11, r4, #24
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 29b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
210:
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
	bne 210b
	mov r0, #19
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
211:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 211b
	ldr r1, [r8, #92]
	lsr r1, r1, #4
	and r1, r1, #1
	str r1, [r8, #148]
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #19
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
	str r11, [r8, #80]
	mov lr, r9
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
213:
	ldr r4, [r0, #0]
	add r3, r11, r4, lsl #16
	lsr r11, r4, #16
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 213b
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #148]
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
	mov r0, #19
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
215:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 215b
	ldr r1, [r8, #92]
	lsr r1, r1, #5
	str r1, [r8, #120]
	mov r1, #4
	str r1, [r8, #116]
216:
	ldr r1, [r8, #120]
	and r1, r1, #1
	str r1, [r8, #148]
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
217:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 217b
	mov r0, #11
	mla r0, r0, r7, r8
	add r0, r0, #160
	ldr r1, [r8, #116]
	mov lr, r9
	add r0, r0, r1
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, r10
	sub lr, lr, r1, lsr #2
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
	mov r0, #10
	mla r0, r0, r7, r8
	add r0, r0, #160
	mov r10, #19
	mla r10, r10, r7, r8
	add r10, r10, #160
	mov r12, #11
	mla r12, r12, r7, r8
	add r12, r12, #160
	mov lr, r9
	ldr r11, [r8, #148]
	mov r4, #0
	sub r4, r4, r11
219:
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
	bne 219b
	mov r0, #19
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
220:
	ldr r1, [r10, #0]
	str r1, [r0, #0]
	add r10, r10, #4
	add r0, r0, #4
	add r12, r12, #4
	subs lr, lr, #1
	bne 220b
	ldr r1, [r8, #120]
	lsr r1, r1, #1
	str r1, [r8, #120]
	ldr r1, [r8, #116]
	lsl r1, r1, #1
	str r1, [r8, #116]
	sub r1, r1, r9, lsl #2
	lsr r1, r1, #31
	cmp r1, #0
	bne 216b
	mov lr, r5
	bx lr
	.p2align 6

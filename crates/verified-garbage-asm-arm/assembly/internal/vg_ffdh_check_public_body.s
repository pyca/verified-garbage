// The functions of `src/internal/vg_ffdh_check_public_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_check_public_body:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #72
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
	mov r2, #4
	mov r3, #7
	mov lr, #4
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #156]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #208]
	subs r1, r1, #1
	str r1, [r0, #208]
	bne 27b
	sub sp, sp, #8
	mov r2, #4
	mov r3, #4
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
	sub sp, sp, #8
	mov r2, #4
	mov r3, #4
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
	sub sp, sp, #8
	mov r2, #4
	mov r3, #4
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
	sub sp, sp, #8
	mov r2, #4
	mov r3, #4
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
	sub sp, sp, #8
	mov r2, #4
	mov r3, #4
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
	sub sp, sp, #8
	mov r2, #4
	mov r3, #4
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
	mov r11, #0
211:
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
	bne 211b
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
	mov r11, #0
213:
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
	bne 213b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	and r11, r11, r3
	cmp r11, #0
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
	mov r11, #0
	cmp r11, #0
	b 220f
219:
	cmp r6, #1
	bne 221f
	mov r11, #0
	cmp r11, #0
	b 222f
221:
	add r4, r4, #1
	sub r6, r6, #1
	mov r11, #1
	cmp r11, #0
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
	sub sp, sp, #8
	mov r2, #6
	mov r3, #4
	mov lr, #7
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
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
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r12, [r0, #120]
	ldr r1, [r0, #48]
	add r1, r1, #2
	lsl r1, r1, #3
	add r12, r12, r1
	str r12, [r0, #220]
	mov r1, #0
	str r1, [r0, #228]
	mov r11, #1
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #220]
	mov r10, r0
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
	ldr r0, [sp, #0]
	ldr r1, [r0, #220]
	ldr r2, [r0, #48]
	add r2, r2, #2
	add r1, r1, r2, lsl #3
	str r1, [r0, #220]
	ldr r1, [r0, #228]
	add r1, r1, #1
	str r1, [r0, #228]
	cmp r1, #8
	mov r11, #1
	ldr r12, [r0, #104]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #220]
	mov r10, r0
	mov r4, #0
	sub r4, r4, r11
227:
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
	bne 227b
	ldr r0, [sp, #0]
	ldr r1, [r0, #220]
	ldr r2, [r0, #48]
	add r2, r2, #2
	add r1, r1, r2, lsl #3
	str r1, [r0, #220]
	ldr r1, [r0, #228]
	add r1, r1, #1
	str r1, [r0, #228]
	cmp r1, #8
	mov r11, #1
	ldr r10, [r0, #72]
	ldr r12, [r0, #104]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #72]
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
	ldr r0, [sp, #0]
229:
	sub sp, sp, #8
	mov r2, #1
	mov r3, #1
	mov lr, #5
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r11, #1
	ldr r12, [r0, #72]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #220]
	mov r10, r0
	mov r4, #0
	sub r4, r4, r11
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
	ldr r1, [r0, #220]
	ldr r2, [r0, #48]
	add r2, r2, #2
	add r1, r1, r2, lsl #3
	str r1, [r0, #220]
	ldr r1, [r0, #228]
	add r1, r1, #1
	str r1, [r0, #228]
	cmp r1, #8
	bne 229b
	mov r1, #0
	str r1, [r0, #196]
	str r1, [r0, #204]
231:
	ldr r2, [r0, #128]
	ldrb r1, [r2, #0]
	str r1, [r0, #200]
	mov r1, #8
	str r1, [r0, #192]
232:
	sub sp, sp, #8
	mov r2, #6
	mov r3, #6
	mov lr, #6
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	ldr r1, [r0, #200]
	lsr r1, r1, #7
	and r1, r1, #1
	ldr r2, [r0, #196]
	add r2, r1, r2, lsl #1
	str r2, [r0, #196]
	ldr r1, [r0, #204]
	add r1, r1, #1
	str r1, [r0, #204]
	cmp r1, #3
	beq 233f
	b 234f
233:
	ldr r12, [r0, #120]
	ldr r1, [r0, #48]
	add r1, r1, #2
	lsl r1, r1, #3
	add r12, r12, r1
	str r12, [r0, #220]
	mov r1, #0
	str r1, [r0, #228]
235:
	ldr r1, [r0, #196]
	ldr r2, [r0, #228]
	eor r11, r1, r2
	sub r11, r11, #1
	lsr r11, r11, #31
	ldr r10, [r0, #72]
	ldr r12, [r0, #220]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #72]
	mov r4, #0
	sub r4, r4, r11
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
	ldr r0, [sp, #0]
	ldr r1, [r0, #220]
	ldr r2, [r0, #48]
	add r2, r2, #2
	add r1, r1, r2, lsl #3
	str r1, [r0, #220]
	ldr r1, [r0, #228]
	add r1, r1, #1
	str r1, [r0, #228]
	cmp r1, #8
	bne 235b
	sub sp, sp, #8
	mov r2, #6
	mov r3, #6
	mov lr, #1
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r1, #0
	str r1, [r0, #196]
	str r1, [r0, #204]
234:
	ldr r1, [r0, #200]
	add r1, r1, r1
	str r1, [r0, #200]
	ldr r1, [r0, #192]
	subs r1, r1, #1
	str r1, [r0, #192]
	bne 232b
	ldr r1, [r0, #128]
	add r1, r1, #1
	str r1, [r0, #128]
	ldr r1, [r0, #132]
	subs r1, r1, #1
	str r1, [r0, #132]
	bne 231b
	ldr r12, [r0, #120]
	ldr r1, [r0, #48]
	add r1, r1, #2
	lsl r1, r1, #3
	add r12, r12, r1
	str r12, [r0, #220]
	mov r1, #0
	str r1, [r0, #228]
237:
	ldr r1, [r0, #196]
	ldr r2, [r0, #228]
	eor r11, r1, r2
	sub r11, r11, #1
	lsr r11, r11, #31
	ldr r10, [r0, #72]
	ldr r12, [r0, #220]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #72]
	mov r4, #0
	sub r4, r4, r11
238:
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
	bne 238b
	ldr r0, [sp, #0]
	ldr r1, [r0, #220]
	ldr r2, [r0, #48]
	add r2, r2, #2
	add r1, r1, r2, lsl #3
	str r1, [r0, #220]
	ldr r1, [r0, #228]
	add r1, r1, #1
	str r1, [r0, #228]
	cmp r1, #8
	bne 237b
	sub sp, sp, #8
	mov r2, #6
	mov r3, #6
	mov lr, #1
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #152]
	blx r12
	add sp, sp, #8
	ldr r0, [sp, #0]
	mov r1, #0
	str r1, [r0, #196]
	str r1, [r0, #204]
	sub sp, sp, #8
	mov r2, #6
	mov r3, #6
	mov lr, #7
	add r12, sp, #0
	str lr, [r12, #0]
	ldr r1, [r0, #48]
	add r1, r1, #6
	lsl r1, r1, #3
	ldr r12, [sp, #152]
	blx r12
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
239:
	str r3, [r0, #0]
	add r0, r0, #4
	subs lr, lr, #1
	bne 239b
	str r5, [r4, #0]
	ldr r0, [sp, #0]
	ldr r10, [r0, #112]
	ldr r12, [r0, #120]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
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
	ldr r0, [sp, #0]
	str r11, [r0, #136]
	ldr r10, [r0, #120]
	ldr r12, [r0, #112]
	ldr lr, [r0, #48]
	add lr, lr, lr
	ldr r0, [r0, #88]
	mov r11, #0
241:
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
	bne 241b
	ldr r0, [sp, #0]
	ldr r3, [r0, #136]
	orr r11, r11, r3
	eor r11, r11, #1
	mov r0, r11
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
	bx lr

// The functions of `src/internal/vg_dsa_pow2_32_8_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_pow2_32_8_umaal:
	mov r12, r0
	str r4, [r12, #8]
	str r5, [r12, #12]
	str r6, [r12, #16]
	str r7, [r12, #20]
	str r8, [r12, #24]
	str r9, [r12, #28]
	str r10, [r12, #32]
	str lr, [r12, #36]
	mov lr, r1
20:
	movw r10, #784
	add r10, r12, r10
	movw r9, #1304
	add r9, r12, r9
	mov r7, #0
21:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 21b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #784
	add r0, r12, r0
	movw r1, #2632
	add r1, r12, r1
22:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2632
	add r8, r12, r8
	movw r9, #2888
	add r9, r12, r9
23:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 23b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
24:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 24b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #2888
	add r9, r12, r9
	cmp r1, r9
	bne 22b
	mov r3, #1
	mov r2, #1
	movw r10, #1040
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #520
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
25:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 25b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1040
	add r10, r12, r10
	movw r8, #520
	add r8, r12, r8
	movw r1, #2632
	add r1, r12, r1
	movw r9, #1296
	add r9, r12, r9
26:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 26b
	movw r10, #784
	add r10, r12, r10
	movw r9, #1304
	add r9, r12, r9
	mov r7, #0
27:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 27b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #784
	add r0, r12, r0
	movw r1, #2632
	add r1, r12, r1
28:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2632
	add r8, r12, r8
	movw r9, #2888
	add r9, r12, r9
29:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 29b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
210:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 210b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #2888
	add r9, r12, r9
	cmp r1, r9
	bne 28b
	mov r3, #1
	mov r2, #1
	movw r10, #1040
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #520
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
211:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 211b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1040
	add r10, r12, r10
	movw r8, #520
	add r8, r12, r8
	movw r1, #2632
	add r1, r12, r1
	movw r9, #1296
	add r9, r12, r9
212:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 212b
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	movw r10, #3424
	add r10, r12, r10
	mov r0, #0
213:
	eor r3, r2, r0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r8, #2896
	add r8, r12, r8
	movw r9, #3152
	add r9, r12, r9
214:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r5, r5, r7
	and r5, r5, r3
	eor r7, r7, r5
	str r7, [r8, #0]
	add r10, r10, #4
	add r8, r8, #4
	cmp r8, r9
	bne 214b
	add r10, r10, #8
	add r0, r0, #1
	cmp r0, #16
	bne 213b
	movw r10, #784
	add r10, r12, r10
	movw r9, #1304
	add r9, r12, r9
	mov r7, #0
215:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 215b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #784
	add r0, r12, r0
	movw r1, #2632
	add r1, r12, r1
216:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #2896
	add r8, r12, r8
	movw r9, #3152
	add r9, r12, r9
217:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 217b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
218:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 218b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #2888
	add r9, r12, r9
	cmp r1, r9
	bne 216b
	mov r3, #1
	mov r2, #1
	movw r10, #1040
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #520
	add r8, r12, r8
	movw r9, #512
	add r9, r12, r9
219:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 219b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1040
	add r10, r12, r10
	movw r8, #520
	add r8, r12, r8
	movw r1, #2632
	add r1, r12, r1
	movw r9, #1296
	add r9, r12, r9
220:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 220b
	subs lr, lr, #1
	bne 20b
	movw lr, #2896
	add lr, r12, lr
	movw r10, #1840
	add r10, r12, r10
	movw r9, #2096
	add r9, r12, r9
221:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 221b
	mov r0, r12
	bl {vg_dsa_mul_32_umaal}
	mov r12, r0
	ldr r4, [r12, #8]
	ldr r5, [r12, #12]
	ldr r6, [r12, #16]
	ldr r7, [r12, #20]
	ldr r8, [r12, #24]
	ldr r9, [r12, #28]
	ldr r10, [r12, #32]
	ldr lr, [r12, #36]
	bx lr
	.p2align 6

// The functions of `src/internal/vg_rsa_generate_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_generate_core:
	push {r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	ldr r9, [sp, #52]
	mov r4, r0
	mov r6, r2
	mov r7, r3
	ldr r5, [r9, #8]
	mov r8, #0
	ldr r0, [r9, #48]
	ldr r1, [r9, #52]
	eor r1, r1, #50331648
	orr r0, r0, r1
	subs r0, r0, #1
	mov r0, #0
	adc r0, r0, #0
	lsl r1, r5, #3
	add r1, r1, r5, lsl #4
	mul r0, r0, r1
	lsl r10, r5, #6
	sub r10, r10, r0
	mov r0, r4
	lsl lr, r5, #2
	mov r2, #0
20:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 20b
	add r0, r4, r5, lsl #2
	add r0, r0, r5
	lsl lr, r5, #2
	mov r2, #0
21:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 21b
22:
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add lr, sp, #0
	mov r12, #8
	str r12, [lr, #0]
	ldr r12, [lr, #72]
	sub r12, r12, #1
	cmp r12, r8
	mov r0, #0
	adc r0, r0, #0
	mul r12, r0, r8
	add r12, r7, r12
	str r12, [lr, #12]
	ldr r12, [lr, #72]
	sub r12, r12, r8
	str r12, [lr, #16]
	ldr r12, [lr, #76]
	str r12, [lr, #20]
	ldr r12, [lr, #80]
	str r12, [lr, #24]
	str r9, [lr, #28]
	add r0, r4, r5, lsl #2
	str r0, [lr, #4]
	ldr r12, [r9, #32]
	mul r12, r12, r5
	str r12, [lr, #8]
	add r0, r0, r12
	mov r1, r5
	mov r2, r6
	add r3, r9, #48
	bl {vg_rsa_prime_search}
	add sp, sp, #32
	ldr r12, [r6, #0]
	add r8, r8, r12
	cmp r0, #0
	beq 23f
	cmp r0, #3
	beq 25f
	cmp r12, #0
	beq 27f
	ldr r12, [r9, #32]
	cmp r12, #0
	beq 29f
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add lr, sp, #0
	mov r0, r4
	lsl r1, r5, #1
	add r2, r0, r1
	mov r3, r1
	add r12, r2, r1
	str r12, [lr, #0]
	str r5, [lr, #4]
	add r12, r12, r5
	str r12, [lr, #8]
	str r5, [lr, #12]
	add r12, r12, r5
	str r12, [lr, #16]
	str r5, [lr, #20]
	add r12, r12, r5
	str r12, [lr, #24]
	str r5, [lr, #28]
	add r12, r12, r5
	str r12, [lr, #32]
	str r5, [lr, #36]
	add r12, r9, #48
	str r12, [lr, #40]
	mov r12, #8
	str r12, [lr, #44]
	ldr r12, [lr, #100]
	str r12, [lr, #48]
	ldr r12, [lr, #104]
	str r12, [lr, #52]
	bl {vg_rsa_keygen_key}
	add sp, sp, #56
	cmp r0, #1
	beq 211f
	cmp r0, #2
	beq 213f
	mov r0, r4
	lsl lr, r5, #3
	add lr, lr, r5
	mov r2, #0
215:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	mov r12, #0
	str r12, [r9, #32]
	str r12, [r9, #36]
	str r12, [r9, #40]
	str r12, [r9, #44]
	mov r10, #2
	b 214f
213:
	mov r12, #0
	str r10, [r9, #0]
	str r12, [r9, #4]
	str r12, [r9, #36]
	mov r12, #0
	str r12, [r9, #32]
214:
	b 212f
211:
	mov r12, #0
	str r12, [r9, #32]
	str r12, [r9, #36]
	str r12, [r9, #40]
	str r12, [r9, #44]
	mov r10, #1
212:
	b 210f
29:
	mov r12, #0
	str r10, [r9, #0]
	str r12, [r9, #4]
	str r12, [r9, #36]
	mov r12, #1
	str r12, [r9, #32]
210:
	b 28f
27:
	mov r0, r4
	lsl lr, r5, #3
	add lr, lr, r5
	mov r2, #0
216:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 216b
	mov r12, #0
	str r12, [r9, #32]
	str r12, [r9, #36]
	str r12, [r9, #40]
	str r12, [r9, #44]
	mov r10, #3
28:
	b 26f
25:
	ldr r0, [r9, #40]
	ldr r1, [r9, #44]
	cmp r0, #2
	mov r0, #0
	adc r0, r0, #0
	orr r0, r0, r1
	cmp r0, #0
	beq 217f
	ldr r0, [r9, #40]
	ldr r1, [r9, #44]
	subs r0, r0, #1
	mov r2, #0
	adc r2, r2, #0
	add r1, r1, r2
	sub r1, r1, #1
	str r0, [r9, #40]
	str r1, [r9, #44]
	mov r12, #0
	str r10, [r9, #0]
	str r12, [r9, #4]
	str r12, [r9, #36]
	mov r12, #0
	str r12, [r9, #32]
	b 218f
217:
	mov r0, r4
	lsl lr, r5, #3
	add lr, lr, r5
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
	mov r12, #0
	str r12, [r9, #32]
	str r12, [r9, #36]
	str r12, [r9, #40]
	str r12, [r9, #44]
	mov r10, #3
218:
26:
	b 24f
23:
	mov r10, #0
24:
	lsr r12, r10, #2
	cmp r12, #0
	bne 22b
	str r8, [r6, #0]
	mov r0, #0
	str r0, [r6, #4]
	mov r0, r10
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	ldr r8, [sp, #16]
	ldr r9, [sp, #20]
	ldr r10, [sp, #24]
	ldr lr, [sp, #36]
	ldr r4, [sp], #40
	bx lr
	.p2align 6

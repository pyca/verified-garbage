// The functions of `src/internal/vg_rsa_prime_search_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_prime_search_umaal:
	push {r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	ldr r12, [sp, #68]
	ldr r9, [r12, #0]
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r7, r3
	mov r8, #0
	mov r10, #0
	mov r11, #4
20:
	cmp r9, #0
	beq 21f
	ldr r0, [sp, #56]
	sub r0, r0, r8
	cmp r0, r5
	mov r12, #0
	adc r12, r12, #0
	cmp r12, #0
	beq 23f
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	mov r0, r4
	mov r1, r5
	mov r2, r6
	mov r3, r7
	add lr, sp, #0
	ldr r12, [sp, #72]
	str r12, [lr, #0]
	ldr r12, [sp, #76]
	str r12, [lr, #4]
	ldr r12, [sp, #80]
	str r12, [lr, #8]
	ldr r12, [sp, #84]
	add r12, r12, r8
	str r12, [lr, #12]
	ldr r12, [sp, #88]
	sub r12, r12, r8
	str r12, [lr, #16]
	ldr r12, [sp, #92]
	str r12, [lr, #20]
	ldr r12, [sp, #96]
	str r12, [lr, #24]
	bl {vg_rsa_keygen_candidate_umaal}
	add sp, sp, #32
	ldr r12, [r6, #0]
	cmp r0, #1
	beq 25f
	cmp r0, #0
	beq 27f
	cmp r12, #0
	beq 29f
	add r8, r8, r12
	cmp r0, #3
	beq 211f
	b 212f
211:
	sub r9, r9, #1
212:
	b 210f
29:
	mov r9, #0
	mov r10, #0
	mov r11, #3
	mov r0, r4
	mov lr, r5
	mov r2, #0
213:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 213b
210:
	b 28f
27:
	ldr r0, [sp, #56]
	sub r0, r0, r8
	lsl r1, r5, #15
	add r1, r1, r5
	cmp r0, r1
	beq 214f
	lsl r2, r5, #4
	cmp r0, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 216f
	b 217f
216:
	mov r0, r2
217:
	add r0, r0, r0
	cmp r0, r1
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 218f
	mov r0, r1
218:
	mov r10, r0
	mov r11, #0
	b 215f
214:
	mov r9, #0
	mov r10, #0
	mov r11, #3
	mov r0, r4
	mov lr, r5
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
215:
28:
	b 26f
25:
	add r8, r8, r12
	mov r9, #0
	mov r10, #0
	mov r11, #1
26:
	b 24f
23:
	mov r0, r4
	mov lr, r5
	mov r2, #0
220:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 220b
	ldr r0, [sp, #56]
	sub r0, r0, r8
	lsl r1, r5, #15
	add r1, r1, r5
	cmp r0, r1
	beq 221f
	lsl r2, r5, #4
	cmp r0, r2
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 223f
	b 224f
223:
	mov r0, r2
224:
	add r0, r0, r0
	cmp r0, r1
	mov r3, #0
	adc r3, r3, #0
	cmp r3, #0
	beq 225f
	mov r0, r1
225:
	mov r10, r0
	mov r11, #0
	b 222f
221:
	mov r9, #0
	mov r10, #0
	mov r11, #3
	mov r0, r4
	mov lr, r5
	mov r2, #0
226:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 226b
222:
24:
	b 22f
21:
	mov r9, #0
	mov r10, #0
	mov r11, #3
	mov r0, r4
	mov lr, r5
	mov r2, #0
227:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 227b
22:
	cmp r11, #4
	beq 20b
	ldr r12, [sp, #68]
	mov r0, #0
	lsl r1, r5, #15
	add r1, r1, r5
	str r9, [r12, #0]
	str r0, [r12, #4]
	str r5, [r12, #8]
	str r0, [r12, #12]
	str r1, [r12, #16]
	str r0, [r12, #20]
	str r10, [r12, #24]
	str r0, [r12, #28]
	str r8, [r6, #0]
	str r0, [r6, #4]
	mov r0, r11
	ldr r5, [sp, #4]
	ldr r6, [sp, #8]
	ldr r7, [sp, #12]
	ldr r8, [sp, #16]
	ldr r9, [sp, #20]
	ldr r10, [sp, #24]
	ldr r11, [sp, #28]
	ldr lr, [sp, #36]
	ldr r4, [sp], #40
	bx lr
	.p2align 6

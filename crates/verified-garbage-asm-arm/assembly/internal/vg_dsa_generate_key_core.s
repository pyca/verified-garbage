// The functions of `src/internal/vg_dsa_generate_key_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_generate_key_core:
	sub sp, sp, #112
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
	mov r10, r12
	str r0, [r10, #96]
	str r1, [r10, #100]
	str r2, [r10, #104]
	str r3, [r10, #108]
	mov r0, #0
	str r0, [r10, #36]
	str r0, [r10, #60]
	ldr r0, [r10, #108]
	ldr r1, [r10, #112]
	ldr r2, [r10, #116]
	ldr r3, [r10, #120]
	ldr r4, [r10, #132]
	ldr r5, [r10, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_check_parameters}
	ldr r4, [sp], #32
	cmp r0, #0
	beq 20f
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r2, [r10, #120]
	mov r3, #0
	mov r4, #0
21:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 22f
	b 23f
22:
	cmp r0, #0
	bne 24f
	b 25f
24:
	mov r3, r2
	mov r4, r0
25:
23:
	add r1, r1, #1
	subs r2, r2, #1
	bne 21b
	ldr r1, [r10, #108]
	ldr r0, [r10, #116]
	add r1, r1, r0
	ldr r0, [r10, #120]
	add r1, r1, r0
	sub r1, r1, r3
	str r1, [r10, #48]
	str r3, [r10, #52]
	mov r5, #255
	lsr r0, r4, #7
	cmp r0, #0
	beq 26f
	b 27f
26:
	mov r5, #127
27:
	lsr r0, r4, #6
	cmp r0, #0
	beq 28f
	b 29f
28:
	mov r5, #63
29:
	lsr r0, r4, #5
	cmp r0, #0
	beq 210f
	b 211f
210:
	mov r5, #31
211:
	lsr r0, r4, #4
	cmp r0, #0
	beq 212f
	b 213f
212:
	mov r5, #15
213:
	lsr r0, r4, #3
	cmp r0, #0
	beq 214f
	b 215f
214:
	mov r5, #7
215:
	lsr r0, r4, #2
	cmp r0, #0
	beq 216f
	b 217f
216:
	mov r5, #3
217:
	lsr r0, r4, #1
	cmp r0, #0
	beq 218f
	b 219f
218:
	mov r5, #1
219:
	str r5, [r10, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 220f
	mov r0, #1
	b 221f
220:
	mov r0, #0
221:
	mov r0, #128
	str r0, [r10, #44]
	mov r0, #4
	str r0, [r10, #60]
222:
	ldr r0, [r10, #128]
	ldr r7, [r10, #36]
	sub r0, r0, r7
	ldr r7, [r10, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 223f
	ldr r1, [r10, #124]
	ldr r0, [r10, #36]
	add r1, r1, r0
	ldr r2, [r10, #52]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	sub r4, r4, r2
	ldrb r0, [r1, #0]
	ldr r7, [r10, #56]
	and r0, r0, r7
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 225f
	b 226f
225:
227:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 227b
226:
	ldr r0, [r10, #36]
	ldr r7, [r10, #52]
	add r0, r0, r7
	str r0, [r10, #36]
	add r4, r10, #64
	ldr r0, [r10, #120]
	add r4, r4, r0
	ldr r1, [r10, #48]
	ldr r2, [r10, #52]
	add r1, r1, r2
	mov r3, #0
	mov r6, #0
228:
	sub r4, r4, #1
	sub r1, r1, #1
	ldrb r0, [r4, #0]
	orr r6, r6, r0
	ldrb r5, [r1, #0]
	add r5, r5, r3
	sub r0, r0, r5
	lsr r0, r0, #31
	mov r3, r0
	subs r2, r2, #1
	bne 228b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 229f
	ldr r0, [r10, #44]
	subs r0, r0, #1
	str r0, [r10, #44]
	beq 231f
	b 232f
231:
	str r0, [r10, #60]
232:
	b 230f
229:
	mov r0, #1
	str r0, [r10, #60]
230:
	b 224f
223:
	mov r0, #2
	str r0, [r10, #60]
224:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 222b
	ldr r0, [r10, #60]
	cmp r0, #1
	beq 233f
	b 234f
233:
	ldr r0, [r10, #96]
	ldr r1, [r10, #100]
	ldr r2, [r10, #108]
	ldr r3, [r10, #112]
	ldr r4, [r10, #116]
	add r5, r10, #64
	ldr r6, [r10, #120]
	ldr r7, [r10, #132]
	ldr r8, [r10, #136]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_derive_key_checked}
	ldr r4, [sp], #32
	str r0, [r10, #60]
234:
20:
	ldr r0, [r10, #60]
	cmp r0, #1
	bne 235f
	b 236f
235:
	ldr r1, [r10, #96]
	ldr r2, [r10, #100]
	mov r0, #0
237:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 237b
236:
	mov r0, #0
	str r0, [r10, #64]
	str r0, [r10, #68]
	str r0, [r10, #72]
	str r0, [r10, #76]
	str r0, [r10, #80]
	str r0, [r10, #84]
	str r0, [r10, #88]
	str r0, [r10, #92]
	ldr r4, [r10, #104]
	ldr r0, [r10, #36]
	str r0, [r4, #0]
	mov r0, #0
	str r0, [r4, #4]
	ldr r0, [r10, #60]
	ldr r4, [r10, #0]
	ldr r5, [r10, #4]
	ldr r6, [r10, #8]
	ldr r7, [r10, #12]
	ldr r8, [r10, #16]
	ldr r9, [r10, #20]
	ldr lr, [r10, #28]
	ldr r10, [r10, #24]
	add sp, sp, #112
	bx lr
	.p2align 6

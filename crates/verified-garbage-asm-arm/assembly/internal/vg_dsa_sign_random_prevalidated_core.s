// The functions of `src/internal/vg_dsa_sign_random_prevalidated_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_sign_random_prevalidated_core:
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
	mov r0, #8
	str r0, [r10, #40]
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
20:
	ldrb r0, [r1, #0]
	cmp r3, #0
	beq 21f
	b 22f
21:
	cmp r0, #0
	bne 23f
	b 24f
23:
	mov r3, r2
	mov r4, r0
24:
22:
	add r1, r1, #1
	subs r2, r2, #1
	bne 20b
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
	beq 25f
	b 26f
25:
	mov r5, #127
26:
	lsr r0, r4, #6
	cmp r0, #0
	beq 27f
	b 28f
27:
	mov r5, #63
28:
	lsr r0, r4, #5
	cmp r0, #0
	beq 29f
	b 210f
29:
	mov r5, #31
210:
	lsr r0, r4, #4
	cmp r0, #0
	beq 211f
	b 212f
211:
	mov r5, #15
212:
	lsr r0, r4, #3
	cmp r0, #0
	beq 213f
	b 214f
213:
	mov r5, #7
214:
	lsr r0, r4, #2
	cmp r0, #0
	beq 215f
	b 216f
215:
	mov r5, #3
216:
	lsr r0, r4, #1
	cmp r0, #0
	beq 217f
	b 218f
217:
	mov r5, #1
218:
	str r5, [r10, #56]
	lsr r0, r3, #1
	lsr r7, r4, #1
	orr r0, r0, r7
	cmp r0, #0
	beq 219f
	mov r0, #1
	b 220f
219:
	mov r0, #0
220:
	cmp r0, #0
	beq 221f
223:
	mov r0, #128
	str r0, [r10, #44]
	mov r0, #4
	str r0, [r10, #60]
224:
	ldr r0, [r10, #136]
	ldr r7, [r10, #36]
	sub r0, r0, r7
	ldr r7, [r10, #52]
	subs r0, r0, r7
	mov r0, #0
	adc r0, r0, #0
	cmp r0, #0
	beq 225f
	ldr r1, [r10, #132]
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
	bne 227f
	b 228f
227:
229:
	ldrb r0, [r1, #0]
	strb r0, [r4, #0]
	add r1, r1, #1
	add r4, r4, #1
	subs r2, r2, #1
	bne 229b
228:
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
230:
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
	bne 230b
	mov r0, #0
	sub r0, r0, r6
	orr r0, r0, r6
	lsr r0, r0, #31
	and r3, r3, r0
	cmp r3, #0
	bne 231f
	ldr r0, [r10, #44]
	subs r0, r0, #1
	str r0, [r10, #44]
	beq 233f
	b 234f
233:
	str r0, [r10, #60]
234:
	b 232f
231:
	mov r0, #1
	str r0, [r10, #60]
232:
	b 226f
225:
	mov r0, #2
	str r0, [r10, #60]
226:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 224b
	ldr r0, [r10, #60]
	cmp r0, #1
	beq 235f
	b 236f
235:
	ldr r0, [r10, #96]
	ldr r1, [r10, #100]
	ldr r2, [r10, #108]
	ldr r3, [r10, #112]
	ldr r4, [r10, #116]
	add r5, r10, #64
	ldr r6, [r10, #120]
	ldr r7, [r10, #124]
	ldr r8, [r10, #128]
	ldr r9, [r10, #140]
	ldr r10, [r10, #144]
	push {r4, r5, r6, r7, r8, r9, r10, r11}
	bl {vg_dsa_sign_prevalidated}
	ldr r4, [sp], #32
	add r10, sp, #0
	str r0, [r10, #60]
	cmp r0, #0
	beq 237f
	b 238f
237:
	ldr r0, [r10, #40]
	subs r0, r0, #1
	str r0, [r10, #40]
	bne 239f
	b 240f
239:
	mov r0, #4
	str r0, [r10, #60]
240:
238:
236:
	ldr r0, [r10, #60]
	cmp r0, #4
	beq 223b
	b 222f
221:
	str r0, [r10, #60]
222:
	ldr r0, [r10, #60]
	cmp r0, #1
	bne 241f
	b 242f
241:
	ldr r1, [r10, #96]
	ldr r2, [r10, #100]
	mov r0, #0
243:
	strb r0, [r1, #0]
	add r1, r1, #1
	subs r2, r2, #1
	bne 243b
242:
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

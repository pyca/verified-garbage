// The functions of `src/internal/vg_md5_update_scratch.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_md5_update_scratch:
	ldr r12, [sp, #8]
	str r4, [r12, #64]
	str r5, [r12, #68]
	str r6, [r12, #72]
	str r7, [r12, #76]
	str r8, [r12, #80]
	str r9, [r12, #84]
	str r10, [r12, #88]
	str r11, [r12, #92]
	str lr, [r12, #96]
	mov r3, r12
	and r4, r2, #63
	ldr r5, [sp, #0]
	ldr r6, [sp, #4]
	cmp r6, #0
	beq 20f
21:
	mov r7, #0
	cmp r4, #0
	beq 22f
	mov r8, #64
	sub r8, r8, r4
	lsr r12, r6, #6
	cmp r12, #0
	beq 24f
	b 25f
24:
	add r12, r6, r4
	lsr r12, r12, #6
	cmp r12, #0
	beq 26f
	b 27f
26:
	mov r8, r6
27:
25:
	sub r6, r6, r8
28:
	ldrb r12, [r5, #0]
	add r1, r0, r4
	strb r12, [r1, #16]
	add r5, r5, #1
	add r4, r4, #1
	subs r8, r8, #1
	bne 28b
	cmp r4, #64
	beq 29f
	b 210f
29:
	add r1, r0, #16
	mov r4, #0
	mov r7, #1
210:
	b 23f
22:
	lsr r12, r6, #6
	cmp r12, #0
	beq 211f
	mov r1, r5
	lsr r7, r6, #6
	lsl r12, r7, #6
	add r5, r5, r12
	sub r6, r6, r12
	b 212f
211:
	mov r8, #64
	sub r8, r8, r4
	lsr r12, r6, #6
	cmp r12, #0
	beq 213f
	b 214f
213:
	add r12, r6, r4
	lsr r12, r12, #6
	cmp r12, #0
	beq 215f
	b 216f
215:
	mov r8, r6
216:
214:
	sub r6, r6, r8
217:
	ldrb r12, [r5, #0]
	add r1, r0, r4
	strb r12, [r1, #16]
	add r5, r5, #1
	add r4, r4, #1
	subs r8, r8, #1
	bne 217b
	cmp r4, #64
	beq 218f
	b 219f
218:
	add r1, r0, #16
	mov r4, #0
	mov r7, #1
219:
212:
23:
	cmp r7, #0
	beq 220f
	mov r2, r7
	bl {vg_md5_compress}
220:
	cmp r6, #0
	bne 21b
20:
	ldr r4, [r3, #64]
	ldr r5, [r3, #68]
	ldr r6, [r3, #72]
	ldr r7, [r3, #76]
	ldr r8, [r3, #80]
	ldr r9, [r3, #84]
	ldr r10, [r3, #88]
	ldr r11, [r3, #92]
	ldr lr, [r3, #96]
	bx lr
	.p2align 5

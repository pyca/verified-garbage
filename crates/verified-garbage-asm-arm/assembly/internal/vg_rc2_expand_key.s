// The functions of `src/internal/vg_rc2_expand_key.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc2_expand_key:
	ldr r12, [sp, #0]
	str r8, [r12, #0]
	str r4, [r12, #4]
	str r5, [r12, #8]
	str r6, [r12, #12]
	str r7, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	mov r8, r12
	mov r4, r0
	mov r5, r1
	mov r6, r3
	mov r7, r2
	movw r0, #0
20:
	add lr, r4, r0
	ldrb r12, [lr, #0]
	add lr, r6, r0
	strb r12, [lr, #0]
	add r0, r0, #1
	cmp r0, r5
	bne 20b
	cmp r0, #128
	bne 21f
	b 22f
21:
23:
	add lr, r6, r0
	sub lr, lr, #1
	ldrb r12, [lr, #0]
	sub r9, r0, r5
	add lr, r6, r9
	ldrb r3, [lr, #0]
	add r3, r12, r3
	bl {vg_rc2_pi_lookup}
	add lr, r6, r0
	strb r3, [lr, #0]
	add r0, r0, #1
	cmp r0, #128
	bne 23b
22:
	add r1, r7, #7
	lsr r1, r1, #3
	movw r0, #128
	sub r0, r0, r1
	mov r9, r7
	lsl r9, r9, #29
	lsr r9, r9, #29
	movw r2, #255
	cmp r9, #1
	beq 24f
	b 25f
24:
	movw r2, #1
25:
	cmp r9, #2
	beq 26f
	b 27f
26:
	movw r2, #3
27:
	cmp r9, #3
	beq 28f
	b 29f
28:
	movw r2, #7
29:
	cmp r9, #4
	beq 210f
	b 211f
210:
	movw r2, #15
211:
	cmp r9, #5
	beq 212f
	b 213f
212:
	movw r2, #31
213:
	cmp r9, #6
	beq 214f
	b 215f
214:
	movw r2, #63
215:
	cmp r9, #7
	beq 216f
	b 217f
216:
	movw r2, #127
217:
	add lr, r6, r0
	ldrb r12, [lr, #0]
	and r3, r12, r2
	bl {vg_rc2_pi_lookup}
	add lr, r6, r0
	strb r3, [lr, #0]
	cmp r0, #0
	bne 218f
	b 219f
218:
220:
	sub r0, r0, #1
	add lr, r6, r0
	add lr, lr, #1
	ldrb r12, [lr, #0]
	add r9, r0, r1
	add lr, r6, r9
	ldrb r3, [lr, #0]
	eor r3, r12, r3
	bl {vg_rc2_pi_lookup}
	add lr, r6, r0
	strb r3, [lr, #0]
	cmp r0, #0
	bne 220b
219:
	mov r12, r8
	ldr r8, [r12, #0]
	ldr r4, [r12, #4]
	ldr r5, [r12, #8]
	ldr r6, [r12, #12]
	ldr r7, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	bx lr
	.p2align 6

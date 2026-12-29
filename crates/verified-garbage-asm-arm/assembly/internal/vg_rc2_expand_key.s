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
	add r0, r6, r0
	sub r4, r6, r0
	sub r0, r0, #1
	movw r1, #1
	add r5, r6, #127
	mov r6, r7
	bl {vg_rc2_pi_loop}
	mov r7, r6
	sub r6, r5, #127
22:
	mov r9, r7
	lsl r9, r9, #29
	lsr r9, r9, #29
	movw r2, #255
	cmp r9, #1
	beq 23f
	b 24f
23:
	movw r2, #1
24:
	cmp r9, #2
	beq 25f
	b 26f
25:
	movw r2, #3
26:
	cmp r9, #3
	beq 27f
	b 28f
27:
	movw r2, #7
28:
	cmp r9, #4
	beq 29f
	b 210f
29:
	movw r2, #15
210:
	cmp r9, #5
	beq 211f
	b 212f
211:
	movw r2, #31
212:
	cmp r9, #6
	beq 213f
	b 214f
213:
	movw r2, #63
214:
	cmp r9, #7
	beq 215f
	b 216f
215:
	movw r2, #127
216:
	add r7, r7, #7
	lsr r7, r7, #3
	add r0, r6, #128
	sub r0, r0, r7
	ldrb r12, [r0, #0]
	and r12, r12, r2
	strb r12, [r0, #0]
	mov r5, r0
	movw r1, #0
	movw r4, #:lower16:({VG_RC2_PITABLE}
	movt r4, #:upper16:({VG_RC2_PITABLE}
2:
	add r4, pc
3:
	add r4, r4, #209
	sub r4, r4, r0
	bl {vg_rc2_pi_loop}
	cmp r0, r6
	bne 217f
	b 218f
217:
	add r4, r6, #128
	sub r4, r4, r0
	mvn r1, #0
	mov r5, r6
	bl {vg_rc2_pi_loop}
218:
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

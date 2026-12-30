// The functions of `src/internal/vg_ffdh_generate_parameters_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_parameters_core:
	push {r4, r9, r10, r11, r12, lr}
	ldr r4, [sp, #44]
	str r0, [r4, #40]
	str r2, [r4, #48]
	str r3, [r4, #56]
	ldr r3, [sp, #24]
	str r3, [r4, #64]
	ldr r3, [sp, #28]
	str r3, [r4, #72]
	ldr r3, [sp, #32]
	str r3, [r4, #80]
	ldr r3, [sp, #36]
	str r3, [r4, #88]
	ldr r3, [sp, #40]
	str r3, [r4, #96]
	mov r3, #0
	str r3, [r4, #32]
20:
	ldr r9, [r4, #0]
	ldr r10, [r4, #4]
	orr r9, r9, r10
	cmp r9, #0
	beq 21f
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 23f
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	ldr r0, [r4, #40]
	ldr r1, [r4, #8]
	add r2, r4, #112
	ldr r3, [r4, #56]
	add r12, sp, #0
	ldr r9, [r4, #64]
	str r9, [r12, #0]
	ldr r9, [r4, #72]
	str r9, [r12, #4]
	ldr r9, [r4, #80]
	str r9, [r12, #8]
	ldr r9, [r4, #88]
	str r9, [r12, #12]
	ldr r9, [r4, #96]
	str r9, [r12, #16]
	bl {vg_ffdh_parameter_candidate_sieved}
	add sp, sp, #24
	cmp r0, #1
	beq 25f
	cmp r0, #2
	beq 27f
	ldr r9, [r4, #80]
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 29f
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
211:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 211b
	b 210f
29:
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	lsl r10, r10, #8
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 212f
	b 213f
212:
	mov r9, r10
213:
	add r9, r9, r9
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 214f
	mov r9, r10
214:
	str r9, [r4, #24]
	mov lr, #0
	str lr, [r4, #28]
	str lr, [r4, #104]
210:
	b 28f
27:
	ldr r9, [r4, #112]
	ldr r10, [r4, #32]
	ldr lr, [r4, #72]
	ldr r12, [r4, #80]
	add r10, r10, r9
	add lr, lr, r9
	sub r12, r12, r9
	str r10, [r4, #32]
	str lr, [r4, #72]
	str r12, [r4, #80]
	ldr r9, [r4, #0]
	ldr r10, [r4, #4]
	subs r9, r9, #1
	mov r12, #0
	adc r12, r12, #0
	sub r10, r10, #1
	add r10, r10, r12
	str r9, [r4, #0]
	str r10, [r4, #4]
	mov lr, #4
	str lr, [r4, #104]
28:
	b 26f
25:
	ldr r9, [r4, #112]
	ldr r10, [r4, #32]
	add r10, r10, r9
	str r10, [r4, #32]
	mov r10, #0
	mov lr, #1
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
26:
	b 24f
23:
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
215:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 215b
	ldr r9, [r4, #80]
	ldr r10, [r4, #8]
	lsl r10, r10, #8
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 216f
	b 217f
216:
	mov r9, r10
217:
	add r9, r9, r9
	ldr r10, [r4, #16]
	subs lr, r9, r10
	mov lr, #0
	adc lr, lr, #0
	cmp lr, #0
	beq 218f
	mov r9, r10
218:
	str r9, [r4, #24]
	mov lr, #0
	str lr, [r4, #28]
	str lr, [r4, #104]
24:
	b 22f
21:
	mov r10, #0
	mov lr, #3
	str r10, [r4, #0]
	str r10, [r4, #4]
	str r10, [r4, #24]
	str r10, [r4, #28]
	str lr, [r4, #104]
	ldr r0, [r4, #40]
	ldr lr, [r4, #8]
	mov r2, #0
219:
	strb r2, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 219b
22:
	ldr r9, [r4, #104]
	cmp r9, #4
	beq 20b
	ldr r1, [r4, #48]
	ldr r2, [r4, #32]
	ldr r0, [r4, #104]
	mov r3, #0
	str r2, [r1, #0]
	str r3, [r1, #4]
	ldr r9, [sp, #4]
	ldr r10, [sp, #8]
	ldr lr, [sp, #20]
	ldr r4, [sp], #24
	bx lr
	.p2align 6

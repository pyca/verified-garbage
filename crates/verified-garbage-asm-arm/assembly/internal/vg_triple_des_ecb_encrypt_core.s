// The functions of `src/internal/vg_triple_des_ecb_encrypt_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_ecb_encrypt_core:
	sub sp, sp, #1024
	ldr r12, [sp]
	mov r12, #0
	add r3, sp, #0
	cmp r2, #0
	beq 20f
	str r4, [r3, #320]
	str r5, [r3, #324]
	str r6, [r3, #328]
	str r7, [r3, #332]
	str r8, [r3, #336]
	str r9, [r3, #340]
	str r10, [r3, #344]
	str r11, [r3, #348]
	str lr, [r3, #352]
21:
	lsr r12, r2, #5
	cmp r12, #0
	beq 22f
	mov r12, #32
	b 23f
22:
	mov r12, r2
23:
	add r4, r3, #32
	mov r5, r1
	mov r6, r12
24:
	ldr r7, [r5, #0]
	str r7, [r4, #0]
	ldr r7, [r5, #4]
	str r7, [r4, #128]
	add r5, r5, #8
	add r4, r4, #4
	subs r6, r6, #1
	bne 24b
	str r0, [r3, #304]
	str r1, [r3, #308]
	str r2, [r3, #312]
	str r12, [r3, #316]
	bl {vg_triple_des_transpose}
	bl {vg_triple_des_passes_encrypt}
	bl {vg_triple_des_transpose}
	ldr r0, [r3, #304]
	ldr r1, [r3, #308]
	ldr r2, [r3, #312]
	ldr r12, [r3, #316]
	add r4, r3, #32
	mov r5, r1
	mov r6, r12
25:
	ldr r7, [r4, #0]
	str r7, [r5, #0]
	ldr r7, [r4, #128]
	str r7, [r5, #4]
	add r5, r5, #8
	add r4, r4, #4
	subs r6, r6, #1
	bne 25b
	add r1, r1, r12, lsl #3
	subs r2, r2, r12
	bne 21b
	ldr r4, [r3, #320]
	ldr r5, [r3, #324]
	ldr r6, [r3, #328]
	ldr r7, [r3, #332]
	ldr r8, [r3, #336]
	ldr r9, [r3, #340]
	ldr r10, [r3, #344]
	ldr r11, [r3, #348]
	ldr lr, [r3, #352]
20:
	add sp, sp, #1024
	bx lr
	.p2align 6

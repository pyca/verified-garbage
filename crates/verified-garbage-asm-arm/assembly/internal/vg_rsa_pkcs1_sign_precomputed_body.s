// The functions of `src/internal/vg_rsa_pkcs1_sign_precomputed_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_sign_precomputed_body:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #1120
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	add r0, r12, #72
	ldr r1, [sp, #1188]
	ldr r2, [sp, #1184]
	ldr r3, [sp, #1132]
	ldr r4, [sp, #1192]
	bl {vg_rsa_pkcs1_encode}
	cmp r3, #0
	beq 20f
	add r12, sp, #0
	ldr r0, [sp, #1176]
	str r0, [r12, #0]
	ldr r0, [sp, #1180]
	str r0, [r12, #4]
	add r0, r12, #72
	str r0, [r12, #8]
	ldr r0, [sp, #1132]
	str r0, [r12, #12]
	ldr r0, [sp, #1196]
	str r0, [r12, #16]
	ldr r0, [sp, #1200]
	str r0, [r12, #20]
	ldr r0, [sp, #1204]
	str r0, [r12, #24]
	ldr r0, [sp, #1208]
	str r0, [r12, #28]
	ldr r0, [sp, #1212]
	str r0, [r12, #32]
	ldr r0, [sp, #1216]
	str r0, [r12, #36]
	ldr r0, [sp, #1220]
	str r0, [r12, #40]
	ldr r0, [sp, #1224]
	str r0, [r12, #44]
	ldr r0, [sp, #1228]
	str r0, [r12, #48]
	ldr r0, [sp, #1232]
	str r0, [r12, #52]
	ldr r0, [sp, #1236]
	str r0, [r12, #56]
	ldr r0, [sp, #1240]
	str r0, [r12, #60]
	ldr r0, [sp, #1244]
	str r0, [r12, #64]
	ldr r0, [sp, #1248]
	str r0, [r12, #68]
	ldr r0, [sp, #1120]
	ldr r1, [sp, #1132]
	ldr r2, [sp, #1128]
	ldr r3, [sp, #1132]
	ldr r12, [sp, #1160]
	blx r12
	add r12, sp, #0
	mov r3, r0
	add r0, r12, #72
	ldr lr, [sp, #1132]
	mov r2, #0
22:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 22b
	mov r0, r3
	b 21f
20:
	add r12, sp, #0
	ldr r0, [sp, #1120]
	ldr lr, [sp, #1132]
	mov r2, #0
23:
	ldrb r1, [r0, #0]
	and r1, r1, r2
	strb r1, [r0, #0]
	add r0, r0, #1
	subs lr, lr, #1
	bne 23b
	mov r0, #0
21:
	add sp, sp, #1120
	ldr r4, [sp, #16]
	ldr r5, [sp, #20]
	ldr r6, [sp, #24]
	ldr r7, [sp, #28]
	ldr r8, [sp, #32]
	ldr r9, [sp, #36]
	ldr r10, [sp, #40]
	ldr r11, [sp, #44]
	ldr lr, [sp, #52]
	ldr r12, [sp], #56
	bx lr
	.p2align 6

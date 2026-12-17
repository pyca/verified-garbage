// The functions of `src/internal/vg_rsa_pkcs1_verify_precomputed_body.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_verify_precomputed_body:
	push {r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, lr}
	sub sp, sp, #2080
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr r0, [sp, #2152]
	ldr r1, [sp, #2084]
	sub r0, r0, r1
	cmp r0, #0
	bne 20f
	add r12, sp, #0
	ldr r0, [sp, #2088]
	str r0, [r12, #0]
	ldr r0, [sp, #2092]
	str r0, [r12, #4]
	ldr r0, [sp, #2148]
	str r0, [r12, #8]
	ldr r0, [sp, #2084]
	str r0, [r12, #12]
	ldr r0, [sp, #2156]
	str r0, [r12, #16]
	ldr r0, [sp, #2160]
	str r0, [r12, #20]
	add r0, r12, #32
	ldr r1, [sp, #2084]
	ldr r2, [sp, #2164]
	ldr r3, [sp, #2168]
	ldr r12, [sp, #2120]
	blx r12
	add r12, sp, #0
	str r0, [r12, #24]
	add r0, r12, #1056
	ldr r1, [sp, #2140]
	ldr r2, [sp, #2136]
	ldr r3, [sp, #2084]
	ldr r4, [sp, #2144]
	bl {vg_rsa_pkcs1_encode}
	add r12, sp, #0
	str r3, [r12, #28]
	add r0, r12, #32
	add r1, r12, #1056
	ldr lr, [sp, #2084]
	mov r2, #0
22:
	ldrb r3, [r0, #0]
	ldrb r12, [r1, #0]
	eor r3, r3, r12
	orr r2, r2, r3
	add r0, r0, #1
	add r1, r1, #1
	subs lr, lr, #1
	bne 22b
	add r12, sp, #0
	ldr r0, [sp, #24]
	ldr r3, [sp, #28]
	mov r1, #0
	sub r1, r1, r2
	orr r1, r1, r2
	lsr r1, r1, #31
	mov r2, #1
	sub r1, r2, r1
	and r0, r0, r3
	and r0, r0, r1
	b 21f
20:
	mov r0, #0
21:
	add sp, sp, #2080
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

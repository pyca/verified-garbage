// The functions of `src/scrypt.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_scrypt:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #48]
	str lr, [r12, #0]
	ldr lr, [sp, #52]
	str lr, [r12, #4]
	ldr lr, [sp, #56]
	str lr, [r12, #8]
	ldr lr, [sp, #60]
	str lr, [r12, #12]
	ldr lr, [sp, #64]
	str lr, [r12, #16]
	ldr lr, [sp, #68]
	str lr, [r12, #20]
	ldr lr, [sp, #72]
	str lr, [r12, #24]
	ldr lr, [sp, #76]
	str lr, [r12, #28]
	ldr lr, [sp, #80]
	str lr, [r12, #32]
	ldr lr, [sp, #44]
	ldr r12, [sp, #20]
	str lr, [r12, #0]
	ldr lr, [sp, #0]
	add r12, r12, lr, lsl #7
	add r12, r12, #1920
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	ldr lr, [sp, #20]
	ldr lr, [lr, #0]
	str lr, [r12, #32]
	mov r8, r0
	mov r9, r1
	ldr r6, [sp, #0]
	ldr r7, [sp, #20]
	ldr r4, [sp, #4]
	ldr r12, [sp, #8]
	mov r5, #1
	mov r10, r4
	lsl r12, r12, #7
	mov lr, r7
	push {r5, r10, r12, lr}
	bl {vg_pbkdf2_hmac_sha256_scratch}
	ldr r12, [sp], #16
20:
	mov r0, r4
	mov r1, r6
	ldr r2, [sp, #12]
	ldr r3, [sp, #16]
	mov r12, r7
	add lr, r6, #2
	push {r12, lr}
	bl {vg_scrypt_romix}
	ldr r12, [sp], #8
	add r4, r4, r6, lsl #7
	ldr r12, [sp, #4]
	ldr lr, [sp, #8]
	add r12, r12, lr, lsl #7
	cmp r4, r12
	bne 20b
	mov r0, r8
	mov r1, r9
	ldr r2, [sp, #4]
	ldr r3, [sp, #8]
	lsl r3, r3, #7
	mov r5, #1
	ldr r10, [sp, #28]
	ldr r12, [sp, #32]
	mov lr, r7
	push {r5, r10, r12, lr}
	bl {vg_pbkdf2_hmac_sha256_scratch}
	ldr r12, [sp], #16
	add r12, r7, r6, lsl #7
	add r12, r12, #1920
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	str r2, [r12, #32]
	str r2, [r12, #36]
	add sp, sp, #40
	mov r0, #0
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

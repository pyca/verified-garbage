// The functions of `src/rsa_pkcs1_sig.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_sign_precomputed_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #88]
	str lr, [r12, #0]
	ldr lr, [sp, #92]
	str lr, [r12, #4]
	ldr lr, [sp, #96]
	str lr, [r12, #8]
	ldr lr, [sp, #100]
	str lr, [r12, #12]
	ldr lr, [sp, #104]
	str lr, [r12, #16]
	ldr lr, [sp, #108]
	str lr, [r12, #20]
	ldr lr, [sp, #112]
	str lr, [r12, #24]
	ldr lr, [sp, #116]
	str lr, [r12, #28]
	ldr lr, [sp, #120]
	str lr, [r12, #32]
	ldr lr, [sp, #124]
	str lr, [r12, #36]
	ldr lr, [sp, #128]
	str lr, [r12, #40]
	ldr lr, [sp, #132]
	str lr, [r12, #44]
	ldr lr, [sp, #136]
	str lr, [r12, #48]
	ldr lr, [sp, #140]
	str lr, [r12, #52]
	ldr lr, [sp, #144]
	str lr, [r12, #56]
	ldr lr, [sp, #148]
	str lr, [r12, #60]
	ldr lr, [sp, #152]
	str lr, [r12, #64]
	ldr lr, [sp, #156]
	str lr, [r12, #68]
	ldr lr, [sp, #160]
	str lr, [r12, #72]
	ldr lr, [sp, #84]
	push {r10, lr}
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #88]
	str lr, [r12, #0]
	ldr lr, [sp, #92]
	str lr, [r12, #4]
	ldr lr, [sp, #96]
	str lr, [r12, #8]
	ldr lr, [sp, #100]
	str lr, [r12, #12]
	ldr lr, [sp, #104]
	str lr, [r12, #16]
	ldr lr, [sp, #108]
	str lr, [r12, #20]
	ldr lr, [sp, #112]
	str lr, [r12, #24]
	ldr lr, [sp, #116]
	str lr, [r12, #28]
	ldr lr, [sp, #120]
	str lr, [r12, #32]
	ldr lr, [sp, #124]
	str lr, [r12, #36]
	ldr lr, [sp, #128]
	str lr, [r12, #40]
	ldr lr, [sp, #132]
	str lr, [r12, #44]
	ldr lr, [sp, #136]
	str lr, [r12, #48]
	ldr lr, [sp, #140]
	str lr, [r12, #52]
	ldr lr, [sp, #144]
	str lr, [r12, #56]
	ldr lr, [sp, #148]
	str lr, [r12, #60]
	ldr lr, [sp, #152]
	str lr, [r12, #64]
	ldr lr, [sp, #156]
	str lr, [r12, #68]
	ldr lr, [sp, #160]
	str lr, [r12, #72]
	movw r10, #:lower16:({vg_rsa_private_checked_precomputed_umaal}
	movt r10, #:upper16:({vg_rsa_private_checked_precomputed_umaal}
2:
	add r10, pc
3:
	bl {vg_rsa_pkcs1_sign_precomputed_body}
	add sp, sp, #80
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #4080
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #127
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	sub sp, sp, #672
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #21
21:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 21b
	add sp, sp, #672
	add sp, sp, #4080
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #80
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_pkcs1_verify_precomputed_umaal:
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
	push {r10, lr}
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
	movw r10, #:lower16:({vg_rsa_public_precomputed_checked_umaal}
	movt r10, #:upper16:({vg_rsa_public_precomputed_checked_umaal}
2:
	add r10, pc
3:
	bl {vg_rsa_pkcs1_verify_precomputed_body}
	add sp, sp, #40
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #2288
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #71
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2288
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_pkcs1_recover_precomputed_umaal:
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
	push {r10, lr}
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
	movw r10, #:lower16:({vg_rsa_public_precomputed_checked_umaal}
	movt r10, #:upper16:({vg_rsa_public_precomputed_checked_umaal}
2:
	add r10, pc
3:
	bl {vg_rsa_pkcs1_recover_precomputed_body}
	add sp, sp, #40
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #2288
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #71
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2288
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_pkcs1_sign_precomputed:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #88]
	str lr, [r12, #0]
	ldr lr, [sp, #92]
	str lr, [r12, #4]
	ldr lr, [sp, #96]
	str lr, [r12, #8]
	ldr lr, [sp, #100]
	str lr, [r12, #12]
	ldr lr, [sp, #104]
	str lr, [r12, #16]
	ldr lr, [sp, #108]
	str lr, [r12, #20]
	ldr lr, [sp, #112]
	str lr, [r12, #24]
	ldr lr, [sp, #116]
	str lr, [r12, #28]
	ldr lr, [sp, #120]
	str lr, [r12, #32]
	ldr lr, [sp, #124]
	str lr, [r12, #36]
	ldr lr, [sp, #128]
	str lr, [r12, #40]
	ldr lr, [sp, #132]
	str lr, [r12, #44]
	ldr lr, [sp, #136]
	str lr, [r12, #48]
	ldr lr, [sp, #140]
	str lr, [r12, #52]
	ldr lr, [sp, #144]
	str lr, [r12, #56]
	ldr lr, [sp, #148]
	str lr, [r12, #60]
	ldr lr, [sp, #152]
	str lr, [r12, #64]
	ldr lr, [sp, #156]
	str lr, [r12, #68]
	ldr lr, [sp, #160]
	str lr, [r12, #72]
	ldr lr, [sp, #84]
	push {r10, lr}
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #88]
	str lr, [r12, #0]
	ldr lr, [sp, #92]
	str lr, [r12, #4]
	ldr lr, [sp, #96]
	str lr, [r12, #8]
	ldr lr, [sp, #100]
	str lr, [r12, #12]
	ldr lr, [sp, #104]
	str lr, [r12, #16]
	ldr lr, [sp, #108]
	str lr, [r12, #20]
	ldr lr, [sp, #112]
	str lr, [r12, #24]
	ldr lr, [sp, #116]
	str lr, [r12, #28]
	ldr lr, [sp, #120]
	str lr, [r12, #32]
	ldr lr, [sp, #124]
	str lr, [r12, #36]
	ldr lr, [sp, #128]
	str lr, [r12, #40]
	ldr lr, [sp, #132]
	str lr, [r12, #44]
	ldr lr, [sp, #136]
	str lr, [r12, #48]
	ldr lr, [sp, #140]
	str lr, [r12, #52]
	ldr lr, [sp, #144]
	str lr, [r12, #56]
	ldr lr, [sp, #148]
	str lr, [r12, #60]
	ldr lr, [sp, #152]
	str lr, [r12, #64]
	ldr lr, [sp, #156]
	str lr, [r12, #68]
	ldr lr, [sp, #160]
	str lr, [r12, #72]
	movw r10, #:lower16:({vg_rsa_private_checked_precomputed}
	movt r10, #:upper16:({vg_rsa_private_checked_precomputed}
2:
	add r10, pc
3:
	bl {vg_rsa_pkcs1_sign_precomputed_body}
	add sp, sp, #80
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #4080
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #127
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	sub sp, sp, #672
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #21
21:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 21b
	add sp, sp, #672
	add sp, sp, #4080
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #80
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_pkcs1_verify_precomputed:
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
	push {r10, lr}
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
	movw r10, #:lower16:({vg_rsa_public_precomputed_checked}
	movt r10, #:upper16:({vg_rsa_public_precomputed_checked}
2:
	add r10, pc
3:
	bl {vg_rsa_pkcs1_verify_precomputed_body}
	add sp, sp, #40
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #2288
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #71
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2288
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_pkcs1_recover_precomputed:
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
	push {r10, lr}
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
	movw r10, #:lower16:({vg_rsa_public_precomputed_checked}
	movt r10, #:upper16:({vg_rsa_public_precomputed_checked}
2:
	add r10, pc
3:
	bl {vg_rsa_pkcs1_recover_precomputed_body}
	add sp, sp, #40
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #2288
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #71
20:
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	str r2, [r12, #24]
	str r2, [r12, #28]
	add r12, r12, #32
	subs r3, r3, #1
	bne 20b
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	add sp, sp, #2288
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

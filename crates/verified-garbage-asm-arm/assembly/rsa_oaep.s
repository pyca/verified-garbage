// The functions of `src/rsa_oaep.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_oaep_decrypt_precomputed_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #96
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #104]
	str lr, [r12, #0]
	ldr lr, [sp, #108]
	str lr, [r12, #4]
	ldr lr, [sp, #112]
	str lr, [r12, #8]
	ldr lr, [sp, #116]
	str lr, [r12, #12]
	ldr lr, [sp, #120]
	str lr, [r12, #16]
	ldr lr, [sp, #124]
	str lr, [r12, #20]
	ldr lr, [sp, #128]
	str lr, [r12, #24]
	ldr lr, [sp, #132]
	str lr, [r12, #28]
	ldr lr, [sp, #136]
	str lr, [r12, #32]
	ldr lr, [sp, #140]
	str lr, [r12, #36]
	ldr lr, [sp, #144]
	str lr, [r12, #40]
	ldr lr, [sp, #148]
	str lr, [r12, #44]
	ldr lr, [sp, #152]
	str lr, [r12, #48]
	ldr lr, [sp, #156]
	str lr, [r12, #52]
	ldr lr, [sp, #160]
	str lr, [r12, #56]
	ldr lr, [sp, #164]
	str lr, [r12, #60]
	ldr lr, [sp, #168]
	str lr, [r12, #64]
	ldr lr, [sp, #172]
	str lr, [r12, #68]
	ldr lr, [sp, #176]
	str lr, [r12, #72]
	ldr lr, [sp, #180]
	str lr, [r12, #76]
	ldr lr, [sp, #184]
	str lr, [r12, #80]
	ldr lr, [sp, #188]
	str lr, [r12, #84]
	ldr lr, [sp, #192]
	str lr, [r12, #88]
	ldr lr, [sp, #100]
	push {r10, lr}
	sub sp, sp, #96
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #104]
	str lr, [r12, #0]
	ldr lr, [sp, #108]
	str lr, [r12, #4]
	ldr lr, [sp, #112]
	str lr, [r12, #8]
	ldr lr, [sp, #116]
	str lr, [r12, #12]
	ldr lr, [sp, #120]
	str lr, [r12, #16]
	ldr lr, [sp, #124]
	str lr, [r12, #20]
	ldr lr, [sp, #128]
	str lr, [r12, #24]
	ldr lr, [sp, #132]
	str lr, [r12, #28]
	ldr lr, [sp, #136]
	str lr, [r12, #32]
	ldr lr, [sp, #140]
	str lr, [r12, #36]
	ldr lr, [sp, #144]
	str lr, [r12, #40]
	ldr lr, [sp, #148]
	str lr, [r12, #44]
	ldr lr, [sp, #152]
	str lr, [r12, #48]
	ldr lr, [sp, #156]
	str lr, [r12, #52]
	ldr lr, [sp, #160]
	str lr, [r12, #56]
	ldr lr, [sp, #164]
	str lr, [r12, #60]
	ldr lr, [sp, #168]
	str lr, [r12, #64]
	ldr lr, [sp, #172]
	str lr, [r12, #68]
	ldr lr, [sp, #176]
	str lr, [r12, #72]
	ldr lr, [sp, #180]
	str lr, [r12, #76]
	ldr lr, [sp, #184]
	str lr, [r12, #80]
	ldr lr, [sp, #188]
	str lr, [r12, #84]
	ldr lr, [sp, #192]
	str lr, [r12, #88]
	movw r10, #:lower16:({vg_rsa_private_checked_precomputed_umaal}
	movt r10, #:upper16:({vg_rsa_private_checked_precomputed_umaal}
2:
	add r10, pc
3:
	bl {vg_rsa_oaep_decrypt_precomputed_body}
	add sp, sp, #96
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #3776
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #118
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
	add sp, sp, #3776
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #96
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_oaep_encrypt_precomputed_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #64]
	str lr, [r12, #0]
	ldr lr, [sp, #68]
	str lr, [r12, #4]
	ldr lr, [sp, #72]
	str lr, [r12, #8]
	ldr lr, [sp, #76]
	str lr, [r12, #12]
	ldr lr, [sp, #80]
	str lr, [r12, #16]
	ldr lr, [sp, #84]
	str lr, [r12, #20]
	ldr lr, [sp, #88]
	str lr, [r12, #24]
	ldr lr, [sp, #92]
	str lr, [r12, #28]
	ldr lr, [sp, #96]
	str lr, [r12, #32]
	ldr lr, [sp, #100]
	str lr, [r12, #36]
	ldr lr, [sp, #104]
	str lr, [r12, #40]
	ldr lr, [sp, #108]
	str lr, [r12, #44]
	ldr lr, [sp, #112]
	str lr, [r12, #48]
	ldr lr, [sp, #116]
	str lr, [r12, #52]
	ldr lr, [sp, #60]
	push {r10, lr}
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #64]
	str lr, [r12, #0]
	ldr lr, [sp, #68]
	str lr, [r12, #4]
	ldr lr, [sp, #72]
	str lr, [r12, #8]
	ldr lr, [sp, #76]
	str lr, [r12, #12]
	ldr lr, [sp, #80]
	str lr, [r12, #16]
	ldr lr, [sp, #84]
	str lr, [r12, #20]
	ldr lr, [sp, #88]
	str lr, [r12, #24]
	ldr lr, [sp, #92]
	str lr, [r12, #28]
	ldr lr, [sp, #96]
	str lr, [r12, #32]
	ldr lr, [sp, #100]
	str lr, [r12, #36]
	ldr lr, [sp, #104]
	str lr, [r12, #40]
	ldr lr, [sp, #108]
	str lr, [r12, #44]
	ldr lr, [sp, #112]
	str lr, [r12, #48]
	ldr lr, [sp, #116]
	str lr, [r12, #52]
	movw r10, #:lower16:({vg_rsa_public_precomputed_checked_umaal}
	movt r10, #:upper16:({vg_rsa_public_precomputed_checked_umaal}
2:
	add r10, pc
3:
	bl {vg_rsa_oaep_encrypt_precomputed_body}
	add sp, sp, #56
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #352
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #11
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
	add sp, sp, #352
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #56
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_oaep_decrypt_precomputed:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #96
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #104]
	str lr, [r12, #0]
	ldr lr, [sp, #108]
	str lr, [r12, #4]
	ldr lr, [sp, #112]
	str lr, [r12, #8]
	ldr lr, [sp, #116]
	str lr, [r12, #12]
	ldr lr, [sp, #120]
	str lr, [r12, #16]
	ldr lr, [sp, #124]
	str lr, [r12, #20]
	ldr lr, [sp, #128]
	str lr, [r12, #24]
	ldr lr, [sp, #132]
	str lr, [r12, #28]
	ldr lr, [sp, #136]
	str lr, [r12, #32]
	ldr lr, [sp, #140]
	str lr, [r12, #36]
	ldr lr, [sp, #144]
	str lr, [r12, #40]
	ldr lr, [sp, #148]
	str lr, [r12, #44]
	ldr lr, [sp, #152]
	str lr, [r12, #48]
	ldr lr, [sp, #156]
	str lr, [r12, #52]
	ldr lr, [sp, #160]
	str lr, [r12, #56]
	ldr lr, [sp, #164]
	str lr, [r12, #60]
	ldr lr, [sp, #168]
	str lr, [r12, #64]
	ldr lr, [sp, #172]
	str lr, [r12, #68]
	ldr lr, [sp, #176]
	str lr, [r12, #72]
	ldr lr, [sp, #180]
	str lr, [r12, #76]
	ldr lr, [sp, #184]
	str lr, [r12, #80]
	ldr lr, [sp, #188]
	str lr, [r12, #84]
	ldr lr, [sp, #192]
	str lr, [r12, #88]
	ldr lr, [sp, #100]
	push {r10, lr}
	sub sp, sp, #96
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #104]
	str lr, [r12, #0]
	ldr lr, [sp, #108]
	str lr, [r12, #4]
	ldr lr, [sp, #112]
	str lr, [r12, #8]
	ldr lr, [sp, #116]
	str lr, [r12, #12]
	ldr lr, [sp, #120]
	str lr, [r12, #16]
	ldr lr, [sp, #124]
	str lr, [r12, #20]
	ldr lr, [sp, #128]
	str lr, [r12, #24]
	ldr lr, [sp, #132]
	str lr, [r12, #28]
	ldr lr, [sp, #136]
	str lr, [r12, #32]
	ldr lr, [sp, #140]
	str lr, [r12, #36]
	ldr lr, [sp, #144]
	str lr, [r12, #40]
	ldr lr, [sp, #148]
	str lr, [r12, #44]
	ldr lr, [sp, #152]
	str lr, [r12, #48]
	ldr lr, [sp, #156]
	str lr, [r12, #52]
	ldr lr, [sp, #160]
	str lr, [r12, #56]
	ldr lr, [sp, #164]
	str lr, [r12, #60]
	ldr lr, [sp, #168]
	str lr, [r12, #64]
	ldr lr, [sp, #172]
	str lr, [r12, #68]
	ldr lr, [sp, #176]
	str lr, [r12, #72]
	ldr lr, [sp, #180]
	str lr, [r12, #76]
	ldr lr, [sp, #184]
	str lr, [r12, #80]
	ldr lr, [sp, #188]
	str lr, [r12, #84]
	ldr lr, [sp, #192]
	str lr, [r12, #88]
	movw r10, #:lower16:({vg_rsa_private_checked_precomputed}
	movt r10, #:upper16:({vg_rsa_private_checked_precomputed}
2:
	add r10, pc
3:
	bl {vg_rsa_oaep_decrypt_precomputed_body}
	add sp, sp, #96
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #3776
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #118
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
	add sp, sp, #3776
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #96
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_rsa_oaep_encrypt_precomputed:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #64]
	str lr, [r12, #0]
	ldr lr, [sp, #68]
	str lr, [r12, #4]
	ldr lr, [sp, #72]
	str lr, [r12, #8]
	ldr lr, [sp, #76]
	str lr, [r12, #12]
	ldr lr, [sp, #80]
	str lr, [r12, #16]
	ldr lr, [sp, #84]
	str lr, [r12, #20]
	ldr lr, [sp, #88]
	str lr, [r12, #24]
	ldr lr, [sp, #92]
	str lr, [r12, #28]
	ldr lr, [sp, #96]
	str lr, [r12, #32]
	ldr lr, [sp, #100]
	str lr, [r12, #36]
	ldr lr, [sp, #104]
	str lr, [r12, #40]
	ldr lr, [sp, #108]
	str lr, [r12, #44]
	ldr lr, [sp, #112]
	str lr, [r12, #48]
	ldr lr, [sp, #116]
	str lr, [r12, #52]
	ldr lr, [sp, #60]
	push {r10, lr}
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #64]
	str lr, [r12, #0]
	ldr lr, [sp, #68]
	str lr, [r12, #4]
	ldr lr, [sp, #72]
	str lr, [r12, #8]
	ldr lr, [sp, #76]
	str lr, [r12, #12]
	ldr lr, [sp, #80]
	str lr, [r12, #16]
	ldr lr, [sp, #84]
	str lr, [r12, #20]
	ldr lr, [sp, #88]
	str lr, [r12, #24]
	ldr lr, [sp, #92]
	str lr, [r12, #28]
	ldr lr, [sp, #96]
	str lr, [r12, #32]
	ldr lr, [sp, #100]
	str lr, [r12, #36]
	ldr lr, [sp, #104]
	str lr, [r12, #40]
	ldr lr, [sp, #108]
	str lr, [r12, #44]
	ldr lr, [sp, #112]
	str lr, [r12, #48]
	ldr lr, [sp, #116]
	str lr, [r12, #52]
	movw r10, #:lower16:({vg_rsa_public_precomputed_checked}
	movt r10, #:upper16:({vg_rsa_public_precomputed_checked}
2:
	add r10, pc
3:
	bl {vg_rsa_oaep_encrypt_precomputed_body}
	add sp, sp, #56
	ldr lr, [sp, #4]
	ldr r10, [sp], #8
	sub sp, sp, #352
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #11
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
	add sp, sp, #352
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #56
	ldr r11, [sp], #8
	bx lr
	.p2align 6

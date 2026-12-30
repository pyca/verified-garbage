// The functions of `src/ffdh.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_precompute_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	bl {vg_ffdh_generate_key_precompute_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #200
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	add sp, sp, #200
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_key_search_cached_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #48
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #56]
	str lr, [r12, #0]
	ldr lr, [sp, #60]
	str lr, [r12, #4]
	ldr lr, [sp, #64]
	str lr, [r12, #8]
	ldr lr, [sp, #68]
	str lr, [r12, #12]
	ldr lr, [sp, #72]
	str lr, [r12, #16]
	ldr lr, [sp, #76]
	str lr, [r12, #20]
	ldr lr, [sp, #80]
	str lr, [r12, #24]
	ldr lr, [sp, #84]
	str lr, [r12, #28]
	ldr lr, [sp, #88]
	str lr, [r12, #32]
	ldr lr, [sp, #92]
	str lr, [r12, #36]
	ldr lr, [sp, #96]
	str lr, [r12, #40]
	ldr lr, [sp, #52]
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #52]
	ldr lr, [sp, #56]
	str lr, [r12, #0]
	ldr lr, [sp, #60]
	str lr, [r12, #4]
	ldr lr, [sp, #64]
	str lr, [r12, #8]
	ldr lr, [sp, #68]
	str lr, [r12, #12]
	ldr lr, [sp, #72]
	str lr, [r12, #16]
	ldr lr, [sp, #76]
	str lr, [r12, #20]
	ldr lr, [sp, #80]
	str lr, [r12, #24]
	ldr lr, [sp, #84]
	str lr, [r12, #28]
	ldr lr, [sp, #88]
	str lr, [r12, #32]
	ldr lr, [sp, #92]
	str lr, [r12, #36]
	ldr lr, [sp, #96]
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	bl {vg_ffdh_generate_key_search_cached_core}
	ldr lr, [sp, #52]
	add sp, sp, #56
	sub sp, sp, #296
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #9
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
	add sp, sp, #296
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #48
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_key_precompute:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	bl {vg_ffdh_generate_key_precompute_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #200
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	add sp, sp, #200
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_key_search_cached:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #48
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #56]
	str lr, [r12, #0]
	ldr lr, [sp, #60]
	str lr, [r12, #4]
	ldr lr, [sp, #64]
	str lr, [r12, #8]
	ldr lr, [sp, #68]
	str lr, [r12, #12]
	ldr lr, [sp, #72]
	str lr, [r12, #16]
	ldr lr, [sp, #76]
	str lr, [r12, #20]
	ldr lr, [sp, #80]
	str lr, [r12, #24]
	ldr lr, [sp, #84]
	str lr, [r12, #28]
	ldr lr, [sp, #88]
	str lr, [r12, #32]
	ldr lr, [sp, #92]
	str lr, [r12, #36]
	ldr lr, [sp, #96]
	str lr, [r12, #40]
	ldr lr, [sp, #52]
	sub sp, sp, #56
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #52]
	ldr lr, [sp, #56]
	str lr, [r12, #0]
	ldr lr, [sp, #60]
	str lr, [r12, #4]
	ldr lr, [sp, #64]
	str lr, [r12, #8]
	ldr lr, [sp, #68]
	str lr, [r12, #12]
	ldr lr, [sp, #72]
	str lr, [r12, #16]
	ldr lr, [sp, #76]
	str lr, [r12, #20]
	ldr lr, [sp, #80]
	str lr, [r12, #24]
	ldr lr, [sp, #84]
	str lr, [r12, #28]
	ldr lr, [sp, #88]
	str lr, [r12, #32]
	ldr lr, [sp, #92]
	str lr, [r12, #36]
	ldr lr, [sp, #96]
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	bl {vg_ffdh_generate_key_search_cached_core}
	ldr lr, [sp, #52]
	add sp, sp, #56
	sub sp, sp, #296
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #9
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
	add sp, sp, #296
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #48
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_derive_public_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #28]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_rsa_window_exp_umaal}
	movt lr, #:upper16:({vg_rsa_window_exp_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_ffdh_derive_public_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #216
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #216
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_derive_public:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #28]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_rsa_window_exp}
	movt lr, #:upper16:({vg_rsa_window_exp}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_ffdh_derive_public_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #216
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #216
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_domain_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_rsa_window_exp_umaal}
	movt lr, #:upper16:({vg_rsa_window_exp_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	bl {vg_ffdh_check_domain_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #200
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	add sp, sp, #200
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_private_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #28]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_rsa_window_exp_umaal}
	movt lr, #:upper16:({vg_rsa_window_exp_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_ffdh_check_private_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #216
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #216
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_public_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_window_exp_umaal}
	movt lr, #:upper16:({vg_rsa_window_exp_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	bl {vg_ffdh_check_public_core}
	ldr lr, [sp, #28]
	add sp, sp, #32
	sub sp, sp, #208
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	add sp, sp, #208
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_domain:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #12]
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_rsa_window_exp}
	movt lr, #:upper16:({vg_rsa_window_exp}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	bl {vg_ffdh_check_domain_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #200
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	add sp, sp, #200
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_private:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #28]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_rsa_window_exp}
	movt lr, #:upper16:({vg_rsa_window_exp}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_ffdh_check_private_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #216
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #216
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_check_public:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #16
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #24]
	str lr, [r12, #0]
	ldr lr, [sp, #28]
	str lr, [r12, #4]
	ldr lr, [sp, #32]
	str lr, [r12, #8]
	ldr lr, [sp, #20]
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_rsa_window_exp}
	movt lr, #:upper16:({vg_rsa_window_exp}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	bl {vg_ffdh_check_public_core}
	ldr lr, [sp, #28]
	add sp, sp, #32
	sub sp, sp, #208
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #6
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
	add sp, sp, #208
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_exchange_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	ldr lr, [sp, #64]
	str lr, [r12, #24]
	ldr lr, [sp, #36]
	sub sp, sp, #48
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #44]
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
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #32]
	movw lr, #:lower16:({vg_rsa_window_exp_umaal}
	movt lr, #:upper16:({vg_rsa_window_exp_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #36]
	bl {vg_ffdh_exchange_core}
	ldr lr, [sp, #44]
	add sp, sp, #48
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #7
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
	add sp, sp, #224
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #32
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_exchange:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	ldr lr, [sp, #64]
	str lr, [r12, #24]
	ldr lr, [sp, #36]
	sub sp, sp, #48
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #44]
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
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #32]
	movw lr, #:lower16:({vg_rsa_window_exp}
	movt lr, #:upper16:({vg_rsa_window_exp}
2:
	add lr, pc
3:
	str lr, [r12, #36]
	bl {vg_ffdh_exchange_core}
	ldr lr, [sp, #44]
	add sp, sp, #48
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #7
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
	add sp, sp, #224
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #32
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_key_generation_init:
	mov r12, #0
	movw r3, #64
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	beq 20f
	mov r12, #0
	movw r3, #1025
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	bne 22f
	mov r3, #128
	mov r12, #0
	str r3, [r0, #0]
	str r12, [r0, #4]
	str r3, [r0, #8]
	str r12, [r0, #12]
	str r1, [r0, #16]
	str r12, [r0, #20]
	str r1, [r0, #24]
	str r12, [r0, #28]
	mov r0, #1
	b 23f
22:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
23:
	b 21f
20:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_ffdh_parameter_generation_init:
	mov r12, #0
	movw r3, #512
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	beq 20f
	mov r12, #0
	movw r3, #8193
	cmp r1, r3
	adc r3, r12, #0
	cmp r3, #0
	bne 22f
	cmp r2, #2
	beq 24f
	cmp r2, #5
	beq 26f
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
	b 27f
26:
	mul r3, r1, r1
	lsr r12, r3, #26
	lsl r3, r3, #6
	str r3, [r0, #0]
	str r12, [r0, #4]
	mov r2, #0
	add r3, r1, #7
	lsr r3, r3, #3
	str r3, [r0, #8]
	str r2, [r0, #12]
	add r12, r3, r3, lsl #15
	str r12, [r0, #16]
	str r2, [r0, #20]
	lsl r12, r3, #9
	str r12, [r0, #24]
	str r2, [r0, #28]
	mov r0, #1
27:
	b 25f
24:
	mul r3, r1, r1
	lsr r12, r3, #26
	lsl r3, r3, #6
	str r3, [r0, #0]
	str r12, [r0, #4]
	mov r2, #0
	add r3, r1, #7
	lsr r3, r3, #3
	str r3, [r0, #8]
	str r2, [r0, #12]
	add r12, r3, r3, lsl #15
	str r12, [r0, #16]
	str r2, [r0, #20]
	lsl r12, r3, #9
	str r12, [r0, #24]
	str r2, [r0, #28]
	mov r0, #1
25:
	b 23f
22:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
23:
	b 21f
20:
	mov r3, #0
	str r3, [r0, #0]
	str r3, [r0, #4]
	str r3, [r0, #8]
	str r3, [r0, #12]
	str r3, [r0, #16]
	str r3, [r0, #20]
	str r3, [r0, #24]
	str r3, [r0, #28]
	mov r0, #0
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_ffdh_generate_parameters_umaal:
	.p2align 5
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #52]
	str lr, [r12, #20]
	ldr lr, [sp, #28]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_miller_rabin_round_umaal}
	movt lr, #:upper16:({vg_miller_rabin_round_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_ffdh_generate_parameters_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #320
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #10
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
	add sp, sp, #320
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ffdh_generate_parameters:
	.p2align 5
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	ldr lr, [sp, #36]
	str lr, [r12, #4]
	ldr lr, [sp, #40]
	str lr, [r12, #8]
	ldr lr, [sp, #44]
	str lr, [r12, #12]
	ldr lr, [sp, #48]
	str lr, [r12, #16]
	ldr lr, [sp, #52]
	str lr, [r12, #20]
	ldr lr, [sp, #28]
	sub sp, sp, #40
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #36]
	ldr lr, [sp, #40]
	str lr, [r12, #0]
	ldr lr, [sp, #44]
	str lr, [r12, #4]
	ldr lr, [sp, #48]
	str lr, [r12, #8]
	ldr lr, [sp, #52]
	str lr, [r12, #12]
	ldr lr, [sp, #56]
	str lr, [r12, #16]
	ldr lr, [sp, #60]
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_miller_rabin_round}
	movt lr, #:upper16:({vg_miller_rabin_round}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	bl {vg_ffdh_generate_parameters_core}
	ldr lr, [sp, #36]
	add sp, sp, #40
	sub sp, sp, #320
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #10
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
	add sp, sp, #320
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

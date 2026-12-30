// The functions of `src/dsa.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_init:
	cmp r1, #128
	beq 20f
	cmp r1, #256
	beq 22f
	cmp r1, #384
	beq 24f
	mov r12, #0
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	str r12, [r0, #16]
	str r12, [r0, #20]
	str r12, [r0, #24]
	str r12, [r0, #28]
	mov r0, #0
	b 25f
24:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
25:
	b 23f
22:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
23:
	b 21f
20:
	mov r12, #0
	str r12, [r0, #4]
	str r12, [r0, #12]
	str r12, [r0, #20]
	str r12, [r0, #28]
	str r1, [r0, #8]
	lsl r12, r1, #15
	add r12, r12, r1
	str r12, [r0, #16]
	lsl r12, r1, #9
	str r12, [r0, #24]
	movw r12, #4096
	str r12, [r0, #0]
	mov r0, #1
21:
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	bx lr
	.p2align 6

vg_dsa_sign_random_prevalidated_umaal:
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
	sub sp, sp, #104
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #100]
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
	movw lr, #:lower16:({vg_dsa_context_16_umaal}
	movt lr, #:upper16:({vg_dsa_context_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_dsa_context_32_umaal}
	movt lr, #:upper16:({vg_dsa_context_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	movw lr, #:lower16:({vg_dsa_context_48_umaal}
	movt lr, #:upper16:({vg_dsa_context_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #48]
	movw lr, #:lower16:({vg_dsa_pow_table_16_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #52]
	movw lr, #:lower16:({vg_dsa_pow_table_32_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #56]
	movw lr, #:lower16:({vg_dsa_pow_table_48_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #60]
	movw lr, #:lower16:({vg_dsa_windows_16_umaal}
	movt lr, #:upper16:({vg_dsa_windows_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #64]
	movw lr, #:lower16:({vg_dsa_windows_32_umaal}
	movt lr, #:upper16:({vg_dsa_windows_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #68]
	movw lr, #:lower16:({vg_dsa_windows_48_umaal}
	movt lr, #:upper16:({vg_dsa_windows_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #72]
	movw lr, #:lower16:({vg_dsa_mulmod_3_umaal}
	movt lr, #:upper16:({vg_dsa_mulmod_3_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #76]
	movw lr, #:lower16:({vg_dsa_mulmod_4_umaal}
	movt lr, #:upper16:({vg_dsa_mulmod_4_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #80]
	movw lr, #:lower16:({vg_dsa_pow_3_5_umaal}
	movt lr, #:upper16:({vg_dsa_pow_3_5_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #84]
	movw lr, #:lower16:({vg_dsa_pow_4_7_umaal}
	movt lr, #:upper16:({vg_dsa_pow_4_7_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #88]
	movw lr, #:lower16:({vg_dsa_pow_4_8_umaal}
	movt lr, #:upper16:({vg_dsa_pow_4_8_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #92]
	bl {vg_dsa_sign_random_prevalidated_core}
	ldr lr, [sp, #100]
	add sp, sp, #104
	sub sp, sp, #248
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
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #248
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_validate_private_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #220]
	ldr lr, [sp, #224]
	str lr, [r12, #0]
	ldr lr, [sp, #228]
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_dsa_context_16_umaal}
	movt lr, #:upper16:({vg_dsa_context_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #184]
	movw lr, #:lower16:({vg_dsa_context_32_umaal}
	movt lr, #:upper16:({vg_dsa_context_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #188]
	movw lr, #:lower16:({vg_dsa_context_48_umaal}
	movt lr, #:upper16:({vg_dsa_context_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #192]
	movw lr, #:lower16:({vg_dsa_pow_table_16_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #196]
	movw lr, #:lower16:({vg_dsa_pow_table_32_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #200]
	movw lr, #:lower16:({vg_dsa_pow_table_48_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #204]
	movw lr, #:lower16:({vg_dsa_windows_16_umaal}
	movt lr, #:upper16:({vg_dsa_windows_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #208]
	movw lr, #:lower16:({vg_dsa_windows_32_umaal}
	movt lr, #:upper16:({vg_dsa_windows_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #212]
	movw lr, #:lower16:({vg_dsa_windows_48_umaal}
	movt lr, #:upper16:({vg_dsa_windows_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #216]
	bl {vg_dsa_validate_private_key_core}
	ldr lr, [sp, #220]
	add sp, sp, #224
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_derive_key_umaal:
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
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #220]
	ldr lr, [sp, #224]
	str lr, [r12, #0]
	ldr lr, [sp, #228]
	str lr, [r12, #4]
	ldr lr, [sp, #232]
	str lr, [r12, #8]
	ldr lr, [sp, #236]
	str lr, [r12, #12]
	ldr lr, [sp, #240]
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_dsa_context_16_umaal}
	movt lr, #:upper16:({vg_dsa_context_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #184]
	movw lr, #:lower16:({vg_dsa_context_32_umaal}
	movt lr, #:upper16:({vg_dsa_context_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #188]
	movw lr, #:lower16:({vg_dsa_context_48_umaal}
	movt lr, #:upper16:({vg_dsa_context_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #192]
	movw lr, #:lower16:({vg_dsa_pow_table_16_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #196]
	movw lr, #:lower16:({vg_dsa_pow_table_32_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #200]
	movw lr, #:lower16:({vg_dsa_pow_table_48_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #204]
	movw lr, #:lower16:({vg_dsa_windows_16_umaal}
	movt lr, #:upper16:({vg_dsa_windows_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #208]
	movw lr, #:lower16:({vg_dsa_windows_32_umaal}
	movt lr, #:upper16:({vg_dsa_windows_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #212]
	movw lr, #:lower16:({vg_dsa_windows_48_umaal}
	movt lr, #:upper16:({vg_dsa_windows_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #216]
	bl {vg_dsa_derive_key_core}
	ldr lr, [sp, #220]
	add sp, sp, #224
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
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_generate_key_umaal:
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
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #76]
	ldr lr, [sp, #80]
	str lr, [r12, #0]
	ldr lr, [sp, #84]
	str lr, [r12, #4]
	ldr lr, [sp, #88]
	str lr, [r12, #8]
	ldr lr, [sp, #92]
	str lr, [r12, #12]
	ldr lr, [sp, #96]
	str lr, [r12, #16]
	ldr lr, [sp, #100]
	str lr, [r12, #20]
	ldr lr, [sp, #104]
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_dsa_context_16_umaal}
	movt lr, #:upper16:({vg_dsa_context_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_dsa_context_32_umaal}
	movt lr, #:upper16:({vg_dsa_context_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	movw lr, #:lower16:({vg_dsa_context_48_umaal}
	movt lr, #:upper16:({vg_dsa_context_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #48]
	movw lr, #:lower16:({vg_dsa_pow_table_16_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #52]
	movw lr, #:lower16:({vg_dsa_pow_table_32_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #56]
	movw lr, #:lower16:({vg_dsa_pow_table_48_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #60]
	movw lr, #:lower16:({vg_dsa_windows_16_umaal}
	movt lr, #:upper16:({vg_dsa_windows_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #64]
	movw lr, #:lower16:({vg_dsa_windows_32_umaal}
	movt lr, #:upper16:({vg_dsa_windows_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #68]
	movw lr, #:lower16:({vg_dsa_windows_48_umaal}
	movt lr, #:upper16:({vg_dsa_windows_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #72]
	bl {vg_dsa_generate_key_core}
	ldr lr, [sp, #76]
	add sp, sp, #80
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

vg_dsa_validate_public_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #220]
	ldr lr, [sp, #224]
	str lr, [r12, #0]
	ldr lr, [sp, #228]
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_dsa_context_16_umaal}
	movt lr, #:upper16:({vg_dsa_context_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #184]
	movw lr, #:lower16:({vg_dsa_context_32_umaal}
	movt lr, #:upper16:({vg_dsa_context_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #188]
	movw lr, #:lower16:({vg_dsa_context_48_umaal}
	movt lr, #:upper16:({vg_dsa_context_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #192]
	movw lr, #:lower16:({vg_dsa_pow_table_16_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #196]
	movw lr, #:lower16:({vg_dsa_pow_table_32_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #200]
	movw lr, #:lower16:({vg_dsa_pow_table_48_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #204]
	movw lr, #:lower16:({vg_dsa_windows_16_umaal}
	movt lr, #:upper16:({vg_dsa_windows_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #208]
	movw lr, #:lower16:({vg_dsa_windows_32_umaal}
	movt lr, #:upper16:({vg_dsa_windows_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #212]
	movw lr, #:lower16:({vg_dsa_windows_48_umaal}
	movt lr, #:upper16:({vg_dsa_windows_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #216]
	bl {vg_dsa_validate_public_key_core}
	ldr lr, [sp, #220]
	add sp, sp, #224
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_verify_prevalidated_umaal:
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
	ldr r12, [sp, #16]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #156]
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #84]
	ldr r4, [sp, #8]
	str r4, [r12, #92]
	ldr r4, [sp, #12]
	str r4, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
227:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
235:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
238:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
242:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r10
	movw lr, #48
243:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 243b
	mov r10, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r10
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
244:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
246:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 247f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
252:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
254:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
261:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 261b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
262:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 262b
	ldr r10, [r12, #76]
	movw r8, #380
	add r8, r10, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
265:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	ldr r10, [r12, #72]
	movw r8, #380
	add r8, r10, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
269:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48_umaal}
	mov r12, r4
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 270b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 271b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #4960
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 272b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 273b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 274b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #5352
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
275:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 275b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
276:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 276b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
277:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 277b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #6528
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
278:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 278b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
279:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 279b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
280:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 280b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #5744
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
281:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 281b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
282:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 282b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
283:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 283b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #6136
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
284:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 284b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
285:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 285b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
286:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 286b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #6920
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
287:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 287b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
288:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 288b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
289:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 289b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #7312
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 290b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
291:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 291b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
292:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 292b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #7704
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
293:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 293b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
294:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 294b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
295:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 295b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #8096
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
296:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 296b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
297:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 297b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
298:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 298b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #8488
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
299:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 299b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2100:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2100b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2101:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2101b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #8880
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2102b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2103:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2103b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2104:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2104b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #9272
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2105:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2105b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2106b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2107:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2107b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #9664
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2108b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2109b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2110b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #10056
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2111b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2112b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2113b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #10448
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2114b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2115b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2116b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw lr, #10840
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2117b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #4960
	add r10, r12, r10
	movw r9, #5344
	add r9, r12, r9
2118:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2118b
	movw lr, #128
2119:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2120:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2120b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2121:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2122:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2122b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2123:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2123b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2121b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2124:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2124b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2125:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2125b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2126:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2126b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2127:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2128:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2128b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2129:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2129b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2127b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2130:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2130b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2131:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2131b
	movw r1, #11624
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #4568
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	movw r10, #4960
	add r10, r12, r10
	mov r0, #0
2132:
	eor r3, r2, r0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2133:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r5, r5, r7
	and r5, r5, r3
	eor r7, r7, r5
	str r7, [r8, #0]
	add r10, r10, #4
	add r8, r8, #4
	cmp r8, r9
	bne 2133b
	add r10, r10, #8
	add r0, r0, #1
	cmp r0, #16
	bne 2132b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #1816
	add r9, r12, r9
	mov r7, #0
2134:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2134b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2135:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2136:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2136b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2137:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2137b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2135b
	mov r3, #1
	mov r2, #1
	movw r10, #1424
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2138:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2138b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1424
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1808
	add r9, r12, r9
2139:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2139b
	subs lr, lr, #1
	bne 2119b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
2140:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2140b
	mov r0, r12
	bl {vg_dsa_mul_48_umaal}
	mov r12, r0
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r10, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2141:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2141b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2142:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2142b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #384
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2143:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2143b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 248f
247:
	mov r0, #0
248:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2144f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2146:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2146b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2147:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2147b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2148:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2148b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2149:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2149b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2150:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2150b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2151:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2151b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2152:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2152b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2153:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2154:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2155:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2156:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2156b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2157:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2157b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2158:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2158b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2159:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2161:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2161b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2162:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2162b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2163:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2165:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2166:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r10
	mov r10, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r10
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2167:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2168:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2169:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2145f
2144:
	mov r0, #0
2145:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2170f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_296}
	mov r0, r12
	bl {vg_dsa_range_28_264_s}
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2172:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2173:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2174:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2175:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2175b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2176:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2176b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2177:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2177b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2179:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2179b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2180:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2181:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2183:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2185:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2186:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2187:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2188:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2189:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2189b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2190:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2191:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2192:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2192b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32_umaal}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32_umaal}
	mov r12, r10
	movw lr, #16
2193:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 2193b
	mov r10, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8_umaal}
	mov r12, r10
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2194:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2195:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2196:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	mov r0, r12
	bl {vg_dsa_equal_28_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2171f
2170:
	mov r0, #0
2171:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2197f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2199:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2199b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2200:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2200b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2201:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2202:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2203:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2203b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2204:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2204b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2205:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2206:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2208:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2209:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2212:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	ldr r10, [r12, #76]
	movw r8, #124
	add r8, r10, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2213:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2214:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2215:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2217:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2218:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2219:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16_umaal}
	mov r12, r4
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2220:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2220b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2221:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2221b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #1888
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2222:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2222b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2223:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2223b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2224:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2224b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2024
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2225:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2225b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2226:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2226b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2227:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2227b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2432
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2228:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2228b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2229:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2229b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2230:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2230b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2160
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2231:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2231b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2232:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2232b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2233:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2233b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2296
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2234:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2234b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2235:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2235b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2236:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2236b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2568
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2237:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2237b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2238:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2238b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2239:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2239b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2704
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2240:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2240b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2241:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2241b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2242:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2242b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2840
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2243:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2243b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2244:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2244b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2245:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2245b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #2976
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2246:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2246b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2247:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2247b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2248:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2248b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3112
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2249:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2249b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2250:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2250b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2251:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2251b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3248
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2252:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2252b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2253:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2253b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2254:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2254b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3384
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2255:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2255b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2256:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2256b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2257:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2257b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3520
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2258:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2258b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2259:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2259b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2260:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2260b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3656
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2261:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2261b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2262:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2262b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2263:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2263b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3792
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2264:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2264b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2265:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2265b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2266:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2266b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw lr, #3928
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2267:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2267b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1888
	add r10, r12, r10
	movw r9, #2016
	add r9, r12, r9
2268:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2268b
	movw lr, #80
2269:
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2270:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2270b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2271:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2272:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2272b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2273:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2273b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2271b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2274:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2274b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2275:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2275b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2276:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2276b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2277:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2278:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2278b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2279:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2279b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2277b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2280:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2280b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2281:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2281b
	movw r1, #4200
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	lsl r6, r2, #2
	movw r1, #1752
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	orr r2, r2, r6
	movw r10, #1888
	add r10, r12, r10
	mov r0, #0
2282:
	eor r3, r2, r0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2283:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r5, r5, r7
	and r5, r5, r3
	eor r7, r7, r5
	str r7, [r8, #0]
	add r10, r10, #4
	add r8, r8, #4
	cmp r8, r9
	bne 2283b
	add r10, r10, #8
	add r0, r0, #1
	cmp r0, #16
	bne 2282b
	movw r10, #528
	add r10, r12, r10
	movw r9, #792
	add r9, r12, r9
	mov r7, #0
2284:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2284b
	movw r5, #256
	add r5, r12, r5
	ldr r5, [r5, #0]
	ldr r4, [r12, #0]
	mul r6, r5, r4
	add r6, r6, #2
	mul r6, r6, r4
	mov r4, #0
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2285:
	ldr r2, [r1, #0]
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2286:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2286b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	mul r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2287:
	ldr r7, [r8, #0]
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r10, #0]
	ldr r7, [r8, #4]
	ldr r5, [r10, #4]
	umaal r5, r3, r7, r2
	str r5, [r10, #4]
	add r10, r10, #8
	add r8, r8, #8
	cmp r8, r9
	bne 2287b
	ldr r5, [r10, #0]
	umaal r5, r3, r4, r4
	str r5, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r3
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2285b
	mov r3, #1
	mov r2, #1
	movw r10, #656
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2288:
	ldr r7, [r1, #0]
	mvn r7, r7
	ldr r5, [r10, #0]
	umaal r5, r3, r7, r2
	str r5, [r8, #0]
	add r10, r10, #4
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2288b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #656
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #784
	add r9, r12, r9
2289:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #4
	add r8, r8, #4
	add r1, r1, #4
	cmp r10, r9
	bne 2289b
	subs lr, lr, #1
	bne 2269b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2290b
	mov r0, r12
	bl {vg_dsa_mul_16_umaal}
	mov r12, r0
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r10, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2291:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2291b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2292:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2292b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #128
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2293:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2293b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2198f
2197:
	mov r0, #0
2198:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr lr, [r12, #156]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_sign_random_prevalidated:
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
	sub sp, sp, #104
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #100]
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
	movw lr, #:lower16:({vg_dsa_context_16}
	movt lr, #:upper16:({vg_dsa_context_16}
2:
	add lr, pc
3:
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_dsa_context_32}
	movt lr, #:upper16:({vg_dsa_context_32}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	movw lr, #:lower16:({vg_dsa_context_48}
	movt lr, #:upper16:({vg_dsa_context_48}
2:
	add lr, pc
3:
	str lr, [r12, #48]
	movw lr, #:lower16:({vg_dsa_pow_table_16}
	movt lr, #:upper16:({vg_dsa_pow_table_16}
2:
	add lr, pc
3:
	str lr, [r12, #52]
	movw lr, #:lower16:({vg_dsa_pow_table_32}
	movt lr, #:upper16:({vg_dsa_pow_table_32}
2:
	add lr, pc
3:
	str lr, [r12, #56]
	movw lr, #:lower16:({vg_dsa_pow_table_48}
	movt lr, #:upper16:({vg_dsa_pow_table_48}
2:
	add lr, pc
3:
	str lr, [r12, #60]
	movw lr, #:lower16:({vg_dsa_windows_16}
	movt lr, #:upper16:({vg_dsa_windows_16}
2:
	add lr, pc
3:
	str lr, [r12, #64]
	movw lr, #:lower16:({vg_dsa_windows_32}
	movt lr, #:upper16:({vg_dsa_windows_32}
2:
	add lr, pc
3:
	str lr, [r12, #68]
	movw lr, #:lower16:({vg_dsa_windows_48}
	movt lr, #:upper16:({vg_dsa_windows_48}
2:
	add lr, pc
3:
	str lr, [r12, #72]
	movw lr, #:lower16:({vg_dsa_mulmod_3}
	movt lr, #:upper16:({vg_dsa_mulmod_3}
2:
	add lr, pc
3:
	str lr, [r12, #76]
	movw lr, #:lower16:({vg_dsa_mulmod_4}
	movt lr, #:upper16:({vg_dsa_mulmod_4}
2:
	add lr, pc
3:
	str lr, [r12, #80]
	movw lr, #:lower16:({vg_dsa_pow_3_5}
	movt lr, #:upper16:({vg_dsa_pow_3_5}
2:
	add lr, pc
3:
	str lr, [r12, #84]
	movw lr, #:lower16:({vg_dsa_pow_4_7}
	movt lr, #:upper16:({vg_dsa_pow_4_7}
2:
	add lr, pc
3:
	str lr, [r12, #88]
	movw lr, #:lower16:({vg_dsa_pow_4_8}
	movt lr, #:upper16:({vg_dsa_pow_4_8}
2:
	add lr, pc
3:
	str lr, [r12, #92]
	bl {vg_dsa_sign_random_prevalidated_core}
	ldr lr, [sp, #100]
	add sp, sp, #104
	sub sp, sp, #248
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
	str r2, [r12, #0]
	str r2, [r12, #4]
	str r2, [r12, #8]
	str r2, [r12, #12]
	str r2, [r12, #16]
	str r2, [r12, #20]
	add sp, sp, #248
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #40
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_validate_private_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #220]
	ldr lr, [sp, #224]
	str lr, [r12, #0]
	ldr lr, [sp, #228]
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_dsa_context_16}
	movt lr, #:upper16:({vg_dsa_context_16}
2:
	add lr, pc
3:
	str lr, [r12, #184]
	movw lr, #:lower16:({vg_dsa_context_32}
	movt lr, #:upper16:({vg_dsa_context_32}
2:
	add lr, pc
3:
	str lr, [r12, #188]
	movw lr, #:lower16:({vg_dsa_context_48}
	movt lr, #:upper16:({vg_dsa_context_48}
2:
	add lr, pc
3:
	str lr, [r12, #192]
	movw lr, #:lower16:({vg_dsa_pow_table_16}
	movt lr, #:upper16:({vg_dsa_pow_table_16}
2:
	add lr, pc
3:
	str lr, [r12, #196]
	movw lr, #:lower16:({vg_dsa_pow_table_32}
	movt lr, #:upper16:({vg_dsa_pow_table_32}
2:
	add lr, pc
3:
	str lr, [r12, #200]
	movw lr, #:lower16:({vg_dsa_pow_table_48}
	movt lr, #:upper16:({vg_dsa_pow_table_48}
2:
	add lr, pc
3:
	str lr, [r12, #204]
	movw lr, #:lower16:({vg_dsa_windows_16}
	movt lr, #:upper16:({vg_dsa_windows_16}
2:
	add lr, pc
3:
	str lr, [r12, #208]
	movw lr, #:lower16:({vg_dsa_windows_32}
	movt lr, #:upper16:({vg_dsa_windows_32}
2:
	add lr, pc
3:
	str lr, [r12, #212]
	movw lr, #:lower16:({vg_dsa_windows_48}
	movt lr, #:upper16:({vg_dsa_windows_48}
2:
	add lr, pc
3:
	str lr, [r12, #216]
	bl {vg_dsa_validate_private_key_core}
	ldr lr, [sp, #220]
	add sp, sp, #224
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_derive_key:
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
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #220]
	ldr lr, [sp, #224]
	str lr, [r12, #0]
	ldr lr, [sp, #228]
	str lr, [r12, #4]
	ldr lr, [sp, #232]
	str lr, [r12, #8]
	ldr lr, [sp, #236]
	str lr, [r12, #12]
	ldr lr, [sp, #240]
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_dsa_context_16}
	movt lr, #:upper16:({vg_dsa_context_16}
2:
	add lr, pc
3:
	str lr, [r12, #184]
	movw lr, #:lower16:({vg_dsa_context_32}
	movt lr, #:upper16:({vg_dsa_context_32}
2:
	add lr, pc
3:
	str lr, [r12, #188]
	movw lr, #:lower16:({vg_dsa_context_48}
	movt lr, #:upper16:({vg_dsa_context_48}
2:
	add lr, pc
3:
	str lr, [r12, #192]
	movw lr, #:lower16:({vg_dsa_pow_table_16}
	movt lr, #:upper16:({vg_dsa_pow_table_16}
2:
	add lr, pc
3:
	str lr, [r12, #196]
	movw lr, #:lower16:({vg_dsa_pow_table_32}
	movt lr, #:upper16:({vg_dsa_pow_table_32}
2:
	add lr, pc
3:
	str lr, [r12, #200]
	movw lr, #:lower16:({vg_dsa_pow_table_48}
	movt lr, #:upper16:({vg_dsa_pow_table_48}
2:
	add lr, pc
3:
	str lr, [r12, #204]
	movw lr, #:lower16:({vg_dsa_windows_16}
	movt lr, #:upper16:({vg_dsa_windows_16}
2:
	add lr, pc
3:
	str lr, [r12, #208]
	movw lr, #:lower16:({vg_dsa_windows_32}
	movt lr, #:upper16:({vg_dsa_windows_32}
2:
	add lr, pc
3:
	str lr, [r12, #212]
	movw lr, #:lower16:({vg_dsa_windows_48}
	movt lr, #:upper16:({vg_dsa_windows_48}
2:
	add lr, pc
3:
	str lr, [r12, #216]
	bl {vg_dsa_derive_key_core}
	ldr lr, [sp, #220]
	add sp, sp, #224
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
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_generate_key:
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
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #76]
	ldr lr, [sp, #80]
	str lr, [r12, #0]
	ldr lr, [sp, #84]
	str lr, [r12, #4]
	ldr lr, [sp, #88]
	str lr, [r12, #8]
	ldr lr, [sp, #92]
	str lr, [r12, #12]
	ldr lr, [sp, #96]
	str lr, [r12, #16]
	ldr lr, [sp, #100]
	str lr, [r12, #20]
	ldr lr, [sp, #104]
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_dsa_context_16}
	movt lr, #:upper16:({vg_dsa_context_16}
2:
	add lr, pc
3:
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_dsa_context_32}
	movt lr, #:upper16:({vg_dsa_context_32}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	movw lr, #:lower16:({vg_dsa_context_48}
	movt lr, #:upper16:({vg_dsa_context_48}
2:
	add lr, pc
3:
	str lr, [r12, #48]
	movw lr, #:lower16:({vg_dsa_pow_table_16}
	movt lr, #:upper16:({vg_dsa_pow_table_16}
2:
	add lr, pc
3:
	str lr, [r12, #52]
	movw lr, #:lower16:({vg_dsa_pow_table_32}
	movt lr, #:upper16:({vg_dsa_pow_table_32}
2:
	add lr, pc
3:
	str lr, [r12, #56]
	movw lr, #:lower16:({vg_dsa_pow_table_48}
	movt lr, #:upper16:({vg_dsa_pow_table_48}
2:
	add lr, pc
3:
	str lr, [r12, #60]
	movw lr, #:lower16:({vg_dsa_windows_16}
	movt lr, #:upper16:({vg_dsa_windows_16}
2:
	add lr, pc
3:
	str lr, [r12, #64]
	movw lr, #:lower16:({vg_dsa_windows_32}
	movt lr, #:upper16:({vg_dsa_windows_32}
2:
	add lr, pc
3:
	str lr, [r12, #68]
	movw lr, #:lower16:({vg_dsa_windows_48}
	movt lr, #:upper16:({vg_dsa_windows_48}
2:
	add lr, pc
3:
	str lr, [r12, #72]
	bl {vg_dsa_generate_key_core}
	ldr lr, [sp, #76]
	add sp, sp, #80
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

vg_dsa_validate_public_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #8
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	ldr lr, [sp, #16]
	str lr, [r12, #0]
	ldr lr, [sp, #20]
	str lr, [r12, #4]
	ldr lr, [sp, #12]
	sub sp, sp, #224
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #220]
	ldr lr, [sp, #224]
	str lr, [r12, #0]
	ldr lr, [sp, #228]
	str lr, [r12, #4]
	movw lr, #:lower16:({vg_dsa_context_16}
	movt lr, #:upper16:({vg_dsa_context_16}
2:
	add lr, pc
3:
	str lr, [r12, #184]
	movw lr, #:lower16:({vg_dsa_context_32}
	movt lr, #:upper16:({vg_dsa_context_32}
2:
	add lr, pc
3:
	str lr, [r12, #188]
	movw lr, #:lower16:({vg_dsa_context_48}
	movt lr, #:upper16:({vg_dsa_context_48}
2:
	add lr, pc
3:
	str lr, [r12, #192]
	movw lr, #:lower16:({vg_dsa_pow_table_16}
	movt lr, #:upper16:({vg_dsa_pow_table_16}
2:
	add lr, pc
3:
	str lr, [r12, #196]
	movw lr, #:lower16:({vg_dsa_pow_table_32}
	movt lr, #:upper16:({vg_dsa_pow_table_32}
2:
	add lr, pc
3:
	str lr, [r12, #200]
	movw lr, #:lower16:({vg_dsa_pow_table_48}
	movt lr, #:upper16:({vg_dsa_pow_table_48}
2:
	add lr, pc
3:
	str lr, [r12, #204]
	movw lr, #:lower16:({vg_dsa_windows_16}
	movt lr, #:upper16:({vg_dsa_windows_16}
2:
	add lr, pc
3:
	str lr, [r12, #208]
	movw lr, #:lower16:({vg_dsa_windows_32}
	movt lr, #:upper16:({vg_dsa_windows_32}
2:
	add lr, pc
3:
	str lr, [r12, #212]
	movw lr, #:lower16:({vg_dsa_windows_48}
	movt lr, #:upper16:({vg_dsa_windows_48}
2:
	add lr, pc
3:
	str lr, [r12, #216]
	bl {vg_dsa_validate_public_key_core}
	ldr lr, [sp, #220]
	add sp, sp, #224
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
	add sp, sp, #8
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_verify_prevalidated:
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
	ldr r12, [sp, #16]
	str r4, [r12, #128]
	str r5, [r12, #132]
	str r6, [r12, #136]
	str r7, [r12, #140]
	str r8, [r12, #144]
	str r9, [r12, #148]
	str r10, [r12, #152]
	str lr, [r12, #156]
	str r0, [r12, #64]
	str r2, [r12, #100]
	str r3, [r12, #104]
	ldr r4, [sp, #0]
	str r4, [r12, #84]
	ldr r4, [sp, #8]
	str r4, [r12, #92]
	ldr r4, [sp, #12]
	str r4, [r12, #108]
	ldr r4, [r12, #64]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #68]
	ldr r5, [r12, #104]
	add r4, r4, r5
	str r4, [r12, #72]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #76]
	ldr r5, [r12, #100]
	add r4, r4, r5
	str r4, [r12, #80]
	ldr r4, [r12, #100]
	movw r5, #128
	cmp r4, r5
	beq 20f
	mov r4, #0
	cmp r4, #1
	b 21f
20:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
21:
	beq 22f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 24f
	mov r4, #0
	cmp r4, #1
	b 25f
24:
	ldr r4, [r12, #104]
	movw r5, #28
	cmp r4, r5
25:
	beq 26f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 28f
	mov r4, #0
	cmp r4, #1
	b 29f
28:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
29:
	beq 210f
	ldr r4, [r12, #100]
	movw r5, #384
	cmp r4, r5
	beq 212f
	mov r4, #0
	cmp r4, #1
	b 213f
212:
	ldr r4, [r12, #104]
	movw r5, #32
	cmp r4, r5
213:
	beq 214f
	ldr r4, [r12, #100]
	movw r5, #256
	cmp r4, r5
	beq 216f
	mov r4, #0
	cmp r4, #1
	b 217f
216:
	ldr r4, [r12, #104]
	movw r5, #20
	cmp r4, r5
217:
	beq 218f
	mov r0, #0
	b 219f
218:
	mov r0, r12
	bl {vg_dsa_shape_256_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 220f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 222b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 223b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 224b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
225:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 225b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
226:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 226b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
227:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 227b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
228:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 228b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
229:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 229b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
230:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 230b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
231:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 231b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
232:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 232b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
233:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 233b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
234:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 234b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
235:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 235b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
236:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 236b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7932
	add r9, r12, r9
237:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 237b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
238:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 238b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
239:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 239b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
240:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 240b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3180
	add r9, r12, r9
241:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 241b
	movw r9, #236
	add r9, r10, r9
	mov r4, #0
242:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 242b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r10
	movw lr, #48
243:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 243b
	mov r10, r12
	mov r0, r12
	movw r1, #80
	bl {vg_dsa_pow2_32_8}
	mov r12, r10
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
244:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 244b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
245:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 245b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
246:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 246b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 221f
220:
	mov r0, #0
221:
219:
	b 215f
214:
	mov r0, r12
	bl {vg_dsa_shape_384_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 247f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
249:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 249b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
250:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 250b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
251:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 251b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
252:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 252b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
253:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 253b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
254:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 254b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
255:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 255b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
256:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 256b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
257:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 257b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
258:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 258b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
259:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 259b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
260:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 260b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
261:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 261b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
262:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 262b
	ldr r10, [r12, #76]
	movw r8, #380
	add r8, r10, r8
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
263:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 263b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
264:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 264b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
265:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 265b
	ldr r10, [r12, #64]
	movw r8, #380
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #640
	add r9, r12, r9
266:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 266b
	ldr r10, [r12, #72]
	movw r8, #380
	add r8, r10, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
267:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 267b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4600
	add r9, r12, r9
268:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 268b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
269:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 269b
	mov r4, r12
	mov r0, r12
	movw r1, #1502
	bl {vg_dsa_context_48}
	mov r12, r4
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 270b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 271b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #4960
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 272b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 273b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 274b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #5352
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
275:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 275b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #11232
	add r10, r12, r10
	movw r9, #11616
	add r9, r12, r9
276:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 276b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #3000
	add r10, r12, r10
	movw r9, #3384
	add r9, r12, r9
277:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 277b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #6528
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
278:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 278b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
279:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 279b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
280:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 280b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #5744
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
281:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 281b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
282:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 282b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
283:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 283b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #6136
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
284:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 284b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
285:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 285b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
286:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 286b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #6920
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
287:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 287b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
288:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 288b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
289:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 289b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #7312
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
290:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 290b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
291:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 291b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
292:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 292b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #7704
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
293:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 293b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
294:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 294b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
295:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 295b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #8096
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
296:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 296b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
297:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 297b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
298:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 298b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #8488
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
299:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 299b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2100:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2100b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2101:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2101b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #8880
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2102:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2102b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2103:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2103b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2104:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2104b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #9272
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2105:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2105b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #8096
	add r10, r12, r10
	movw r9, #8480
	add r9, r12, r9
2106:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2106b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6528
	add r10, r12, r10
	movw r9, #6912
	add r9, r12, r9
2107:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2107b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #9664
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2108:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2108b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2109:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2109b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5352
	add r10, r12, r10
	movw r9, #5736
	add r9, r12, r9
2110:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2110b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #10056
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2111:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2111b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2112:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2112b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #5744
	add r10, r12, r10
	movw r9, #6128
	add r9, r12, r9
2113:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2113b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #10448
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2114:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2114b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #9664
	add r10, r12, r10
	movw r9, #10048
	add r9, r12, r9
2115:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2115b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #6136
	add r10, r12, r10
	movw r9, #6520
	add r9, r12, r9
2116:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2116b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw lr, #10840
	add lr, r12, lr
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2117:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2117b
	movw lr, #3784
	add lr, r12, lr
	movw r10, #4960
	add r10, r12, r10
	movw r9, #5344
	add r9, r12, r9
2118:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2118b
	movw lr, #128
2119:
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2120:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2120b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2121:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2122:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2122b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2123:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2123b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2124:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2124b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2125:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2125b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2121b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2126:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2126b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2127:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2127b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2128:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2128b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2129:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2130:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2130b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2131:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2131b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #3784
	add r8, r12, r8
	movw r9, #4168
	add r9, r12, r9
2132:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2132b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2133:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2133b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2129b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2134:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2134b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2135:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2135b
	movw r1, #11624
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #4568
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	movw r10, #4960
	add r10, r12, r10
	mov r0, #0
2136:
	eor r3, r2, r0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2137:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r5, r5, r7
	and r5, r5, r3
	eor r7, r7, r5
	str r7, [r8, #0]
	add r10, r10, #4
	add r8, r8, #4
	cmp r8, r9
	bne 2137b
	add r10, r10, #8
	add r0, r0, #1
	cmp r0, #16
	bne 2136b
	movw r10, #1040
	add r10, r12, r10
	movw r9, #2584
	add r9, r12, r9
	mov r7, #0
2138:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2138b
	movw r6, #65535
	movw r0, #1040
	add r0, r12, r0
	movw r1, #3784
	add r1, r12, r1
2139:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2140:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2140b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2141:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2141b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #4176
	add r8, r12, r8
	movw r9, #4560
	add r9, r12, r9
2142:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2142b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2143:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2143b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #4168
	add r9, r12, r9
	cmp r1, r9
	bne 2139b
	movw r6, #65535
	mov r3, #1
	movw r10, #1808
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #648
	add r8, r12, r8
	movw r9, #640
	add r9, r12, r9
2144:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2144b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #1808
	add r10, r12, r10
	movw r8, #648
	add r8, r12, r8
	movw r1, #3784
	add r1, r12, r1
	movw r9, #1032
	add r9, r12, r9
2145:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2145b
	subs lr, lr, #1
	bne 2119b
	movw lr, #4176
	add lr, r12, lr
	movw r10, #2608
	add r10, r12, r10
	movw r9, #2992
	add r9, r12, r9
2146:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2146b
	mov r0, r12
	bl {vg_dsa_mul_48}
	mov r12, r0
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #380
	add r8, r10, r8
	movw r10, #3784
	add r10, r12, r10
	movw r9, #4168
	add r9, r12, r9
2147:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2147b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2148:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2148b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #384
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2149:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2149b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 248f
247:
	mov r0, #0
248:
215:
	b 211f
210:
	mov r0, r12
	bl {vg_dsa_shape_256_32}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2150f
	mov r0, r12
	bl {vg_dsa_minus_32_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_32_264_296}
	mov r0, r12
	bl {vg_dsa_range_32_264_s}
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2152:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2152b
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2153:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2153b
	movw r10, #14912
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2154:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2154b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_8}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2155:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2155b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2156:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2156b
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2157:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2157b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2158:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2158b
	movw r10, #14880
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2159:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2159b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2160:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2160b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2161:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2161b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2162:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2162b
	ldr r10, [r12, #84]
	movw r8, #28
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #608
	add r9, r12, r9
2163:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2163b
	movw r10, #14784
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #728
	add r9, r12, r9
2164:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2164b
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2165:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2165b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2166:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2166b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7944
	add r9, r12, r9
2167:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2167b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2168:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2168b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2169:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2169b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2170:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2170b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #28
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3192
	add r9, r12, r9
2171:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2171b
	movw r9, #224
	add r9, r10, r9
	mov r4, #0
2172:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2172b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r10
	mov r10, r12
	mov r0, r12
	movw r1, #128
	bl {vg_dsa_pow2_32_8}
	mov r12, r10
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2173:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2173b
	ldr r10, [r12, #68]
	movw r8, #28
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #288
	add r9, r12, r9
2174:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2174b
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #28
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #648
	add r9, r12, r9
2175:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2175b
	mov r0, r12
	bl {vg_dsa_equal_32_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2151f
2150:
	mov r0, #0
2151:
211:
	b 27f
26:
	mov r0, r12
	bl {vg_dsa_shape_256_28}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2176f
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_28_264_296}
	mov r0, r12
	bl {vg_dsa_range_28_264_s}
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2178:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2178b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2179:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2179b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2180:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2180b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_pow_4_7}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2181:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2181b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2182:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2182b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2183:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2183b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2184:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2184b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2185:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2185b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2186:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2186b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2187:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2187b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2188:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2188b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #24
	add r8, r10, r8
	movw r10, #576
	add r10, r12, r10
	movw r9, #604
	add r9, r12, r9
2189:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2189b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #696
	add r10, r12, r10
	movw r9, #724
	add r9, r12, r9
2190:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2190b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_mulmod_4}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2191:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2191b
	ldr r10, [r12, #76]
	movw r8, #252
	add r8, r10, r8
	movw r10, #7648
	add r10, r12, r10
	movw r9, #7904
	add r9, r12, r9
2192:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2192b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #7912
	add r10, r12, r10
	movw r9, #7940
	add r9, r12, r9
2193:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2193b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2194:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2194b
	ldr r10, [r12, #64]
	movw r8, #252
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #512
	add r9, r12, r9
2195:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2195b
	ldr r10, [r12, #72]
	movw r8, #252
	add r8, r10, r8
	movw r10, #2368
	add r10, r12, r10
	movw r9, #2624
	add r9, r12, r9
2196:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2196b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #24
	add r8, r10, r8
	movw r10, #3160
	add r10, r12, r10
	movw r9, #3188
	add r9, r12, r9
2197:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2197b
	movw r9, #228
	add r9, r10, r9
	mov r4, #0
2198:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2198b
	mov r4, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_context_32}
	mov r12, r4
	mov r10, r12
	mov r0, r12
	bl {vg_dsa_table2_32}
	mov r12, r10
	movw lr, #16
2199:
	movw r1, #7912
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	lsl r6, r2, #2
	movw r1, #3160
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	ldr r4, [r1, #20]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #20]
	ldr r4, [r1, #24]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #24]
	ldr r4, [r1, #28]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #28]
	orr r2, r2, r6
	subs lr, lr, #1
	bne 2199b
	mov r10, r12
	mov r0, r12
	movw r1, #112
	bl {vg_dsa_pow2_32_8}
	mov r12, r10
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #252
	add r8, r10, r8
	movw r10, #2632
	add r10, r12, r10
	movw r9, #2888
	add r9, r12, r9
2200:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2200b
	ldr r10, [r12, #68]
	movw r8, #24
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #284
	add r9, r12, r9
2201:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2201b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #256
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #24
	add r8, r10, r8
	movw r10, #616
	add r10, r12, r10
	movw r9, #644
	add r9, r12, r9
2202:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2202b
	mov r0, r12
	bl {vg_dsa_equal_28_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2177f
2176:
	mov r0, #0
2177:
27:
	b 23f
22:
	mov r0, r12
	bl {vg_dsa_shape_128_20}
	ldr r4, [r12, #116]
	cmp r4, #0
	beq 2203f
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2205:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2205b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	ldr r4, [r12, #104]
	add r10, r10, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2206:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2206b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14912
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2207:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2207b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5}
	mov r12, r10
	movw r10, #14784
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2208:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2208b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2209:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2209b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14880
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2210:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2210b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2211b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14880
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2212b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2213:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2213b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2214:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2214b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2215:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2215b
	mov r4, #0
	str r4, [r10, #0]
	ldr r10, [r12, #84]
	movw r8, #16
	add r8, r10, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
2216:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2216b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14784
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
2217:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2217b
	mov r4, #0
	str r4, [r10, #0]
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3}
	mov r12, r10
	movw r10, #14848
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2218:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2218b
	ldr r10, [r12, #76]
	movw r8, #124
	add r8, r10, r8
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2219:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2219b
	movw r10, #14848
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #4200
	add r10, r12, r10
	movw r9, #4220
	add r9, r12, r9
2220:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2220b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2221:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2221b
	ldr r10, [r12, #64]
	movw r8, #124
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #384
	add r9, r12, r9
2222:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2222b
	ldr r10, [r12, #72]
	movw r8, #124
	add r8, r10, r8
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2223:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2223b
	movw r10, #14816
	add r10, r12, r10
	movw r8, #16
	add r8, r10, r8
	movw r10, #1752
	add r10, r12, r10
	movw r9, #1772
	add r9, r12, r9
2224:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2224b
	movw r9, #108
	add r9, r10, r9
	mov r4, #0
2225:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2225b
	mov r4, r12
	mov r0, r12
	movw r1, #542
	bl {vg_dsa_context_16}
	mov r12, r4
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2226:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2226b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2227:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2227b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #1888
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2228:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2228b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1344
	add r10, r12, r10
	movw r9, #1472
	add r9, r12, r9
2229:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2229b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2230:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2230b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2024
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2231:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2231b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #4064
	add r10, r12, r10
	movw r9, #4192
	add r9, r12, r9
2232:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2232b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1208
	add r10, r12, r10
	movw r9, #1336
	add r9, r12, r9
2233:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2233b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2432
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2234:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2234b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2235:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2235b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2236:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2236b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2160
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2237:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2237b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2238:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2238b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2239:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2239b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2296
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2240:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2240b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2241:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2241b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2242:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2242b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2568
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2243:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2243b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2244:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2244b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2245:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2245b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2704
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2246:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2246b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2247:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2247b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2248:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2248b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2840
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2249:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2249b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2250:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2250b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2251:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2251b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #2976
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2252:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2252b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2253:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2253b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2254:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2254b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3112
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2255:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2255b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2256:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2256b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2257:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2257b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3248
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2258:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2258b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2259:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2259b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2260:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2260b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3384
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2261:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2261b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #2976
	add r10, r12, r10
	movw r9, #3104
	add r9, r12, r9
2262:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2262b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2432
	add r10, r12, r10
	movw r9, #2560
	add r9, r12, r9
2263:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2263b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3520
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2264:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2264b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2265:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2265b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2024
	add r10, r12, r10
	movw r9, #2152
	add r9, r12, r9
2266:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2266b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3656
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2267:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2267b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2268:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2268b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2160
	add r10, r12, r10
	movw r9, #2288
	add r9, r12, r9
2269:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2269b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3792
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2270:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2270b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #3520
	add r10, r12, r10
	movw r9, #3648
	add r9, r12, r9
2271:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2271b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #2296
	add r10, r12, r10
	movw r9, #2424
	add r9, r12, r9
2272:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2272b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw lr, #3928
	add lr, r12, lr
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2273:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2273b
	movw lr, #1480
	add lr, r12, lr
	movw r10, #1888
	add r10, r12, r10
	movw r9, #2016
	add r9, r12, r9
2274:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2274b
	movw lr, #80
2275:
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2276:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2276b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2277:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2278:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2278b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2279:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2279b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2280:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2280b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2281:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2281b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2277b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2282:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2282b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2283:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2283b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2284:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2284b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2285:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2286:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2286b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2287:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2287b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1480
	add r8, r12, r8
	movw r9, #1608
	add r9, r12, r9
2288:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2288b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2289:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2289b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2285b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2290:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2290b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2291:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2291b
	movw r1, #4200
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	lsl r6, r2, #2
	movw r1, #1752
	add r1, r12, r1
	mov r2, #0
	ldr r4, [r1, #0]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #0]
	ldr r4, [r1, #4]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #4]
	ldr r4, [r1, #8]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #8]
	ldr r4, [r1, #12]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #12]
	ldr r4, [r1, #16]
	orr r5, r2, r4, lsl #2
	lsr r2, r4, #30
	str r5, [r1, #16]
	orr r2, r2, r6
	movw r10, #1888
	add r10, r12, r10
	mov r0, #0
2292:
	eor r3, r2, r0
	sub r3, r3, #1
	lsr r3, r3, #31
	mov r4, #0
	sub r3, r4, r3
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2293:
	ldr r5, [r10, #0]
	ldr r7, [r8, #0]
	eor r5, r5, r7
	and r5, r5, r3
	eor r7, r7, r5
	str r7, [r8, #0]
	add r10, r10, #4
	add r8, r8, #4
	cmp r8, r9
	bne 2293b
	add r10, r10, #8
	add r0, r0, #1
	cmp r0, #16
	bne 2292b
	movw r10, #528
	add r10, r12, r10
	movw r9, #1048
	add r9, r12, r9
	mov r7, #0
2294:
	str r7, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 2294b
	movw r6, #65535
	movw r0, #528
	add r0, r12, r0
	movw r1, #1480
	add r1, r12, r1
2295:
	ldr r2, [r1, #0]
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2296:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2296b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2297:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2297b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	ldr r2, [r1, #0]
	lsr r2, r2, #16
	mov r3, #0
	mov r10, r0
	movw r8, #1616
	add r8, r12, r8
	movw r9, #1744
	add r9, r12, r9
2298:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2298b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	ldr r2, [r0, #0]
	ldr r4, [r12, #0]
	mul r2, r2, r4
	and r2, r2, r6
	mov r3, #0
	mov r10, r0
	movw r8, #256
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2299:
	ldr r7, [r8, #0]
	and r4, r7, r6
	ldr r5, [r10, #0]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #0]
	lsr r3, r5, #16
	lsr r4, r7, #16
	ldr r5, [r10, #4]
	mla r5, r2, r4, r5
	add r5, r5, r3
	and r4, r5, r6
	str r4, [r10, #4]
	lsr r3, r5, #16
	add r10, r10, #8
	add r8, r8, #4
	cmp r8, r9
	bne 2299b
	ldr r5, [r10, #0]
	add r5, r5, r3
	and r7, r5, r6
	str r7, [r10, #0]
	ldr r7, [r10, #4]
	add r7, r7, r5, lsr #16
	str r7, [r10, #4]
	add r0, r0, #4
	add r1, r1, #4
	movw r9, #1608
	add r9, r12, r9
	cmp r1, r9
	bne 2295b
	movw r6, #65535
	mov r3, #1
	movw r10, #784
	add r10, r12, r10
	movw r1, #256
	add r1, r12, r1
	movw r8, #392
	add r8, r12, r8
	movw r9, #384
	add r9, r12, r9
2300:
	ldr r7, [r1, #0]
	ldr r5, [r10, #0]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r2, r5, r6
	ldr r5, [r10, #4]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r2, r2, r5, lsl #16
	str r2, [r8, #0]
	add r10, r10, #8
	add r1, r1, #4
	add r8, r8, #4
	cmp r1, r9
	bne 2300b
	ldr r5, [r10, #0]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	movw r10, #784
	add r10, r12, r10
	movw r8, #392
	add r8, r12, r8
	movw r1, #1480
	add r1, r12, r1
	movw r9, #520
	add r9, r12, r9
2301:
	ldr r5, [r10, #0]
	ldr r7, [r10, #4]
	orr r5, r5, r7, lsl #16
	ldr r7, [r8, #0]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [r1, #0]
	add r10, r10, #8
	add r8, r8, #4
	add r1, r1, #4
	cmp r8, r9
	bne 2301b
	subs lr, lr, #1
	bne 2275b
	movw lr, #1616
	add lr, r12, lr
	movw r10, #1072
	add r10, r12, r10
	movw r9, #1200
	add r9, r12, r9
2302:
	ldr r5, [r10, #0]
	str r5, [lr, #0]
	add r10, r10, #4
	add lr, lr, #4
	cmp r10, r9
	bne 2302b
	mov r0, r12
	bl {vg_dsa_mul_16}
	mov r12, r0
	movw r10, #14944
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #124
	add r8, r10, r8
	movw r10, #1480
	add r10, r12, r10
	movw r9, #1608
	add r9, r12, r9
2303:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2303b
	ldr r10, [r12, #68]
	movw r8, #16
	add r8, r10, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
2304:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2304b
	mov r4, #0
	str r4, [r10, #0]
	movw r10, #14944
	add r10, r12, r10
	movw lr, #128
	add lr, lr, r10
	mov r2, r10
	sub r3, lr, r10
	mov r10, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r10
	movw r10, #14816
	add r10, r12, r10
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r10, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
2305:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 2305b
	mov r0, r12
	bl {vg_dsa_equal_20_l14816_296}
	ldr r0, [r12, #116]
	and r0, r0, #1
	b 2204f
2203:
	mov r0, #0
2204:
23:
	ldr r4, [r12, #128]
	ldr r5, [r12, #132]
	ldr r6, [r12, #136]
	ldr r7, [r12, #140]
	ldr r8, [r12, #144]
	ldr r9, [r12, #148]
	ldr r10, [r12, #152]
	ldr lr, [r12, #156]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #24
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_parameter_search_umaal:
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
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #76]
	ldr lr, [sp, #80]
	str lr, [r12, #0]
	ldr lr, [sp, #84]
	str lr, [r12, #4]
	ldr lr, [sp, #88]
	str lr, [r12, #8]
	ldr lr, [sp, #92]
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_dsa_context_16_umaal}
	movt lr, #:upper16:({vg_dsa_context_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_dsa_context_32_umaal}
	movt lr, #:upper16:({vg_dsa_context_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	movw lr, #:lower16:({vg_dsa_context_48_umaal}
	movt lr, #:upper16:({vg_dsa_context_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #32]
	movw lr, #:lower16:({vg_dsa_pow_table_16_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #36]
	movw lr, #:lower16:({vg_dsa_pow_table_32_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_dsa_pow_table_48_umaal}
	movt lr, #:upper16:({vg_dsa_pow_table_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	movw lr, #:lower16:({vg_dsa_windows_16_umaal}
	movt lr, #:upper16:({vg_dsa_windows_16_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #48]
	movw lr, #:lower16:({vg_dsa_windows_32_umaal}
	movt lr, #:upper16:({vg_dsa_windows_32_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #52]
	movw lr, #:lower16:({vg_dsa_windows_48_umaal}
	movt lr, #:upper16:({vg_dsa_windows_48_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #56]
	movw lr, #:lower16:({vg_rsa_mont_mul_umaal}
	movt lr, #:upper16:({vg_rsa_mont_mul_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #60]
	movw lr, #:lower16:({vg_rsa_mont_double_umaal}
	movt lr, #:upper16:({vg_rsa_mont_double_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #64]
	movw lr, #:lower16:({vg_miller_rabin_round_umaal}
	movt lr, #:upper16:({vg_miller_rabin_round_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #68]
	bl {vg_dsa_parameter_search_core}
	ldr lr, [sp, #76]
	add sp, sp, #80
	sub sp, sp, #432
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #13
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
	add sp, sp, #432
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_dsa_parameter_search:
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
	ldr lr, [sp, #36]
	str lr, [r12, #12]
	ldr lr, [sp, #20]
	sub sp, sp, #80
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #76]
	ldr lr, [sp, #80]
	str lr, [r12, #0]
	ldr lr, [sp, #84]
	str lr, [r12, #4]
	ldr lr, [sp, #88]
	str lr, [r12, #8]
	ldr lr, [sp, #92]
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_dsa_context_16}
	movt lr, #:upper16:({vg_dsa_context_16}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	movw lr, #:lower16:({vg_dsa_context_32}
	movt lr, #:upper16:({vg_dsa_context_32}
2:
	add lr, pc
3:
	str lr, [r12, #28]
	movw lr, #:lower16:({vg_dsa_context_48}
	movt lr, #:upper16:({vg_dsa_context_48}
2:
	add lr, pc
3:
	str lr, [r12, #32]
	movw lr, #:lower16:({vg_dsa_pow_table_16}
	movt lr, #:upper16:({vg_dsa_pow_table_16}
2:
	add lr, pc
3:
	str lr, [r12, #36]
	movw lr, #:lower16:({vg_dsa_pow_table_32}
	movt lr, #:upper16:({vg_dsa_pow_table_32}
2:
	add lr, pc
3:
	str lr, [r12, #40]
	movw lr, #:lower16:({vg_dsa_pow_table_48}
	movt lr, #:upper16:({vg_dsa_pow_table_48}
2:
	add lr, pc
3:
	str lr, [r12, #44]
	movw lr, #:lower16:({vg_dsa_windows_16}
	movt lr, #:upper16:({vg_dsa_windows_16}
2:
	add lr, pc
3:
	str lr, [r12, #48]
	movw lr, #:lower16:({vg_dsa_windows_32}
	movt lr, #:upper16:({vg_dsa_windows_32}
2:
	add lr, pc
3:
	str lr, [r12, #52]
	movw lr, #:lower16:({vg_dsa_windows_48}
	movt lr, #:upper16:({vg_dsa_windows_48}
2:
	add lr, pc
3:
	str lr, [r12, #56]
	movw lr, #:lower16:({vg_rsa_mont_mul}
	movt lr, #:upper16:({vg_rsa_mont_mul}
2:
	add lr, pc
3:
	str lr, [r12, #60]
	movw lr, #:lower16:({vg_rsa_mont_double}
	movt lr, #:upper16:({vg_rsa_mont_double}
2:
	add lr, pc
3:
	str lr, [r12, #64]
	movw lr, #:lower16:({vg_miller_rabin_round}
	movt lr, #:upper16:({vg_miller_rabin_round}
2:
	add lr, pc
3:
	str lr, [r12, #68]
	bl {vg_dsa_parameter_search_core}
	ldr lr, [sp, #76]
	add sp, sp, #80
	sub sp, sp, #432
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	mov r2, #0
	mov r3, #13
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
	add sp, sp, #432
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	add sp, sp, #16
	ldr r11, [sp], #8
	bx lr
	.p2align 6

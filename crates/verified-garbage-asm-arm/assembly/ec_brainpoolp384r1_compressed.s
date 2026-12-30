// The functions of `src/ec_brainpoolp384r1_compressed.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp384r1_compress_public_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp384r1_add_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_add_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	bl {vg_ec_brainpoolp384r1_compress_public_key_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #24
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
	add sp, sp, #24
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ec_brainpoolp384r1_decompress_public_key:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp384r1_add_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_add_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_p}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_p}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	bl {vg_ec_brainpoolp384r1_decompress_public_key_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #24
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
	add sp, sp, #24
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ec_brainpoolp384r1_compress_public_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp384r1_add_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_add_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	bl {vg_ec_brainpoolp384r1_compress_public_key_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #24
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
	add sp, sp, #24
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ec_brainpoolp384r1_decompress_public_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	sub sp, sp, #24
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp384r1_mul_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_mul_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp384r1_add_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_add_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp384r1_sub_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp384r1_sub_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	bl {vg_ec_brainpoolp384r1_decompress_public_key_core}
	ldr lr, [sp, #20]
	add sp, sp, #24
	sub sp, sp, #24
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
	add sp, sp, #24
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

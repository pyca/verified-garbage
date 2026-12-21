// The functions of `src/sm4_gcm.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_gcm_seal_ctr32_sm4_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_seal_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1056
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_open_ctr32_sm4_ghash_aes:
	sub sp, sp, #32
	ldr xzr, [sp]
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	str x30, [sp, #16]
	umov x16, v8.d[0]
	str x16, [sp, #24]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	mov v8.d[0], x16
	bl {vg_sm4_gcm_open_core_ctr32_sm4}
	ldr x16, [sp, #24]
	mov v8.d[0], x16
	ldr x30, [sp, #16]
	add sp, sp, #32
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	mov v8.d[1], x1
	add w0, w0, #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_ctr32_sm4_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_encrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_ctr32_sm4_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_decrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_ctr32_sm4_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_finish_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_verify_ctr32_sm4_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_verify_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_init_ctr32_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #768
	ldr xzr, [sp]
	add x2, sp, #0
	stp x20, x21, [x2, #136]
	stp x22, x23, [x2, #152]
	stp x24, x25, [x2, #168]
	stp x26, x27, [x2, #184]
	stp x28, x30, [x2, #200]
	str x19, [x2, #128]
	add x19, x2, #0
	add x21, x1, #0
	bl {vg_sm4_expand_key_sm4}
	movz x9, #0, lsl #0
	str x9, [x21, #240]
	str x9, [x21, #248]
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x0, x21, #0
	add x1, x19, #96
	add x2, x21, #240
	movz x3, #1, lsl #0
	bl {vg_sm4_ctr32_sm4}
	ldp x20, x21, [x19, #136]
	ldp x22, x23, [x19, #152]
	ldp x24, x25, [x19, #168]
	ldp x26, x27, [x19, #184]
	ldp x28, x30, [x19, #200]
	ldr x19, [x19, #128]
	add sp, sp, #768
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #992
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #15, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #992
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_seal_ctr32_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_seal_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1056
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_open_ctr32_sm4:
	sub sp, sp, #32
	ldr xzr, [sp]
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	str x30, [sp, #16]
	umov x16, v8.d[0]
	str x16, [sp, #24]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	bl {vg_sm4_gcm_open_core_ctr32_sm4}
	ldr x16, [sp, #24]
	mov v8.d[0], x16
	ldr x30, [sp, #16]
	add sp, sp, #32
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	mov v8.d[1], x1
	add w0, w0, #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_ctr32_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_encrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_ctr32_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_decrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_ctr32_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_finish_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_verify_ctr32_sm4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32_sm4}
	add x16, x16, {vg_sm4_ctr32_sm4}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_verify_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_seal_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_seal_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #16
	ldr xzr, [sp]
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #64, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #4080
	add sp, sp, #16
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_open_ghash_aes:
	sub sp, sp, #32
	ldr xzr, [sp]
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	str x30, [sp, #16]
	umov x16, v8.d[0]
	str x16, [sp, #24]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	mov v8.d[0], x16
	bl {vg_sm4_gcm_open_core}
	ldr x16, [sp, #24]
	mov v8.d[0], x16
	ldr x30, [sp, #16]
	add sp, sp, #32
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	mov v8.d[1], x1
	add w0, w0, #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_encrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_decrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_finish_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_finish_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_verify_ghash_aes:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_aes}
	add x16, x16, {vg_ghash_aes}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_verify_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_init:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #768
	ldr xzr, [sp]
	add x2, sp, #0
	stp x20, x21, [x2, #136]
	stp x22, x23, [x2, #152]
	stp x24, x25, [x2, #168]
	stp x26, x27, [x2, #184]
	stp x28, x30, [x2, #200]
	str x19, [x2, #128]
	add x19, x2, #0
	add x21, x1, #0
	bl {vg_sm4_expand_key_core}
	movz x9, #0, lsl #0
	str x9, [x21, #240]
	str x9, [x21, #248]
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x0, x21, #0
	add x1, x19, #96
	add x2, x21, #240
	movz x3, #1, lsl #0
	bl {vg_sm4_ctr32}
	ldp x20, x21, [x19, #136]
	ldp x22, x23, [x19, #152]
	ldp x24, x25, [x19, #168]
	ldp x26, x27, [x19, #184]
	ldp x28, x30, [x19, #200]
	ldr x19, [x19, #128]
	add sp, sp, #768
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	sub sp, sp, #4032
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #4032
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_seal:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_seal_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #16
	ldr xzr, [sp]
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #64, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #4080
	add sp, sp, #16
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_open:
	sub sp, sp, #32
	ldr xzr, [sp]
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	str x30, [sp, #16]
	umov x16, v8.d[0]
	str x16, [sp, #24]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	bl {vg_sm4_gcm_open_core}
	ldr x16, [sp, #24]
	mov v8.d[0], x16
	ldr x30, [sp, #16]
	add sp, sp, #32
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	mov v8.d[1], x1
	add w0, w0, #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ret
	.p2align 6

vg_sm4_gcm_stream_encrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_encrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_decrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_decrypt_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_finish:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_finish_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_sm4_gcm_stream_verify:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	str x16, [sp, #0]
	adrp x16, {vg_sm4_ctr32}
	add x16, x16, {vg_sm4_ctr32}
	str x16, [sp, #8]
	bl {vg_sm4_gcm_stream_verify_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #63, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

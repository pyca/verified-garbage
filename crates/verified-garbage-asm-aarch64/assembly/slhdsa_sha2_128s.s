// The functions of `src/slhdsa_sha2_128s.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_128s_keygen_sha2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	str x16, [sp, #0]
	adrp x16, {vg_sha256_compress_sha2}
	add x16, x16, {vg_sha256_compress_sha2}
	str x16, [sp, #8]
	adrp x16, {vg_slhdsa_sha2_wots4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_wots4_n16_sha2}
	str x16, [sp, #16]
	bl {vg_slhdsa_sha2_128s_keygen_entry}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #176
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	add sp, sp, #176
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_sha2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	str x16, [sp, #0]
	adrp x16, {vg_sha256_compress_sha2}
	add x16, x16, {vg_sha256_compress_sha2}
	str x16, [sp, #8]
	adrp x16, {vg_slhdsa_sha2_wots4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_wots4_n16_sha2}
	str x16, [sp, #16]
	adrp x16, {vg_sha256_update_scratch_sha2}
	add x16, x16, {vg_sha256_update_scratch_sha2}
	str x16, [sp, #24]
	adrp x16, {vg_sha256_finalize_scratch_sha2}
	add x16, x16, {vg_sha256_finalize_scratch_sha2}
	str x16, [sp, #32]
	bl {vg_slhdsa_sha2_128s_sign_entry}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	str q31, [x9, #192]
	add sp, sp, #208
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic_sha2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	str x16, [sp, #0]
	adrp x16, {vg_sha256_compress_sha2}
	add x16, x16, {vg_sha256_compress_sha2}
	str x16, [sp, #8]
	adrp x16, {vg_slhdsa_sha2_wots4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_wots4_n16_sha2}
	str x16, [sp, #16]
	adrp x16, {vg_sha256_update_scratch_sha2}
	add x16, x16, {vg_sha256_update_scratch_sha2}
	str x16, [sp, #24]
	adrp x16, {vg_sha256_finalize_scratch_sha2}
	add x16, x16, {vg_sha256_finalize_scratch_sha2}
	str x16, [sp, #32]
	bl {vg_slhdsa_sha2_128s_det_body}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	str q31, [x9, #192]
	add sp, sp, #208
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify_sha2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_sha2_thash1_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_thash1_n16_sha2}
	str x16, [sp, #0]
	adrp x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16_sha2}
	str x16, [sp, #8]
	adrp x16, {vg_sha256_compress_sha2}
	add x16, x16, {vg_sha256_compress_sha2}
	str x16, [sp, #16]
	adrp x16, {vg_sha256_update_scratch_sha2}
	add x16, x16, {vg_sha256_update_scratch_sha2}
	str x16, [sp, #24]
	adrp x16, {vg_sha256_finalize_scratch_sha2}
	add x16, x16, {vg_sha256_finalize_scratch_sha2}
	str x16, [sp, #32]
	bl {vg_slhdsa_sha2_128s_verify_body}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #192
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	add sp, sp, #192
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_keygen:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_sha2_thash4_n16}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16}
	str x16, [sp, #0]
	adrp x16, {vg_sha256_compress}
	add x16, x16, {vg_sha256_compress}
	str x16, [sp, #8]
	adrp x16, {vg_slhdsa_sha2_wots4_n16}
	add x16, x16, {vg_slhdsa_sha2_wots4_n16}
	str x16, [sp, #16]
	bl {vg_slhdsa_sha2_128s_keygen_entry}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #176
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	add sp, sp, #176
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_sha2_thash4_n16}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16}
	str x16, [sp, #0]
	adrp x16, {vg_sha256_compress}
	add x16, x16, {vg_sha256_compress}
	str x16, [sp, #8]
	adrp x16, {vg_slhdsa_sha2_wots4_n16}
	add x16, x16, {vg_slhdsa_sha2_wots4_n16}
	str x16, [sp, #16]
	adrp x16, {vg_sha256_update_scratch}
	add x16, x16, {vg_sha256_update_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_sha256_finalize_scratch}
	add x16, x16, {vg_sha256_finalize_scratch}
	str x16, [sp, #32]
	bl {vg_slhdsa_sha2_128s_sign_entry}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	str q31, [x9, #192]
	add sp, sp, #208
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_sign_deterministic:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_sha2_thash4_n16}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16}
	str x16, [sp, #0]
	adrp x16, {vg_sha256_compress}
	add x16, x16, {vg_sha256_compress}
	str x16, [sp, #8]
	adrp x16, {vg_slhdsa_sha2_wots4_n16}
	add x16, x16, {vg_slhdsa_sha2_wots4_n16}
	str x16, [sp, #16]
	adrp x16, {vg_sha256_update_scratch}
	add x16, x16, {vg_sha256_update_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_sha256_finalize_scratch}
	add x16, x16, {vg_sha256_finalize_scratch}
	str x16, [sp, #32]
	bl {vg_slhdsa_sha2_128s_det_body}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #208
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	str q31, [x9, #192]
	add sp, sp, #208
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_verify:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_sha2_thash1_n16}
	add x16, x16, {vg_slhdsa_sha2_thash1_n16}
	str x16, [sp, #0]
	adrp x16, {vg_slhdsa_sha2_thash4_n16}
	add x16, x16, {vg_slhdsa_sha2_thash4_n16}
	str x16, [sp, #8]
	adrp x16, {vg_sha256_compress}
	add x16, x16, {vg_sha256_compress}
	str x16, [sp, #16]
	adrp x16, {vg_sha256_update_scratch}
	add x16, x16, {vg_sha256_update_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_sha256_finalize_scratch}
	add x16, x16, {vg_sha256_finalize_scratch}
	str x16, [sp, #32]
	bl {vg_slhdsa_sha2_128s_verify_body}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #192
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	str q31, [x9, #80]
	str q31, [x9, #96]
	str q31, [x9, #112]
	str q31, [x9, #128]
	str q31, [x9, #144]
	str q31, [x9, #160]
	str q31, [x9, #176]
	add sp, sp, #192
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_sha2_128s_public_key:
	ldr q16, [x0, #32]
	str q16, [x1, #0]
	ldr q16, [x0, #48]
	str q16, [x1, #16]
	movi v16.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	ret
	.p2align 6

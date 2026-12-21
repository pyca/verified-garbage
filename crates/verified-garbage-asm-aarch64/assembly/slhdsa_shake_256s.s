// The functions of `src/slhdsa_shake_256s.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_256s_keygen_sha3_apple:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	str x16, [sp, #0]
	bl {vg_slhdsa_shake_256s_keygen_entry}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #160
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
	add sp, sp, #160
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_shake_256s_sign_sha3_apple:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #24]
	bl {vg_slhdsa_shake_256s_sign_entry}
	ldr x30, [sp, #32]
	add sp, sp, #48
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

vg_slhdsa_shake_256s_sign_deterministic_sha3_apple:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #24]
	bl {vg_slhdsa_shake_256s_det_body}
	ldr x30, [sp, #32]
	add sp, sp, #48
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

vg_slhdsa_shake_256s_verify_sha3_apple:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_shake_thash2_n32_sha3_apple}
	add x16, x16, {vg_slhdsa_shake_thash2_n32_sha3_apple}
	str x16, [sp, #0]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3_apple}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #32]
	bl {vg_slhdsa_shake_256s_verify_body}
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

vg_slhdsa_shake_256s_keygen_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3}
	str x16, [sp, #0]
	bl {vg_slhdsa_shake_256s_keygen_entry}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #160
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
	add sp, sp, #160
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_shake_256s_sign_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #24]
	bl {vg_slhdsa_shake_256s_sign_entry}
	ldr x30, [sp, #32]
	add sp, sp, #48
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

vg_slhdsa_shake_256s_sign_deterministic_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #24]
	bl {vg_slhdsa_shake_256s_det_body}
	ldr x30, [sp, #32]
	add sp, sp, #48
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

vg_slhdsa_shake_256s_verify_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_shake_thash2_n32_sha3}
	add x16, x16, {vg_slhdsa_shake_thash2_n32_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_slhdsa_shake_thash4_n32_sha3}
	add x16, x16, {vg_slhdsa_shake_thash4_n32_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #32]
	bl {vg_slhdsa_shake_256s_verify_body}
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

vg_slhdsa_shake_256s_keygen:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_slhdsa_shake_thash4_n32}
	add x16, x16, {vg_slhdsa_shake_thash4_n32}
	str x16, [sp, #0]
	bl {vg_slhdsa_shake_256s_keygen_entry}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #160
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
	add sp, sp, #160
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_slhdsa_shake_256s_sign:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_shake_thash4_n32}
	add x16, x16, {vg_slhdsa_shake_thash4_n32}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #24]
	bl {vg_slhdsa_shake_256s_sign_entry}
	ldr x30, [sp, #32]
	add sp, sp, #48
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

vg_slhdsa_shake_256s_sign_deterministic:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_slhdsa_shake_thash4_n32}
	add x16, x16, {vg_slhdsa_shake_thash4_n32}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #24]
	bl {vg_slhdsa_shake_256s_det_body}
	ldr x30, [sp, #32]
	add sp, sp, #48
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

vg_slhdsa_shake_256s_verify:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_slhdsa_shake_thash2_n32}
	add x16, x16, {vg_slhdsa_shake_thash2_n32}
	str x16, [sp, #0]
	adrp x16, {vg_slhdsa_shake_thash4_n32}
	add x16, x16, {vg_slhdsa_shake_thash4_n32}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #32]
	bl {vg_slhdsa_shake_256s_verify_body}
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

vg_slhdsa_shake_256s_public_key:
	ldr q16, [x0, #64]
	str q16, [x1, #0]
	ldr q16, [x0, #80]
	str q16, [x1, #16]
	ldr q16, [x0, #96]
	str q16, [x1, #32]
	ldr q16, [x0, #112]
	str q16, [x1, #48]
	movi v16.2d, #0
	tst x1, x1
	movz x0, #0, lsl #0
	ret
	.p2align 6

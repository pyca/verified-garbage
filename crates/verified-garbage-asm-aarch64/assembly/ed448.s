// The functions of `src/ed448.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_public_key_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	bl {vg_ed448_public_key_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #432
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #6, lsl #0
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
	add sp, sp, #432
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ed448_public_key:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	bl {vg_ed448_public_key_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #432
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #6, lsl #0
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
	add sp, sp, #432
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ed448_sign_cached_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	bl {vg_ed448_sign_cached_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #432
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #6, lsl #0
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
	add sp, sp, #432
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ed448_sign_cached:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	bl {vg_ed448_sign_cached_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #432
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #6, lsl #0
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
	add sp, sp, #432
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ed448_verify_sha3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch_sha3}
	add x16, x16, {vg_keccak_absorb_scratch_sha3}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch_sha3}
	add x16, x16, {vg_keccak_pad_scratch_sha3}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch_sha3}
	add x16, x16, {vg_keccak_squeeze_scratch_sha3}
	str x16, [sp, #16]
	bl {vg_ed448_verify_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #432
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #6, lsl #0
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
	add sp, sp, #432
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ed448_verify:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	str x30, [sp, #32]
	adrp x16, {vg_keccak_absorb_scratch}
	add x16, x16, {vg_keccak_absorb_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_keccak_pad_scratch}
	add x16, x16, {vg_keccak_pad_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_keccak_squeeze_scratch}
	add x16, x16, {vg_keccak_squeeze_scratch}
	str x16, [sp, #16]
	bl {vg_ed448_verify_core}
	ldr x30, [sp, #32]
	add sp, sp, #48
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #432
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #6, lsl #0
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
	add sp, sp, #432
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

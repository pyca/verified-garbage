// The functions of `src/pbkdf2_sha512_224.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha512_224_sha512:
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_sha512_update_scratch_sha512}
	add x16, x16, {vg_sha512_update_scratch_sha512}
	str x16, [sp, #0]
	adrp x16, {vg_sha512_finalize_scratch_sha512}
	add x16, x16, {vg_sha512_finalize_scratch_sha512}
	str x16, [sp, #8]
	adrp x16, {vg_hmac_sha512_224_init_scratch_sha512}
	add x16, x16, {vg_hmac_sha512_224_init_scratch_sha512}
	str x16, [sp, #16]
	adrp x16, {vg_hmac_sha512_224_finalize_scratch_sha512}
	add x16, x16, {vg_hmac_sha512_224_finalize_scratch_sha512}
	str x16, [sp, #24]
	adrp x16, {vg_sha512_compress_sha512}
	add x16, x16, {vg_sha512_compress_sha512}
	str x16, [sp, #32]
	bl {vg_pbkdf2_hmac_sha512_224_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	add x11, x30, #0
	bl {vg_wipe_3488}
	add x30, x11, #0
	ret
	.p2align 6

vg_pbkdf2_hmac_sha512_224:
	sub sp, sp, #64
	ldr xzr, [sp]
	str x30, [sp, #48]
	adrp x16, {vg_sha512_update_scratch}
	add x16, x16, {vg_sha512_update_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_sha512_finalize_scratch}
	add x16, x16, {vg_sha512_finalize_scratch}
	str x16, [sp, #8]
	adrp x16, {vg_hmac_sha512_224_init_scratch}
	add x16, x16, {vg_hmac_sha512_224_init_scratch}
	str x16, [sp, #16]
	adrp x16, {vg_hmac_sha512_224_finalize_scratch}
	add x16, x16, {vg_hmac_sha512_224_finalize_scratch}
	str x16, [sp, #24]
	adrp x16, {vg_sha512_compress}
	add x16, x16, {vg_sha512_compress}
	str x16, [sp, #32]
	bl {vg_pbkdf2_hmac_sha512_224_core}
	ldr x30, [sp, #48]
	add sp, sp, #64
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	add x11, x30, #0
	bl {vg_wipe_3488}
	add x30, x11, #0
	ret
	.p2align 6

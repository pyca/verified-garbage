// The functions of `src/ed25519.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_key_pair_sha512:
	str x30, [sp, #-16]!
	sub sp, sp, #32
	ldr xzr, [sp]
	str x0, [sp, #0]
	str x1, [sp, #8]
	str x3, [sp, #16]
	add x0, x2, #0
	add x2, x1, #0
	movz x1, #32, lsl #0
	bl {vg_sha512_digest_sha512}
	ldr x0, [sp, #0]
	ldr x1, [sp, #8]
	ldr x2, [sp, #16]
	bl {vg_ed25519_public_key_expanded}
	add sp, sp, #32
	ldr x30, [sp], #16
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	add x11, x30, #0
	bl {vg_wipe_944}
	add x30, x11, #0
	ret
	.p2align 6

vg_ed25519_key_pair:
	str x30, [sp, #-16]!
	sub sp, sp, #32
	ldr xzr, [sp]
	str x0, [sp, #0]
	str x1, [sp, #8]
	str x3, [sp, #16]
	add x0, x2, #0
	add x2, x1, #0
	movz x1, #32, lsl #0
	bl {vg_sha512_digest}
	ldr x0, [sp, #0]
	ldr x1, [sp, #8]
	ldr x2, [sp, #16]
	bl {vg_ed25519_public_key_expanded}
	add sp, sp, #32
	ldr x30, [sp], #16
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	add x11, x30, #0
	bl {vg_wipe_944}
	add x30, x11, #0
	ret
	.p2align 6

vg_ed25519_sign_expanded_sha512:
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_sha512_update_scratch_sha512}
	add x16, x16, {vg_sha512_update_scratch_sha512}
	str x16, [sp, #0]
	adrp x16, {vg_sha512_finalize_scratch_sha512}
	add x16, x16, {vg_sha512_finalize_scratch_sha512}
	str x16, [sp, #8]
	bl {vg_ed25519_sign_expanded_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	add x11, x30, #0
	bl {vg_wipe_384}
	add x30, x11, #0
	ret
	.p2align 6

vg_ed25519_sign_expanded:
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_sha512_update_scratch}
	add x16, x16, {vg_sha512_update_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_sha512_finalize_scratch}
	add x16, x16, {vg_sha512_finalize_scratch}
	str x16, [sp, #8]
	bl {vg_ed25519_sign_expanded_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	movz x0, #0, lsl #0
	add x11, x30, #0
	bl {vg_wipe_384}
	add x30, x11, #0
	ret
	.p2align 6

vg_ed25519_verify_sha512:
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_sha512_update_scratch_sha512}
	add x16, x16, {vg_sha512_update_scratch_sha512}
	str x16, [sp, #0]
	adrp x16, {vg_sha512_finalize_scratch_sha512}
	add x16, x16, {vg_sha512_finalize_scratch_sha512}
	str x16, [sp, #8]
	bl {vg_ed25519_verify_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	add x11, x30, #0
	bl {vg_wipe_384}
	add x30, x11, #0
	ret
	.p2align 6

vg_ed25519_verify:
	sub sp, sp, #32
	ldr xzr, [sp]
	str x30, [sp, #16]
	adrp x16, {vg_sha512_update_scratch}
	add x16, x16, {vg_sha512_update_scratch}
	str x16, [sp, #0]
	adrp x16, {vg_sha512_finalize_scratch}
	add x16, x16, {vg_sha512_finalize_scratch}
	str x16, [sp, #8]
	bl {vg_ed25519_verify_core}
	ldr x30, [sp, #16]
	add sp, sp, #32
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	add x11, x30, #0
	bl {vg_wipe_384}
	add x30, x11, #0
	ret
	.p2align 6

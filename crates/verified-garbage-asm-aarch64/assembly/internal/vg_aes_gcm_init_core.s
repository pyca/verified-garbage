// The functions of `src/internal/vg_aes_gcm_init_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_init_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #2560
	ldr xzr, [sp]
	add x3, sp, #0
	stp x20, x21, [x3, #136]
	stp x22, x23, [x3, #152]
	stp x24, x25, [x3, #168]
	stp x26, x27, [x3, #184]
	stp x28, x30, [x3, #200]
	str x19, [x3, #128]
	add x19, x3, #0
	add x21, x2, #0
	lsr x22, x1, #2
	add x22, x22, #6
	add x3, x19, #512
	bl {vg_aes_expand_key_scratch}
	movz x9, #0, lsl #0
	str x9, [x21, #240]
	str x9, [x21, #248]
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #96
	add x3, x21, #240
	movz x4, #1, lsl #0
	add x5, x19, #512
	umov x16, v9.d[0]
	blr x16
	ldp x20, x21, [x19, #136]
	ldp x22, x23, [x19, #152]
	ldp x24, x25, [x19, #168]
	ldp x26, x27, [x19, #184]
	ldp x28, x30, [x19, #200]
	ldr x19, [x19, #128]
	add sp, sp, #2560
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

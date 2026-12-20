// The functions of `src/pbkdf2_md5.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_md5:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #1024
	ldr xzr, [sp]
	add x7, sp, #0
	add x10, x4, #0
	add x4, x7, #0
	str x19, [x4, #384]
	str x20, [x4, #392]
	str x21, [x4, #400]
	str x22, [x4, #408]
	str x24, [x4, #416]
	str x30, [x4, #424]
	str x23, [x4, #432]
	add x23, x4, #0
	str x5, [x23, #440]
	sub w9, w10, #1
	str x9, [x23, #448]
	str x6, [x23, #456]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x2, #0
	add x22, x3, #0
	lsr x9, x20, #6
	cbz x9, 20f
	sub x9, x20, #64
	cbz x9, 22f
	add x0, x23, #704
	bl {vg_md5_init}
	add x0, x23, #704
	movz x1, #0, lsl #0
	add x2, x19, #0
	add x3, x20, #0
	add x4, x23, #0
	bl {vg_md5_update_scratch}
	add x0, x23, #704
	add x1, x20, #0
	add x2, x23, #816
	add x3, x23, #0
	bl {vg_md5_finalize_scratch}
	add x2, x23, #816
	movz x3, #16, lsl #0
	b 23f
22:
	add x2, x19, #0
	add x3, x20, #0
23:
	b 21f
20:
	add x2, x19, #0
	add x3, x20, #0
21:
	add x0, x23, #464
	add x1, x23, #544
	add x4, x23, #0
	bl {vg_hmac_md5_init_scratch}
	add x12, x23, #464
	add x13, x23, #624
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	ldp x9, x10, [x12, #64]
	stp x9, x10, [x13, #64]
	add x0, x23, #624
	movz x1, #64, lsl #0
	add x2, x21, #0
	add x3, x22, #0
	add x4, x23, #0
	bl {vg_md5_update_scratch}
	add x20, x22, #0
	ldr x22, [x23, #440]
	ldr x21, [x23, #456]
	movz x19, #1, lsl #0
	cbz x21, 24f
25:
	add x12, x23, #624
	add x13, x23, #704
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	ldp x9, x10, [x12, #64]
	stp x9, x10, [x13, #64]
	rev w9, w19
	str w9, [x23, #832]
	add x0, x23, #704
	add x1, x20, #64
	add x2, x23, #832
	movz x3, #4, lsl #0
	add x4, x23, #0
	bl {vg_md5_update_scratch}
	add x0, x23, #704
	add x1, x23, #544
	add x2, x20, #68
	add x3, x23, #784
	add x4, x23, #0
	bl {vg_hmac_md5_finalize_scratch}
	add x12, x23, #784
	add x13, x23, #800
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	add x0, x23, #464
	add x1, x23, #784
	ldr x2, [x23, #448]
	add x3, x23, #800
	add x4, x23, #0
	bl {vg_pbkdf2_hmac_md5_iterate}
	movz x11, #16, lsl #0
	sub x9, x21, #16
	lsr x9, x9, #63
	cbz x9, 26f
	add x11, x21, #0
26:
	movz x24, #0, lsl #0
27:
	add x12, x23, x24
	ldrb w9, [x12, #800]
	add x13, x22, x24
	strb w9, [x13, #0]
	add x24, x24, #1
	sub x11, x11, #1
	cbnz x11, 27b
	add x22, x22, x24
	add x19, x19, #1
	sub x21, x21, x24
	cbnz x21, 25b
24:
	ldr x19, [x23, #384]
	ldr x20, [x23, #392]
	ldr x21, [x23, #400]
	ldr x22, [x23, #408]
	ldr x24, [x23, #416]
	ldr x30, [x23, #424]
	ldr x23, [x23, #432]
	add sp, sp, #1024
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1040
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
28:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 28b
	str q31, [x9, #0]
	add sp, sp, #1040
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

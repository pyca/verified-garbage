// The functions of `src/rsa_pkcs1_sig.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_sign_precomputed:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #128
	ldr xzr, [sp]
	ldr x16, [sp, #144]
	str x16, [sp, #0]
	ldr x16, [sp, #152]
	str x16, [sp, #8]
	ldr x16, [sp, #160]
	str x16, [sp, #16]
	ldr x16, [sp, #168]
	str x16, [sp, #24]
	ldr x16, [sp, #176]
	str x16, [sp, #32]
	ldr x16, [sp, #184]
	str x16, [sp, #40]
	ldr x16, [sp, #192]
	str x16, [sp, #48]
	ldr x16, [sp, #200]
	str x16, [sp, #56]
	ldr x16, [sp, #208]
	str x16, [sp, #64]
	ldr x16, [sp, #216]
	str x16, [sp, #72]
	ldr x16, [sp, #224]
	str x16, [sp, #80]
	ldr x16, [sp, #232]
	str x16, [sp, #88]
	ldr x16, [sp, #240]
	str x16, [sp, #96]
	ldr x16, [sp, #248]
	str x16, [sp, #104]
	ldr x16, [sp, #256]
	str x16, [sp, #112]
	sub sp, sp, #1152
	ldr xzr, [sp]
	add x16, sp, #0
	str x19, [x16, #112]
	str x30, [x16, #120]
	add x19, x3, #0
	add x8, sp, #128
	add x9, x3, #0
	add w10, w6, #0
	add x6, x0, #0
	add x11, x7, #0
	ldr x12, [sp, #1152]
	bl {vg_rsa_pkcs1_encode}
	cbz x0, 20f
	add x16, sp, #0
	ldr x15, [sp, #1160]
	str x15, [x16, #0]
	ldr x15, [sp, #1168]
	str x15, [x16, #8]
	ldr x15, [sp, #1176]
	str x15, [x16, #16]
	ldr x15, [sp, #1184]
	str x15, [x16, #24]
	ldr x15, [sp, #1192]
	str x15, [x16, #32]
	ldr x15, [sp, #1200]
	str x15, [x16, #40]
	ldr x15, [sp, #1208]
	str x15, [x16, #48]
	ldr x15, [sp, #1216]
	str x15, [x16, #56]
	ldr x15, [sp, #1224]
	str x15, [x16, #64]
	ldr x15, [sp, #1232]
	str x15, [x16, #72]
	ldr x15, [sp, #1240]
	str x15, [x16, #80]
	ldr x15, [sp, #1248]
	str x15, [x16, #88]
	ldr x15, [sp, #1256]
	str x15, [x16, #96]
	ldr x15, [sp, #1264]
	str x15, [x16, #104]
	add x0, x6, #0
	add x6, x8, #0
	add x7, x19, #0
	bl {vg_rsa_private_checked_precomputed}
	add x14, sp, #128
	add x13, x19, #0
	movz x15, #0, lsl #0
22:
	strb w15, [x14, #0]
	add x14, x14, #1
	sub x13, x13, #1
	cbnz x13, 22b
	b 21f
20:
	add x14, x6, #0
	add x13, x19, #0
	movz x15, #0, lsl #0
23:
	strb w15, [x14, #0]
	add x14, x14, #1
	sub x13, x13, #1
	cbnz x13, 23b
	movz x0, #0, lsl #0
21:
	add x16, sp, #0
	ldr x19, [x16, #112]
	ldr x30, [x16, #120]
	add sp, sp, #1152
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #320
	ldr xzr, [sp]
	sub sp, sp, #4080
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #68, lsl #0
24:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 24b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #4080
	add sp, sp, #320
	add sp, sp, #128
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_rsa_pkcs1_verify_precomputed:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	ldr x16, [sp, #64]
	str x16, [sp, #0]
	ldr x16, [sp, #72]
	str x16, [sp, #8]
	ldr x16, [sp, #80]
	str x16, [sp, #16]
	ldr x16, [sp, #88]
	str x16, [sp, #24]
	ldr x16, [sp, #96]
	str x16, [sp, #32]
	ldr x8, [sp, #0]
	sub x8, x8, x1
	cbnz x8, 20f
	sub sp, sp, #2128
	ldr xzr, [sp]
	add x16, sp, #0
	str x19, [x16, #16]
	str x20, [x16, #24]
	str x21, [x16, #32]
	str x22, [x16, #40]
	str x30, [x16, #48]
	add x19, x1, #0
	add w20, w4, #0
	add x21, x5, #0
	add x22, x6, #0
	ldr x8, [sp, #2136]
	str x8, [x16, #0]
	ldr x8, [sp, #2144]
	str x8, [x16, #8]
	add x4, x2, #0
	add x5, x3, #0
	add x2, x0, #0
	add x3, x1, #0
	add x6, x7, #0
	add x7, x1, #0
	add x0, sp, #80
	ldr x2, [sp, #2152]
	ldr x3, [sp, #2160]
	bl {vg_rsa_public_precomputed_checked}
	add x16, sp, #0
	str x0, [x16, #56]
	add x8, sp, #1104
	add x9, x19, #0
	add x10, x20, #0
	add x11, x21, #0
	add x12, x22, #0
	bl {vg_rsa_pkcs1_encode}
	cbz x0, 22f
	add x14, sp, #80
	add x15, sp, #1104
	add x13, x19, #0
	movz x12, #0, lsl #0
24:
	ldrb w10, [x14, #0]
	ldrb w11, [x15, #0]
	eor x10, x10, x11
	orr x12, x12, x10
	add x14, x14, #1
	add x15, x15, #1
	sub x13, x13, #1
	cbnz x13, 24b
	sub x0, x12, #1
	lsr x0, x0, #63
	b 23f
22:
	movz x0, #0, lsl #0
23:
	add x16, sp, #0
	ldr x8, [x16, #56]
	and w0, w0, w8
	add x16, sp, #0
	ldr x19, [x16, #16]
	ldr x20, [x16, #24]
	ldr x21, [x16, #32]
	ldr x22, [x16, #40]
	ldr x30, [x16, #48]
	add sp, sp, #2128
	b 21f
20:
	movz x0, #0, lsl #0
21:
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #2144
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #33, lsl #0
25:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 25b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2144
	add sp, sp, #48
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_rsa_pkcs1_recover_precomputed:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #48
	ldr xzr, [sp]
	ldr x16, [sp, #64]
	str x16, [sp, #0]
	ldr x16, [sp, #72]
	str x16, [sp, #8]
	ldr x16, [sp, #80]
	str x16, [sp, #16]
	ldr x16, [sp, #88]
	str x16, [sp, #24]
	ldr x16, [sp, #96]
	str x16, [sp, #32]
	ldr x8, [sp, #0]
	sub x8, x8, x3
	cbnz x8, 20f
	sub sp, sp, #2128
	ldr xzr, [sp]
	add x16, sp, #0
	str x19, [x16, #16]
	str x20, [x16, #24]
	str x21, [x16, #32]
	str x22, [x16, #40]
	str x30, [x16, #48]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x3, #0
	add w22, w6, #0
	ldr x8, [sp, #2136]
	str x8, [x16, #0]
	ldr x8, [sp, #2144]
	str x8, [x16, #8]
	add x1, x3, #0
	add x6, x7, #0
	add x7, x3, #0
	add x0, sp, #80
	ldr x2, [sp, #2152]
	ldr x3, [sp, #2160]
	bl {vg_rsa_public_precomputed_checked}
	add x16, sp, #0
	str x0, [x16, #56]
	add x8, sp, #1104
	add x9, x21, #0
	add x10, x22, #0
	add x12, x20, #0
	add x11, sp, #80
	add x11, x11, x21
	sub x11, x11, x20
	bl {vg_rsa_pkcs1_encode}
	cbz x0, 22f
	add x14, sp, #80
	add x15, sp, #1104
	add x13, x21, #0
	movz x12, #0, lsl #0
24:
	ldrb w10, [x14, #0]
	ldrb w11, [x15, #0]
	eor x10, x10, x11
	orr x12, x12, x10
	add x14, x14, #1
	add x15, x15, #1
	sub x13, x13, #1
	cbnz x13, 24b
	movz x13, #1, lsl #0
	subs x12, x12, x13
	sbc x12, x12, x12
	add x16, sp, #0
	ldr x8, [x16, #56]
	subs w8, w8, w13
	sbc x8, x8, x8
	bic x12, x12, x8, ror #0
	str x12, [x16, #64]
	add x14, x19, #0
	add x12, x20, #0
	add x11, sp, #80
	add x11, x11, x21
	sub x11, x11, x20
25:
	ldrb w15, [x11, #0]
	strb w15, [x14, #0]
	add x11, x11, #1
	add x14, x14, #1
	sub x12, x12, #1
	cbnz x12, 25b
	movz x0, #1, lsl #0
	add x16, sp, #0
	ldr x9, [x16, #64]
	add x11, x19, #0
	add x12, x20, #0
26:
	ldrb w10, [x11, #0]
	and x10, x10, x9
	strb w10, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 26b
	and x0, x0, x9
	b 23f
22:
	add x14, x19, #0
	add x13, x20, #0
	movz x15, #0, lsl #0
27:
	strb w15, [x14, #0]
	add x14, x14, #1
	sub x13, x13, #1
	cbnz x13, 27b
	movz x0, #0, lsl #0
23:
	add x16, sp, #0
	ldr x19, [x16, #16]
	ldr x20, [x16, #24]
	ldr x21, [x16, #32]
	ldr x22, [x16, #40]
	ldr x30, [x16, #48]
	add sp, sp, #2128
	b 21f
20:
	add x14, x0, #0
	add x13, x1, #0
	movz x15, #0, lsl #0
28:
	strb w15, [x14, #0]
	add x14, x14, #1
	sub x13, x13, #1
	cbnz x13, 28b
	movz x0, #0, lsl #0
21:
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #2144
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #33, lsl #0
29:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 29b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2144
	add sp, sp, #48
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

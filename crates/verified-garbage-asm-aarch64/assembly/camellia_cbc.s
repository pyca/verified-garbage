// The functions of `src/camellia_cbc.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_cbc_encrypt_chained:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #3344
	ldr xzr, [sp]
	add x5, sp, #0
	add x5, x5, #0
	str x19, [x5, #3152]
	str x20, [x5, #3160]
	str x21, [x5, #3168]
	str x22, [x5, #3176]
	str x23, [x5, #3184]
	str x24, [x5, #3192]
	str x25, [x5, #3200]
	str x26, [x5, #3208]
	str x27, [x5, #3216]
	str x28, [x5, #3224]
	add x19, x2, #0
	cbz x4, 20f
	ldr x6, [x3, #0]
	ldr x7, [x2, #0]
	eor x6, x6, x7
	str x6, [x3, #0]
	ldr x6, [x3, #8]
	ldr x7, [x2, #8]
	eor x6, x6, x7
	str x6, [x3, #8]
20:
	add x23, x3, #0
	add x24, x4, #0
	add x20, x30, #0
	add x22, x5, #0
	add x26, x1, #0
	add x2, x5, #0
	movz x3, #418, lsl #0
	bl {vg_camellia_prepare_encrypt_keys}
	add x5, x22, #0
	add x30, x20, #0
	cbz x24, 21f
22:
	ldr x6, [x23, #0]
	str x6, [x5, #768]
	ldr x6, [x23, #8]
	str x6, [x5, #776]
	add x20, x30, #0
	add x0, x26, #0
	add x1, x5, #0
	movz x2, #418, lsl #0
	bl {vg_camellia_encrypt_prepared}
	add x5, x22, #0
	add x30, x20, #0
	ldr x6, [x5, #768]
	str x6, [x23, #0]
	ldr x6, [x5, #776]
	str x6, [x23, #8]
	sub x24, x24, #1
	cbz x24, 23f
	ldr x6, [x23, #16]
	ldr x7, [x5, #768]
	eor x6, x6, x7
	str x6, [x23, #16]
	ldr x6, [x23, #24]
	ldr x7, [x5, #776]
	eor x6, x6, x7
	str x6, [x23, #24]
23:
	add x23, x23, #16
	cbnz x24, 22b
	ldr x6, [x5, #768]
	str x6, [x19, #0]
	ldr x6, [x5, #776]
	str x6, [x19, #8]
21:
	ldr x19, [x5, #3152]
	ldr x20, [x5, #3160]
	ldr x21, [x5, #3168]
	ldr x22, [x5, #3176]
	ldr x23, [x5, #3184]
	ldr x24, [x5, #3192]
	ldr x25, [x5, #3200]
	ldr x26, [x5, #3208]
	ldr x27, [x5, #3216]
	ldr x28, [x5, #3224]
	add sp, sp, #3344
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #3344
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #52, lsl #0
24:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 24b
	str q31, [x9, #0]
	add sp, sp, #3344
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_camellia_cbc_decrypt_chained:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #3344
	ldr xzr, [sp]
	add x5, sp, #0
	add x5, x5, #0
	str x19, [x5, #3248]
	str x20, [x5, #3256]
	str x21, [x5, #3264]
	str x22, [x5, #3272]
	str x23, [x5, #3280]
	str x24, [x5, #3288]
	str x25, [x5, #3296]
	str x26, [x5, #3304]
	str x27, [x5, #3312]
	str x28, [x5, #3320]
	ldr x6, [x2, #0]
	str x6, [x5, #3328]
	ldr x6, [x2, #8]
	str x6, [x5, #3336]
	cbz x4, 20f
	sub x7, x4, #1
	lsl x7, x7, #4
	add x7, x7, x3
	ldr x6, [x7, #0]
	str x6, [x2, #0]
	ldr x6, [x7, #8]
	str x6, [x2, #8]
20:
	add x23, x3, #0
	add x24, x4, #0
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	dup v26.2d, x1
	movz x2, #1, lsl #0
	add x3, x5, #0
	movz x4, #406, lsl #0
	bl {vg_camellia_prepare_keys}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	umov x4, v26.d[0]
	cbz x24, 21f
22:
	lsr x13, x24, #3
	cbnz x13, 23f
	add x16, x24, #0
	b 24f
23:
	movz x16, #8, lsl #0
24:
	add x14, x5, #0
	add x14, x14, #3024
	add x15, x23, #0
	add x17, x16, #0
25:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 25b
	dup v28.2d, x30
	dup v27.2d, x5
	dup v29.2d, x23
	dup v30.2d, x24
	dup v26.2d, x4
	add x0, x4, #0
	add x1, x5, #0
	movz x2, #406, lsl #0
	bl {vg_camellia_crypt_prepared}
	umov x5, v27.d[0]
	umov x30, v28.d[0]
	umov x23, v29.d[0]
	umov x24, v30.d[0]
	umov x4, v26.d[0]
	lsr x13, x24, #3
	cbnz x13, 26f
	add x16, x24, #0
	b 27f
26:
	movz x16, #8, lsl #0
27:
	add x14, x5, #0
	add x14, x14, #3024
	add x15, x23, #0
	add x17, x16, #0
28:
	ldr x8, [x14, #0]
	ldr x9, [x5, #3328]
	eor x8, x8, x9
	str x8, [x14, #0]
	ldr x8, [x14, #8]
	ldr x9, [x5, #3336]
	eor x8, x8, x9
	str x8, [x14, #8]
	ldr x8, [x15, #0]
	str x8, [x5, #3328]
	ldr x8, [x15, #8]
	str x8, [x5, #3336]
	ldr x8, [x14, #0]
	str x8, [x15, #0]
	ldr x8, [x14, #8]
	str x8, [x15, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 28b
	add x23, x15, #0
	sub x24, x24, x16
	cbnz x24, 22b
21:
	ldr x19, [x5, #3248]
	ldr x20, [x5, #3256]
	ldr x21, [x5, #3264]
	ldr x22, [x5, #3272]
	ldr x23, [x5, #3280]
	ldr x24, [x5, #3288]
	ldr x25, [x5, #3296]
	ldr x26, [x5, #3304]
	ldr x27, [x5, #3312]
	ldr x28, [x5, #3320]
	add sp, sp, #3344
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #3344
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #52, lsl #0
29:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 29b
	str q31, [x9, #0]
	add sp, sp, #3344
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

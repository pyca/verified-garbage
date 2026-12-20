// The functions of `src/camellia_ofb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_ofb:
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
	ldr x6, [x19, #0]
	str x6, [x5, #768]
	ldr x6, [x19, #8]
	str x6, [x5, #776]
	cbz x24, 20f
21:
	add x20, x30, #0
	add x0, x26, #0
	add x1, x5, #0
	movz x2, #418, lsl #0
	bl {vg_camellia_encrypt_prepared}
	add x5, x22, #0
	add x30, x20, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #768]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #8]
	ldr x7, [x5, #776]
	eor x6, x6, x7
	str x6, [x23, #8]
	add x23, x23, #16
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #768]
	str x6, [x19, #0]
	ldr x6, [x5, #776]
	str x6, [x19, #8]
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
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	str q31, [x9, #0]
	add sp, sp, #3344
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_camellia_ofb_final:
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
	ldr x6, [x19, #0]
	str x6, [x5, #768]
	ldr x6, [x19, #8]
	str x6, [x5, #776]
	cbz x24, 20f
21:
	add x20, x30, #0
	add x0, x26, #0
	add x1, x5, #0
	movz x2, #418, lsl #0
	bl {vg_camellia_encrypt_prepared}
	add x5, x22, #0
	add x30, x20, #0
	lsr x8, x24, #4
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #768]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #8]
	ldr x7, [x5, #776]
	eor x6, x6, x7
	str x6, [x23, #8]
	add x23, x23, #16
	sub x24, x24, #16
	b 23f
22:
	add x9, x5, #768
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x23, #0]
	eor x7, x7, x6
	strb w7, [x23, #0]
	add x9, x9, #1
	add x23, x23, #1
	sub x24, x24, #1
	cbnz x24, 24b
23:
	cbnz x24, 21b
20:
	ldr x6, [x5, #768]
	str x6, [x19, #0]
	ldr x6, [x5, #776]
	str x6, [x19, #8]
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
25:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 25b
	str q31, [x9, #0]
	add sp, sp, #3344
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

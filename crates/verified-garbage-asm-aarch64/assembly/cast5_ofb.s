// The functions of `src/cast5_ofb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_ofb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #112
	ldr xzr, [sp]
	add x5, sp, #0
	add x5, x5, #0
	str x19, [x5, #8]
	str x20, [x5, #16]
	str x21, [x5, #24]
	str x22, [x5, #32]
	str x23, [x5, #40]
	str x24, [x5, #48]
	str x25, [x5, #56]
	str x26, [x5, #64]
	str x27, [x5, #72]
	str x28, [x5, #80]
	add x25, x2, #0
	add x23, x3, #0
	add x24, x4, #0
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	add x22, x5, #0
	add x2, x5, #0
	add x26, x30, #0
	bl {vg_cast5_encrypt_block}
	add x30, x26, #0
	add x5, x22, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	add x23, x23, #8
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #0]
	str x6, [x25, #0]
	ldr x19, [x5, #8]
	ldr x20, [x5, #16]
	ldr x21, [x5, #24]
	ldr x22, [x5, #32]
	ldr x23, [x5, #40]
	ldr x24, [x5, #48]
	ldr x25, [x5, #56]
	ldr x26, [x5, #64]
	ldr x27, [x5, #72]
	ldr x28, [x5, #80]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	str x17, [sp, #96]
	add sp, sp, #112
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x10, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	tst x4, x4
	sub sp, sp, #112
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	stp q31, q31, [x9, #64]
	str q31, [x9, #96]
	add sp, sp, #112
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_cast5_ofb_final:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #112
	ldr xzr, [sp]
	add x5, sp, #0
	add x5, x5, #0
	str x19, [x5, #8]
	str x20, [x5, #16]
	str x21, [x5, #24]
	str x22, [x5, #32]
	str x23, [x5, #40]
	str x24, [x5, #48]
	str x25, [x5, #56]
	str x26, [x5, #64]
	str x27, [x5, #72]
	str x28, [x5, #80]
	add x25, x2, #0
	add x23, x3, #0
	add x24, x4, #0
	ldr x6, [x25, #0]
	str x6, [x5, #0]
	cbz x24, 20f
21:
	add x22, x5, #0
	add x2, x5, #0
	add x26, x30, #0
	bl {vg_cast5_encrypt_block}
	add x30, x26, #0
	add x5, x22, #0
	lsr x8, x24, #3
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #0]
	eor x6, x6, x7
	str x6, [x23, #0]
	add x23, x23, #8
	sub x24, x24, #8
	b 23f
22:
	add x9, x5, #0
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
	ldr x6, [x5, #0]
	str x6, [x25, #0]
	ldr x19, [x5, #8]
	ldr x20, [x5, #16]
	ldr x21, [x5, #24]
	ldr x22, [x5, #32]
	ldr x23, [x5, #40]
	ldr x24, [x5, #48]
	ldr x25, [x5, #56]
	ldr x26, [x5, #64]
	ldr x27, [x5, #72]
	ldr x28, [x5, #80]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	str x17, [sp, #96]
	add sp, sp, #112
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x10, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	tst x4, x4
	sub sp, sp, #112
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	stp q31, q31, [x9, #64]
	str q31, [x9, #96]
	add sp, sp, #112
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

// The functions of `src/triple_des_cfb8.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_cfb8_encrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #560
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #464]
	str x20, [x5, #472]
	str x21, [x5, #480]
	str x22, [x5, #488]
	str x23, [x5, #496]
	str x24, [x5, #504]
	str x25, [x5, #512]
	str x26, [x5, #520]
	str x27, [x5, #528]
	str x28, [x5, #536]
	add x28, x1, #0
	add x2, x2, #0
	add x3, x3, #0
	add x4, x0, #0
	cbz x3, 20f
21:
	ldr x6, [x28, #0]
	str x6, [x5, #456]
	add x14, x4, #0
	add x15, x5, #0
	ldr x5, [x15, #456]
	rev x5, x5
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	rev x5, x5
	str x5, [x15, #456]
	add x5, x15, #0
	ldrb w6, [x2, #0]
	ldrb w7, [x5, #456]
	eor x6, x6, x7
	strb w6, [x2, #0]
	ldrb w7, [x28, #1]
	strb w7, [x28, #0]
	ldrb w7, [x28, #2]
	strb w7, [x28, #1]
	ldrb w7, [x28, #3]
	strb w7, [x28, #2]
	ldrb w7, [x28, #4]
	strb w7, [x28, #3]
	ldrb w7, [x28, #5]
	strb w7, [x28, #4]
	ldrb w7, [x28, #6]
	strb w7, [x28, #5]
	ldrb w7, [x28, #7]
	strb w7, [x28, #6]
	strb w6, [x28, #7]
	add x2, x2, #1
	sub x3, x3, #1
	cbnz x3, 21b
20:
	ldr x19, [x5, #464]
	ldr x20, [x5, #472]
	ldr x21, [x5, #480]
	ldr x22, [x5, #488]
	ldr x23, [x5, #496]
	ldr x24, [x5, #504]
	ldr x25, [x5, #512]
	ldr x26, [x5, #520]
	ldr x27, [x5, #528]
	ldr x28, [x5, #536]
	add sp, sp, #560
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #560
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #8, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #560
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_triple_des_cfb8_decrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #560
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #464]
	str x20, [x5, #472]
	str x21, [x5, #480]
	str x22, [x5, #488]
	str x23, [x5, #496]
	str x24, [x5, #504]
	str x25, [x5, #512]
	str x26, [x5, #520]
	str x27, [x5, #528]
	str x28, [x5, #536]
	add x28, x1, #0
	add x2, x2, #0
	add x3, x3, #0
	add x4, x0, #0
	cbz x3, 20f
21:
	ldr x6, [x28, #0]
	str x6, [x5, #456]
	add x14, x4, #0
	add x15, x5, #0
	ldr x5, [x15, #456]
	rev x5, x5
	add x9, x30, #0
	bl {vg_triple_des_prep}
	add x30, x9, #0
	add x10, x15, #0
	movz x13, #8, lsl #0
	dup v7.2d, x30
	bl {vg_triple_des_crypt}
	umov x30, v7.d[0]
	ldr x19, [x15, #384]
	ldr x20, [x15, #392]
	ldr x21, [x15, #400]
	ldr x22, [x15, #408]
	ldr x23, [x15, #416]
	ldr x24, [x15, #424]
	ldr x25, [x15, #432]
	ldr x26, [x15, #440]
	ldr x27, [x15, #448]
	rev x5, x5
	str x5, [x15, #456]
	add x5, x15, #0
	ldrb w6, [x2, #0]
	ldrb w7, [x5, #456]
	eor x7, x7, x6
	strb w7, [x2, #0]
	ldrb w7, [x28, #1]
	strb w7, [x28, #0]
	ldrb w7, [x28, #2]
	strb w7, [x28, #1]
	ldrb w7, [x28, #3]
	strb w7, [x28, #2]
	ldrb w7, [x28, #4]
	strb w7, [x28, #3]
	ldrb w7, [x28, #5]
	strb w7, [x28, #4]
	ldrb w7, [x28, #6]
	strb w7, [x28, #5]
	ldrb w7, [x28, #7]
	strb w7, [x28, #6]
	strb w6, [x28, #7]
	add x2, x2, #1
	sub x3, x3, #1
	cbnz x3, 21b
20:
	ldr x19, [x5, #464]
	ldr x20, [x5, #472]
	ldr x21, [x5, #480]
	ldr x22, [x5, #488]
	ldr x23, [x5, #496]
	ldr x24, [x5, #504]
	ldr x25, [x5, #512]
	ldr x26, [x5, #520]
	ldr x27, [x5, #528]
	ldr x28, [x5, #536]
	add sp, sp, #560
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #560
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #8, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #560
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

// The functions of `src/internal/vg_rsa_square_4_4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_square_4_4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v30.d[1], x30
	ldr x12, [x0, #48]
	lsr x3, x12, #4
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 20f
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	cbnz x3, 22f
	ldr x8, [x0, #80]
	ldr x9, [x0, #96]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #96]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	b 23f
22:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #96]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_square_wide}
	bl {vg_mont_square_redc}
	ldr x5, [x0, #96]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
23:
	b 21f
20:
	cbz x4, 24f
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	cbnz x3, 26f
	ldr x8, [x0, #80]
	ldr x9, [x0, #96]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #96]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	b 27f
26:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #96]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_square_wide}
	bl {vg_mont_square_redc}
	ldr x5, [x0, #96]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
27:
	b 25f
24:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #96]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, x12
	add x14, x14, #2
28:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 28b
	add x5, x8, #8
	add x11, x9, #8
	movz x13, #1, lsl #0
	sub x6, x12, #1
29:
	ldr x1, [x11, #0]
	add x16, x5, #0
	add x17, x9, #0
	adds x2, x7, x7
	lsr x14, x13, #2
	cbnz x14, 210f
	b 211f
210:
212:
	ldr x3, [x17, #0]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #0]
	adds x4, x4, x3
	str x4, [x16, #0]
	ldr x3, [x17, #8]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #8]
	adds x4, x4, x3
	str x4, [x16, #8]
	ldr x3, [x17, #16]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #16]
	adds x4, x4, x3
	str x4, [x16, #16]
	ldr x3, [x17, #24]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #24]
	adds x4, x4, x3
	str x4, [x16, #24]
	add x16, x16, #32
	add x17, x17, #32
	sub x14, x14, #1
	cbnz x14, 212b
211:
	movz x3, #3, lsl #0
	and x14, x13, x3
	cbnz x14, 213f
	b 214f
213:
215:
	ldr x3, [x17, #0]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #0]
	adds x4, x4, x3
	str x4, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 215b
214:
	adc x2, x2, x7
	str x2, [x16, #0]
	add x5, x5, #8
	add x11, x11, #8
	add x13, x13, #1
	sub x6, x6, #1
	cbnz x6, 29b
	add x16, x8, #0
	add x11, x9, #0
	add x14, x12, #0
	movz x5, #0, lsl #0
216:
	ldr x1, [x11, #0]
	mul x2, x1, x1
	umulh x1, x1, x1
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	adds x3, x3, x3
	adcs x4, x4, x4
	adc x6, x7, x7
	adds x3, x3, x2
	adcs x4, x4, x1
	adc x6, x6, x7
	adds x3, x3, x5
	adcs x4, x4, x7
	adc x5, x6, x7
	str x3, [x16, #0]
	str x4, [x16, #8]
	add x16, x16, #16
	add x11, x11, #8
	sub x14, x14, #1
	cbnz x14, 216b
	str x5, [x16, #0]
	ldr x16, [x0, #96]
	str x19, [x16, #0]
	str x20, [x16, #8]
	str x21, [x16, #16]
	str x22, [x16, #24]
	str x23, [x16, #32]
	str x24, [x16, #40]
	str x25, [x16, #48]
	str x26, [x16, #56]
	str x27, [x16, #64]
	str x28, [x16, #72]
	str x30, [x16, #80]
	bl {vg_mont_redc8}
	ldr x16, [x0, #96]
	ldr x19, [x16, #0]
	ldr x20, [x16, #8]
	ldr x21, [x16, #16]
	ldr x22, [x16, #24]
	ldr x23, [x16, #32]
	ldr x24, [x16, #40]
	ldr x25, [x16, #48]
	ldr x26, [x16, #56]
	ldr x27, [x16, #64]
	ldr x28, [x16, #72]
	ldr x30, [x16, #80]
	ldr x5, [x0, #96]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
25:
21:
	umov x30, v30.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

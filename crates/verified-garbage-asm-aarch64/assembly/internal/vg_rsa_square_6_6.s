// The functions of `src/internal/vg_rsa_square_6_6.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_square_6_6:
	mov v30.d[1], x30
	ldr x12, [x0, #48]
	lsr x3, x12, #4
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 20f
	ldr x12, [x0, #48]
	lsr x3, x12, #4
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 22f
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	cbnz x3, 24f
	ldr x8, [x0, #80]
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x11, [x0, #112]
	ldr x5, [x0, #112]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	b 25f
24:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_square_wide}
	bl {vg_mont_square_redc}
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
25:
	b 23f
22:
	cbz x4, 26f
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	cbnz x3, 28f
	ldr x8, [x0, #80]
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x11, [x0, #112]
	ldr x5, [x0, #112]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	b 29f
28:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_square_wide}
	bl {vg_mont_square_redc}
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
29:
	b 27f
26:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, x12
	add x14, x14, #2
210:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 210b
	add x5, x8, #8
	add x11, x9, #8
	movz x13, #1, lsl #0
	sub x6, x12, #1
211:
	ldr x1, [x11, #0]
	add x16, x5, #0
	add x17, x9, #0
	adds x2, x7, x7
	lsr x14, x13, #2
	cbnz x14, 212f
	b 213f
212:
214:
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
	cbnz x14, 214b
213:
	movz x3, #3, lsl #0
	and x14, x13, x3
	cbnz x14, 215f
	b 216f
215:
217:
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
	cbnz x14, 217b
216:
	adc x2, x2, x7
	str x2, [x16, #0]
	add x5, x5, #8
	add x11, x11, #8
	add x13, x13, #1
	sub x6, x6, #1
	cbnz x6, 211b
	add x16, x8, #0
	add x11, x9, #0
	add x14, x12, #0
	movz x5, #0, lsl #0
218:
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
	cbnz x14, 218b
	str x5, [x16, #0]
	ldr x16, [x0, #112]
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
	ldr x16, [x0, #112]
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
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
27:
23:
	b 21f
20:
	cbz x4, 219f
	ldr x12, [x0, #48]
	lsr x3, x12, #4
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 221f
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	cbnz x3, 223f
	ldr x8, [x0, #80]
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x11, [x0, #112]
	ldr x5, [x0, #112]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	b 224f
223:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_square_wide}
	bl {vg_mont_square_redc}
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
224:
	b 222f
221:
	cbz x4, 225f
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	cbnz x3, 227f
	ldr x8, [x0, #80]
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x11, [x0, #112]
	ldr x5, [x0, #112]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	b 228f
227:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_square_wide}
	bl {vg_mont_square_redc}
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
228:
	b 226f
225:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, x12
	add x14, x14, #2
229:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 229b
	add x5, x8, #8
	add x11, x9, #8
	movz x13, #1, lsl #0
	sub x6, x12, #1
230:
	ldr x1, [x11, #0]
	add x16, x5, #0
	add x17, x9, #0
	adds x2, x7, x7
	lsr x14, x13, #2
	cbnz x14, 231f
	b 232f
231:
233:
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
	cbnz x14, 233b
232:
	movz x3, #3, lsl #0
	and x14, x13, x3
	cbnz x14, 234f
	b 235f
234:
236:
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
	cbnz x14, 236b
235:
	adc x2, x2, x7
	str x2, [x16, #0]
	add x5, x5, #8
	add x11, x11, #8
	add x13, x13, #1
	sub x6, x6, #1
	cbnz x6, 230b
	add x16, x8, #0
	add x11, x9, #0
	add x14, x12, #0
	movz x5, #0, lsl #0
237:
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
	cbnz x14, 237b
	str x5, [x16, #0]
	ldr x16, [x0, #112]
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
	ldr x16, [x0, #112]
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
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish}
226:
222:
	b 220f
219:
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, x12
	lsr x14, x14, #3
238:
	str x7, [x16, #0]
	str x7, [x16, #8]
	str x7, [x16, #16]
	str x7, [x16, #24]
	str x7, [x16, #32]
	str x7, [x16, #40]
	str x7, [x16, #48]
	str x7, [x16, #56]
	add x16, x16, #64
	sub x14, x14, #1
	cbnz x14, 238b
	str x7, [x16, #0]
	str x7, [x16, #8]
	mov v16.d[0], x19
	mov v17.d[0], x20
	mov v18.d[0], x21
	mov v19.d[0], x22
	mov v20.d[0], x23
	mov v21.d[0], x24
	mov v22.d[0], x25
	mov v23.d[0], x26
	mov v24.d[0], x27
	mov v25.d[0], x28
	mov v26.d[0], x30
	ldr x8, [x0, #112]
	lsr x12, x12, #3
239:
	ldr x17, [x0, #112]
	sub x16, x8, x17
	lsl x16, x16, #1
	ldr x13, [x0, #80]
	add x13, x13, #16
	add x16, x16, x13
	ldr x2, [x8, #0]
	ldr x3, [x8, #8]
	ldr x4, [x8, #16]
	ldr x5, [x8, #24]
	ldr x6, [x8, #32]
	ldr x9, [x8, #40]
	ldr x11, [x8, #48]
	ldr x27, [x8, #56]
	mul x13, x3, x2
	adds x20, x7, x13
	adc x21, x7, x7
	umulh x13, x3, x2
	adds x21, x21, x13
	str x20, [x16, #8]
	mul x13, x4, x2
	adds x21, x21, x13
	mul x13, x4, x3
	adcs x22, x7, x13
	adc x23, x7, x7
	umulh x13, x4, x2
	adds x22, x22, x13
	umulh x13, x4, x3
	adcs x23, x23, x13
	str x21, [x16, #16]
	mul x13, x5, x2
	adds x22, x22, x13
	mul x13, x5, x3
	adcs x23, x23, x13
	mul x13, x5, x4
	adcs x24, x7, x13
	adc x25, x7, x7
	umulh x13, x5, x2
	adds x23, x23, x13
	umulh x13, x5, x3
	adcs x24, x24, x13
	umulh x13, x5, x4
	adcs x25, x25, x13
	str x22, [x16, #24]
	mul x13, x6, x2
	adds x23, x23, x13
	mul x13, x6, x3
	adcs x24, x24, x13
	mul x13, x6, x4
	adcs x25, x25, x13
	mul x13, x6, x5
	adcs x26, x7, x13
	adc x19, x7, x7
	umulh x13, x6, x2
	adds x24, x24, x13
	umulh x13, x6, x3
	adcs x25, x25, x13
	umulh x13, x6, x4
	adcs x26, x26, x13
	umulh x13, x6, x5
	adcs x19, x19, x13
	str x23, [x16, #32]
	mul x13, x9, x2
	adds x24, x24, x13
	mul x13, x9, x3
	adcs x25, x25, x13
	mul x13, x9, x4
	adcs x26, x26, x13
	mul x13, x9, x5
	adcs x19, x19, x13
	mul x13, x9, x6
	adcs x20, x7, x13
	adc x21, x7, x7
	umulh x13, x9, x2
	adds x25, x25, x13
	umulh x13, x9, x3
	adcs x26, x26, x13
	umulh x13, x9, x4
	adcs x19, x19, x13
	umulh x13, x9, x5
	adcs x20, x20, x13
	umulh x13, x9, x6
	adcs x21, x21, x13
	str x24, [x16, #40]
	mul x13, x11, x2
	adds x25, x25, x13
	mul x13, x11, x3
	adcs x26, x26, x13
	mul x13, x11, x4
	adcs x19, x19, x13
	mul x13, x11, x5
	adcs x20, x20, x13
	mul x13, x11, x6
	adcs x21, x21, x13
	mul x13, x11, x9
	adcs x22, x7, x13
	adc x23, x7, x7
	umulh x13, x11, x2
	adds x26, x26, x13
	umulh x13, x11, x3
	adcs x19, x19, x13
	umulh x13, x11, x4
	adcs x20, x20, x13
	umulh x13, x11, x5
	adcs x21, x21, x13
	umulh x13, x11, x6
	adcs x22, x22, x13
	umulh x13, x11, x9
	adcs x23, x23, x13
	str x25, [x16, #48]
	mul x13, x27, x2
	adds x26, x26, x13
	mul x13, x27, x3
	adcs x19, x19, x13
	mul x13, x27, x4
	adcs x20, x20, x13
	mul x13, x27, x5
	adcs x21, x21, x13
	mul x13, x27, x6
	adcs x22, x22, x13
	mul x13, x27, x9
	adcs x23, x23, x13
	mul x13, x27, x11
	adcs x24, x7, x13
	adc x25, x7, x7
	umulh x13, x27, x2
	adds x19, x19, x13
	umulh x13, x27, x3
	adcs x20, x20, x13
	umulh x13, x27, x4
	adcs x21, x21, x13
	umulh x13, x27, x5
	adcs x22, x22, x13
	umulh x13, x27, x6
	adcs x23, x23, x13
	umulh x13, x27, x9
	adcs x24, x24, x13
	umulh x13, x27, x11
	adcs x25, x25, x13
	str x26, [x16, #56]
	str x19, [x16, #64]
	str x20, [x16, #72]
	str x21, [x16, #80]
	str x22, [x16, #88]
	str x23, [x16, #96]
	str x24, [x16, #104]
	str x25, [x16, #112]
	movz x10, #0, lsl #0
	ldr x17, [x0, #112]
	sub x16, x8, x17
	ldr x13, [x0, #80]
	add x13, x13, #16
	add x16, x16, x13
	ldr x15, [x0, #48]
	lsr x15, x15, #3
	sub x15, x15, x12
	cbnz x15, 240f
	b 241f
240:
242:
	ldr x19, [x16, #0]
	ldr x20, [x16, #8]
	ldr x21, [x16, #16]
	ldr x22, [x16, #24]
	ldr x23, [x16, #32]
	ldr x24, [x16, #40]
	ldr x25, [x16, #48]
	ldr x26, [x16, #56]
	ldr x2, [x17, #8]
	ldr x3, [x17, #16]
	ldr x4, [x17, #24]
	ldr x5, [x17, #32]
	ldr x6, [x17, #40]
	ldr x9, [x17, #48]
	ldr x11, [x17, #56]
	adds x1, x7, x7
	adc x1, x7, x7
	ldr x27, [x8, #0]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #8]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #16]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #24]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #32]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #40]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #48]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	adc x1, x7, x7
	ldr x27, [x8, #56]
	ldr x13, [x17, #0]
	mul x13, x27, x13
	mul x14, x27, x2
	mul x28, x27, x3
	mul x30, x27, x4
	adds x19, x19, x13
	mul x13, x27, x5
	adcs x20, x20, x14
	mul x14, x27, x6
	adcs x21, x21, x28
	mul x28, x27, x9
	adcs x22, x22, x30
	mul x30, x27, x11
	adcs x23, x23, x13
	ldr x13, [x17, #0]
	umulh x13, x27, x13
	adcs x24, x24, x14
	umulh x14, x27, x2
	adcs x25, x25, x28
	umulh x28, x27, x3
	adcs x26, x26, x30
	umulh x30, x27, x4
	adc x1, x1, x7
	str x19, [x16, #0]
	add x16, x16, #8
	adds x19, x20, x13
	umulh x13, x27, x5
	adcs x20, x21, x14
	umulh x14, x27, x6
	adcs x21, x22, x28
	umulh x28, x27, x9
	adcs x22, x23, x30
	umulh x30, x27, x11
	adcs x23, x24, x13
	adcs x24, x25, x14
	adcs x25, x26, x28
	adcs x26, x1, x30
	movz x1, #1, lsl #0
	subs x1, x10, x1
	ldr x13, [x16, #0]
	adcs x19, x19, x13
	ldr x13, [x16, #8]
	adcs x20, x20, x13
	ldr x13, [x16, #16]
	adcs x21, x21, x13
	ldr x13, [x16, #24]
	adcs x22, x22, x13
	ldr x13, [x16, #32]
	adcs x23, x23, x13
	ldr x13, [x16, #40]
	adcs x24, x24, x13
	ldr x13, [x16, #48]
	adcs x25, x25, x13
	ldr x13, [x16, #56]
	adcs x26, x26, x13
	adc x10, x7, x7
	str x19, [x16, #0]
	str x20, [x16, #8]
	str x21, [x16, #16]
	str x22, [x16, #24]
	str x23, [x16, #32]
	str x24, [x16, #40]
	str x25, [x16, #48]
	str x26, [x16, #56]
	add x17, x17, #64
	sub x15, x15, #1
	cbnz x15, 242b
241:
	ldr x17, [x0, #112]
	sub x16, x8, x17
	lsl x16, x16, #1
	ldr x13, [x0, #80]
	add x13, x13, #16
	add x16, x16, x13
	ldr x13, [x16, #64]
	adds x13, x13, x10
	str x13, [x16, #64]
	ldr x13, [x16, #72]
	adcs x13, x13, x7
	str x13, [x16, #72]
	ldr x13, [x16, #80]
	adcs x13, x13, x7
	str x13, [x16, #80]
	ldr x13, [x16, #88]
	adcs x13, x13, x7
	str x13, [x16, #88]
	ldr x13, [x16, #96]
	adcs x13, x13, x7
	str x13, [x16, #96]
	ldr x13, [x16, #104]
	adcs x13, x13, x7
	str x13, [x16, #104]
	ldr x13, [x16, #112]
	adcs x13, x13, x7
	str x13, [x16, #112]
	add x8, x8, #64
	sub x12, x12, #1
	cbnz x12, 239b
	umov x19, v16.d[0]
	umov x20, v17.d[0]
	umov x21, v18.d[0]
	umov x22, v19.d[0]
	umov x23, v20.d[0]
	umov x24, v21.d[0]
	umov x25, v22.d[0]
	umov x26, v23.d[0]
	umov x27, v24.d[0]
	umov x28, v25.d[0]
	umov x30, v26.d[0]
	ldr x8, [x0, #80]
	add x8, x8, #16
	ldr x9, [x0, #112]
	ldr x10, [x0, #64]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x11, x9, #0
	lsr x14, x12, #2
	adds x5, x7, x7
243:
	ldr x1, [x11, #0]
	mul x2, x1, x1
	umulh x1, x1, x1
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x6, x4, x3, #63
	extr x3, x3, x5, #63
	add x5, x4, #0
	adcs x3, x3, x2
	adcs x6, x6, x1
	str x3, [x16, #0]
	str x6, [x16, #8]
	ldr x1, [x11, #8]
	mul x2, x1, x1
	umulh x1, x1, x1
	ldr x3, [x16, #16]
	ldr x4, [x16, #24]
	extr x6, x4, x3, #63
	extr x3, x3, x5, #63
	add x5, x4, #0
	adcs x3, x3, x2
	adcs x6, x6, x1
	str x3, [x16, #16]
	str x6, [x16, #24]
	ldr x1, [x11, #16]
	mul x2, x1, x1
	umulh x1, x1, x1
	ldr x3, [x16, #32]
	ldr x4, [x16, #40]
	extr x6, x4, x3, #63
	extr x3, x3, x5, #63
	add x5, x4, #0
	adcs x3, x3, x2
	adcs x6, x6, x1
	str x3, [x16, #32]
	str x6, [x16, #40]
	ldr x1, [x11, #24]
	mul x2, x1, x1
	umulh x1, x1, x1
	ldr x3, [x16, #48]
	ldr x4, [x16, #56]
	extr x6, x4, x3, #63
	extr x3, x3, x5, #63
	add x5, x4, #0
	adcs x3, x3, x2
	adcs x6, x6, x1
	str x3, [x16, #48]
	str x6, [x16, #56]
	add x16, x16, #64
	add x11, x11, #32
	sub x14, x14, #1
	cbnz x14, 243b
	lsr x5, x5, #63
	adc x5, x5, x7
	str x5, [x16, #0]
	ldr x16, [x0, #112]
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
	ldr x16, [x0, #112]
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
	ldr x5, [x0, #112]
	ldr x6, [x0, #80]
	bl {vg_mont_finish4}
220:
21:
	umov x30, v30.d[1]
	ret
	.p2align 6

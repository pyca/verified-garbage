// The functions of `src/rsa.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_public_precompute:
	str x0, [x4, #128]
	str x2, [x4, #136]
	str x3, [x4, #144]
	add x0, x4, #0
	ldrb w5, [x2, #0]
	sub x6, x3, #1
	add x6, x2, x6
	ldrb w6, [x6, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x10, x5, x8
	csel x10, x8, x7, hs
	and x6, x6, x8
	sub x11, x3, #64
	lsl x11, x11, #8
	add x11, x11, x5
	movz x12, #128, lsl #0
	subs x12, x11, x12
	csel x11, x8, x7, hs
	and x9, x10, x6
	and x9, x9, x11
	cbz x9, 20f
	ldr x3, [x0, #144]
	add x12, x3, #7
	lsr x12, x12, #3
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	ldr x1, [x0, #136]
	ldr x8, [x0, #64]
	ldr x2, [x0, #144]
	movz x6, #7, lsl #0
	and x4, x2, x6
	cbz x4, 22f
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
24:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 25f
	b 26f
25:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
26:
	cbnz x2, 24b
	b 23f
22:
	add x5, x8, x2
27:
	ldr x3, [x1, #0]
	rev x3, x3
	sub x5, x5, #8
	str x3, [x5, #0]
	add x1, x1, #8
	sub x2, x2, #8
	cbnz x2, 27b
23:
	ldr x3, [x8, #0]
	add x4, x3, #0
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	movz x6, #0, lsl #0
	sub x15, x6, x4
	str x15, [x0, #56]
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 28f
	mov v30.d[1], x30
	bl {vg_mont_r2_pub}
	umov x30, v30.d[1]
	b 29f
28:
	ldr x12, [x0, #48]
	sub x13, x12, #2
	cbz x13, 210f
	mov v30.d[1], x30
	bl {vg_mont_r2_norm}
	umov x30, v30.d[1]
	b 211f
210:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
212:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 212b
211:
29:
	ldr x12, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #128]
	add x14, x12, #0
213:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 213b
	ldr x16, [x0, #96]
	add x14, x12, #0
214:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	movz x0, #1, lsl #0
	b 21f
20:
	ldr x1, [x0, #128]
	ldr x2, [x0, #144]
	add x2, x2, #7
	lsr x2, x2, #3
	lsl x2, x2, #1
	movz x3, #0, lsl #0
215:
	str x3, [x1, #0]
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 215b
	movz x0, #0, lsl #0
21:
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_rsa_private_precompute:
	ldr x8, [sp, #0]
	str x0, [x8, #128]
	str x2, [x8, #136]
	str x3, [x8, #144]
	str x0, [x8, #168]
	str x4, [x8, #152]
	str x5, [x8, #160]
	str x6, [x8, #184]
	str x7, [x8, #192]
	str x4, [x8, #200]
	str x6, [x8, #216]
	str x0, [x8, #224]
	movz x9, #0, lsl #0
	add x10, x0, #0
20:
	str x9, [x10, #0]
	add x10, x10, #8
	sub x1, x1, #1
	cbnz x1, 20b
	add x0, x8, #0
	ldrb w5, [x2, #0]
	sub x6, x3, #1
	add x6, x2, x6
	ldrb w6, [x6, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x10, x5, x8
	csel x10, x8, x7, hs
	and x6, x6, x8
	sub x11, x3, #64
	lsl x11, x11, #8
	add x11, x11, x5
	movz x12, #128, lsl #0
	subs x12, x11, x12
	csel x11, x8, x7, hs
	and x9, x10, x6
	and x9, x9, x11
	cbz x9, 21f
	ldr x3, [x0, #144]
	add x12, x3, #7
	lsr x12, x12, #3
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	ldr x1, [x0, #136]
	ldr x8, [x0, #64]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
23:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 24f
	b 25f
24:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
25:
	cbnz x2, 23b
	ldr x3, [x8, #0]
	add x4, x3, #0
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	movz x6, #0, lsl #0
	sub x15, x6, x4
	str x15, [x0, #56]
	ldr x1, [x0, #168]
	ldr x2, [x0, #144]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
26:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 27f
	b 28f
27:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
28:
	cbnz x2, 26b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
29:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 29b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
210:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 210b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 211f
	mov v30.d[1], x30
	bl {vg_mont_r2_pub}
	umov x30, v30.d[1]
	b 212f
211:
	ldr x12, [x0, #48]
	sub x13, x12, #2
	cbz x13, 213f
	mov v30.d[1], x30
	bl {vg_mont_r2_norm}
	umov x30, v30.d[1]
	b 214f
213:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
215:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 215b
214:
212:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
216:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 216b
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #160]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x5, #2, lsl #0
	subs x6, x12, x5
	csel x12, x12, x5, hs
	add x1, x0, #0
	add x0, x4, #0
	str x1, [x0, #128]
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	add x0, x1, #0
	ldr x5, [x0, #232]
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	lsl x6, x6, #5
	add x4, x4, x6
	str x4, [x0, #240]
	ldr x12, [x0, #192]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x5, #2, lsl #0
	subs x6, x12, x5
	csel x12, x12, x5, hs
	add x1, x0, #0
	add x0, x4, #0
	str x1, [x0, #128]
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	add x0, x1, #0
	ldr x0, [x0, #232]
	ldr x8, [x0, #64]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
217:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 217b
	ldr x5, [x0, #128]
	ldr x1, [x5, #152]
	ldr x2, [x5, #160]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
218:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 219f
	b 220f
219:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
220:
	cbnz x2, 218b
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
221:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 221b
	ldr x5, [x0, #128]
	ldr x1, [x5, #224]
	ldr x2, [x5, #160]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
222:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 223f
	b 224f
223:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
224:
	cbnz x2, 222b
	ldr x0, [x0, #128]
	ldr x0, [x0, #240]
	ldr x8, [x0, #64]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
225:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 225b
	ldr x5, [x0, #128]
	ldr x1, [x5, #184]
	ldr x2, [x5, #192]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
226:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 227f
	b 228f
227:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
228:
	cbnz x2, 226b
	ldr x0, [x0, #128]
	ldr x16, [x0, #80]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x14, x12, x12
	add x14, x14, #2
229:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 229b
	ldr x5, [x0, #232]
	ldr x11, [x5, #64]
	ldr x13, [x5, #48]
	ldr x5, [x0, #240]
	ldr x9, [x5, #64]
	ldr x12, [x5, #48]
	ldr x8, [x0, #80]
	movz x7, #0, lsl #0
230:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
231:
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
	cbnz x14, 231b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 230b
	ldr x12, [x0, #48]
	ldr x16, [x0, #80]
	ldr x17, [x0, #64]
	movz x9, #0, lsl #0
	add x14, x12, #0
232:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 232b
	add x14, x12, #2
233:
	ldr x3, [x16, #0]
	orr x9, x9, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 233b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x0, [x0, #232]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
234:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 234b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x5, [x0, #128]
	ldr x3, [x5, #176]
	and x15, x15, x3
	str x15, [x5, #176]
	ldr x5, [x0, #128]
	ldr x5, [x5, #176]
	str x5, [x0, #192]
	ldr x15, [x0, #192]
	ldr x12, [x0, #48]
	ldr x16, [x0, #64]
	add x14, x12, #0
235:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 235b
	movz x4, #3, lsl #0
	and x5, x15, x4
	eor x5, x5, x4
	ldr x16, [x0, #64]
	ldr x3, [x16, #0]
	orr x3, x3, x5
	str x3, [x16, #0]
	add x4, x3, #0
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	movz x6, #0, lsl #0
	sub x15, x6, x4
	str x15, [x0, #56]
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
236:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 236b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x0, [x0, #128]
	ldr x0, [x0, #240]
	ldr x5, [x0, #128]
	ldr x5, [x5, #176]
	str x5, [x0, #192]
	ldr x15, [x0, #192]
	ldr x12, [x0, #48]
	ldr x16, [x0, #64]
	add x14, x12, #0
237:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 237b
	movz x4, #3, lsl #0
	and x5, x15, x4
	eor x5, x5, x4
	ldr x16, [x0, #64]
	ldr x3, [x16, #0]
	orr x3, x3, x5
	str x3, [x16, #0]
	add x4, x3, #0
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	mul x5, x3, x4
	movz x6, #2, lsl #0
	sub x5, x6, x5
	mul x4, x4, x5
	movz x6, #0, lsl #0
	sub x15, x6, x4
	str x15, [x0, #56]
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
238:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 238b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x0, [x0, #128]
	ldr x17, [x0, #128]
	ldr x4, [x0, #48]
	lsl x4, x4, #4
	add x17, x17, x4
	str x17, [x0, #248]
	ldr x0, [x0, #232]
	ldr x8, [x0, #96]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
239:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 239b
	ldr x5, [x0, #128]
	ldr x3, [x5, #96]
	str x3, [x0, #184]
	ldr x3, [x5, #48]
	str x3, [x0, #176]
240:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
241:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 241b
	ldr x3, [x0, #176]
	ldr x12, [x0, #48]
	subs x4, x3, x12
	csel x12, x12, x3, hs
	ldr x16, [x0, #184]
	ldr x17, [x0, #72]
	add x14, x12, #0
242:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 242b
	str x16, [x0, #184]
	ldr x3, [x0, #176]
	sub x3, x3, x12
	str x3, [x0, #176]
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #96]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #72]
	ldr x5, [x0, #104]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	ldr x9, [x0, #96]
	ldr x17, [x0, #104]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #96]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
243:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 243b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
244:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 244b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
245:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 245b
	ldr x3, [x0, #176]
	cbnz x3, 240b
	ldr x5, [x0, #128]
	ldr x12, [x5, #48]
	ldr x5, [x0, #48]
	movz x3, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
246:
	add x3, x3, x5
	subs x4, x3, x12
	csel x4, x7, x8, hs
	cbnz x4, 246b
	lsl x4, x12, #1
	sub x3, x4, x3
	str x3, [x0, #168]
	add x13, x5, #0
	lsl x6, x13, #1
	subs x6, x6, x3
	csel x4, x7, x8, hs
	cbnz x4, 247f
	b 248f
247:
249:
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #96]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	ldr x3, [x0, #168]
	ldr x13, [x0, #48]
	sub x3, x3, x13
	str x3, [x0, #168]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	lsl x6, x13, #1
	subs x6, x6, x3
	csel x4, x7, x8, hs
	cbnz x4, 249b
248:
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #112]
	add x14, x12, #0
250:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 250b
	ldr x3, [x0, #168]
	ldr x13, [x0, #48]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x5, x13, x3
	csel x6, x7, x13, hs
	add x6, x6, x13
	sub x6, x6, x3
	lsl x6, x6, #6
	csel x4, x13, x7, hs
	add x3, x6, x4
	str x3, [x0, #160]
	csel x4, x8, x7, hs
	str x4, [x0, #168]
	cbnz x3, 251f
	b 252f
251:
253:
	ldr x9, [x0, #112]
	ldr x17, [x0, #112]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
254:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 254b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
255:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 255b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
256:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 256b
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 253b
252:
	ldr x3, [x0, #168]
	cbnz x3, 257f
	b 258f
257:
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
258:
	ldr x5, [x0, #128]
	ldr x17, [x5, #248]
	ldr x15, [x5, #176]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	add x14, x12, #0
259:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 259b
	ldr x5, [x0, #128]
	str x17, [x5, #248]
	ldr x0, [x0, #128]
	ldr x0, [x0, #240]
	ldr x8, [x0, #96]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
260:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 260b
	ldr x5, [x0, #128]
	ldr x3, [x5, #96]
	str x3, [x0, #184]
	ldr x3, [x5, #48]
	str x3, [x0, #176]
261:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
262:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 262b
	ldr x3, [x0, #176]
	ldr x12, [x0, #48]
	subs x4, x3, x12
	csel x12, x12, x3, hs
	ldr x16, [x0, #184]
	ldr x17, [x0, #72]
	add x14, x12, #0
263:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 263b
	str x16, [x0, #184]
	ldr x3, [x0, #176]
	sub x3, x3, x12
	str x3, [x0, #176]
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #96]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #72]
	ldr x5, [x0, #104]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	ldr x9, [x0, #96]
	ldr x17, [x0, #104]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #96]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
264:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 264b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
265:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 265b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
266:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 266b
	ldr x3, [x0, #176]
	cbnz x3, 261b
	ldr x5, [x0, #128]
	ldr x12, [x5, #48]
	ldr x5, [x0, #48]
	movz x3, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
267:
	add x3, x3, x5
	subs x4, x3, x12
	csel x4, x7, x8, hs
	cbnz x4, 267b
	lsl x4, x12, #1
	sub x3, x4, x3
	str x3, [x0, #168]
	add x13, x5, #0
	lsl x6, x13, #1
	subs x6, x6, x3
	csel x4, x7, x8, hs
	cbnz x4, 268f
	b 269f
268:
270:
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #96]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	ldr x3, [x0, #168]
	ldr x13, [x0, #48]
	sub x3, x3, x13
	str x3, [x0, #168]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	lsl x6, x13, #1
	subs x6, x6, x3
	csel x4, x7, x8, hs
	cbnz x4, 270b
269:
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #112]
	add x14, x12, #0
271:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 271b
	ldr x3, [x0, #168]
	ldr x13, [x0, #48]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x5, x13, x3
	csel x6, x7, x13, hs
	add x6, x6, x13
	sub x6, x6, x3
	lsl x6, x6, #6
	csel x4, x13, x7, hs
	add x3, x6, x4
	str x3, [x0, #160]
	csel x4, x8, x7, hs
	str x4, [x0, #168]
	cbnz x3, 272f
	b 273f
272:
274:
	ldr x9, [x0, #112]
	ldr x17, [x0, #112]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
275:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 275b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
276:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 276b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
277:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 277b
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 274b
273:
	ldr x3, [x0, #168]
	cbnz x3, 278f
	b 279f
278:
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
279:
	ldr x5, [x0, #128]
	ldr x17, [x5, #248]
	ldr x15, [x5, #176]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	add x14, x12, #0
280:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 280b
	ldr x5, [x0, #128]
	str x17, [x5, #248]
	ldr x0, [x0, #128]
	ldr x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #128]
	add x14, x12, #0
281:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 281b
	ldr x16, [x0, #96]
	add x14, x12, #0
282:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 282b
	ldr x0, [x0, #176]
	movz x3, #1, lsl #0
	and x0, x0, x3
	b 22f
21:
	movz x0, #0, lsl #0
22:
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_rsa_crt_values:
	ldr x8, [sp, #48]
	str x0, [x8, #128]
	str x1, [x8, #168]
	str x2, [x8, #152]
	str x3, [x8, #184]
	str x4, [x8, #160]
	str x6, [x8, #136]
	str x7, [x8, #144]
	ldr x9, [sp, #0]
	str x9, [x8, #192]
	ldr x9, [sp, #16]
	str x9, [x8, #200]
	ldr x9, [sp, #32]
	str x9, [x8, #208]
	ldr x9, [sp, #40]
	str x9, [x8, #216]
	add x0, x8, #0
	add x2, x6, #0
	add x3, x7, #0
	ldrb w5, [x2, #0]
	sub x6, x3, #1
	add x6, x2, x6
	ldrb w6, [x6, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x10, x5, x8
	csel x10, x8, x7, hs
	and x6, x6, x8
	sub x11, x3, #64
	lsl x11, x11, #8
	add x11, x11, x5
	movz x12, #128, lsl #0
	subs x12, x11, x12
	csel x11, x8, x7, hs
	and x9, x10, x6
	and x9, x9, x11
	cbz x9, 20f
	ldr x3, [x0, #144]
	add x12, x3, #7
	lsr x12, x12, #3
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	add x3, x12, #2
	lsl x3, x3, #3
	str x3, [x0, #224]
	movz x7, #0, lsl #0
	sub x4, x7, #1
	str x4, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
23:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 24f
	b 25f
24:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
25:
	cbnz x2, 23b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
26:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #192]
	ldr x2, [x0, #168]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
27:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 28f
	b 29f
28:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
29:
	cbnz x2, 27b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
210:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 210b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #200]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
211:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 212f
	b 213f
212:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
213:
	cbnz x2, 211b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
214:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #208]
	ldr x2, [x0, #216]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
215:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 216f
	b 217f
216:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
217:
	cbnz x2, 215b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
218:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
219:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 219b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x5, x0, #256
	add x5, x5, x11
	movz x9, #4, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	add x11, x5, #0
	ldr x12, [x0, #184]
	add x12, x12, #7
	lsr x12, x12, #3
	ldr x13, [x0, #168]
	add x13, x13, #7
	lsr x13, x13, #3
	movz x7, #0, lsl #0
220:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
221:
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
	cbnz x14, 221b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 220b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	add x17, x0, #256
222:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 222b
	add x14, x12, #4
223:
	ldr x3, [x16, #0]
	orr x9, x9, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 223b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
224:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 224b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	add x14, x12, #0
225:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 225b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
226:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 226b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
227:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 227b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
228:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 228b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
229:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 229b
	ldr x13, [x0, #144]
	ldr x14, [x0, #168]
	ldr x15, [x0, #184]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 230f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x3, [x0, #168]
	ldr x4, [x0, #184]
	sub x5, x3, x4
	lsr x6, x5, #63
	movz x7, #0, lsl #0
	sub x6, x7, x6
	and x5, x5, x6
	sub x12, x3, x5
	add x12, x12, #7
	lsr x12, x12, #3
	mov v31.d[1], x30
	bl {vg_rsa_inverse_batches}
	umov x30, v31.d[1]
	movi v31.2d, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
	movz x7, #0, lsl #0
	adds x3, x15, x15
232:
	ldr x3, [x16, #0]
	eor x3, x3, x15
	adcs x3, x3, x7
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 232b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
	movz x7, #0, lsl #0
	adds x3, x15, x15
233:
	ldr x3, [x16, #0]
	eor x3, x3, x15
	adcs x3, x3, x7
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 233b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	add x14, x12, #0
	adds x3, x7, x7
	add x10, x0, #256
	add x10, x10, x11
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
234:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 234b
	ldr x3, [x5, #0]
	adc x3, x3, x7
	str x3, [x5, #0]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	add x14, x12, #0
	adds x3, x7, x7
	add x10, x0, #256
	add x10, x10, x11
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
235:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 235b
	ldr x3, [x5, #0]
	adc x3, x3, x7
	str x3, [x5, #0]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x10, x0, #256
	add x10, x10, x11
	movz x6, #8, lsl #0
	madd x6, x6, x11, x0
	add x6, x6, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
236:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 236b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
237:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 237b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	lsl x15, x12, #4
	sub x15, x15, x12
	add x15, x15, #10
238:
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	add x10, x0, #256
	add x10, x10, x11
	movz x8, #8, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x6, x0, #256
	add x6, x6, x11
	add x6, x6, x11
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
239:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 239b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
240:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 240b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
241:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 241b
	sub x15, x15, #1
	cbnz x15, 238b
	umov x1, v19.d[0]
	umov x2, v19.d[1]
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	lsl x3, x12, #3
	add x8, x8, x3
	lsr x13, x11, #3
	sub x13, x13, #2
	sub x13, x13, x12
	add x3, x12, #0
	add x12, x13, #0
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
242:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 242b
	add x12, x3, #0
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	lsl x3, x12, #3
	add x8, x8, x3
	lsr x13, x11, #3
	sub x13, x13, #2
	sub x13, x13, x12
	add x3, x12, #0
	add x12, x13, #0
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
243:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 243b
	add x12, x3, #0
	b 231f
230:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x3, [x0, #168]
	ldr x4, [x0, #184]
	sub x5, x3, x4
	lsr x6, x5, #63
	movz x7, #0, lsl #0
	sub x6, x7, x6
	and x5, x5, x6
	sub x12, x3, x5
	add x12, x12, #7
	lsr x12, x12, #3
	mov v31.d[1], x30
	bl {vg_rsa_inverse_batches}
	umov x30, v31.d[1]
	movi v31.2d, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
	movz x7, #0, lsl #0
	adds x3, x15, x15
244:
	ldr x3, [x16, #0]
	eor x3, x3, x15
	adcs x3, x3, x7
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 244b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
	movz x7, #0, lsl #0
	adds x3, x15, x15
245:
	ldr x3, [x16, #0]
	eor x3, x3, x15
	adcs x3, x3, x7
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 245b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	add x14, x12, #0
	adds x3, x7, x7
	add x10, x0, #256
	add x10, x10, x11
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
246:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 246b
	ldr x3, [x5, #0]
	adc x3, x3, x7
	str x3, [x5, #0]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	add x14, x12, #0
	adds x3, x7, x7
	add x10, x0, #256
	add x10, x10, x11
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
247:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 247b
	ldr x3, [x5, #0]
	adc x3, x3, x7
	str x3, [x5, #0]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x10, x0, #256
	add x10, x10, x11
	movz x6, #8, lsl #0
	madd x6, x6, x11, x0
	add x6, x6, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
248:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 248b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
249:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 249b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	umov x1, v19.d[0]
	umov x2, v19.d[1]
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	lsl x3, x12, #3
	add x8, x8, x3
	lsr x13, x11, #3
	sub x13, x13, #2
	sub x13, x13, x12
	add x3, x12, #0
	add x12, x13, #0
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
250:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 250b
	add x12, x3, #0
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	lsl x3, x12, #3
	add x8, x8, x3
	lsr x13, x11, #3
	sub x13, x13, #2
	sub x13, x13, x12
	add x3, x12, #0
	add x12, x13, #0
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
251:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 251b
	add x12, x3, #0
231:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
252:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 252b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
253:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 253b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x13, [x0, #144]
	ldr x14, [x0, #168]
	ldr x15, [x0, #184]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 254f
	b 255f
254:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x5, x12, #1
	lsl x6, x5, #4
	sub x6, x6, x5
	add x6, x6, #9
	lsr x13, x6, #6
	movz x3, #63, lsl #0
	and x15, x6, x3
	add x15, x15, #1
256:
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x16, #0
	add x14, x5, #1
	movz x7, #0, lsl #0
	adds x3, x7, x7
257:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 257b
	sub x15, x15, #1
	cbnz x15, 256b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
258:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 258b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x5, x12, #1
	lsl x6, x5, #4
	sub x6, x6, x5
	add x6, x6, #9
	lsr x13, x6, #6
	movz x3, #63, lsl #0
	and x15, x6, x3
	add x15, x15, #1
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	lsl x3, x13, #3
	add x17, x17, x3
	add x12, x5, #1
	add x14, x12, #0
259:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 259b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
260:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 260b
	add x16, x0, #256
	add x16, x16, x11
	movz x6, #8, lsl #0
	madd x6, x6, x11, x0
	add x6, x6, #256
	lsl x13, x12, #2
	add x13, x13, x12
	lsl x13, x13, #4
	sub x13, x13, x12
	lsr x13, x13, #1
	add x13, x13, #9
	lsr x13, x13, #6
	add x13, x13, #1
	lsr x12, x12, #1
	sub x8, x13, x12
	add x8, x8, #1
	movz x7, #0, lsl #0
	add x9, x6, #8
	add x17, x9, #0
	add x14, x12, #0
261:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 261b
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	movz x4, #1, lsl #0
	lsl x4, x4, #63
	orr x3, x3, x4
	str x3, [x13, #0]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x5, [x13, #0]
	sub x2, x7, x5
	sub x2, x2, #1
	movz x10, #0, lsl #0
	movz x4, #1, lsl #0
	movz x13, #64, lsl #0
262:
	lsr x3, x2, #63
	lsl x2, x2, #1
	orr x2, x2, x4
	subs x15, x2, x5
	adc x16, x7, x7
	orr x16, x16, x3
	tst x16, x16
	csel x2, x15, x2, ne
	add x10, x10, x10
	add x10, x10, x16
	sub x13, x13, #1
	cbnz x13, 262b
	str x10, [x6, #0]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x8, #3
	add x16, x16, x3
	movz x17, #7, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	sub x12, x12, #1
	add x14, x12, #0
263:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 263b
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x11, x16, #0
	add x12, x12, #1
264:
	lsl x16, x12, #5
	add x16, x16, #24
	add x16, x11, x16
	lsl x3, x8, #3
	add x16, x16, x3
	ldr x10, [x16, #0]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x14, x9, x13
	ldr x5, [x14, #0]
	add x16, x11, x13
	ldr x2, [x16, #0]
	sub x16, x16, #8
	ldr x3, [x16, #0]
	sub x4, x5, x2
	ldr x17, [x6, #0]
	mul x13, x17, x2
	umulh x14, x17, x2
	adds x13, x13, x3
	adc x14, x14, x2
	add x14, x14, #1
	mul x15, x14, x5
	sub x15, x3, x15
	sub x16, x14, #1
	add x17, x15, x5
	subs x3, x13, x15
	csel x14, x16, x14, lo
	csel x15, x17, x15, lo
	subs x3, x15, x5
	adc x14, x14, x7
	movz x16, #0, lsl #0
	sub x16, x16, #1
	tst x4, x4
	csel x1, x16, x14, eq
	lsl x13, x12, #3
	sub x13, x13, #24
	add x16, x11, x13
	ldr x3, [x16, #8]
	ldr x4, [x16, #0]
	add x17, x9, x13
	ldr x15, [x17, #8]
	sub x14, x12, #2
	tst x14, x14
	csel x4, x14, x4, eq
	mul x13, x1, x15
	umulh x14, x1, x15
	mul x16, x1, x5
	umulh x17, x1, x5
	adds x14, x14, x16
	adc x17, x17, x7
	subs x4, x4, x13
	sbcs x3, x3, x14
	sbc x2, x2, x17
	adds x4, x4, x15
	adcs x3, x3, x5
	adc x16, x2, x7
	sub x17, x1, #1
	tst x2, x2
	csel x1, x17, x1, mi
	csel x2, x16, x2, mi
	lsr x2, x2, #63
	sub x1, x1, x2
	add x16, x11, #0
	add x17, x9, #0
	add x14, x12, #0
	add x2, x7, #0
	movz x15, #0, lsl #0
	sub x15, x15, #1
	eor x13, x10, x15
	adds x3, x7, x7
265:
	ldr x3, [x17, #0]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #0]
	adds x4, x4, x13
	eor x13, x3, x15
	eor x4, x4, x15
	str x4, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 265b
	adc x4, x13, x2
	eor x4, x4, x15
	str x4, [x16, #0]
	lsl x13, x12, #3
	add x13, x11, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	sub x15, x7, x3
	add x16, x11, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x3, x7, x7
266:
	ldr x4, [x17, #0]
	and x4, x4, x15
	ldr x3, [x16, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 266b
	ldr x3, [x16, #0]
	adc x3, x3, x7
	str x3, [x16, #0]
	sub x8, x8, #1
	cbnz x8, 264b
255:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
267:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 267b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
268:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 268b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	sub x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
269:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 269b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	add x14, x12, #0
270:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 270b
	ldr x13, [x0, #144]
	ldr x14, [x0, #168]
	ldr x15, [x0, #184]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 271f
	mov v31.d[1], x30
	bl {vg_rsa_crt_divmod}
	umov x30, v31.d[1]
	b 272f
271:
	mov v31.d[1], x30
	bl {vg_rsa_crt_wdiv}
	umov x30, v31.d[1]
272:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
273:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 273b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #6, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
274:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
275:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 275b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
276:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 276b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	sub x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
277:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 277b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	add x14, x12, #0
278:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 278b
	ldr x13, [x0, #144]
	ldr x14, [x0, #168]
	ldr x15, [x0, #184]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 279f
	mov v31.d[1], x30
	bl {vg_rsa_crt_divmod}
	umov x30, v31.d[1]
	b 280f
279:
	mov v31.d[1], x30
	bl {vg_rsa_crt_wdiv}
	umov x30, v31.d[1]
280:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #168]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
281:
	and x5, x2, x6
	cbz x5, 282f
	b 283f
282:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
283:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 281b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #128]
	ldr x9, [x0, #168]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
284:
	and x5, x2, x6
	cbz x5, 285f
	b 286f
285:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
286:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 284b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #152]
	ldr x9, [x0, #184]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
287:
	and x5, x2, x6
	cbz x5, 288f
	b 289f
288:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
289:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 287b
	ldr x3, [x0, #176]
	movz x4, #1, lsl #0
	and x0, x3, x4
	b 21f
20:
	ldr x1, [x0, #128]
	ldr x2, [x0, #168]
	movz x3, #0, lsl #0
290:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 290b
	ldr x1, [x0, #152]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
291:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 291b
	ldr x1, [x0, #160]
	ldr x2, [x0, #168]
	movz x3, #0, lsl #0
292:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 292b
	movz x0, #0, lsl #0
21:
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_rsa_recover_primes_det:
	mov v27.d[0], x30
	ldr x8, [sp, #16]
	str x0, [x8, #128]
	str x2, [x8, #168]
	str x4, [x8, #136]
	str x5, [x8, #144]
	str x6, [x8, #152]
	str x7, [x8, #160]
	ldr x9, [sp, #0]
	str x9, [x8, #184]
	ldr x9, [sp, #8]
	str x9, [x8, #192]
	add x0, x8, #0
	add x2, x4, #0
	add x3, x5, #0
	ldrb w5, [x2, #0]
	sub x6, x3, #1
	add x6, x2, x6
	ldrb w6, [x6, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x10, x5, x8
	csel x10, x8, x7, hs
	and x6, x6, x8
	sub x11, x3, #64
	lsl x11, x11, #8
	add x11, x11, x5
	movz x12, #128, lsl #0
	subs x12, x11, x12
	csel x11, x8, x7, hs
	and x9, x10, x6
	and x9, x9, x11
	cbz x9, 20f
	ldr x3, [x0, #144]
	add x12, x3, #7
	lsr x12, x12, #3
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	add x3, x12, #2
	lsl x3, x3, #3
	str x3, [x0, #224]
	movz x7, #0, lsl #0
	sub x4, x7, #1
	str x4, [x0, #176]
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_zero_0}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	bl {vg_rsa_load_be}
	bl {vg_rsa_zero_8}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #8, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #152]
	ldr x2, [x0, #160]
	bl {vg_rsa_load_be}
	bl {vg_rsa_zero_9}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #184]
	ldr x2, [x0, #192]
	bl {vg_rsa_load_be}
	bl {vg_rsa_zero_10}
	bl {vg_rsa_zero_11}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x5, #8, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	movz x9, #9, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	movz x8, #10, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x11, x5, #0
	ldr x3, [x0, #160]
	add x3, x3, #7
	lsr x13, x3, #3
	movz x7, #0, lsl #0
	bl {vg_rsa_mul_rows}
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_8}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #6, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
22:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 22b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x3, [x0, #176]
	and x3, x3, x15
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #9, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
23:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 23b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x3, [x0, #176]
	and x3, x3, x15
	str x3, [x0, #176]
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_zero_1}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	bl {vg_rsa_zero_2}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x17, x0, #256
	add x17, x17, x11
	add x13, x0, #256
	add x13, x13, x11
	add x13, x13, x11
24:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 24b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	bl {vg_rsa_zero_3}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
25:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 25b
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x7, #0, lsl #0
	sub x15, x7, #1
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x8, #0, lsl #0
	add x14, x12, #0
26:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	orr x3, x3, x4
	rbit x4, x3
	clz x4, x4
	add x4, x4, x8
	subs x9, x7, x3
	adc x9, x7, x7
	sub x9, x9, #1
	eor x10, x6, x15
	and x10, x10, x9
	eor x4, x4, x5
	and x4, x4, x10
	eor x5, x5, x4
	orr x6, x6, x9
	add x8, x8, #64
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 26b
	str x5, [x0, #232]
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	movz x7, #0, lsl #0
	sub x15, x7, #1
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x8, #0, lsl #0
	add x14, x12, #0
27:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	orr x3, x3, x4
	rbit x4, x3
	clz x4, x4
	add x4, x4, x8
	subs x9, x7, x3
	adc x9, x7, x7
	sub x9, x9, #1
	eor x10, x6, x15
	and x10, x10, x9
	eor x4, x4, x5
	and x4, x4, x10
	eor x5, x5, x4
	orr x6, x6, x9
	add x8, x8, #64
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 27b
	str x5, [x0, #240]
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 28f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #6
	movz x14, #1, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 29f
28:
	bl {vg_rsa_set_narrow}
29:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 210f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #7
	movz x14, #2, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 211f
210:
	bl {vg_rsa_set_narrow}
211:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 212f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #8
	movz x14, #4, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 213f
212:
	bl {vg_rsa_set_narrow}
213:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 214f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #9
	movz x14, #8, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 215f
214:
	bl {vg_rsa_set_narrow}
215:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 216f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #10
	movz x14, #16, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 217f
216:
	bl {vg_rsa_set_narrow}
217:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 218f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #11
	movz x14, #32, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 219f
218:
	bl {vg_rsa_set_narrow}
219:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 220f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #12
	movz x14, #64, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 221f
220:
	bl {vg_rsa_set_narrow}
221:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 222f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #13
	movz x14, #128, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 223f
222:
	bl {vg_rsa_set_narrow}
223:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #8
	cbz x3, 224f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	lsr x10, x10, #14
	movz x14, #256, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 225f
224:
	bl {vg_rsa_set_narrow}
225:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	bl {vg_rsa_shr_bits_0}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	bl {vg_rsa_shr_bits_1}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	bl {vg_rsa_shr_bits_2}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	bl {vg_rsa_shr_bits_3}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	bl {vg_rsa_shr_bits_4}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #240]
	bl {vg_rsa_shr_bits_5}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 226f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #6
	movz x14, #1, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 227f
226:
	bl {vg_rsa_set_narrow}
227:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 228f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #7
	movz x14, #2, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 229f
228:
	bl {vg_rsa_set_narrow}
229:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 230f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #8
	movz x14, #4, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 231f
230:
	bl {vg_rsa_set_narrow}
231:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 232f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #9
	movz x14, #8, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 233f
232:
	bl {vg_rsa_set_narrow}
233:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 234f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #10
	movz x14, #16, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 235f
234:
	bl {vg_rsa_set_narrow}
235:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 236f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #11
	movz x14, #32, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 237f
236:
	bl {vg_rsa_set_narrow}
237:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 238f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #12
	movz x14, #64, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 239f
238:
	bl {vg_rsa_set_narrow}
239:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 240f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #13
	movz x14, #128, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 241f
240:
	bl {vg_rsa_set_narrow}
241:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #8
	cbz x3, 242f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #14
	movz x14, #256, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 243f
242:
	bl {vg_rsa_set_narrow}
243:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shr_bits_0}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shr_bits_1}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shr_bits_2}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shr_bits_3}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shr_bits_4}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shr_bits_5}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 244f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #6
	movz x14, #1, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 245f
244:
	bl {vg_rsa_set_narrow}
245:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 246f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #7
	movz x14, #2, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 247f
246:
	bl {vg_rsa_set_narrow}
247:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 248f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #8
	movz x14, #4, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 249f
248:
	bl {vg_rsa_set_narrow}
249:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 250f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #9
	movz x14, #8, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 251f
250:
	bl {vg_rsa_set_narrow}
251:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 252f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #10
	movz x14, #16, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 253f
252:
	bl {vg_rsa_set_narrow}
253:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 254f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #11
	movz x14, #32, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 255f
254:
	bl {vg_rsa_set_narrow}
255:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 256f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #12
	movz x14, #64, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 257f
256:
	bl {vg_rsa_set_narrow}
257:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 258f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #13
	movz x14, #128, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 259f
258:
	bl {vg_rsa_set_narrow}
259:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #8
	cbz x3, 260f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #14
	movz x14, #256, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 261f
260:
	bl {vg_rsa_set_narrow}
261:
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_0}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_1}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_2}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_3}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_4}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_5}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_zero_4}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #4, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
262:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 262b
	bl {vg_rsa_zero_5}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	bl {vg_rsa_zero_6}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x3, x12, #21
	cbz x3, 263f
	lsl x6, x12, #7
265:
	movz x7, #0, lsl #0
	add x14, x12, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x7, x3
	add x9, x15, #0
	subs x3, x7, x7
266:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 266b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	and x15, x15, x9
	add x14, x12, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
267:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x5, x3, x4
	and x5, x5, x15
	eor x3, x3, x5
	eor x4, x4, x5
	str x3, [x16, #0]
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 267b
	add x14, x12, #0
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #6, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
268:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x5, x3, x4
	and x5, x5, x15
	eor x3, x3, x5
	eor x4, x4, x5
	str x3, [x16, #0]
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 268b
	movz x7, #0, lsl #0
	add x15, x9, #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
269:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 269b
	add x15, x9, #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #6, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
270:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 270b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	add x14, x12, #0
	adds x3, x7, x7
	movz x10, #4, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #5, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
271:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 271b
	add x14, x12, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
272:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 272b
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x3, [x8, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x7, x3
	add x14, x12, #0
	adds x3, x7, x7
	movz x10, #4, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
273:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 273b
	adc x3, x7, x7
	str x3, [x5, #0]
	add x14, x12, #0
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
274:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
	sub x6, x6, #1
	cbnz x6, 265b
	b 264f
263:
	mov v19.d[0], x1
	mov v19.d[1], x2
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	lsl x3, x12, #3
	add x16, x16, x3
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x3, [x8, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x3, #1
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x10, #4, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x5, #3, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
275:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 275b
	adc x3, x7, x7
	str x3, [x5, #0]
	movz x3, #1, lsl #0
	mov v18.d[0], x3
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	ldr x4, [x16, #0]
	orr x4, x4, x3
	str x4, [x16, #0]
	add x15, x12, x12
	add x15, x15, x12
	add x15, x15, #2
276:
	mov v20.d[0], x19
	mov v20.d[1], x20
	mov v21.d[0], x21
	mov v21.d[1], x22
	mov v22.d[0], x23
	mov v22.d[1], x24
	mov v23.d[0], x25
	mov v23.d[1], x26
	mov v24.d[0], x27
	mov v24.d[1], x28
	add x2, x0, #256
	add x2, x2, x11
	add x2, x2, x11
	ldr x2, [x2, #0]
	movz x3, #3, lsl #0
	madd x3, x3, x11, x0
	add x3, x3, #256
	ldr x3, [x3, #0]
	umov x1, v18.d[0]
	lsl x14, x11, #32
	add x14, x14, x12
	bl {vg_divsteps59}
	mov v18.d[0], x1
	mov v16.d[0], x4
	mov v16.d[1], x5
	mov v17.d[0], x6
	mov v17.d[1], x7
	lsr x11, x14, #32
	lsl x13, x11, #32
	sub x12, x14, x13
	sub x15, x15, #1
	umov x4, v16.d[0]
	umov x5, v16.d[1]
	umov x6, v17.d[0]
	umov x7, v17.d[1]
	movz x13, #0, lsl #0
	lsr x9, x4, #63
	sub x9, x13, x9
	lsr x10, x5, #63
	sub x10, x13, x10
	lsr x19, x6, #63
	sub x19, x13, x19
	lsr x20, x7, #63
	sub x20, x13, x20
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	ldr x2, [x16, #0]
	ldr x3, [x17, #0]
	movz x13, #0, lsl #0
	movz x25, #0, lsl #0
	mul x26, x4, x2
	umulh x21, x4, x2
	and x22, x2, x9
	sub x21, x21, x22
	umulh x23, x5, x3
	and x22, x3, x10
	sub x23, x23, x22
	mul x22, x5, x3
	adds x26, x26, x22
	adc x21, x21, x23
	lsr x22, x13, #63
	sub x22, x22, #1
	adds x26, x26, x13
	sbc x13, x21, x22
	mul x27, x6, x2
	umulh x21, x6, x2
	and x22, x2, x19
	sub x21, x21, x22
	umulh x23, x7, x3
	and x22, x3, x20
	sub x23, x23, x22
	mul x22, x7, x3
	adds x27, x27, x22
	adc x21, x21, x23
	lsr x22, x25, #63
	sub x22, x22, #1
	adds x27, x27, x25
	sbc x25, x21, x22
	add x14, x12, #0
277:
	ldr x2, [x16, #8]
	ldr x3, [x17, #8]
	mul x1, x4, x2
	umulh x21, x4, x2
	and x22, x2, x9
	sub x21, x21, x22
	umulh x23, x5, x3
	and x22, x3, x10
	sub x23, x23, x22
	mul x22, x5, x3
	adds x1, x1, x22
	adc x21, x21, x23
	lsr x22, x13, #63
	sub x22, x22, #1
	adds x1, x1, x13
	sbc x13, x21, x22
	mul x24, x6, x2
	umulh x21, x6, x2
	and x22, x2, x19
	sub x21, x21, x22
	umulh x23, x7, x3
	and x22, x3, x20
	sub x23, x23, x22
	mul x22, x7, x3
	adds x24, x24, x22
	adc x21, x21, x23
	lsr x22, x25, #63
	sub x22, x22, #1
	adds x24, x24, x25
	sbc x25, x21, x22
	extr x22, x1, x26, #59
	str x22, [x16, #0]
	add x26, x1, #0
	extr x22, x24, x27, #59
	str x22, [x17, #0]
	add x27, x24, #0
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 277b
	lsr x22, x2, #63
	lsr x23, x3, #63
	movz x21, #0, lsl #0
	sub x22, x21, x22
	sub x23, x21, x23
	and x22, x22, x4
	and x23, x23, x5
	sub x13, x13, x22
	sub x13, x13, x23
	lsr x22, x2, #63
	lsr x23, x3, #63
	movz x21, #0, lsl #0
	sub x22, x21, x22
	sub x23, x21, x23
	and x22, x22, x6
	and x23, x23, x7
	sub x25, x25, x22
	sub x25, x25, x23
	extr x22, x13, x26, #59
	str x22, [x16, #0]
	extr x22, x25, x27, #59
	str x22, [x17, #0]
	umov x19, v20.d[0]
	umov x20, v20.d[1]
	umov x21, v21.d[0]
	umov x22, v21.d[1]
	umov x23, v22.d[0]
	umov x24, v22.d[1]
	umov x25, v23.d[0]
	umov x26, v23.d[1]
	umov x27, v24.d[0]
	umov x28, v24.d[1]
	cbnz x15, 276b
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	lsl x3, x12, #3
	add x16, x16, x3
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x15, x7, x3
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	add x14, x12, #1
	movz x7, #0, lsl #0
	adds x3, x15, x15
278:
	ldr x3, [x16, #0]
	eor x3, x3, x15
	adcs x3, x3, x7
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 278b
	umov x1, v19.d[0]
	umov x2, v19.d[1]
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
264:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
279:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 279b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	add x16, x0, #256
	add x16, x16, x11
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
280:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 280b
	bl {vg_rsa_zero_7}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #7, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
281:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 281b
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_7}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x5, #7, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #6, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x11, x5, #0
	lsr x13, x12, #1
	sub x13, x13, #1
	movz x7, #0, lsl #0
282:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
283:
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
	cbnz x14, 283b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 282b
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	movz x7, #0, lsl #0
	str x7, [x16, #0]
	str x7, [x16, #8]
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_4}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
284:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 284b
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_6}
	bl {vg_rsa_zero_9}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x9, x0, #256
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x6, #9, lsl #0
	madd x6, x6, x11, x0
	add x6, x6, #256
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #6, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	add x11, x5, #0
	add x13, x12, #0
	lsr x12, x12, #1
	sub x12, x12, #2
	movz x7, #0, lsl #0
	bl {vg_rsa_divide_top}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsr x14, x12, #1
	add x3, x14, #3
	lsl x3, x3, #3
	add x16, x16, x3
	sub x14, x14, #3
	movz x7, #0, lsl #0
285:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 285b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #4, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
286:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 286b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x3, x3, x15
	str x3, [x0, #176]
	bl {vg_rsa_set_narrow}
	movz x7, #0, lsl #0
	sub x15, x7, #1
	bl {vg_rsa_zero_2}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x10, #14, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	add x8, x0, #256
	add x8, x8, x11
	add x5, x0, #256
	add x5, x5, x11
	add x5, x5, x11
287:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 287b
	bl {vg_rsa_zero_3}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	movz x17, #12, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #3, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
288:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 288b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x7, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	add x14, x12, #0
289:
	ldr x3, [x16, #0]
	subs x4, x7, x3
	adc x4, x7, x7
	sub x4, x4, #1
	eor x3, x5, x6
	and x3, x3, x4
	eor x5, x5, x3
	add x6, x6, #1
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 289b
	sub x10, x12, x5
	sub x10, x10, #1
	str x10, [x0, #208]
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_5}
	bl {vg_rsa_zero_9}
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #10, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
290:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 290b
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 291f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #0
	movz x14, #1, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 292f
291:
	bl {vg_rsa_set_narrow}
292:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 293f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #0
	movz x14, #1, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 294f
293:
	bl {vg_rsa_set_narrow}
294:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 295f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #1
	movz x14, #2, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 296f
295:
	bl {vg_rsa_set_narrow}
296:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 297f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #1
	movz x14, #2, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 298f
297:
	bl {vg_rsa_set_narrow}
298:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 299f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #2
	movz x14, #4, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2100f
299:
	bl {vg_rsa_set_narrow}
2100:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 2101f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #2
	movz x14, #4, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2102f
2101:
	bl {vg_rsa_set_narrow}
2102:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 2103f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #3
	movz x14, #8, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2104f
2103:
	bl {vg_rsa_set_narrow}
2104:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 2105f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #3
	movz x14, #8, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2106f
2105:
	bl {vg_rsa_set_narrow}
2106:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 2107f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #4
	movz x14, #16, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2108f
2107:
	bl {vg_rsa_set_narrow}
2108:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 2109f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #4
	movz x14, #16, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2110f
2109:
	bl {vg_rsa_set_narrow}
2110:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 2111f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #5
	movz x14, #32, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2112f
2111:
	bl {vg_rsa_set_narrow}
2112:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 2113f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #5
	movz x14, #32, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2114f
2113:
	bl {vg_rsa_set_narrow}
2114:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 2115f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #6
	movz x14, #64, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2116f
2115:
	bl {vg_rsa_set_narrow}
2116:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 2117f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #6
	movz x14, #64, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2118f
2117:
	bl {vg_rsa_set_narrow}
2118:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 2119f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x10, [x0, #208]
	lsr x10, x10, #7
	movz x14, #128, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2120f
2119:
	bl {vg_rsa_set_narrow}
2120:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 2121f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #208]
	lsr x10, x10, #7
	movz x14, #128, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2122f
2121:
	bl {vg_rsa_set_narrow}
2122:
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	lsl x3, x12, #3
	add x16, x16, x3
	sub x16, x16, #8
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	movz x7, #0, lsl #0
	subs x5, x3, x4
	adc x5, x7, x7
	add x3, x3, x4
	sub x3, x3, x5
	str x3, [x16, #0]
	bl {vg_rsa_zero_4}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x9, x0, #256
	add x9, x9, x11
	add x9, x9, x11
	movz x5, #4, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x6, #9, lsl #0
	madd x6, x6, x11, x0
	add x6, x6, #256
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x11, x5, #0
	sub x13, x12, #2
	lsr x12, x12, #1
	sub x12, x12, #1
	movz x7, #0, lsl #0
	bl {vg_rsa_divide_top}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_zero_3}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
2123:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2123b
	bl {vg_rsa_zero_5}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2124:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2124b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	bl {vg_rsa_zero_6}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x10, #3, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	add x8, x0, #256
	add x8, x8, x11
	movz x5, #6, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
2125:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2125b
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_6}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	bl {vg_rsa_set_narrow}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #6, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	add x11, x9, #0
	add x13, x12, #0
	movz x7, #0, lsl #0
	bl {vg_rsa_mul_rows}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	adds x3, x7, x7
2126:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2126b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	adds x3, x7, x7
2127:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2127b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #4, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #7, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
2128:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2128b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x3, [x0, #176]
	and x3, x3, x15
	str x3, [x0, #176]
	bl {vg_rsa_zero_8}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #9, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
2129:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2129b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x3, [x0, #176]
	and x3, x3, x15
	str x3, [x0, #176]
	bl {vg_rsa_set_wide}
	bl {vg_rsa_zero_5}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x7, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	add x14, x12, #0
2130:
	ldr x3, [x16, #0]
	subs x4, x7, x3
	adc x4, x7, x7
	sub x4, x4, #1
	eor x13, x5, x8
	and x13, x13, x4
	eor x5, x5, x13
	eor x13, x6, x3
	and x13, x13, x4
	eor x6, x6, x13
	orr x9, x9, x4
	add x8, x8, #1
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2130b
	clz x3, x6
	sub x4, x12, x5
	sub x4, x4, #1
	lsl x4, x4, #6
	add x4, x4, x3
	lsr x4, x4, #1
	lsl x4, x4, #1
	and x4, x4, x9
	str x4, [x0, #232]
	lsr x3, x4, #1
	str x3, [x0, #216]
	sub x13, x7, #1
	eor x13, x13, x9
	str x13, [x0, #248]
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 2131f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #6
	movz x14, #1, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2132f
2131:
	bl {vg_rsa_set_narrow}
2132:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 2133f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #7
	movz x14, #2, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2134f
2133:
	bl {vg_rsa_set_narrow}
2134:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 2135f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #8
	movz x14, #4, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2136f
2135:
	bl {vg_rsa_set_narrow}
2136:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 2137f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #9
	movz x14, #8, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2138f
2137:
	bl {vg_rsa_set_narrow}
2138:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 2139f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #10
	movz x14, #16, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2140f
2139:
	bl {vg_rsa_set_narrow}
2140:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 2141f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #11
	movz x14, #32, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2142f
2141:
	bl {vg_rsa_set_narrow}
2142:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 2143f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #12
	movz x14, #64, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2144f
2143:
	bl {vg_rsa_set_narrow}
2144:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 2145f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #13
	movz x14, #128, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2146f
2145:
	bl {vg_rsa_set_narrow}
2146:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #8
	cbz x3, 2147f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	lsr x10, x10, #14
	movz x14, #256, lsl #0
	bl {vg_rsa_shl_words}
	bl {vg_rsa_set_narrow}
	b 2148f
2147:
	bl {vg_rsa_set_narrow}
2148:
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_0}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_1}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_2}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_3}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_4}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #232]
	bl {vg_rsa_shl_bits_5}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x10, #7, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x9, #5, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	add x11, x9, #0
	movz x7, #0, lsl #0
	lsl x3, x12, #3
	add x16, x10, x3
	sub x16, x16, #16
	ldr x2, [x16, #8]
	ldr x3, [x16, #0]
	movz x1, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x14, #64, lsl #0
2149:
	lsl x4, x4, #2
	lsr x6, x5, #62
	orr x4, x4, x6
	lsl x5, x5, #2
	lsr x6, x2, #62
	orr x5, x5, x6
	lsl x2, x2, #2
	lsr x6, x3, #62
	orr x2, x2, x6
	lsl x3, x3, #2
	lsl x1, x1, #1
	lsl x13, x1, #1
	movz x6, #1, lsl #0
	orr x13, x13, x6
	lsr x17, x1, #63
	subs x6, x5, x13
	sbcs x13, x4, x17
	adc x17, x7, x7
	sub x15, x7, x17
	eor x6, x6, x5
	and x6, x6, x15
	eor x5, x5, x6
	eor x13, x13, x4
	and x13, x13, x15
	eor x4, x4, x13
	orr x1, x1, x17
	sub x14, x14, #1
	cbnz x14, 2149b
	str x5, [x16, #0]
	str x4, [x16, #8]
	str x1, [x0, #240]
	lsr x3, x12, #1
	lsl x3, x3, #3
	add x3, x11, x3
	sub x3, x3, #8
	str x1, [x3, #0]
	add x5, x1, #0
	sub x2, x7, x5
	sub x2, x2, #1
	movz x10, #0, lsl #0
	movz x4, #1, lsl #0
	movz x13, #64, lsl #0
2150:
	lsr x3, x2, #63
	lsl x2, x2, #1
	orr x2, x2, x4
	subs x15, x2, x5
	adc x16, x7, x7
	orr x16, x16, x3
	tst x16, x16
	csel x2, x15, x2, ne
	add x10, x10, x10
	add x10, x10, x16
	sub x13, x13, #1
	cbnz x13, 2150b
	str x10, [x0, #200]
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x10, #7, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x9, #5, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	add x11, x9, #0
	movz x7, #0, lsl #0
	movz x3, #1, lsl #0
	str x3, [x0, #208]
2151:
	ldr x8, [x0, #208]
	sub x3, x12, x8
	lsl x3, x3, #3
	add x16, x10, x3
	sub x16, x16, #16
	ldr x2, [x16, #16]
	ldr x3, [x16, #8]
	ldr x4, [x16, #0]
	lsl x5, x2, #63
	lsr x6, x3, #1
	orr x2, x5, x6
	lsl x6, x3, #63
	lsr x4, x4, #1
	orr x3, x6, x4
	ldr x5, [x0, #240]
	add x6, x0, #200
	ldr x17, [x6, #0]
	mul x13, x17, x2
	umulh x14, x17, x2
	adds x13, x13, x3
	adc x14, x14, x2
	add x14, x14, #1
	mul x15, x14, x5
	sub x15, x3, x15
	sub x16, x14, #1
	add x17, x15, x5
	subs x3, x13, x15
	csel x14, x16, x14, lo
	csel x15, x17, x15, lo
	subs x3, x15, x5
	adc x14, x14, x7
	subs x4, x2, x5
	adc x4, x7, x7
	sub x4, x7, x4
	orr x1, x14, x4
	ldr x9, [x0, #208]
	lsl x3, x9, #4
	lsl x4, x12, #3
	sub x3, x4, x3
	sub x3, x3, #16
	add x8, x10, x3
	mul x3, x1, x1
	umulh x4, x1, x1
	ldr x5, [x8, #0]
	subs x5, x5, x3
	str x5, [x8, #0]
	sbc x6, x7, x7
	sub x13, x4, x6
	add x16, x8, #8
	ldr x6, [x0, #208]
	lsr x3, x12, #1
	sub x3, x3, x6
	lsl x3, x3, #3
	add x17, x11, x3
	movz x2, #0, lsl #0
	add x14, x6, #1
2152:
	ldr x3, [x17, #0]
	lsl x4, x3, #1
	lsr x5, x2, #63
	orr x4, x4, x5
	add x2, x3, #0
	mul x5, x1, x4
	umulh x6, x1, x4
	adds x5, x5, x13
	adc x6, x6, x7
	ldr x3, [x16, #0]
	subs x3, x3, x5
	str x3, [x16, #0]
	sbc x5, x7, x7
	sub x13, x6, x5
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2152b
	ldr x3, [x16, #0]
	subs x3, x3, x13
	str x3, [x16, #0]
	sbc x5, x7, x7
	sub x9, x7, x5
	bl {vg_rsa_sqrt_correct}
	bl {vg_rsa_sqrt_correct}
	bl {vg_rsa_sqrt_correct}
	ldr x9, [x0, #208]
	lsr x3, x12, #1
	sub x3, x3, x9
	sub x3, x3, #1
	lsl x3, x3, #3
	add x3, x11, x3
	str x1, [x3, #0]
	add x9, x9, #1
	str x9, [x0, #208]
	lsr x3, x12, #1
	sub x3, x3, x9
	cbnz x3, 2151b
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x10, #7, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x9, #5, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	add x11, x9, #0
	movz x7, #0, lsl #0
	add x16, x10, #0
	movz x9, #0, lsl #0
	add x14, x12, #0
2153:
	ldr x3, [x16, #0]
	orr x9, x9, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2153b
	ldr x3, [x0, #248]
	movz x4, #0, lsl #0
	sub x4, x4, #1
	eor x3, x3, x4
	and x9, x9, x3
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #0
	cbz x3, 2154f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #6
	movz x14, #1, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2155f
2154:
	bl {vg_rsa_set_narrow}
2155:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #1
	cbz x3, 2156f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #7
	movz x14, #2, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2157f
2156:
	bl {vg_rsa_set_narrow}
2157:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #2
	cbz x3, 2158f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #8
	movz x14, #4, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2159f
2158:
	bl {vg_rsa_set_narrow}
2159:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #3
	cbz x3, 2160f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #9
	movz x14, #8, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2161f
2160:
	bl {vg_rsa_set_narrow}
2161:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #4
	cbz x3, 2162f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #10
	movz x14, #16, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2163f
2162:
	bl {vg_rsa_set_narrow}
2163:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #5
	cbz x3, 2164f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #11
	movz x14, #32, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2165f
2164:
	bl {vg_rsa_set_narrow}
2165:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #6
	cbz x3, 2166f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #12
	movz x14, #64, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2167f
2166:
	bl {vg_rsa_set_narrow}
2167:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #7
	cbz x3, 2168f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #13
	movz x14, #128, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2169f
2168:
	bl {vg_rsa_set_narrow}
2169:
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	sub x3, x12, #1
	lsr x3, x3, #8
	cbz x3, 2170f
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	lsr x10, x10, #14
	movz x14, #256, lsl #0
	bl {vg_rsa_shr_words}
	bl {vg_rsa_set_narrow}
	b 2171f
2170:
	bl {vg_rsa_set_narrow}
2171:
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	bl {vg_rsa_shr_bits_0}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	bl {vg_rsa_shr_bits_1}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	bl {vg_rsa_shr_bits_2}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	bl {vg_rsa_shr_bits_3}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	bl {vg_rsa_shr_bits_4}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_wide}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x10, [x0, #216]
	bl {vg_rsa_shr_bits_5}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_set_narrow}
	bl {vg_rsa_zero_4}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #4, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
2172:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2172b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x15, [x0, #248]
	movz x4, #0, lsl #0
	sub x4, x4, #1
	eor x15, x15, x4
	add x14, x12, #0
2173:
	ldr x3, [x16, #0]
	and x3, x3, x15
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2173b
	movz x7, #0, lsl #0
	sub x15, x7, #1
	bl {vg_rsa_zero_8}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x10, #6, lsl #0
	madd x10, x10, x11, x0
	add x10, x10, #256
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x5, #8, lsl #0
	madd x5, x5, x11, x0
	add x5, x5, #256
2174:
	ldr x3, [x10, #0]
	and x3, x3, x15
	ldr x4, [x8, #0]
	adcs x3, x3, x4
	str x3, [x5, #0]
	add x10, x10, #8
	add x8, x8, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2174b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2175:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2175b
	bl {vg_rsa_zero_9}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #4, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #9, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
2176:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2176b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2177:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2177b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #8, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #128]
	ldr x9, [x0, #144]
	add x1, x1, x9
	ldr x15, [x0, #176]
	bl {vg_rsa_store_be}
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #144]
	add x1, x1, x9
	ldr x15, [x0, #176]
	bl {vg_rsa_store_be}
	ldr x3, [x0, #176]
	movz x4, #1, lsl #0
	and x0, x3, x4
	b 21f
20:
	ldr x1, [x0, #128]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
2178:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2178b
	ldr x1, [x0, #168]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
2179:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2179b
	movz x0, #0, lsl #0
21:
	umov x30, v27.d[0]
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_rsa_check_key:
	ldr x8, [sp, #64]
	str x0, [x8, #136]
	str x1, [x8, #144]
	str x2, [x8, #152]
	str x3, [x8, #160]
	str x4, [x8, #128]
	str x5, [x8, #168]
	str x6, [x8, #184]
	str x7, [x8, #192]
	ldr x9, [sp, #0]
	str x9, [x8, #200]
	ldr x9, [sp, #8]
	str x9, [x8, #208]
	ldr x9, [sp, #16]
	str x9, [x8, #216]
	ldr x9, [sp, #32]
	str x9, [x8, #232]
	ldr x9, [sp, #48]
	str x9, [x8, #240]
	add x0, x8, #0
	add x4, x2, #0
	add x5, x3, #0
	movz x16, #65535, lsl #0
	movk x16, #65535, lsl #16
	movk x16, #3, lsl #32
	movz x17, #0, lsl #0
	movz x15, #1, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
20:
	lsl x10, x10, #8
	add x12, x4, x11
	ldrb w12, [x12, #0]
	add x10, x10, x12
	lsr x13, x10, #33
	adds x13, x13, x17
	csel x10, x10, x16, eq
	add x11, x11, #1
	sub x14, x5, x11
	cbnz x14, 20b
	lsr x13, x10, #33
	adds x13, x13, x17
	csel x13, x15, x17, eq
	and x14, x10, x15
	movz x12, #3, lsl #0
	subs x12, x10, x12
	csel x12, x15, x17, hs
	and x9, x13, x14
	and x9, x9, x12
	cbz x9, 21f
	ldr x2, [x0, #136]
	ldr x3, [x0, #144]
	ldrb w5, [x2, #0]
	sub x6, x3, #1
	add x6, x2, x6
	ldrb w6, [x6, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x10, x5, x8
	csel x10, x8, x7, hs
	and x6, x6, x8
	sub x11, x3, #64
	lsl x11, x11, #8
	add x11, x11, x5
	movz x12, #128, lsl #0
	subs x12, x11, x12
	csel x11, x8, x7, hs
	and x9, x10, x6
	and x9, x9, x11
	cbz x9, 23f
	ldr x3, [x0, #144]
	add x12, x3, #7
	lsr x12, x12, #3
	add x12, x12, x12
	add x12, x12, #2
	str x12, [x0, #48]
	add x3, x12, #2
	lsl x3, x3, #3
	add x4, x0, #256
	str x4, [x0, #64]
	add x4, x4, x3
	str x4, [x0, #72]
	add x4, x4, x3
	str x4, [x0, #80]
	add x4, x4, x3
	str x4, [x0, #88]
	add x4, x4, x3
	str x4, [x0, #96]
	add x4, x4, x3
	str x4, [x0, #104]
	add x4, x4, x3
	str x4, [x0, #112]
	add x4, x4, x3
	str x4, [x0, #120]
	add x4, x4, x3
	add x3, x12, #2
	lsl x3, x3, #3
	str x3, [x0, #224]
	movz x7, #0, lsl #0
	sub x4, x7, #1
	str x4, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
25:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 25b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
26:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 27f
	b 28f
27:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
28:
	cbnz x2, 26b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #8, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
29:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 29b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #8, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #152]
	ldr x2, [x0, #160]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
210:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 211f
	b 212f
211:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
212:
	cbnz x2, 210b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
213:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 213b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
214:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #128]
	ldr x2, [x0, #168]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
215:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 216f
	b 217f
216:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
217:
	cbnz x2, 215b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x16, x16, x11
	add x17, x0, #256
218:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 218b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
219:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 219b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #184]
	ldr x2, [x0, #192]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
220:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 221f
	b 222f
221:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
222:
	cbnz x2, 220b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
223:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 223b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x1, [x0, #200]
	ldr x2, [x0, #208]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
224:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 225f
	b 226f
225:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
226:
	cbnz x2, 224b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
227:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 227b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x5, x0, #256
	add x5, x5, x11
	add x9, x0, #256
	add x9, x9, x11
	add x9, x9, x11
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x11, x5, #0
	ldr x12, [x0, #208]
	add x12, x12, #7
	lsr x12, x12, #3
	ldr x13, [x0, #192]
	add x13, x13, #7
	lsr x13, x13, #3
	movz x7, #0, lsl #0
228:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
229:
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
	cbnz x14, 229b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 228b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
230:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 230b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
231:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 231b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #184]
	ldr x2, [x0, #192]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
232:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 233f
	b 234f
233:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
234:
	cbnz x2, 232b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	sub x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
235:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 235b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #216]
	ldr x2, [x0, #192]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
236:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 237f
	b 238f
237:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
238:
	cbnz x2, 236b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
239:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 239b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
240:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 240b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #128]
	ldr x2, [x0, #168]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
241:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 242f
	b 243f
242:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
243:
	cbnz x2, 241b
	mov v30.d[1], x30
	bl {vg_rsa_check_mul_e}
	umov x30, v30.d[1]
	ldr x13, [x0, #144]
	ldr x14, [x0, #192]
	ldr x15, [x0, #208]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 244f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
246:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 246b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
247:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 247b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #208]
	add x13, x13, #7
	lsr x13, x13, #3
	add x13, x13, #1
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	lsl x3, x13, #3
	add x16, x16, x3
	sub x12, x12, x13
	add x14, x12, #0
248:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 248b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #208]
	add x13, x13, #7
	lsr x13, x13, #3
	add x13, x13, #1
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	sub x3, x12, x13
	lsl x3, x3, #3
	add x17, x17, x3
	add x12, x13, #0
	add x14, x12, #0
249:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 249b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #208]
	add x13, x13, #7
	lsr x13, x13, #3
	add x13, x13, #1
	lsl x6, x13, #6
250:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
251:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 251b
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
252:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 252b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #6, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
253:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 253b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
254:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 254b
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 250b
	b 245f
244:
	mov v30.d[1], x30
	bl {vg_rsa_check_wdiv}
	umov x30, v30.d[1]
245:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #7, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
255:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 255b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
256:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 256b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #216]
	ldr x2, [x0, #192]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
257:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 258f
	b 259f
258:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
259:
	cbnz x2, 257b
	mov v30.d[1], x30
	bl {vg_rsa_check_mul_e}
	umov x30, v30.d[1]
	mov v30.d[1], x30
	bl {vg_rsa_check_dx}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
260:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 260b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #200]
	ldr x2, [x0, #208]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
261:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 262f
	b 263f
262:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
263:
	cbnz x2, 261b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	sub x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
264:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 264b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #232]
	ldr x2, [x0, #208]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
265:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 266f
	b 267f
266:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
267:
	cbnz x2, 265b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
268:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 268b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
269:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 269b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #128]
	ldr x2, [x0, #168]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
270:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 271f
	b 272f
271:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
272:
	cbnz x2, 270b
	mov v30.d[1], x30
	bl {vg_rsa_check_mul_e}
	umov x30, v30.d[1]
	ldr x13, [x0, #144]
	ldr x14, [x0, #192]
	ldr x15, [x0, #208]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 273f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
275:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 275b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
276:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 276b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #192]
	add x13, x13, #7
	lsr x13, x13, #3
	add x13, x13, #1
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	lsl x3, x13, #3
	add x16, x16, x3
	sub x12, x12, x13
	add x14, x12, #0
277:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 277b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #192]
	add x13, x13, #7
	lsr x13, x13, #3
	add x13, x13, #1
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	sub x3, x12, x13
	lsl x3, x3, #3
	add x17, x17, x3
	add x12, x13, #0
	add x14, x12, #0
278:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 278b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #192]
	add x13, x13, #7
	lsr x13, x13, #3
	add x13, x13, #1
	lsl x6, x13, #6
279:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
280:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 280b
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
281:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 281b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #6, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
282:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 282b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
283:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 283b
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 279b
	b 274f
273:
	mov v30.d[1], x30
	bl {vg_rsa_check_wdiv}
	umov x30, v30.d[1]
274:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #7, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
284:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 284b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
285:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 285b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #232]
	ldr x2, [x0, #208]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
286:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 287f
	b 288f
287:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
288:
	cbnz x2, 286b
	mov v30.d[1], x30
	bl {vg_rsa_check_mul_e}
	umov x30, v30.d[1]
	mov v30.d[1], x30
	bl {vg_rsa_check_dx}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
289:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 289b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #184]
	ldr x2, [x0, #192]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
290:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 291f
	b 292f
291:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
292:
	cbnz x2, 290b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
293:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 293b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #240]
	ldr x2, [x0, #192]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
294:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 295f
	b 296f
295:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
296:
	cbnz x2, 294b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
297:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 297b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
298:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 298b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	ldr x1, [x0, #200]
	ldr x2, [x0, #208]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
299:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2100f
	b 2101f
2100:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2101:
	cbnz x2, 299b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2102:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2102b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x5, x0, #256
	add x5, x5, x11
	add x9, x0, #256
	add x9, x9, x11
	add x9, x9, x11
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x11, x5, #0
	ldr x12, [x0, #208]
	add x12, x12, #7
	lsr x12, x12, #3
	ldr x13, [x0, #192]
	add x13, x13, #7
	lsr x13, x13, #3
	movz x7, #0, lsl #0
2103:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
2104:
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
	cbnz x14, 2104b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 2103b
	ldr x13, [x0, #144]
	ldr x14, [x0, #192]
	ldr x15, [x0, #208]
	ldr x16, [x0, #136]
	ldrb w16, [x16, #0]
	movz x3, #15, lsl #0
	and x9, x13, x3
	add x4, x14, x14
	eor x4, x4, x13
	orr x9, x9, x4
	eor x4, x14, x15
	orr x9, x9, x4
	lsr x16, x16, #7
	movz x3, #1, lsl #0
	eor x16, x16, x3
	orr x9, x9, x16
	cbz x9, 2105f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2107:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2107b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2108:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2108b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #208]
	add x13, x13, #7
	lsr x13, x13, #3
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	lsl x3, x13, #3
	add x16, x16, x3
	sub x12, x12, x13
	add x14, x12, #0
2109:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2109b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #208]
	add x13, x13, #7
	lsr x13, x13, #3
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	sub x3, x12, x13
	lsl x3, x3, #3
	add x17, x17, x3
	add x12, x13, #0
	add x14, x12, #0
2110:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2110b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x13, [x0, #208]
	add x13, x13, #7
	lsr x13, x13, #3
	lsl x6, x13, #6
2111:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
2112:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2112b
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
2113:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2113b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #6, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
2114:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2114b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #6, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
2115:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2115b
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 2111b
	b 2106f
2105:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2116:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2116b
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x6, #6, lsl #0
	madd x6, x6, x11, x0
	add x6, x6, #256
	sub x13, x12, #2
	lsr x13, x13, #1
	sub x12, x12, #2
	lsr x12, x12, #2
	sub x8, x13, x12
	add x8, x8, #1
	movz x7, #0, lsl #0
	add x9, x6, #8
	add x17, x9, #0
	add x14, x12, #0
2117:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2117b
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	movz x4, #1, lsl #0
	lsl x4, x4, #63
	orr x3, x3, x4
	str x3, [x13, #0]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x5, [x13, #0]
	sub x2, x7, x5
	sub x2, x2, #1
	movz x10, #0, lsl #0
	movz x4, #1, lsl #0
	movz x13, #64, lsl #0
2118:
	lsr x3, x2, #63
	lsl x2, x2, #1
	orr x2, x2, x4
	subs x15, x2, x5
	adc x16, x7, x7
	orr x16, x16, x3
	tst x16, x16
	csel x2, x15, x2, ne
	add x10, x10, x10
	add x10, x10, x16
	sub x13, x13, #1
	cbnz x13, 2118b
	str x10, [x6, #0]
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x8, #3
	add x16, x16, x3
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	sub x12, x12, #1
	add x14, x12, #0
2119:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2119b
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x11, x16, #0
	add x12, x12, #1
2120:
	lsl x16, x12, #5
	add x16, x16, #40
	sub x16, x11, x16
	lsl x3, x8, #3
	add x16, x16, x3
	ldr x10, [x16, #0]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x14, x9, x13
	ldr x5, [x14, #0]
	add x16, x11, x13
	ldr x2, [x16, #0]
	sub x16, x16, #8
	ldr x3, [x16, #0]
	sub x4, x5, x2
	ldr x17, [x6, #0]
	mul x13, x17, x2
	umulh x14, x17, x2
	adds x13, x13, x3
	adc x14, x14, x2
	add x14, x14, #1
	mul x15, x14, x5
	sub x15, x3, x15
	sub x16, x14, #1
	add x17, x15, x5
	subs x3, x13, x15
	csel x14, x16, x14, lo
	csel x15, x17, x15, lo
	subs x3, x15, x5
	adc x14, x14, x7
	movz x16, #0, lsl #0
	sub x16, x16, #1
	tst x4, x4
	csel x1, x16, x14, eq
	lsl x13, x12, #3
	sub x13, x13, #24
	add x16, x11, x13
	ldr x3, [x16, #8]
	ldr x4, [x16, #0]
	add x17, x9, x13
	ldr x15, [x17, #8]
	sub x14, x12, #2
	tst x14, x14
	csel x4, x14, x4, eq
	mul x13, x1, x15
	umulh x14, x1, x15
	mul x16, x1, x5
	umulh x17, x1, x5
	adds x14, x14, x16
	adc x17, x17, x7
	subs x4, x4, x13
	sbcs x3, x3, x14
	sbc x2, x2, x17
	adds x4, x4, x15
	adcs x3, x3, x5
	adc x16, x2, x7
	sub x17, x1, #1
	tst x2, x2
	csel x1, x17, x1, mi
	csel x2, x16, x2, mi
	lsr x2, x2, #63
	sub x1, x1, x2
	add x16, x11, #0
	add x17, x9, #0
	add x14, x12, #0
	add x2, x7, #0
	movz x15, #0, lsl #0
	sub x15, x15, #1
	eor x13, x10, x15
	adds x3, x7, x7
2121:
	ldr x3, [x17, #0]
	mul x4, x1, x3
	umulh x3, x1, x3
	adcs x4, x4, x2
	adc x2, x3, x7
	ldr x3, [x16, #0]
	adds x4, x4, x13
	eor x13, x3, x15
	eor x4, x4, x15
	str x4, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2121b
	adc x4, x13, x2
	eor x4, x4, x15
	str x4, [x16, #0]
	lsl x13, x12, #3
	add x13, x11, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	sub x15, x7, x3
	add x16, x11, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x3, x7, x7
2122:
	ldr x4, [x17, #0]
	and x4, x4, x15
	ldr x3, [x16, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2122b
	ldr x3, [x16, #0]
	adc x3, x3, x7
	str x3, [x16, #0]
	sub x8, x8, #1
	cbnz x8, 2120b
2106:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #7, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2123:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2123b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #176]
	and x15, x15, x3
	str x15, [x0, #176]
	ldr x3, [x0, #176]
	movz x4, #1, lsl #0
	and x0, x3, x4
	b 24f
23:
	movz x0, #0, lsl #0
24:
	b 22f
21:
	movz x0, #0, lsl #0
22:
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v30.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

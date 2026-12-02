// The functions of `src/ffdh.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_precompute:
	str x0, [x5, #128]
	str x2, [x5, #136]
	str x3, [x5, #152]
	str x4, [x5, #144]
	add x0, x5, #0
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	ldr x3, [x0, #152]
	lsl x4, x2, #1
	subs x3, x3, x4
	add x4, x1, x4
	csel x1, x1, x4, eq
	movz x10, #0, lsl #0
20:
	ldrb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbz x3, 20b
	lsl x2, x2, #3
21:
	add x10, x10, #1
	lsr x3, x3, #1
	cbnz x3, 21b
	add x10, x10, x2
	str x10, [x0, #160]
	adrp x4, {VG_FFDH_VETTED_GROUPS_A64}
	add x4, x4, {VG_FFDH_VETTED_GROUPS_A64}
	movz x7, #10, lsl #0
22:
	ldr w5, [x4, #0]
	ldr w6, [x4, #4]
	add x4, x4, #8
	ldr x3, [x0, #144]
	sub x3, x3, x5
	cbz x3, 23f
	b 24f
23:
	ldr x1, [x0, #136]
	ldr x5, [x0, #152]
	add x2, x4, #0
	movz x11, #0, lsl #0
25:
	ldrb w8, [x1, #0]
	ldrb w9, [x2, #0]
	eor x8, x8, x9
	orr x11, x11, x8
	add x1, x1, #1
	add x2, x2, #1
	sub x5, x5, #1
	cbnz x5, 25b
	cbz x11, 26f
	b 27f
26:
	ldr x10, [x0, #160]
	subs x9, x10, x6
	csel x10, x6, x10, hs
	str x10, [x0, #160]
	movz x7, #1, lsl #0
27:
24:
	sub x2, x4, #8
	ldr w5, [x2, #0]
	lsl x3, x5, #1
	add x3, x3, x5
	add x4, x4, x3
	sub x7, x7, #1
	cbnz x7, 22b
	ldr x10, [x0, #160]
	add x11, x10, #7
	lsr x11, x11, #3
	str x11, [x0, #168]
	add x12, x10, #4
	movz x13, #0, lsl #0
28:
	sub x12, x12, #5
	add x13, x13, #1
	movz x14, #5, lsl #0
	subs x14, x12, x14
	lsr x14, x14, #63
	cbz x14, 28b
	str x13, [x0, #176]
	ldr x8, [x0, #128]
	str x10, [x8, #0]
	str x11, [x8, #8]
	str x13, [x8, #16]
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
	cbz x4, 29f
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
	b 210f
29:
	add x5, x8, x2
214:
	ldr x3, [x1, #0]
	rev x3, x3
	sub x5, x5, #8
	str x3, [x5, #0]
	add x1, x1, #8
	sub x2, x2, #8
	cbnz x2, 214b
210:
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
	cbz x3, 215f
	mov v30.d[1], x30
	bl {vg_mont_r2_pub}
	umov x30, v30.d[1]
	b 216f
215:
	ldr x12, [x0, #48]
	sub x13, x12, #2
	cbz x13, 217f
	mov v30.d[1], x30
	bl {vg_mont_r2_norm}
	umov x30, v30.d[1]
	b 218f
217:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
219:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 219b
218:
216:
	ldr x17, [x0, #128]
	add x17, x17, #24
	ldr x16, [x0, #64]
	ldr x12, [x0, #48]
	add x14, x12, #0
220:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 220b
	ldr x16, [x0, #96]
	ldr x12, [x0, #48]
	add x14, x12, #0
221:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 221b
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
222:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 222b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	movz x3, #0, lsl #0
	ldr x17, [x0, #128]
	ldr x12, [x0, #48]
	add x3, x3, #2
	mul x3, x3, x12
	lsl x3, x3, #3
	add x17, x17, x3
	add x17, x17, #24
	ldr x16, [x0, #112]
	add x14, x12, #0
223:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 223b
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	add x1, x1, x2
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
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
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	movz x3, #1, lsl #0
	ldr x17, [x0, #128]
	ldr x12, [x0, #48]
	add x3, x3, #2
	mul x3, x3, x12
	lsl x3, x3, #3
	add x17, x17, x3
	add x17, x17, #24
	ldr x16, [x0, #104]
	add x14, x12, #0
227:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 227b
	movz x3, #2, lsl #0
	str x3, [x0, #216]
228:
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
229:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 229b
	ldr x3, [x0, #176]
	str x3, [x0, #208]
230:
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #208]
	sub x3, x3, #1
	str x3, [x0, #208]
	cbnz x3, 230b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #104]
	add x14, x12, #0
231:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	ldr x3, [x0, #216]
	ldr x17, [x0, #128]
	ldr x12, [x0, #48]
	add x3, x3, #2
	mul x3, x3, x12
	lsl x3, x3, #3
	add x17, x17, x3
	add x17, x17, #24
	ldr x16, [x0, #104]
	add x14, x12, #0
232:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 232b
	movz x3, #1, lsl #0
	str x3, [x0, #232]
233:
	ldr x3, [x0, #232]
	ldr x17, [x0, #128]
	ldr x12, [x0, #48]
	add x3, x3, #2
	mul x3, x3, x12
	lsl x3, x3, #3
	add x17, x17, x3
	add x17, x17, #24
	add x16, x17, #0
	ldr x17, [x0, #72]
	add x14, x12, #0
234:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 234b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_1}
	umov x30, v31.d[0]
	ldr x3, [x0, #232]
	ldr x4, [x0, #216]
	add x3, x3, x4
	ldr x17, [x0, #128]
	ldr x12, [x0, #48]
	add x3, x3, #2
	mul x3, x3, x12
	lsl x3, x3, #3
	add x17, x17, x3
	add x17, x17, #24
	ldr x16, [x0, #112]
	add x14, x12, #0
235:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 235b
	ldr x3, [x0, #232]
	add x3, x3, #1
	str x3, [x0, #232]
	ldr x4, [x0, #216]
	sub x3, x3, x4
	cbnz x3, 233b
	ldr x3, [x0, #216]
	lsl x3, x3, #1
	str x3, [x0, #216]
	sub x3, x3, #32
	cbnz x3, 228b
	movz x0, #1, lsl #0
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

vg_ffdh_generate_key_search_cached:
	add x14, sp, #0
	ldr x8, [x14, #32]
	ldr x9, [x14, #0]
	ldr x10, [x14, #8]
	ldr x11, [x14, #16]
	ldr x12, [x14, #24]
	str x19, [x8, #32]
	add x19, x8, #0
	movz x13, #0, lsl #0
	str x0, [x19, #40]
	str x2, [x19, #48]
	str x5, [x19, #56]
	str x6, [x19, #64]
	str x9, [x19, #72]
	str x10, [x19, #80]
	str x13, [x19, #88]
	str x11, [x19, #96]
	str x12, [x19, #104]
	str x4, [x19, #120]
	str x30, [sp, #-16]!
20:
	ldr x9, [x19, #0]
	cbz x9, 21f
	ldr x9, [x19, #8]
	cbz x9, 23f
	ldr x9, [x19, #80]
	ldr x10, [x19, #16]
	movz x13, #0, lsl #0
	movz x14, #1, lsl #0
	subs x11, x9, x10
	csel x12, x14, x13, hs
	cbz x12, 25f
	sub sp, sp, #48
	ldr x12, [sp, #104]
	ldr x13, [sp, #112]
	ldr x0, [x19, #40]
	ldr x1, [x19, #16]
	ldr x2, [x19, #48]
	ldr x3, [x19, #16]
	ldr x4, [x19, #56]
	ldr x5, [x19, #64]
	ldr x6, [x19, #16]
	ldr x7, [x19, #72]
	ldr x9, [x19, #96]
	ldr x10, [x19, #104]
	add x11, sp, #0
	str x1, [x11, #0]
	str x9, [x11, #8]
	str x10, [x11, #16]
	str x12, [x11, #24]
	str x13, [x11, #32]
	bl {vg_ffdh_generate_key_cached}
	add sp, sp, #48
	add w9, w0, #0
	ldr x11, [x19, #16]
	ldr x12, [x19, #72]
	ldr x13, [x19, #80]
	ldr x14, [x19, #88]
	add x12, x12, x11
	sub x13, x13, x11
	add x14, x14, x11
	str x12, [x19, #72]
	str x13, [x19, #80]
	str x14, [x19, #88]
	sub x10, x9, #1
	cbz x10, 27f
	sub x10, x9, #2
	cbz x10, 29f
	sub x10, x9, #3
	cbz x10, 211f
	movz x10, #0, lsl #0
	movz x11, #3, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #8]
	str x10, [x19, #24]
	str x11, [x19, #112]
	ldr x1, [x19, #40]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
213:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 213b
	ldr x1, [x19, #48]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
214:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 214b
	b 212f
211:
	ldr x10, [x19, #0]
	sub x10, x10, #1
	movz x11, #128, lsl #0
	movz x12, #4, lsl #0
	str x10, [x19, #0]
	str x11, [x19, #8]
	str x12, [x19, #112]
212:
	b 210f
29:
	ldr x10, [x19, #8]
	sub x10, x10, #1
	movz x11, #4, lsl #0
	str x10, [x19, #8]
	str x11, [x19, #112]
210:
	b 28f
27:
	movz x10, #0, lsl #0
	movz x11, #1, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #8]
	str x10, [x19, #24]
	str x11, [x19, #112]
28:
	b 26f
25:
	ldr x10, [x19, #16]
	movz x11, #0, lsl #0
	str x10, [x19, #24]
	str x11, [x19, #112]
	ldr x1, [x19, #40]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
215:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 215b
	ldr x1, [x19, #48]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
216:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 216b
26:
	b 24f
23:
	movz x10, #0, lsl #0
	movz x11, #3, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #8]
	str x10, [x19, #24]
	str x11, [x19, #112]
	ldr x1, [x19, #40]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
217:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 217b
	ldr x1, [x19, #48]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
218:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 218b
24:
	b 22f
21:
	movz x10, #0, lsl #0
	movz x11, #3, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #8]
	str x10, [x19, #24]
	str x11, [x19, #112]
	ldr x1, [x19, #40]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
219:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 219b
	ldr x1, [x19, #48]
	ldr x2, [x19, #16]
	movz x3, #0, lsl #0
220:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 220b
22:
	ldr x9, [x19, #112]
	sub x9, x9, #4
	cbz x9, 20b
	ldr x30, [sp], #16
	ldr x1, [x19, #120]
	ldr x2, [x19, #88]
	ldr x0, [x19, #112]
	ldr x19, [x19, #32]
	str x2, [x1, #0]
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
	sub sp, sp, #64
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	add sp, sp, #64
	ret
	.p2align 6

vg_ffdh_check_public:
	str x0, [x5, #128]
	str x1, [x5, #136]
	str x2, [x5, #144]
	str x3, [x5, #152]
	add x0, x5, #0
	ldr x2, [x0, #128]
	ldr x3, [x0, #144]
	add x4, x2, x3
	str x4, [x0, #216]
	add x4, x4, x3
	str x4, [x0, #224]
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
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #144]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #144]
	ldr x8, [x0, #64]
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
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
26:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
27:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 27b
	ldr x5, [x0, #128]
	ldr x1, [x5, #152]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
28:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 29f
	b 210f
29:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
210:
	cbnz x2, 28b
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #104]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
211:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 211b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #88]
	add x14, x12, #0
212:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 212b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
213:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 213b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	cbz x9, 214f
	ldr x0, [x0, #128]
	ldr x3, [x0, #136]
	ldr x4, [x0, #144]
	sub x3, x3, x4
	sub x3, x3, x4
	cbz x3, 216f
	ldr x1, [x0, #224]
	ldr x2, [x0, #144]
218:
	ldrb w4, [x1, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x3, x4, x8
	csel x5, x7, x8, hs
	movz x9, #2, lsl #0
	subs x3, x2, x9
	csel x6, x8, x7, hs
	and x5, x5, x6
	add x1, x1, x5
	sub x2, x2, x5
	cbnz x5, 218b
	str x1, [x0, #160]
	str x2, [x0, #168]
	ldrb w3, [x1, #0]
	ldr x0, [x0, #232]
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 219f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 220f
219:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
221:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 221b
220:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
222:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 222b
	ldr x5, [x0, #128]
	ldr x1, [x5, #152]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
223:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 224f
	b 225f
224:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
225:
	cbnz x2, 223b
	str x30, [x0, #248]
	bl {vg_ffdh_pow}
	ldr x30, [x0, #248]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #120]
	movz x9, #0, lsl #0
	add x14, x12, #0
226:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 226b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x3, x9, x8
	csel x9, x7, x8, hs
	add x0, x9, #0
	b 217f
216:
	movz x0, #1, lsl #0
217:
	b 215f
214:
	movz x0, #0, lsl #0
215:
	b 21f
20:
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
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ffdh_check_domain:
	str x0, [x3, #136]
	str x1, [x3, #152]
	str x2, [x3, #144]
	str x4, [x3, #128]
	add x0, x3, #0
	movz x10, #4095, lsl #0
	str x10, [x0, #160]
	adrp x4, {VG_FFDH_VETTED_GROUPS_A64}
	add x4, x4, {VG_FFDH_VETTED_GROUPS_A64}
	movz x7, #10, lsl #0
20:
	ldr w5, [x4, #0]
	ldr w6, [x4, #4]
	add x4, x4, #8
	ldr x3, [x0, #144]
	sub x3, x3, x5
	cbz x3, 21f
	b 22f
21:
	ldr x1, [x0, #136]
	ldr x5, [x0, #152]
	add x2, x4, #0
	movz x11, #0, lsl #0
23:
	ldrb w8, [x1, #0]
	ldrb w9, [x2, #0]
	eor x8, x8, x9
	orr x11, x11, x8
	add x1, x1, #1
	add x2, x2, #1
	sub x5, x5, #1
	cbnz x5, 23b
	cbz x11, 24f
	b 25f
24:
	ldr x10, [x0, #160]
	subs x9, x10, x6
	csel x10, x6, x10, hs
	str x10, [x0, #160]
	movz x7, #1, lsl #0
25:
22:
	sub x2, x4, #8
	ldr w5, [x2, #0]
	lsl x3, x5, #1
	add x3, x3, x5
	add x4, x4, x3
	sub x7, x7, #1
	cbnz x7, 20b
	ldr x10, [x0, #160]
	sub x10, x10, #4095
	cbnz x10, 26f
	ldr x1, [x0, #152]
	ldr x2, [x0, #144]
	ldr x4, [x0, #128]
	add x3, x0, #0
	ldr x0, [x0, #136]
	str x0, [x3, #128]
	str x1, [x3, #136]
	str x2, [x3, #144]
	add x0, x3, #0
	ldr x2, [x0, #128]
	ldr x3, [x0, #144]
	add x4, x2, x3
	str x4, [x0, #216]
	add x4, x4, x3
	str x4, [x0, #224]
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
	cbz x9, 28f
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
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #144]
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
210:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 210b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #144]
	ldr x8, [x0, #64]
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
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
214:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 214b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
215:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 215b
	ldr x5, [x0, #128]
	ldr x1, [x5, #216]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
216:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 217f
	b 218f
217:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
218:
	cbnz x2, 216b
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #104]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
219:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 219b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #88]
	add x14, x12, #0
220:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 220b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
221:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 221b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	cbz x9, 222f
	ldr x0, [x0, #128]
	ldr x3, [x0, #136]
	ldr x4, [x0, #144]
	sub x3, x3, x4
	sub x3, x3, x4
	cbz x3, 224f
	ldr x0, [x0, #232]
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
226:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 226b
	ldr x5, [x0, #128]
	ldr x1, [x5, #224]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
227:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 228f
	b 229f
228:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
229:
	cbnz x2, 227b
	ldr x16, [x0, #104]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x9, x3, x4
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #104]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
230:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 230b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #88]
	add x14, x12, #0
231:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
232:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 232b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	cbz x9, 233f
	ldr x0, [x0, #128]
	ldr x1, [x0, #224]
	ldr x2, [x0, #144]
235:
	ldrb w4, [x1, #0]
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x3, x4, x8
	csel x5, x7, x8, hs
	movz x9, #2, lsl #0
	subs x3, x2, x9
	csel x6, x8, x7, hs
	and x5, x5, x6
	add x1, x1, x5
	sub x2, x2, x5
	cbnz x5, 235b
	str x1, [x0, #160]
	str x2, [x0, #168]
	ldrb w3, [x1, #0]
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
236:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 236b
	ldr x1, [x0, #128]
	ldr x2, [x0, #144]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
237:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 238f
	b 239f
238:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
239:
	cbnz x2, 237b
	ldr x3, [x8, #0]
	sub x3, x3, #1
	str x3, [x8, #0]
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #168]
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
240:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 240b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x2, [x5, #168]
	ldr x8, [x0, #64]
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
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
244:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 244b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x8, [x0, #96]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
245:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 245b
	ldr x5, [x0, #128]
	ldr x3, [x5, #72]
	str x3, [x0, #184]
	ldr x3, [x5, #48]
	str x3, [x0, #176]
246:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
247:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 247b
	ldr x3, [x0, #176]
	ldr x12, [x0, #48]
	subs x4, x3, x12
	csel x12, x12, x3, hs
	ldr x16, [x0, #184]
	ldr x17, [x0, #72]
	add x14, x12, #0
248:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 248b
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
249:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 249b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
250:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 250b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
251:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 251b
	ldr x3, [x0, #176]
	cbnz x3, 246b
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #120]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
252:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 252b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	cbz x9, 253f
	ldr x0, [x0, #128]
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #144]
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
255:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 255b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #144]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
256:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 257f
	b 258f
257:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
258:
	cbnz x2, 256b
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
259:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 259b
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
	cbz x3, 260f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 261f
260:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
262:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 262b
261:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
263:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 263b
	ldr x5, [x0, #128]
	ldr x1, [x5, #216]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
264:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 265f
	b 266f
265:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
266:
	cbnz x2, 264b
	str x30, [x0, #248]
	bl {vg_ffdh_pow}
	ldr x30, [x0, #248]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #120]
	movz x9, #0, lsl #0
	add x14, x12, #0
267:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 267b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x3, x9, x8
	csel x9, x7, x8, hs
	add x0, x9, #0
	b 254f
253:
	movz x0, #0, lsl #0
254:
	b 234f
233:
	movz x0, #0, lsl #0
234:
	b 225f
224:
	movz x0, #1, lsl #0
225:
	b 223f
222:
	movz x0, #0, lsl #0
223:
	b 29f
28:
	movz x0, #0, lsl #0
29:
	b 27f
26:
	movz x0, #1, lsl #0
27:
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
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ffdh_exchange:
	ldr x8, [sp, #8]
	str x0, [x8, #176]
	str x2, [x8, #128]
	str x3, [x8, #136]
	str x4, [x8, #144]
	str x5, [x8, #160]
	str x6, [x8, #168]
	str x7, [x8, #152]
	add x0, x8, #0
	ldr x2, [x0, #128]
	ldr x3, [x0, #144]
	add x4, x2, x3
	str x4, [x0, #216]
	add x4, x4, x3
	str x4, [x0, #224]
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
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #144]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #144]
	ldr x8, [x0, #64]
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
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
26:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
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
	cbz x3, 27f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 28f
27:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
29:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 29b
28:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
210:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 210b
	ldr x5, [x0, #128]
	ldr x1, [x5, #152]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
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
	str x30, [x0, #248]
	bl {vg_ffdh_pow}
	ldr x30, [x0, #248]
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #112]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
214:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #88]
	add x14, x12, #0
215:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 215b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
216:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 216b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x8, [x0, #112]
	ldr x5, [x0, #128]
	ldr x1, [x5, #176]
	ldr x9, [x5, #144]
	add x1, x1, x9
	movz x7, #0, lsl #0
	ldr x3, [x0, #240]
	sub x15, x7, x3
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
217:
	and x5, x2, x6
	cbz x5, 218f
	b 219f
218:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
219:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 217b
	ldr x0, [x0, #240]
	b 21f
20:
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
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ffdh_check_private:
	str x0, [x7, #128]
	str x1, [x7, #136]
	str x2, [x7, #144]
	str x3, [x7, #152]
	str x5, [x7, #160]
	str x6, [x7, #168]
	add x0, x7, #0
	ldr x2, [x0, #128]
	ldr x3, [x0, #144]
	add x4, x2, x3
	str x4, [x0, #216]
	add x4, x4, x3
	str x4, [x0, #224]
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
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #144]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #144]
	ldr x8, [x0, #64]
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
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
26:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
27:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 27b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x2, [x5, #168]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
28:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 29f
	b 210f
29:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
210:
	cbnz x2, 28b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #120]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
211:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 211b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x8, x7, hs
	str x9, [x0, #240]
	ldr x0, [x0, #128]
	ldr x3, [x0, #136]
	ldr x4, [x0, #144]
	sub x3, x3, x4
	sub x3, x3, x4
	cbz x3, 212f
	ldr x0, [x0, #232]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
214:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x5, [x0, #128]
	ldr x1, [x5, #224]
	ldr x2, [x5, #144]
	ldr x8, [x0, #112]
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
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
218:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 218b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	b 213f
212:
	ldr x0, [x0, #232]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #88]
	add x14, x12, #0
219:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 219b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
220:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 220b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
213:
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	cbz x9, 221f
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
223:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 223b
	ldr x5, [x0, #128]
	ldr x1, [x5, #152]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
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
	ldr x16, [x0, #120]
	ldr x17, [x0, #104]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
227:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 227b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #88]
	add x14, x12, #0
228:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 228b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
229:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 229b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	cbz x9, 230f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 232f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 233f
232:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
234:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 234b
233:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
235:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 235b
	ldr x5, [x0, #128]
	ldr x1, [x5, #216]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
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
	str x30, [x0, #248]
	bl {vg_ffdh_pow}
	ldr x30, [x0, #248]
	ldr x8, [x0, #104]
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
	ldr x1, [x5, #152]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
240:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 241f
	b 242f
241:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
242:
	cbnz x2, 240b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #104]
	movz x9, #0, lsl #0
	add x14, x12, #0
243:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 243b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	subs x3, x9, x8
	csel x9, x7, x8, hs
	add x0, x9, #0
	b 231f
230:
	movz x0, #0, lsl #0
231:
	b 222f
221:
	movz x0, #2, lsl #0
222:
	b 21f
20:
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
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ffdh_derive_public:
	str x0, [x7, #176]
	str x2, [x7, #128]
	str x3, [x7, #136]
	str x4, [x7, #144]
	str x5, [x7, #160]
	str x6, [x7, #168]
	add x0, x7, #0
	ldr x2, [x0, #128]
	ldr x3, [x0, #144]
	add x4, x2, x3
	str x4, [x0, #216]
	add x4, x4, x3
	str x4, [x0, #224]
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
	add x5, x0, #0
	ldr x4, [x5, #120]
	ldr x6, [x5, #48]
	add x6, x6, #2
	lsl x6, x6, #3
	add x4, x4, x6
	str x4, [x0, #232]
	ldr x12, [x0, #144]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #144]
	ldr x8, [x0, #64]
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
	ldr x8, [x0, #64]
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
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
26:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
27:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 27b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x2, [x5, #168]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
28:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 29f
	b 210f
29:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
210:
	cbnz x2, 28b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #120]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
211:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 211b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x8, x7, hs
	str x9, [x0, #240]
	ldr x0, [x0, #128]
	ldr x3, [x0, #136]
	ldr x4, [x0, #144]
	sub x3, x3, x4
	sub x3, x3, x4
	cbz x3, 212f
	ldr x0, [x0, #232]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
214:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x5, [x0, #128]
	ldr x1, [x5, #224]
	ldr x2, [x5, #144]
	ldr x8, [x0, #112]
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
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
218:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 218b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	b 213f
212:
	ldr x0, [x0, #232]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #88]
	add x14, x12, #0
219:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 219b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
220:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 220b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
213:
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	cbz x9, 221f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 223f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 224f
223:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
225:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 225b
224:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
226:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 226b
	ldr x5, [x0, #128]
	ldr x1, [x5, #216]
	ldr x2, [x5, #144]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
227:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 228f
	b 229f
228:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
229:
	cbnz x2, 227b
	str x30, [x0, #248]
	bl {vg_ffdh_pow}
	ldr x30, [x0, #248]
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #112]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
230:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 230b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #88]
	add x14, x12, #0
231:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	ldr x16, [x0, #88]
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #88]
	ldr x17, [x0, #64]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
232:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 232b
	movz x7, #0, lsl #0
	movz x8, #1, lsl #0
	csel x9, x7, x8, hs
	ldr x3, [x0, #240]
	and x9, x9, x3
	str x9, [x0, #240]
	ldr x12, [x0, #48]
	ldr x8, [x0, #112]
	ldr x5, [x0, #128]
	ldr x1, [x5, #176]
	ldr x9, [x5, #144]
	add x1, x1, x9
	movz x7, #0, lsl #0
	ldr x3, [x0, #240]
	sub x15, x7, x3
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
233:
	and x5, x2, x6
	cbz x5, 234f
	b 235f
234:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
235:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 233b
	ldr x9, [x0, #240]
	movz x0, #3, lsl #0
	lsl x9, x9, #1
	sub x0, x0, x9
	b 222f
221:
	ldr x0, [x0, #128]
	ldr x1, [x0, #176]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
236:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 236b
	movz x0, #2, lsl #0
222:
	b 21f
20:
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
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ffdh_parameter_generation_init:
	movz x11, #0, lsl #0
	movz x12, #1, lsl #0
	movz x9, #512, lsl #0
	subs x10, x1, x9
	csel x13, x12, x11, hs
	movz x9, #8193, lsl #0
	subs x10, x1, x9
	csel x14, x11, x12, hs
	and x13, x13, x14
	add w2, w2, #0
	movz x9, #2, lsl #0
	subs x10, x2, x9
	csel x15, x12, x11, hs
	movz x9, #3, lsl #0
	subs x10, x2, x9
	csel x16, x11, x12, hs
	and x15, x15, x16
	movz x9, #5, lsl #0
	subs x10, x2, x9
	csel x16, x12, x11, hs
	movz x9, #6, lsl #0
	subs x10, x2, x9
	csel x17, x11, x12, hs
	and x16, x16, x17
	orr x15, x15, x16
	and x13, x13, x15
	cbz x13, 20f
	mul x9, x1, x1
	lsl x9, x9, #6
	add x10, x1, #7
	lsr x10, x10, #3
	lsl x11, x10, #15
	add x11, x11, x10
	lsl x12, x10, #9
	str x9, [x0, #0]
	str x10, [x0, #8]
	str x11, [x0, #16]
	str x12, [x0, #24]
	movz x0, #1, lsl #0
	b 21f
20:
	movz x9, #0, lsl #0
	str x9, [x0, #0]
	str x9, [x0, #8]
	str x9, [x0, #16]
	str x9, [x0, #24]
	movz x0, #0, lsl #0
21:
	ret
	.p2align 6

vg_ffdh_key_generation_init:
	movz x9, #64, lsl #0
	movz x11, #0, lsl #0
	movz x12, #1, lsl #0
	subs x10, x1, x9
	csel x13, x12, x11, hs
	movz x9, #1025, lsl #0
	subs x10, x1, x9
	csel x14, x11, x12, hs
	and x13, x13, x14
	cbz x13, 20f
	movz x9, #128, lsl #0
	str x9, [x0, #0]
	str x9, [x0, #8]
	str x1, [x0, #16]
	str x1, [x0, #24]
	movz x0, #1, lsl #0
	b 21f
20:
	movz x9, #0, lsl #0
	str x9, [x0, #0]
	str x9, [x0, #8]
	str x9, [x0, #16]
	str x9, [x0, #24]
	movz x0, #0, lsl #0
21:
	ret
	.p2align 6

vg_ffdh_generate_parameters:
	add x14, sp, #0
	ldr x8, [x14, #8]
	ldr x9, [x14, #0]
	add w4, w4, #0
	str x19, [x8, #32]
	add x19, x8, #0
	movz x13, #0, lsl #0
	str x0, [x19, #40]
	str x1, [x19, #48]
	str x2, [x19, #56]
	str x3, [x19, #64]
	str x4, [x19, #72]
	str x5, [x19, #80]
	str x6, [x19, #88]
	str x13, [x19, #96]
	str x7, [x19, #104]
	str x9, [x19, #120]
	str x30, [sp, #-16]!
20:
	ldr x9, [x19, #0]
	cbz x9, 21f
	sub sp, sp, #16
	ldr x0, [x19, #40]
	ldr x1, [x19, #48]
	ldr x2, [x19, #56]
	ldr x3, [x19, #64]
	ldr x4, [x19, #72]
	ldr x5, [x19, #80]
	ldr x6, [x19, #88]
	ldr x7, [x19, #104]
	ldr x9, [x19, #120]
	add x11, sp, #0
	str x9, [x11, #0]
	bl {vg_ffdh_parameter_candidate_sieved}
	add sp, sp, #16
	add w9, w0, #0
	ldr x11, [x19, #56]
	ldr x10, [x11, #0]
	sub x12, x9, #1
	cbz x12, 23f
	sub x12, x9, #2
	cbz x12, 25f
	ldr x10, [x19, #88]
	ldr x11, [x19, #16]
	subs x12, x10, x11
	movz x13, #0, lsl #0
	movz x14, #1, lsl #0
	csel x12, x14, x13, hs
	cbz x12, 27f
	movz x10, #0, lsl #0
	movz x11, #3, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #24]
	str x11, [x19, #112]
	ldr x1, [x19, #40]
	ldr x2, [x19, #48]
	movz x3, #0, lsl #0
29:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 29b
	b 28f
27:
	ldr x10, [x19, #88]
	ldr x11, [x19, #48]
	ldr x12, [x19, #16]
	lsl x11, x11, #8
	subs x13, x10, x11
	csel x10, x10, x11, hs
	add x10, x10, x10
	subs x13, x10, x12
	csel x10, x12, x10, hs
	movz x11, #0, lsl #0
	str x10, [x19, #24]
	str x11, [x19, #112]
28:
	b 26f
25:
	ldr x11, [x19, #96]
	ldr x12, [x19, #80]
	ldr x13, [x19, #88]
	ldr x14, [x19, #0]
	add x11, x11, x10
	add x12, x12, x10
	sub x13, x13, x10
	sub x14, x14, #1
	movz x15, #4, lsl #0
	str x11, [x19, #96]
	str x12, [x19, #80]
	str x13, [x19, #88]
	str x14, [x19, #0]
	str x15, [x19, #112]
26:
	b 24f
23:
	ldr x11, [x19, #96]
	add x11, x11, x10
	str x11, [x19, #96]
	movz x10, #0, lsl #0
	movz x11, #1, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #24]
	str x11, [x19, #112]
24:
	b 22f
21:
	movz x10, #0, lsl #0
	movz x11, #3, lsl #0
	str x10, [x19, #0]
	str x10, [x19, #24]
	str x11, [x19, #112]
	ldr x1, [x19, #40]
	ldr x2, [x19, #48]
	movz x3, #0, lsl #0
210:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 210b
22:
	ldr x9, [x19, #112]
	sub x9, x9, #4
	cbz x9, 20b
	ldr x30, [sp], #16
	ldr x1, [x19, #56]
	ldr x2, [x19, #96]
	ldr x0, [x19, #112]
	ldr x19, [x19, #32]
	str x2, [x1, #0]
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
	sub sp, sp, #32
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	add sp, sp, #32
	ret
	.p2align 6

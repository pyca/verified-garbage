// The functions of `src/dsa.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_init:
	sub x9, x1, #128
	cbz x9, 20f
	sub x9, x1, #256
	cbz x9, 22f
	sub x9, x1, #384
	cbz x9, 24f
	movz x9, #0, lsl #0
	str x9, [x0, #0]
	str x9, [x0, #8]
	str x9, [x0, #16]
	str x9, [x0, #24]
	movz x0, #0, lsl #0
	b 25f
24:
	movz x9, #4096, lsl #0
	str x9, [x0, #0]
	str x1, [x0, #8]
	lsl x10, x1, #15
	add x10, x10, x1
	str x10, [x0, #16]
	lsl x10, x1, #9
	str x10, [x0, #24]
	movz x0, #1, lsl #0
25:
	b 23f
22:
	movz x9, #4096, lsl #0
	str x9, [x0, #0]
	str x1, [x0, #8]
	lsl x10, x1, #15
	add x10, x10, x1
	str x10, [x0, #16]
	lsl x10, x1, #9
	str x10, [x0, #24]
	movz x0, #1, lsl #0
23:
	b 21f
20:
	movz x9, #4096, lsl #0
	str x9, [x0, #0]
	str x1, [x0, #8]
	lsl x10, x1, #15
	add x10, x10, x1
	str x10, [x0, #16]
	lsl x10, x1, #9
	str x10, [x0, #24]
	movz x0, #1, lsl #0
21:
	ret
	.p2align 6

vg_dsa_sign_random_prevalidated:
	sub sp, sp, #256
	add x15, sp, #40
	str x0, [x15, #0]
	add x15, sp, #48
	str x1, [x15, #0]
	add x15, sp, #56
	str x2, [x15, #0]
	add x15, sp, #64
	str x3, [x15, #0]
	add x15, sp, #72
	str x4, [x15, #0]
	add x15, sp, #80
	str x5, [x15, #0]
	add x15, sp, #88
	str x6, [x15, #0]
	add x15, sp, #96
	str x7, [x15, #0]
	add x15, sp, #232
	str x30, [x15, #0]
	add x4, x3, x5
	add x15, sp, #168
	str x4, [x15, #0]
	movz x0, #0, lsl #0
	add x15, sp, #144
	str x0, [x15, #0]
	movz x0, #8, lsl #0
	add x15, sp, #152
	str x0, [x15, #0]
	ldr x0, [sp, #256]
	add x15, sp, #104
	str x0, [x15, #0]
	ldr x0, [sp, #264]
	add x15, sp, #112
	str x0, [x15, #0]
	ldr x0, [sp, #272]
	add x15, sp, #120
	str x0, [x15, #0]
	ldr x0, [sp, #280]
	add x15, sp, #128
	str x0, [x15, #0]
	ldr x0, [sp, #288]
	add x15, sp, #136
	str x0, [x15, #0]
	movz x0, #0, lsl #0
	add x15, sp, #200
	str x0, [x15, #0]
	add x15, sp, #208
	str x0, [x15, #0]
	add x15, sp, #216
	str x0, [x15, #0]
	add x15, sp, #224
	str x0, [x15, #0]
	ldr x12, [sp, #168]
	ldr x9, [sp, #88]
	add x1, x12, #0
	add x13, x9, #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
20:
	ldrb w3, [x1, #0]
	cbz x8, 21f
	b 22f
21:
	cbnz x3, 23f
	b 24f
23:
	add x8, x9, #0
	add x10, x3, #0
24:
22:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 20b
	sub x13, x13, x8
	add x12, x12, x13
	add x9, x8, #0
	add x0, x10, #0
	add x15, sp, #168
	str x12, [x15, #0]
	add x15, sp, #176
	str x9, [x15, #0]
	add x10, x0, #0
	movz x8, #255, lsl #0
	movz x4, #127, lsl #0
	movz x3, #128, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #63, lsl #0
	movz x3, #64, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #31, lsl #0
	movz x3, #32, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #15, lsl #0
	movz x3, #16, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #7, lsl #0
	movz x3, #8, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #3, lsl #0
	movz x3, #4, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #1, lsl #0
	movz x3, #2, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	add x15, sp, #184
	str x8, [x15, #0]
	movz x0, #0, lsl #0
	movz x4, #1, lsl #0
	movz x3, #2, lsl #0
	subs x3, x9, x3
	csel x0, x4, x0, hs
	movz x3, #2, lsl #0
	subs x3, x10, x3
	csel x0, x4, x0, hs
	cbz x0, 25f
27:
	movz x0, #128, lsl #0
	add x15, sp, #160
	str x0, [x15, #0]
	movz x0, #4, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
28:
	ldr x0, [sp, #120]
	ldr x4, [sp, #144]
	sub x0, x0, x4
	ldr x4, [sp, #176]
	subs x3, x0, x4
	movz x0, #0, lsl #0
	movz x4, #1, lsl #0
	csel x3, x0, x4, hs
	cbnz x3, 29f
	ldr x12, [sp, #112]
	ldr x4, [sp, #144]
	add x12, x12, x4
	ldr x9, [sp, #176]
	add x2, sp, #200
	ldr x4, [sp, #88]
	add x2, x2, x4
	sub x2, x2, x9
	ldrb w0, [x12, #0]
	ldr x4, [sp, #184]
	and x0, x0, x4
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 211f
	b 212f
211:
213:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 213b
212:
	ldr x0, [sp, #144]
	ldr x4, [sp, #176]
	add x0, x0, x4
	add x15, sp, #144
	str x0, [x15, #0]
	add x2, sp, #200
	ldr x4, [sp, #88]
	add x2, x2, x4
	ldr x12, [sp, #168]
	ldr x9, [sp, #176]
	add x12, x12, x9
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
214:
	sub x2, x2, #1
	sub x12, x12, #1
	ldrb w0, [x2, #0]
	orr x10, x10, x0
	ldrb w4, [x12, #0]
	add x4, x4, x8
	sub x0, x0, x4
	lsr x0, x0, #63
	add x8, x0, #0
	sub x9, x9, #1
	cbnz x9, 214b
	movz x0, #0, lsl #0
	tst x10, x10
	csel x8, x0, x8, eq
	cbnz x8, 215f
	ldr x0, [sp, #160]
	sub x0, x0, #1
	add x15, sp, #160
	str x0, [x15, #0]
	cbz x0, 217f
	b 218f
217:
	add x15, sp, #192
	str x0, [x15, #0]
218:
	b 216f
215:
	movz x0, #1, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
216:
	b 210f
29:
	movz x0, #2, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
210:
	ldr x0, [sp, #192]
	sub x4, x0, #4
	cbz x4, 28b
	ldr x0, [sp, #192]
	sub x4, x0, #1
	cbz x4, 219f
	b 220f
219:
	ldr x0, [sp, #104]
	add x15, sp, #0
	str x0, [x15, #0]
	ldr x0, [sp, #128]
	add x15, sp, #8
	str x0, [x15, #0]
	ldr x0, [sp, #136]
	add x15, sp, #16
	str x0, [x15, #0]
	ldr x0, [sp, #40]
	ldr x1, [sp, #48]
	ldr x2, [sp, #64]
	ldr x3, [sp, #72]
	ldr x4, [sp, #80]
	add x5, sp, #200
	ldr x6, [sp, #88]
	ldr x7, [sp, #96]
	bl {vg_dsa_sign_prevalidated}
	ldr x30, [sp, #232]
	orr w0, w0, w0
	add x15, sp, #192
	str x0, [x15, #0]
	cbz x0, 221f
	b 222f
221:
	ldr x0, [sp, #152]
	sub x0, x0, #1
	add x15, sp, #152
	str x0, [x15, #0]
	cbnz x0, 223f
	b 224f
223:
	movz x0, #4, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
224:
222:
220:
	ldr x0, [sp, #192]
	sub x4, x0, #4
	cbz x4, 27b
	b 26f
25:
	add x15, sp, #192
	str x0, [x15, #0]
26:
	ldr x0, [sp, #192]
	sub x4, x0, #1
	cbnz x4, 225f
	b 226f
225:
	ldr x12, [sp, #40]
	ldr x9, [sp, #48]
	movz x0, #0, lsl #0
227:
	strb w0, [x12, #0]
	add x12, x12, #1
	sub x9, x9, #1
	cbnz x9, 227b
226:
	movz x0, #0, lsl #0
	add x15, sp, #200
	str x0, [x15, #0]
	add x15, sp, #208
	str x0, [x15, #0]
	add x15, sp, #216
	str x0, [x15, #0]
	add x15, sp, #224
	str x0, [x15, #0]
	ldr x2, [sp, #56]
	ldr x0, [sp, #144]
	str x0, [x2, #0]
	ldr x0, [sp, #192]
	add sp, sp, #256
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
	sub sp, sp, #256
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #4, lsl #0
228:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 228b
	add sp, sp, #256
	ret
	.p2align 6

vg_dsa_validate_private_key:
	add x11, x4, #0
	movz x12, #0, lsl #0
	str x12, [x11, #296]
	str x12, [x11, #320]
	str x12, [x11, #304]
	str x12, [x11, #312]
	str x12, [x11, #344]
	str x0, [x11, #256]
	str x2, [x11, #328]
	str x3, [x11, #336]
	ldr x3, [x11, #256]
	ldr x12, [x11, #328]
	add x3, x3, x12
	str x3, [x11, #264]
	ldr x13, [x11, #336]
	add x3, x3, x13
	str x3, [x11, #272]
	add x3, x3, x12
	str x3, [x11, #280]
	add x3, x3, x12
	str x3, [x11, #288]
	add x0, x11, #0
	ldr x3, [x11, #288]
	str x3, [x11, #304]
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
20:
	ldrb w3, [x1, #0]
	cbz x8, 21f
	b 22f
21:
	cbnz x3, 23f
	b 24f
23:
	add x8, x9, #0
	add x10, x3, #0
24:
22:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 20b
	str x8, [x0, #176]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	str x3, [x0, #360]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
25:
	ldrb w3, [x1, #0]
	cbz x8, 26f
	b 27f
26:
	cbnz x3, 28f
	b 29f
28:
	add x8, x9, #0
	add x10, x3, #0
29:
27:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 25b
	str x8, [x0, #352]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x2, [x0, #176]
	sub x6, x2, #128
	cbz x6, 210f
	sub x6, x2, #256
	cbz x6, 212f
	sub x6, x2, #384
	cbz x6, 214f
	movz x3, #0, lsl #0
	b 215f
214:
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
215:
	b 213f
212:
	movz x3, #28, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	add x11, x3, #0
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
	add x11, x3, #0
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
213:
	b 211f
210:
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
211:
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w3, [x1, #0]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w2, [x1, #0]
	and x3, x3, x2
	movz x2, #1, lsl #0
	and x3, x3, x2
	movz x2, #0, lsl #0
	sub x3, x2, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #344]
	ldr x2, [x0, #352]
	subs x4, x2, x3
	csel x3, x3, x2, hs
	str x3, [x0, #352]
	ldr x3, [x0, #360]
	cbz x3, 216f
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	ldr x3, [x0, #256]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #3456, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
218:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
219:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 220f
	b 221f
220:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
221:
	cbnz x2, 219b
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #264]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #13312, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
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
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
230:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 230b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
231:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #280]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
232:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 232b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
233:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 234f
	b 235f
234:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
235:
	cbnz x2, 233b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
236:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 236b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
237:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 237b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #1, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
238:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 238b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
239:
	and x5, x2, x6
	cbz x5, 240f
	b 241f
240:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
241:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 239b
	ldr x0, [x0, #128]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
242:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 242b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 243f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 245f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 246f
245:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
247:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 247b
246:
	b 244f
243:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
248:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 248b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
249:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
250:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 250b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
251:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 251b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
252:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 252b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 249b
244:
	ldr x12, [x0, #48]
	movz x9, #256, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #72]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
253:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 253b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
254:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 254b
	ldr x8, [x0, #72]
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
	ldr x3, [x5, #136]
	str x1, [x0, #184]
	str x3, [x0, #176]
	cbz x3, 256f
257:
	ldr x1, [x0, #184]
	ldrb w3, [x1, #0]
	ldr x8, [x0, #72]
	str x3, [x8, #0]
	add x1, x1, #1
	str x1, [x0, #184]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_6}
	umov x30, v31.d[0]
	ldr x9, [x0, #112]
	ldr x17, [x0, #72]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
258:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 258b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
259:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 259b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
260:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 260b
	ldr x3, [x0, #176]
	sub x3, x3, #1
	str x3, [x0, #176]
	cbnz x3, 257b
256:
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
261:
	and x5, x2, x6
	cbz x5, 262f
	b 263f
262:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
263:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 261b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
264:
	ldrb w3, [x1, #0]
	orr x8, x8, x3
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 264b
	tst x8, x8
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14912, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #2, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
265:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 265b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
266:
	and x5, x2, x6
	cbz x5, 267f
	b 268f
267:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
268:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 266b
	ldr x0, [x0, #128]
	ldr x3, [x0, #288]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
269:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 269b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
273:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 273b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
274:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #304]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
275:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 275b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
276:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 277f
	b 278f
277:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
278:
	cbnz x2, 276b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
279:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 279b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
280:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 280b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	ldr x3, [x0, #288]
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
281:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 281b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 282f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 284f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 285f
284:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
286:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 286b
285:
	b 283f
282:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
287:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 287b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
288:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
289:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 289b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
290:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 290b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
291:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 291b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 288b
283:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
292:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 292b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
293:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 294f
	b 295f
294:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
295:
	cbnz x2, 293b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #96]
	add x14, x12, #0
296:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 296b
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #160]
297:
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
298:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 298b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 297b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #264]
	str x3, [x0, #184]
	ldr x3, [x5, #152]
	str x3, [x0, #152]
299:
	ldr x4, [x0, #152]
	sub x4, x4, #1
	ldr x1, [x0, #136]
	add x1, x1, x4
	ldr x2, [x0, #184]
	add x2, x2, x4
	ldrb w5, [x1, #0]
	ldrb w6, [x2, #0]
	movz x3, #3, lsl #0
	cbz x4, 2100f
	sub x4, x4, #1
	sub x1, x1, #1
	sub x2, x2, #1
	ldrb w7, [x1, #0]
	lsl x7, x7, #8
	orr x5, x5, x7
	ldrb w7, [x2, #0]
	lsl x7, x7, #8
	orr x6, x6, x7
	movz x3, #6, lsl #0
	cbz x4, 2101f
	sub x4, x4, #1
	sub x1, x1, #1
	sub x2, x2, #1
	ldrb w7, [x1, #0]
	lsl x7, x7, #16
	orr x5, x5, x7
	ldrb w7, [x2, #0]
	lsl x7, x7, #16
	orr x6, x6, x7
	movz x3, #8, lsl #0
2101:
2100:
	str x4, [x0, #152]
	str x5, [x0, #168]
	str x6, [x0, #192]
	str x3, [x0, #160]
2102:
	ldr x3, [x0, #168]
	movz x4, #7, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 2103f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
2105:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
2106:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2106b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 2105b
	b 2104f
2103:
	cbz x4, 2107f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
2109:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
2110:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2110b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 2109b
	b 2108f
2107:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
2111:
	ldr x16, [x0, #104]
	sub x16, x17, x16
	ldr x3, [x0, #200]
	add x16, x16, x3
	movi v23.2d, #0
	movz x14, #16, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
2112:
	cmeq v20.2d, v23.2d, v22.2d
	ldr q21, [x16, #0]
	bit v16.16b, v21.16b, v20.16b
	ldr q21, [x16, #16]
	bit v17.16b, v21.16b, v20.16b
	ldr q21, [x16, #32]
	bit v18.16b, v21.16b, v20.16b
	ldr q21, [x16, #48]
	bit v19.16b, v21.16b, v20.16b
	add x16, x16, x6
	add v23.2d, v23.2d, v24.2d
	sub x14, x14, #1
	cbnz x14, 2112b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 2111b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
2108:
2104:
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
2113:
	ldr x16, [x0, #104]
	sub x16, x17, x16
	ldr x3, [x0, #200]
	add x16, x16, x3
	movi v23.2d, #0
	movz x14, #8, lsl #0
	ldr q16, [x17, #0]
	ldr q17, [x17, #16]
	ldr q18, [x17, #32]
	ldr q19, [x17, #48]
2114:
	cmeq v20.2d, v23.2d, v22.2d
	ldr q21, [x16, #0]
	bit v21.16b, v16.16b, v20.16b
	str q21, [x16, #0]
	ldr q21, [x16, #16]
	bit v21.16b, v17.16b, v20.16b
	str q21, [x16, #16]
	ldr q21, [x16, #32]
	bit v21.16b, v18.16b, v20.16b
	str q21, [x16, #32]
	ldr q21, [x16, #48]
	bit v21.16b, v19.16b, v20.16b
	str q21, [x16, #48]
	add x16, x16, x6
	add v23.2d, v23.2d, v24.2d
	sub x14, x14, #1
	cbnz x14, 2114b
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 2113b
	ldr x3, [x0, #192]
	movz x4, #7, lsl #0
	and x3, x3, x4
	cbz x3, 2115f
	add x3, x3, #8
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
2116:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2116b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x3, x16, #0
	add x16, x17, #0
	add x17, x3, #0
	add x14, x12, #0
2117:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2117b
2115:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x3, [x0, #168]
	lsr x3, x3, #3
	str x3, [x0, #168]
	ldr x3, [x0, #192]
	lsr x3, x3, #3
	str x3, [x0, #192]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 2102b
	ldr x3, [x0, #152]
	cbnz x3, 299b
	movz x3, #15, lsl #0
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
2118:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2118b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
2119:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2119b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
2120:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2120b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
2121:
	ldr x3, [x0, #160]
	add x3, x3, #8
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
2122:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2122b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 2121b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
2123:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2123b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
2124:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2124b
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	str x3, [x0, #192]
	movz x3, #7, lsl #0
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
2125:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2125b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
2126:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2126b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
2127:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2127b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
2128:
	ldr x3, [x0, #160]
	add x3, x3, #0
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
2129:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2129b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 2128b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
2130:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2130b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2131:
	and x5, x2, x6
	cbz x5, 2132f
	b 2133f
2132:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2133:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2131b
	ldr x0, [x0, #128]
	ldr x3, [x0, #3648]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x3, [x0, #280]
	add x2, x3, #0
	ldr x9, [x0, #328]
	movz x8, #0, lsl #0
2134:
	ldrb w3, [x1, #0]
	ldrb w10, [x2, #0]
	eor x3, x3, x10
	orr x8, x8, x3
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2134b
	tst x8, x8
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #360]
	movz x0, #1, lsl #0
	and x0, x3, x0
	b 217f
216:
	movz x0, #0, lsl #0
217:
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

vg_dsa_validate_public_key:
	add x11, x4, #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x12, #0, lsl #0
	str x12, [x11, #320]
	str x12, [x11, #304]
	str x0, [x11, #256]
	str x2, [x11, #328]
	str x3, [x11, #336]
	str x4, [x11, #296]
	str x6, [x11, #312]
	str x7, [x11, #344]
	ldr x3, [x11, #256]
	ldr x12, [x11, #328]
	add x3, x3, x12
	str x3, [x11, #264]
	ldr x13, [x11, #336]
	add x3, x3, x13
	str x3, [x11, #272]
	add x3, x3, x12
	str x3, [x11, #280]
	add x3, x3, x12
	str x3, [x11, #288]
	add x0, x11, #0
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
20:
	ldrb w3, [x1, #0]
	cbz x8, 21f
	b 22f
21:
	cbnz x3, 23f
	b 24f
23:
	add x8, x9, #0
	add x10, x3, #0
24:
22:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 20b
	str x8, [x0, #176]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	str x3, [x0, #360]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
25:
	ldrb w3, [x1, #0]
	cbz x8, 26f
	b 27f
26:
	cbnz x3, 28f
	b 29f
28:
	add x8, x9, #0
	add x10, x3, #0
29:
27:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 25b
	str x8, [x0, #352]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x2, [x0, #176]
	sub x6, x2, #128
	cbz x6, 210f
	sub x6, x2, #256
	cbz x6, 212f
	sub x6, x2, #384
	cbz x6, 214f
	movz x3, #0, lsl #0
	b 215f
214:
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
215:
	b 213f
212:
	movz x3, #28, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	add x11, x3, #0
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
	add x11, x3, #0
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
213:
	b 211f
210:
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
211:
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w3, [x1, #0]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w2, [x1, #0]
	and x3, x3, x2
	movz x2, #1, lsl #0
	and x3, x3, x2
	movz x2, #0, lsl #0
	sub x3, x2, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #344]
	ldr x2, [x0, #352]
	subs x4, x2, x3
	csel x3, x3, x2, hs
	str x3, [x0, #352]
	ldr x3, [x0, #360]
	cbz x3, 216f
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	ldr x3, [x0, #256]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #3456, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
218:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
219:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 220f
	b 221f
220:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
221:
	cbnz x2, 219b
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #264]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #13312, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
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
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
230:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 230b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
231:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #280]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
232:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 232b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
233:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 234f
	b 235f
234:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
235:
	cbnz x2, 233b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
236:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 236b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
237:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 237b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #1, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
238:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 238b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
239:
	and x5, x2, x6
	cbz x5, 240f
	b 241f
240:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
241:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 239b
	ldr x0, [x0, #128]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
242:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 242b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 243f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 245f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 246f
245:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
247:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 247b
246:
	b 244f
243:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
248:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 248b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
249:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
250:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 250b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
251:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 251b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
252:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 252b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 249b
244:
	ldr x12, [x0, #48]
	movz x9, #256, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #72]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
253:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 253b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
254:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 254b
	ldr x8, [x0, #72]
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
	ldr x3, [x5, #136]
	str x1, [x0, #184]
	str x3, [x0, #176]
	cbz x3, 256f
257:
	ldr x1, [x0, #184]
	ldrb w3, [x1, #0]
	ldr x8, [x0, #72]
	str x3, [x8, #0]
	add x1, x1, #1
	str x1, [x0, #184]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_6}
	umov x30, v31.d[0]
	ldr x9, [x0, #112]
	ldr x17, [x0, #72]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
258:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 258b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
259:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 259b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
260:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 260b
	ldr x3, [x0, #176]
	sub x3, x3, #1
	str x3, [x0, #176]
	cbnz x3, 257b
256:
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
261:
	and x5, x2, x6
	cbz x5, 262f
	b 263f
262:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
263:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 261b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
264:
	ldrb w3, [x1, #0]
	orr x8, x8, x3
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 264b
	tst x8, x8
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14912, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #2, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
265:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 265b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
266:
	and x5, x2, x6
	cbz x5, 267f
	b 268f
267:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
268:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 266b
	ldr x0, [x0, #128]
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	ldr x3, [x0, #264]
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
269:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 269b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 270f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 272f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 273f
272:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
274:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 274b
273:
	b 271f
270:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
275:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 275b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
276:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
277:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 277b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
278:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 278b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
279:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 279b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 276b
271:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
280:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 280b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
281:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 282f
	b 283f
282:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
283:
	cbnz x2, 281b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #96]
	add x14, x12, #0
284:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 284b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #152]
	str x3, [x0, #144]
	movz x3, #0, lsl #0
	str x3, [x0, #152]
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
285:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 285b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #208]
	add x14, x12, #0
286:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 286b
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #104]
	add x14, x12, #0
287:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 287b
	movz x3, #14, lsl #0
	str x3, [x0, #160]
288:
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #208]
	add x14, x12, #0
289:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 289b
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 288b
290:
	ldr x3, [x0, #136]
	ldr x4, [x0, #152]
	add x3, x3, x4
	ldrb w3, [x3, #0]
	str x3, [x0, #168]
	movz x3, #2, lsl #0
	str x3, [x0, #160]
291:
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
	ldr x3, [x0, #168]
	lsl x4, x3, #4
	str x4, [x0, #168]
	lsr x3, x3, #4
	movz x4, #15, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x3, [x0, #216]
	cbz x3, 292f
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
293:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 293b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
292:
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 291b
	ldr x3, [x0, #152]
	add x3, x3, #1
	str x3, [x0, #152]
	ldr x4, [x0, #144]
	sub x3, x4, x3
	cbnz x3, 290b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
294:
	and x5, x2, x6
	cbz x5, 295f
	b 296f
295:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
296:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 294b
	ldr x0, [x0, #128]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
297:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 297b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
298:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 299f
	b 2100f
299:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2100:
	cbnz x2, 298b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
2101:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2101b
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #280]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	ldr x3, [x0, #264]
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2102:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2102b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 2103f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 2105f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 2106f
2105:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
2107:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2107b
2106:
	b 2104f
2103:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2108:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2108b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
2109:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2110:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2110b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2111:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2111b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2112:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2112b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2109b
2104:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2113:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2113b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2114:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2115f
	b 2116f
2115:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2116:
	cbnz x2, 2114b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #96]
	add x14, x12, #0
2117:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2117b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #152]
	str x3, [x0, #144]
	movz x3, #0, lsl #0
	str x3, [x0, #152]
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2118:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2118b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #208]
	add x14, x12, #0
2119:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2119b
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #104]
	add x14, x12, #0
2120:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2120b
	movz x3, #14, lsl #0
	str x3, [x0, #160]
2121:
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #208]
	add x14, x12, #0
2122:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2122b
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 2121b
2123:
	ldr x3, [x0, #136]
	ldr x4, [x0, #152]
	add x3, x3, x4
	ldrb w3, [x3, #0]
	str x3, [x0, #168]
	movz x3, #2, lsl #0
	str x3, [x0, #160]
2124:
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
	ldr x3, [x0, #168]
	lsl x4, x3, #4
	str x4, [x0, #168]
	lsr x3, x3, #4
	movz x4, #15, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x3, [x0, #216]
	cbz x3, 2125f
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
2126:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2126b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
2125:
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 2124b
	ldr x3, [x0, #152]
	add x3, x3, #1
	str x3, [x0, #152]
	ldr x4, [x0, #144]
	sub x3, x4, x3
	cbnz x3, 2123b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2127:
	and x5, x2, x6
	cbz x5, 2128f
	b 2129f
2128:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2129:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2127b
	ldr x0, [x0, #128]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2130:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2130b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2131:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2132f
	b 2133f
2132:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2133:
	cbnz x2, 2131b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
2134:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2134b
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #360]
	movz x0, #1, lsl #0
	and x0, x3, x0
	b 217f
216:
	movz x0, #0, lsl #0
217:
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

vg_dsa_verify_prevalidated:
	ldr x11, [sp, #0]
	movz x12, #0, lsl #0
	str x12, [x11, #320]
	str x12, [x11, #304]
	str x0, [x11, #256]
	str x2, [x11, #328]
	str x3, [x11, #336]
	str x4, [x11, #296]
	str x6, [x11, #312]
	str x7, [x11, #344]
	ldr x3, [x11, #256]
	ldr x12, [x11, #328]
	add x3, x3, x12
	str x3, [x11, #264]
	ldr x13, [x11, #336]
	add x3, x3, x13
	str x3, [x11, #272]
	add x3, x3, x12
	str x3, [x11, #280]
	add x3, x3, x12
	str x3, [x11, #288]
	add x0, x11, #0
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
20:
	ldrb w3, [x1, #0]
	cbz x8, 21f
	b 22f
21:
	cbnz x3, 23f
	b 24f
23:
	add x8, x9, #0
	add x10, x3, #0
24:
22:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 20b
	str x8, [x0, #176]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	str x3, [x0, #360]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
25:
	ldrb w3, [x1, #0]
	cbz x8, 26f
	b 27f
26:
	cbnz x3, 28f
	b 29f
28:
	add x8, x9, #0
	add x10, x3, #0
29:
27:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 25b
	str x8, [x0, #352]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x2, [x0, #176]
	sub x6, x2, #128
	cbz x6, 210f
	sub x6, x2, #256
	cbz x6, 212f
	sub x6, x2, #384
	cbz x6, 214f
	movz x3, #0, lsl #0
	b 215f
214:
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
215:
	b 213f
212:
	movz x3, #28, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	add x11, x3, #0
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
	add x11, x3, #0
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
213:
	b 211f
210:
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
211:
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w3, [x1, #0]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w2, [x1, #0]
	and x3, x3, x2
	movz x2, #1, lsl #0
	and x3, x3, x2
	movz x2, #0, lsl #0
	sub x3, x2, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #344]
	ldr x2, [x0, #352]
	subs x4, x2, x3
	csel x3, x3, x2, hs
	str x3, [x0, #352]
	ldr x3, [x0, #360]
	cbz x3, 216f
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	ldr x3, [x0, #256]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #3456, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
218:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
219:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 220f
	b 221f
220:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
221:
	cbnz x2, 219b
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #264]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #13312, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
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
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	movz x3, #14912, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #2, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
226:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 226b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
227:
	and x5, x2, x6
	cbz x5, 228f
	b 229f
228:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
229:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 227b
	ldr x0, [x0, #128]
	ldr x3, [x0, #296]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
230:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 230b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
231:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 232f
	b 233f
232:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
233:
	cbnz x2, 231b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
234:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 234b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
235:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 235b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #296]
	ldr x4, [x0, #336]
	add x3, x3, x4
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x4, #13312, lsl #0
	add x0, x0, x4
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
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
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
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
240:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 240b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
241:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 241b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #296]
	ldr x4, [x0, #336]
	add x3, x3, x4
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x3, #14912, lsl #0
	add x3, x0, x3
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #14784, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
242:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 242b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 243f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 245f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 246f
245:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
247:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 247b
246:
	b 244f
243:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
248:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 248b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
249:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
250:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 250b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
251:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 251b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
252:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 252b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 249b
244:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
253:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 253b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
254:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 255f
	b 256f
255:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
256:
	cbnz x2, 254b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #96]
	add x14, x12, #0
257:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 257b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #152]
	str x3, [x0, #144]
	movz x3, #0, lsl #0
	str x3, [x0, #152]
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
258:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 258b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #208]
	add x14, x12, #0
259:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 259b
	ldr x12, [x0, #48]
	ldr x16, [x0, #96]
	ldr x17, [x0, #104]
	add x14, x12, #0
260:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 260b
	movz x3, #14, lsl #0
	str x3, [x0, #160]
261:
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #208]
	add x14, x12, #0
262:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 262b
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 261b
263:
	ldr x3, [x0, #136]
	ldr x4, [x0, #152]
	add x3, x3, x4
	ldrb w3, [x3, #0]
	str x3, [x0, #168]
	movz x3, #2, lsl #0
	str x3, [x0, #160]
264:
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
	ldr x3, [x0, #168]
	lsl x4, x3, #4
	str x4, [x0, #168]
	lsr x3, x3, #4
	movz x4, #15, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 265f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
267:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
268:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 268b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 267b
	b 266f
265:
	cbz x4, 269f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
271:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
272:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 272b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 271b
	b 270f
269:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
273:
	ldr x16, [x0, #104]
	sub x16, x17, x16
	ldr x3, [x0, #200]
	add x16, x16, x3
	movi v23.2d, #0
	movz x14, #16, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
274:
	cmeq v20.2d, v23.2d, v22.2d
	ldr q21, [x16, #0]
	bit v16.16b, v21.16b, v20.16b
	ldr q21, [x16, #16]
	bit v17.16b, v21.16b, v20.16b
	ldr q21, [x16, #32]
	bit v18.16b, v21.16b, v20.16b
	ldr q21, [x16, #48]
	bit v19.16b, v21.16b, v20.16b
	add x16, x16, x6
	add v23.2d, v23.2d, v24.2d
	sub x14, x14, #1
	cbnz x14, 274b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 273b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
270:
266:
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 264b
	ldr x3, [x0, #152]
	add x3, x3, #1
	str x3, [x0, #152]
	ldr x4, [x0, #144]
	sub x3, x4, x3
	cbnz x3, 263b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
275:
	and x5, x2, x6
	cbz x5, 276f
	b 277f
276:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
277:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 275b
	ldr x0, [x0, #128]
	ldr x3, [x0, #312]
	str x3, [x0, #128]
	ldr x3, [x0, #352]
	str x3, [x0, #136]
	movz x3, #14880, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
278:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 278b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 279f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 281f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 282f
281:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
283:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 283b
282:
	b 280f
279:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
284:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 284b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
285:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
286:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 286b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
287:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 287b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
288:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 288b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 285b
280:
	ldr x12, [x0, #48]
	movz x9, #256, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #72]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
289:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 289b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
290:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 290b
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
291:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 291b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x3, [x5, #136]
	str x1, [x0, #184]
	str x3, [x0, #176]
	cbz x3, 292f
293:
	ldr x1, [x0, #184]
	ldrb w3, [x1, #0]
	ldr x8, [x0, #72]
	str x3, [x8, #0]
	add x1, x1, #1
	str x1, [x0, #184]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_6}
	umov x30, v31.d[0]
	ldr x9, [x0, #112]
	ldr x17, [x0, #72]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
294:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 294b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
295:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 295b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
296:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 296b
	ldr x3, [x0, #176]
	sub x3, x3, #1
	str x3, [x0, #176]
	cbnz x3, 293b
292:
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
297:
	and x5, x2, x6
	cbz x5, 298f
	b 299f
298:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
299:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 297b
	ldr x0, [x0, #128]
	movz x3, #14880, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x3, #14784, lsl #0
	add x3, x0, x3
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2100:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2100b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 2101f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 2103f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 2104f
2103:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
2105:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2105b
2104:
	b 2102f
2101:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2106:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2106b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
2107:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2108:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2108b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2109:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2109b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2110:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2110b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2107b
2102:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2111:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2111b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2112:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2113f
	b 2114f
2113:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2114:
	cbnz x2, 2112b
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2115:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2115b
	ldr x5, [x0, #128]
	ldr x1, [x5, #144]
	ldr x2, [x5, #152]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2116:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2117f
	b 2118f
2117:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2118:
	cbnz x2, 2116b
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_1}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2119:
	and x5, x2, x6
	cbz x5, 2120f
	b 2121f
2120:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2121:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2119b
	ldr x0, [x0, #128]
	ldr x3, [x0, #296]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x3, #14784, lsl #0
	add x3, x0, x3
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #14848, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2122:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2122b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 2123f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 2125f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 2126f
2125:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
2127:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2127b
2126:
	b 2124f
2123:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2128:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2128b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
2129:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2130:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2130b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2131:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2131b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2132:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2132b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2129b
2124:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2133:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2133b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2134:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2135f
	b 2136f
2135:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2136:
	cbnz x2, 2134b
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2137:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2137b
	ldr x5, [x0, #128]
	ldr x1, [x5, #144]
	ldr x2, [x5, #152]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2138:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2139f
	b 2140f
2139:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2140:
	cbnz x2, 2138b
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_1}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2141:
	and x5, x2, x6
	cbz x5, 2142f
	b 2143f
2142:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2143:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2141b
	ldr x0, [x0, #128]
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	ldr x3, [x0, #280]
	str x3, [x0, #144]
	ldr x3, [x0, #328]
	str x3, [x0, #152]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2144:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2144b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 2145f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 2147f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 2148f
2147:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
2149:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2149b
2148:
	b 2146f
2145:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2150:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2150b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
2151:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2152:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2152b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2153:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2153b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2154:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2154b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2151b
2146:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2155:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2155b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2156:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2157f
	b 2158f
2157:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2158:
	cbnz x2, 2156b
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2159:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2159b
	ldr x5, [x0, #128]
	ldr x1, [x5, #144]
	ldr x2, [x5, #152]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2160:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2161f
	b 2162f
2161:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2162:
	cbnz x2, 2160b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #96]
	add x14, x12, #0
2163:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2163b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #120]
	add x14, x12, #0
2164:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2164b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #72]
	add x14, x12, #0
2165:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2165b
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2166:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2166b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2167:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2167b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2168:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2168b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2169:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2169b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #112]
	add x14, x12, #0
2170:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2170b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2171:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2171b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2172:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2172b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2173:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2173b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2174:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2174b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #112]
	add x14, x12, #0
2175:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2175b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2176:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2176b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2177:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2177b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2178:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2178b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2179:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2179b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #112]
	add x14, x12, #0
2180:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2180b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2181:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2181b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2182:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2182b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2183:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2183b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
2184:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2184b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x17, [x0, #112]
	add x14, x12, #0
2185:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2185b
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #112]
	add x14, x12, #0
2186:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2186b
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2187:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2187b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x5, [x0, #128]
	ldr x3, [x5, #336]
	str x3, [x0, #144]
	movz x4, #14816, lsl #0
	add x4, x5, x4
	str x4, [x0, #136]
	movz x4, #14848, lsl #0
	add x4, x5, x4
	str x4, [x0, #176]
	movz x3, #0, lsl #0
	str x3, [x0, #152]
2188:
	ldr x3, [x0, #136]
	ldr x4, [x0, #152]
	add x3, x3, x4
	ldr x5, [x0, #176]
	add x5, x5, x4
	ldrb w3, [x3, #0]
	ldrb w5, [x5, #0]
	lsl x3, x3, #8
	add x3, x3, x5
	str x3, [x0, #168]
	movz x3, #4, lsl #0
	str x3, [x0, #160]
2189:
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #168]
	lsl x4, x3, #2
	str x4, [x0, #168]
	lsr x4, x3, #14
	movz x5, #3, lsl #0
	and x4, x4, x5
	lsl x4, x4, #2
	lsr x3, x3, #6
	and x3, x3, x5
	add x3, x4, x3
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 2190f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
2192:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
2193:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2193b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 2192b
	b 2191f
2190:
	cbz x4, 2194f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
2196:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
2197:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2197b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 2196b
	b 2195f
2194:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
2198:
	ldr x16, [x0, #104]
	sub x16, x17, x16
	ldr x3, [x0, #200]
	add x16, x16, x3
	movi v23.2d, #0
	movz x14, #16, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
2199:
	cmeq v20.2d, v23.2d, v22.2d
	ldr q21, [x16, #0]
	bit v16.16b, v21.16b, v20.16b
	ldr q21, [x16, #16]
	bit v17.16b, v21.16b, v20.16b
	ldr q21, [x16, #32]
	bit v18.16b, v21.16b, v20.16b
	ldr q21, [x16, #48]
	bit v19.16b, v21.16b, v20.16b
	add x16, x16, x6
	add v23.2d, v23.2d, v24.2d
	sub x14, x14, #1
	cbnz x14, 2199b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 2198b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
2195:
2191:
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 2189b
	ldr x3, [x0, #152]
	add x3, x3, #1
	str x3, [x0, #152]
	ldr x4, [x0, #144]
	sub x3, x4, x3
	cbnz x3, 2188b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2200:
	and x5, x2, x6
	cbz x5, 2201f
	b 2202f
2201:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2202:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2200b
	ldr x0, [x0, #128]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2203:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2203b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 2204f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 2206f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 2207f
2206:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
2208:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2208b
2207:
	b 2205f
2204:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2209:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2209b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
2210:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2211:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2211b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2212:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2212b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2213:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2213b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2210b
2205:
	ldr x12, [x0, #48]
	movz x9, #256, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #72]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2214:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2214b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2215:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2215b
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2216:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2216b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x3, [x5, #136]
	str x1, [x0, #184]
	str x3, [x0, #176]
	cbz x3, 2217f
2218:
	ldr x1, [x0, #184]
	ldrb w3, [x1, #0]
	ldr x8, [x0, #72]
	str x3, [x8, #0]
	add x1, x1, #1
	str x1, [x0, #184]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_6}
	umov x30, v31.d[0]
	ldr x9, [x0, #112]
	ldr x17, [x0, #72]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2219:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2219b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2220:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2220b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2221:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2221b
	ldr x3, [x0, #176]
	sub x3, x3, #1
	str x3, [x0, #176]
	cbnz x3, 2218b
2217:
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2222:
	and x5, x2, x6
	cbz x5, 2223f
	b 2224f
2223:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2224:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2222b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x3, [x0, #296]
	add x2, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
2225:
	ldrb w3, [x1, #0]
	ldrb w10, [x2, #0]
	eor x3, x3, x10
	orr x8, x8, x3
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2225b
	tst x8, x8
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #360]
	movz x0, #1, lsl #0
	and x0, x3, x0
	b 217f
216:
	movz x0, #0, lsl #0
217:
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

vg_dsa_generate_key:
	sub sp, sp, #256
	add x15, sp, #40
	str x0, [x15, #0]
	add x15, sp, #48
	str x1, [x15, #0]
	add x15, sp, #56
	str x2, [x15, #0]
	add x15, sp, #64
	str x3, [x15, #0]
	add x15, sp, #72
	str x4, [x15, #0]
	add x15, sp, #80
	str x5, [x15, #0]
	add x15, sp, #88
	str x6, [x15, #0]
	add x15, sp, #112
	str x7, [x15, #0]
	add x15, sp, #232
	str x30, [x15, #0]
	add x4, x3, x5
	add x15, sp, #168
	str x4, [x15, #0]
	movz x0, #0, lsl #0
	add x15, sp, #144
	str x0, [x15, #0]
	add x15, sp, #192
	str x0, [x15, #0]
	ldr x0, [sp, #256]
	add x15, sp, #120
	str x0, [x15, #0]
	ldr x0, [sp, #264]
	add x15, sp, #128
	str x0, [x15, #0]
	ldr x0, [sp, #272]
	add x15, sp, #136
	str x0, [x15, #0]
	ldr x0, [sp, #64]
	ldr x1, [sp, #72]
	ldr x2, [sp, #80]
	ldr x3, [sp, #88]
	ldr x4, [sp, #128]
	ldr x5, [sp, #136]
	bl {vg_dsa_check_parameters}
	ldr x30, [sp, #232]
	orr w0, w0, w0
	cbz x0, 20f
	movz x0, #0, lsl #0
	add x15, sp, #200
	str x0, [x15, #0]
	add x15, sp, #208
	str x0, [x15, #0]
	add x15, sp, #216
	str x0, [x15, #0]
	add x15, sp, #224
	str x0, [x15, #0]
	ldr x12, [sp, #168]
	ldr x9, [sp, #88]
	add x1, x12, #0
	add x13, x9, #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
21:
	ldrb w3, [x1, #0]
	cbz x8, 22f
	b 23f
22:
	cbnz x3, 24f
	b 25f
24:
	add x8, x9, #0
	add x10, x3, #0
25:
23:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 21b
	sub x13, x13, x8
	add x12, x12, x13
	add x9, x8, #0
	add x0, x10, #0
	add x15, sp, #168
	str x12, [x15, #0]
	add x15, sp, #176
	str x9, [x15, #0]
	add x10, x0, #0
	movz x8, #255, lsl #0
	movz x4, #127, lsl #0
	movz x3, #128, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #63, lsl #0
	movz x3, #64, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #31, lsl #0
	movz x3, #32, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #15, lsl #0
	movz x3, #16, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #7, lsl #0
	movz x3, #8, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #3, lsl #0
	movz x3, #4, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	movz x4, #1, lsl #0
	movz x3, #2, lsl #0
	subs x3, x0, x3
	csel x8, x8, x4, hs
	add x15, sp, #184
	str x8, [x15, #0]
	movz x0, #0, lsl #0
	movz x4, #1, lsl #0
	movz x3, #2, lsl #0
	subs x3, x9, x3
	csel x0, x4, x0, hs
	movz x3, #2, lsl #0
	subs x3, x10, x3
	csel x0, x4, x0, hs
	cbz x0, 26f
	movz x0, #128, lsl #0
	add x15, sp, #160
	str x0, [x15, #0]
	movz x0, #4, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
28:
	ldr x0, [sp, #120]
	ldr x4, [sp, #144]
	sub x0, x0, x4
	ldr x4, [sp, #176]
	subs x3, x0, x4
	movz x0, #0, lsl #0
	movz x4, #1, lsl #0
	csel x3, x0, x4, hs
	cbnz x3, 29f
	ldr x12, [sp, #112]
	ldr x4, [sp, #144]
	add x12, x12, x4
	ldr x9, [sp, #176]
	add x2, sp, #200
	ldr x4, [sp, #88]
	add x2, x2, x4
	sub x2, x2, x9
	ldrb w0, [x12, #0]
	ldr x4, [sp, #184]
	and x0, x0, x4
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 211f
	b 212f
211:
213:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 213b
212:
	ldr x0, [sp, #144]
	ldr x4, [sp, #176]
	add x0, x0, x4
	add x15, sp, #144
	str x0, [x15, #0]
	add x2, sp, #200
	ldr x4, [sp, #88]
	add x2, x2, x4
	ldr x12, [sp, #168]
	ldr x9, [sp, #176]
	add x12, x12, x9
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
214:
	sub x2, x2, #1
	sub x12, x12, #1
	ldrb w0, [x2, #0]
	orr x10, x10, x0
	ldrb w4, [x12, #0]
	add x4, x4, x8
	sub x0, x0, x4
	lsr x0, x0, #63
	add x8, x0, #0
	sub x9, x9, #1
	cbnz x9, 214b
	movz x0, #0, lsl #0
	tst x10, x10
	csel x8, x0, x8, eq
	cbnz x8, 215f
	ldr x0, [sp, #160]
	sub x0, x0, #1
	add x15, sp, #160
	str x0, [x15, #0]
	cbz x0, 217f
	b 218f
217:
	add x15, sp, #192
	str x0, [x15, #0]
218:
	b 216f
215:
	movz x0, #1, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
216:
	b 210f
29:
	movz x0, #2, lsl #0
	add x15, sp, #192
	str x0, [x15, #0]
210:
	ldr x0, [sp, #192]
	sub x4, x0, #4
	cbz x4, 28b
	ldr x0, [sp, #192]
	add x15, sp, #192
	str x0, [x15, #0]
	sub x4, x0, #1
	cbz x4, 219f
	b 220f
219:
	ldr x0, [sp, #136]
	add x15, sp, #0
	str x0, [x15, #0]
	ldr x0, [sp, #40]
	ldr x1, [sp, #48]
	ldr x2, [sp, #64]
	ldr x3, [sp, #72]
	ldr x4, [sp, #80]
	add x5, sp, #200
	ldr x6, [sp, #88]
	ldr x7, [sp, #128]
	bl {vg_dsa_derive_key_checked}
	ldr x30, [sp, #232]
	orr w0, w0, w0
	add x15, sp, #192
	str x0, [x15, #0]
220:
	b 27f
26:
	add x15, sp, #192
	str x0, [x15, #0]
27:
20:
	ldr x0, [sp, #192]
	sub x4, x0, #1
	cbnz x4, 221f
	b 222f
221:
	ldr x12, [sp, #40]
	ldr x9, [sp, #48]
	movz x0, #0, lsl #0
223:
	strb w0, [x12, #0]
	add x12, x12, #1
	sub x9, x9, #1
	cbnz x9, 223b
222:
	movz x0, #0, lsl #0
	add x15, sp, #200
	str x0, [x15, #0]
	add x15, sp, #208
	str x0, [x15, #0]
	add x15, sp, #216
	str x0, [x15, #0]
	add x15, sp, #224
	str x0, [x15, #0]
	ldr x2, [sp, #56]
	ldr x0, [sp, #144]
	str x0, [x2, #0]
	ldr x0, [sp, #192]
	add sp, sp, #256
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
	sub sp, sp, #256
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #4, lsl #0
224:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 224b
	add sp, sp, #256
	ret
	.p2align 6

vg_dsa_derive_key:
	add x11, x7, #0
	movz x12, #0, lsl #0
	str x12, [x11, #296]
	str x12, [x11, #304]
	str x12, [x11, #312]
	str x12, [x11, #344]
	str x0, [x11, #320]
	str x2, [x11, #256]
	str x4, [x11, #328]
	str x6, [x11, #336]
	ldr x3, [x11, #256]
	ldr x12, [x11, #328]
	add x3, x3, x12
	str x3, [x11, #264]
	ldr x13, [x11, #336]
	add x3, x3, x13
	str x3, [x11, #272]
	add x3, x3, x12
	str x3, [x11, #280]
	add x3, x3, x12
	str x3, [x11, #288]
	add x0, x11, #0
	str x5, [x11, #288]
	movz x3, #15712, lsl #0
	add x3, x11, x3
	str x3, [x11, #280]
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
20:
	ldrb w3, [x1, #0]
	cbz x8, 21f
	b 22f
21:
	cbnz x3, 23f
	b 24f
23:
	add x8, x9, #0
	add x10, x3, #0
24:
22:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 20b
	str x8, [x0, #176]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	str x3, [x0, #360]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
25:
	ldrb w3, [x1, #0]
	cbz x8, 26f
	b 27f
26:
	cbnz x3, 28f
	b 29f
28:
	add x8, x9, #0
	add x10, x3, #0
29:
27:
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 25b
	str x8, [x0, #352]
	lsr x3, x10, #7
	movz x4, #0, lsl #0
	sub x3, x4, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x2, [x0, #176]
	sub x6, x2, #128
	cbz x6, 210f
	sub x6, x2, #256
	cbz x6, 212f
	sub x6, x2, #384
	cbz x6, 214f
	movz x3, #0, lsl #0
	b 215f
214:
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
215:
	b 213f
212:
	movz x3, #28, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	add x11, x3, #0
	movz x3, #32, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
	add x11, x3, #0
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	orr x3, x3, x11
213:
	b 211f
210:
	movz x3, #20, lsl #0
	eor x3, x8, x3
	tst x3, x3
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
211:
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x1, [x0, #256]
	ldr x9, [x0, #328]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w3, [x1, #0]
	ldr x1, [x0, #264]
	ldr x9, [x0, #336]
	sub x9, x9, #1
	add x1, x1, x9
	ldrb w2, [x1, #0]
	and x3, x3, x2
	movz x2, #1, lsl #0
	and x3, x3, x2
	movz x2, #0, lsl #0
	sub x3, x2, x3
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #344]
	ldr x2, [x0, #352]
	subs x4, x2, x3
	csel x3, x3, x2, hs
	str x3, [x0, #352]
	ldr x3, [x0, #360]
	cbz x3, 216f
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	ldr x3, [x0, #256]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #3456, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
218:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
219:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 220f
	b 221f
220:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
221:
	cbnz x2, 219b
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #264]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	add x1, x0, #0
	ldr x12, [x0, #136]
	add x12, x12, #7
	lsr x12, x12, #3
	movz x4, #13312, lsl #0
	add x0, x0, x4
	str x12, [x0, #48]
	str x1, [x0, #128]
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
	ldr x8, [x0, #64]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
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
	ldr x3, [x0, #64]
	ldr x3, [x3, #0]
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
	ldr x0, [x0, #128]
	ldr x3, [x0, #288]
	str x3, [x0, #128]
	ldr x3, [x0, #336]
	str x3, [x0, #136]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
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
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
230:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 230b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
231:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	ldr x3, [x0, #288]
	str x3, [x0, #144]
	ldr x3, [x0, #336]
	str x3, [x0, #152]
	movz x3, #15328, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
232:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 232b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 233f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 235f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 236f
235:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
237:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 237b
236:
	b 234f
233:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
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
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
239:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
240:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 240b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
241:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 241b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
242:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 242b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 239b
234:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
243:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 243b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
244:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 245f
	b 246f
245:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
246:
	cbnz x2, 244b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #96]
	add x14, x12, #0
247:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 247b
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #160]
248:
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
249:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 249b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 248b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #264]
	str x3, [x0, #184]
	ldr x3, [x5, #152]
	str x3, [x0, #152]
250:
	ldr x4, [x0, #152]
	sub x4, x4, #1
	ldr x1, [x0, #136]
	add x1, x1, x4
	ldr x2, [x0, #184]
	add x2, x2, x4
	ldrb w5, [x1, #0]
	ldrb w6, [x2, #0]
	movz x3, #3, lsl #0
	cbz x4, 251f
	sub x4, x4, #1
	sub x1, x1, #1
	sub x2, x2, #1
	ldrb w7, [x1, #0]
	lsl x7, x7, #8
	orr x5, x5, x7
	ldrb w7, [x2, #0]
	lsl x7, x7, #8
	orr x6, x6, x7
	movz x3, #6, lsl #0
	cbz x4, 252f
	sub x4, x4, #1
	sub x1, x1, #1
	sub x2, x2, #1
	ldrb w7, [x1, #0]
	lsl x7, x7, #16
	orr x5, x5, x7
	ldrb w7, [x2, #0]
	lsl x7, x7, #16
	orr x6, x6, x7
	movz x3, #8, lsl #0
252:
251:
	str x4, [x0, #152]
	str x5, [x0, #168]
	str x6, [x0, #192]
	str x3, [x0, #160]
253:
	ldr x3, [x0, #168]
	movz x4, #7, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 254f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
256:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
257:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 257b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 256b
	b 255f
254:
	cbz x4, 258f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
260:
	ldr x3, [x0, #224]
	ldr x4, [x0, #216]
	eor x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x16, [x0, #208]
	ldr x17, [x0, #104]
	add x14, x12, #0
261:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 261b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #224]
	add x3, x3, #1
	str x3, [x0, #224]
	sub x4, x3, #16
	cbnz x4, 260b
	b 259f
258:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
262:
	ldr x16, [x0, #104]
	sub x16, x17, x16
	ldr x3, [x0, #200]
	add x16, x16, x3
	movi v23.2d, #0
	movz x14, #16, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
263:
	cmeq v20.2d, v23.2d, v22.2d
	ldr q21, [x16, #0]
	bit v16.16b, v21.16b, v20.16b
	ldr q21, [x16, #16]
	bit v17.16b, v21.16b, v20.16b
	ldr q21, [x16, #32]
	bit v18.16b, v21.16b, v20.16b
	ldr q21, [x16, #48]
	bit v19.16b, v21.16b, v20.16b
	add x16, x16, x6
	add v23.2d, v23.2d, v24.2d
	sub x14, x14, #1
	cbnz x14, 263b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 262b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
259:
255:
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
264:
	ldr x16, [x0, #104]
	sub x16, x17, x16
	ldr x3, [x0, #200]
	add x16, x16, x3
	movi v23.2d, #0
	movz x14, #8, lsl #0
	ldr q16, [x17, #0]
	ldr q17, [x17, #16]
	ldr q18, [x17, #32]
	ldr q19, [x17, #48]
265:
	cmeq v20.2d, v23.2d, v22.2d
	ldr q21, [x16, #0]
	bit v21.16b, v16.16b, v20.16b
	str q21, [x16, #0]
	ldr q21, [x16, #16]
	bit v21.16b, v17.16b, v20.16b
	str q21, [x16, #16]
	ldr q21, [x16, #32]
	bit v21.16b, v18.16b, v20.16b
	str q21, [x16, #32]
	ldr q21, [x16, #48]
	bit v21.16b, v19.16b, v20.16b
	str q21, [x16, #48]
	add x16, x16, x6
	add v23.2d, v23.2d, v24.2d
	sub x14, x14, #1
	cbnz x14, 265b
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 264b
	ldr x3, [x0, #192]
	movz x4, #7, lsl #0
	and x3, x3, x4
	cbz x3, 266f
	add x3, x3, #8
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
267:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 267b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_5_4}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x3, x16, #0
	add x16, x17, #0
	add x17, x3, #0
	add x14, x12, #0
268:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 268b
266:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x3, [x0, #168]
	lsr x3, x3, #3
	str x3, [x0, #168]
	ldr x3, [x0, #192]
	lsr x3, x3, #3
	str x3, [x0, #192]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 253b
	ldr x3, [x0, #152]
	cbnz x3, 250b
	movz x3, #15, lsl #0
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
269:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 269b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
270:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 270b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
271:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 271b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
272:
	ldr x3, [x0, #160]
	add x3, x3, #8
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
273:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 273b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 272b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
274:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
275:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 275b
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	str x3, [x0, #192]
	movz x3, #7, lsl #0
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
276:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 276b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
277:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 277b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
278:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 278b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
279:
	ldr x3, [x0, #160]
	add x3, x3, #0
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	add x4, x12, #2
	ldr x3, [x0, #216]
	mul x4, x4, x3
	lsl x4, x4, #3
	ldr x16, [x0, #200]
	add x16, x16, x4
	ldr x17, [x0, #104]
	add x14, x12, #0
280:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 280b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 279b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
281:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 281b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
282:
	and x5, x2, x6
	cbz x5, 283f
	b 284f
283:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
284:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 282b
	ldr x0, [x0, #128]
	ldr x3, [x0, #3648]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #15328, lsl #0
	add x1, x0, x3
	movz x3, #15712, lsl #0
	add x2, x0, x3
	ldr x9, [x0, #328]
	movz x8, #0, lsl #0
	sub x8, x8, #1
285:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 285b
	ldr x3, [x0, #272]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
286:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 286b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
287:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 288f
	b 289f
288:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
289:
	cbnz x2, 287b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
290:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 290b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
291:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 291b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	ldr x3, [x0, #280]
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
292:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 292b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
293:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 294f
	b 295f
294:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
295:
	cbnz x2, 293b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
296:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 296b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
297:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 297b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	ldr x0, [x0, #128]
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #328]
	str x3, [x0, #168]
	movz x4, #3456, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #1, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
298:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 298b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
299:
	and x5, x2, x6
	cbz x5, 2100f
	b 2101f
2100:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2101:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 299b
	ldr x0, [x0, #128]
	movz x3, #14944, lsl #0
	add x3, x0, x3
	str x3, [x0, #128]
	ldr x3, [x0, #328]
	str x3, [x0, #136]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2102:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2102b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 2103f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 2105f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 2106f
2105:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
2107:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2107b
2106:
	b 2104f
2103:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2108:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2108b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
2109:
	ldr x5, [x0, #96]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x17, x5, #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2110:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2110b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2111:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2111b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2112:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2112b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 2109b
2104:
	ldr x12, [x0, #48]
	movz x9, #256, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #72]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2113:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2113b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x8, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2114:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2114b
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2115:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2115b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x3, [x5, #136]
	str x1, [x0, #184]
	str x3, [x0, #176]
	cbz x3, 2116f
2117:
	ldr x1, [x0, #184]
	ldrb w3, [x1, #0]
	ldr x8, [x0, #72]
	str x3, [x8, #0]
	add x1, x1, #1
	str x1, [x0, #184]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_5_6}
	umov x30, v31.d[0]
	ldr x9, [x0, #112]
	ldr x17, [x0, #72]
	ldr x10, [x0, #64]
	ldr x8, [x0, #80]
	ldr x6, [x0, #88]
	ldr x5, [x0, #112]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #0
	adds x3, x7, x7
2118:
	ldr x3, [x9, #0]
	ldr x4, [x17, #0]
	adcs x3, x3, x4
	str x3, [x16, #0]
	add x9, x9, #8
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2118b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
2119:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 2119b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
2120:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 2120b
	ldr x3, [x0, #176]
	sub x3, x3, #1
	str x3, [x0, #176]
	cbnz x3, 2117b
2116:
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2121:
	and x5, x2, x6
	cbz x5, 2122f
	b 2123f
2122:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2123:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2121b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
2124:
	ldrb w3, [x1, #0]
	orr x8, x8, x3
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 2124b
	tst x8, x8
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, eq
	ldr x4, [x0, #360]
	and x3, x3, x4
	str x3, [x0, #360]
	movz x3, #14912, lsl #0
	add x3, x0, x3
	str x3, [x0, #160]
	ldr x3, [x0, #336]
	str x3, [x0, #168]
	movz x4, #13312, lsl #0
	add x0, x0, x4
	ldr x14, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #112]
	movz x4, #2, lsl #0
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	subs x3, x3, x4
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
2125:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2125b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2126:
	and x5, x2, x6
	cbz x5, 2127f
	b 2128f
2127:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2128:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2126b
	ldr x0, [x0, #128]
	ldr x8, [x0, #360]
	ldr x10, [x0, #320]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #328]
	ldr x14, [x0, #336]
	add x2, x10, #0
	ldr x1, [x0, #256]
	add x9, x13, x13
	add x9, x9, x14
2129:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2129b
	add x2, x10, x13
	add x2, x2, x13
	add x2, x2, x14
	add x1, x11, #0
	add x9, x13, #0
2130:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2130b
	add x2, x10, x13
	add x2, x2, x13
	add x2, x2, x13
	add x2, x2, x14
	add x1, x12, #0
	add x9, x14, #0
2131:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2131b
	ldr x3, [x0, #360]
	movz x0, #1, lsl #0
	and x0, x3, x0
	b 217f
216:
	ldr x1, [x0, #320]
	ldr x2, [x0, #328]
	add x3, x2, x2
	add x2, x3, x2
	ldr x3, [x0, #336]
	add x2, x2, x3
	add x2, x2, x3
	movz x3, #0, lsl #0
2132:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2132b
	movz x0, #0, lsl #0
217:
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

vg_dsa_parameter_search_sha1_sha2_sha256_sha2:
	sub sp, sp, #480
	str x19, [sp, #304]
	str x20, [sp, #312]
	str x21, [sp, #320]
	str x22, [sp, #328]
	str x23, [sp, #336]
	str x24, [sp, #344]
	str x25, [sp, #352]
	str x26, [sp, #360]
	str x27, [sp, #368]
	str x28, [sp, #376]
	umov x9, v8.d[0]
	str x9, [sp, #384]
	umov x9, v9.d[0]
	str x9, [sp, #392]
	umov x9, v10.d[0]
	str x9, [sp, #400]
	umov x9, v11.d[0]
	str x9, [sp, #408]
	umov x9, v12.d[0]
	str x9, [sp, #416]
	umov x9, v13.d[0]
	str x9, [sp, #424]
	umov x9, v14.d[0]
	str x9, [sp, #432]
	umov x9, v15.d[0]
	str x9, [sp, #440]
	str x30, [sp, #296]
	ldr x8, [x7, #0]
	ldr x9, [x7, #8]
	str x0, [sp, #48]
	str x1, [sp, #56]
	str x3, [sp, #64]
	str x4, [sp, #72]
	str x3, [sp, #88]
	str x3, [sp, #112]
	str x4, [sp, #120]
	str x5, [sp, #40]
	str x9, [sp, #136]
	movz x3, #0, lsl #0
	str x3, [sp, #80]
	str x3, [sp, #104]
	str x2, [sp, #448]
	str x7, [sp, #456]
	str x8, [sp, #464]
	ldr x3, [sp, #40]
	movz x4, #24576, lsl #0
	add x3, x3, x4
	str x3, [sp, #24]
	ldr x3, [sp, #40]
	movz x4, #24640, lsl #0
	add x3, x3, x4
	str x3, [sp, #32]
	ldr x3, [sp, #40]
	movz x4, #16384, lsl #0
	add x3, x3, x4
	str x3, [sp, #96]
	movz x3, #0, lsl #0
	str x3, [sp, #128]
	ldr x3, [sp, #136]
	sub x4, x3, #128
	cbz x4, 20f
	sub x4, x3, #256
	cbz x4, 22f
	movz x3, #32, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
24:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 25f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #32, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 27f
	ldr x3, [sp, #112]
	str x3, [sp, #88]
	add x3, x3, x0
	str x3, [sp, #8]
	movz x4, #32, lsl #0
	add x0, x0, x4
	str x0, [sp, #128]
	movz x4, #0, lsl #0
	str x4, [sp, #104]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [sp, #0]
	ldr x3, [sp, #8]
	str x3, [sp, #200]
	movz x3, #32, lsl #0
	str x3, [sp, #208]
	ldr x0, [sp, #208]
	sub x0, x0, #20
	cbz x0, 29f
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	b 210f
29:
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
210:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 211f
	b 212f
211:
213:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 213b
212:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_256}
	add w0, w0, #0
	cbz x0, 214f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
214:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 215f
	b 216f
215:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
217:
	ldr x3, [x0, #8]
	ldr x4, [sp, #40]
	movz x5, #25024, lsl #0
	add x4, x4, x5
	str x4, [sp, #0]
	str x3, [sp, #16]
	ldr x4, [sp, #24]
	str x4, [sp, #200]
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #0
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #352
	movz x9, #32, lsl #0
	cbnz x9, 218f
	b 219f
218:
220:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 220b
219:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #320
	movz x9, #32, lsl #0
	cbnz x9, 221f
	b 222f
221:
223:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 223b
222:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #288
	movz x9, #32, lsl #0
	cbnz x9, 224f
	b 225f
224:
226:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 226b
225:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #256
	movz x9, #32, lsl #0
	cbnz x9, 227f
	b 228f
227:
229:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 229b
228:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #224
	movz x9, #32, lsl #0
	cbnz x9, 230f
	b 231f
230:
232:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 232b
231:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #192
	movz x9, #32, lsl #0
	cbnz x9, 233f
	b 234f
233:
235:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 235b
234:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #160
	movz x9, #32, lsl #0
	cbnz x9, 236f
	b 237f
236:
238:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 238b
237:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #7
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #128
	movz x9, #32, lsl #0
	cbnz x9, 239f
	b 240f
239:
241:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 241b
240:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #8
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #96
	movz x9, #32, lsl #0
	cbnz x9, 242f
	b 243f
242:
244:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 244b
243:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #9
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #64
	movz x9, #32, lsl #0
	cbnz x9, 245f
	b 246f
245:
247:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 247b
246:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #10
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #32
	movz x9, #32, lsl #0
	cbnz x9, 248f
	b 249f
248:
250:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 250b
249:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #11
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #0
	movz x9, #32, lsl #0
	cbnz x9, 251f
	b 252f
251:
253:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 253b
252:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #0
	movz x9, #384, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 254f
	b 255f
254:
256:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 256b
255:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	movz x3, #400, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #25024, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #384, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #32, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #40]
	movz x4, #25856, lsl #0
	add x3, x3, x4
	str x3, [x0, #168]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
257:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 257b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
258:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 259f
	b 260f
259:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
260:
	cbnz x2, 258b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
261:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 261b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
262:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 263f
	b 264f
263:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
264:
	cbnz x2, 262b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
265:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 265b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
266:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 266b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
267:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 267b
	add x13, x0, #256
	lsl x3, x12, #3
	add x13, x13, x3
	add x6, x12, #0
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
268:
	sub x13, x13, #8
	ldr x14, [x13, #0]
	movz x15, #0, lsl #0
	movz x9, #64, lsl #0
	adds x14, x14, x14
269:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adcs x3, x3, x3
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	adcs x3, x3, x3
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	adcs x3, x3, x3
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	adcs x3, x3, x3
	str x3, [x16, #32]
	subs x3, x7, x7
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x8, #0]
	ldr x3, [x16, #8]
	ldr x4, [x17, #8]
	sbcs x3, x3, x4
	str x3, [x8, #8]
	ldr x3, [x16, #16]
	ldr x4, [x17, #16]
	sbcs x3, x3, x4
	str x3, [x8, #16]
	ldr x3, [x16, #24]
	ldr x4, [x17, #24]
	sbcs x3, x3, x4
	str x3, [x8, #24]
	ldr x3, [x16, #32]
	ldr x4, [x17, #32]
	sbcs x3, x3, x4
	str x3, [x8, #32]
	ldr x3, [x16, #0]
	ldr x4, [x8, #0]
	csel x3, x4, x3, hs
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	ldr x4, [x8, #8]
	csel x3, x4, x3, hs
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	ldr x4, [x8, #16]
	csel x3, x4, x3, hs
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	ldr x4, [x8, #24]
	csel x3, x4, x3, hs
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	ldr x4, [x8, #32]
	csel x3, x4, x3, hs
	str x3, [x16, #32]
	adcs x15, x15, x15
	adds x14, x14, x14
	sub x9, x9, #1
	cbnz x9, 269b
	str x15, [x13, #0]
	sub x6, x6, #1
	cbnz x6, 268b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	add x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
271:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 271b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
272:
	and x5, x2, x6
	cbz x5, 273f
	b 274f
273:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
274:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 272b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
275:
	and x5, x2, x6
	cbz x5, 276f
	b 277f
276:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
277:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 275b
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 278f
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_3072}
	add w0, w0, #0
	cbz x0, 280f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
280:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 279f
278:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
279:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 281f
	b 282f
281:
	ldr x3, [x0, #0]
	add x3, x3, #1
	str x3, [x0, #0]
	ldr x4, [x0, #8]
	add x4, x4, #12
	str x4, [x0, #8]
	movz x4, #12288, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 283f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 284f
283:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
284:
282:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 217b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 285f
	b 286f
285:
	ldr x3, [sp, #112]
	ldr x4, [sp, #128]
	ldr x6, [sp, #120]
	add x5, x3, x4
	str x5, [sp, #88]
	sub x3, x6, x4
	movz x5, #49152, lsl #0
	subs x6, x3, x5
	csel x3, x5, x3, hs
	str x3, [sp, #104]
	ldr x0, [sp, #40]
	movz x1, #11264, lsl #0
	ldr x2, [sp, #88]
	ldr x3, [sp, #104]
	bl {vg_dsa_generator_3072}
	lsr x4, x0, #2
	ldr x5, [sp, #128]
	add x5, x5, x4
	str x5, [sp, #128]
	lsl x4, x4, #2
	sub x3, x0, x4
	sub x4, x3, #3
	cbz x4, 287f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 288f
287:
	ldr x4, [sp, #104]
	movz x5, #49152, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
288:
286:
216:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 289f
	b 290f
289:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
290:
	b 28f
27:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
28:
	b 26f
25:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
26:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 24b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 291f
	sub x3, x3, #1
	cbz x3, 293f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 294f
293:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
294:
	b 292f
291:
	ldr x10, [sp, #120]
	ldr x9, [sp, #472]
	sub x10, x10, x9
	movz x9, #384, lsl #0
	lsl x11, x9, #15
	add x11, x11, x9
	subs x12, x10, x11
	movz x12, #0, lsl #0
	movz x13, #1, lsl #0
	csel x12, x13, x12, hs
	cbz x12, 295f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 296f
295:
	lsl x12, x9, #8
	subs x13, x10, x12
	csel x10, x10, x12, hs
	add x10, x10, x10
	subs x13, x10, x11
	csel x10, x11, x10, hs
	ldr x11, [sp, #464]
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #0, lsl #0
	str x9, [sp, #472]
296:
292:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 297f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
299:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 299b
	movz x0, #0, lsl #0
	b 298f
297:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2100f
	b 2101f
2100:
2102:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2102b
2101:
	movz x0, #1, lsl #0
298:
	ldr x0, [sp, #472]
	b 23f
22:
	movz x3, #32, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
2103:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 2104f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #32, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 2106f
	ldr x3, [sp, #112]
	str x3, [sp, #88]
	add x3, x3, x0
	str x3, [sp, #8]
	movz x4, #32, lsl #0
	add x0, x0, x4
	str x0, [sp, #128]
	movz x4, #0, lsl #0
	str x4, [sp, #104]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [sp, #0]
	ldr x3, [sp, #8]
	str x3, [sp, #200]
	movz x3, #32, lsl #0
	str x3, [sp, #208]
	ldr x0, [sp, #208]
	sub x0, x0, #20
	cbz x0, 2108f
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	b 2109f
2108:
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
2109:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2110f
	b 2111f
2110:
2112:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2112b
2111:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_256}
	add w0, w0, #0
	cbz x0, 2113f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2113:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2114f
	b 2115f
2114:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
2116:
	ldr x3, [x0, #8]
	ldr x4, [sp, #40]
	movz x5, #25024, lsl #0
	add x4, x4, x5
	str x4, [sp, #0]
	str x3, [sp, #16]
	ldr x4, [sp, #24]
	str x4, [sp, #200]
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #0
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #224
	movz x9, #32, lsl #0
	cbnz x9, 2117f
	b 2118f
2117:
2119:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2119b
2118:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #192
	movz x9, #32, lsl #0
	cbnz x9, 2120f
	b 2121f
2120:
2122:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2122b
2121:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #160
	movz x9, #32, lsl #0
	cbnz x9, 2123f
	b 2124f
2123:
2125:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2125b
2124:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #128
	movz x9, #32, lsl #0
	cbnz x9, 2126f
	b 2127f
2126:
2128:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2128b
2127:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #96
	movz x9, #32, lsl #0
	cbnz x9, 2129f
	b 2130f
2129:
2131:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2131b
2130:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #64
	movz x9, #32, lsl #0
	cbnz x9, 2132f
	b 2133f
2132:
2134:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2134b
2133:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #32
	movz x9, #32, lsl #0
	cbnz x9, 2135f
	b 2136f
2135:
2137:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2137b
2136:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #7
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #0
	movz x9, #32, lsl #0
	cbnz x9, 2138f
	b 2139f
2138:
2140:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2140b
2139:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #0
	movz x9, #256, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2141f
	b 2142f
2141:
2143:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2143b
2142:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #32, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	movz x3, #272, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #25024, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #256, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #32, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #40]
	movz x4, #25856, lsl #0
	add x3, x3, x4
	str x3, [x0, #168]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2144:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2144b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2145:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2146f
	b 2147f
2146:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2147:
	cbnz x2, 2145b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2148:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2148b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2149:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2150f
	b 2151f
2150:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2151:
	cbnz x2, 2149b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
2152:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2152b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
2153:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2153b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2154:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2154b
	add x13, x0, #256
	lsl x3, x12, #3
	add x13, x13, x3
	add x6, x12, #0
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2155:
	sub x13, x13, #8
	ldr x14, [x13, #0]
	movz x15, #0, lsl #0
	movz x9, #64, lsl #0
	adds x14, x14, x14
2156:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adcs x3, x3, x3
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	adcs x3, x3, x3
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	adcs x3, x3, x3
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	adcs x3, x3, x3
	str x3, [x16, #32]
	subs x3, x7, x7
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x8, #0]
	ldr x3, [x16, #8]
	ldr x4, [x17, #8]
	sbcs x3, x3, x4
	str x3, [x8, #8]
	ldr x3, [x16, #16]
	ldr x4, [x17, #16]
	sbcs x3, x3, x4
	str x3, [x8, #16]
	ldr x3, [x16, #24]
	ldr x4, [x17, #24]
	sbcs x3, x3, x4
	str x3, [x8, #24]
	ldr x3, [x16, #32]
	ldr x4, [x17, #32]
	sbcs x3, x3, x4
	str x3, [x8, #32]
	ldr x3, [x16, #0]
	ldr x4, [x8, #0]
	csel x3, x4, x3, hs
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	ldr x4, [x8, #8]
	csel x3, x4, x3, hs
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	ldr x4, [x8, #16]
	csel x3, x4, x3, hs
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	ldr x4, [x8, #24]
	csel x3, x4, x3, hs
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	ldr x4, [x8, #32]
	csel x3, x4, x3, hs
	str x3, [x16, #32]
	adcs x15, x15, x15
	adds x14, x14, x14
	sub x9, x9, #1
	cbnz x9, 2156b
	str x15, [x13, #0]
	sub x6, x6, #1
	cbnz x6, 2155b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2157:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 2157b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	add x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
2158:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2158b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2159:
	and x5, x2, x6
	cbz x5, 2160f
	b 2161f
2160:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2161:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2159b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2162:
	and x5, x2, x6
	cbz x5, 2163f
	b 2164f
2163:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2164:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2162b
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2165f
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_2048}
	add w0, w0, #0
	cbz x0, 2167f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2167:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2166f
2165:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2166:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2168f
	b 2169f
2168:
	ldr x3, [x0, #0]
	add x3, x3, #1
	str x3, [x0, #0]
	ldr x4, [x0, #8]
	add x4, x4, #8
	str x4, [x0, #8]
	movz x4, #8192, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 2170f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2171f
2170:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2171:
2169:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2116b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2172f
	b 2173f
2172:
	ldr x3, [sp, #112]
	ldr x4, [sp, #128]
	ldr x6, [sp, #120]
	add x5, x3, x4
	str x5, [sp, #88]
	sub x3, x6, x4
	movz x5, #32768, lsl #0
	subs x6, x3, x5
	csel x3, x5, x3, hs
	str x3, [sp, #104]
	ldr x0, [sp, #40]
	movz x1, #9216, lsl #0
	ldr x2, [sp, #88]
	ldr x3, [sp, #104]
	bl {vg_dsa_generator_2048}
	lsr x4, x0, #2
	ldr x5, [sp, #128]
	add x5, x5, x4
	str x5, [sp, #128]
	lsl x4, x4, #2
	sub x3, x0, x4
	sub x4, x3, #3
	cbz x4, 2174f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2175f
2174:
	ldr x4, [sp, #104]
	movz x5, #32768, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2175:
2173:
2115:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2176f
	b 2177f
2176:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2177:
	b 2107f
2106:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
2107:
	b 2105f
2104:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
2105:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2103b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2178f
	sub x3, x3, #1
	cbz x3, 2180f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2181f
2180:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2181:
	b 2179f
2178:
	ldr x10, [sp, #120]
	ldr x9, [sp, #472]
	sub x10, x10, x9
	movz x9, #256, lsl #0
	lsl x11, x9, #15
	add x11, x11, x9
	subs x12, x10, x11
	movz x12, #0, lsl #0
	movz x13, #1, lsl #0
	csel x12, x13, x12, hs
	cbz x12, 2182f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2183f
2182:
	lsl x12, x9, #8
	subs x13, x10, x12
	csel x10, x10, x12, hs
	add x10, x10, x10
	subs x13, x10, x11
	csel x10, x11, x10, hs
	ldr x11, [sp, #464]
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #0, lsl #0
	str x9, [sp, #472]
2183:
2179:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2184f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2186:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2186b
	movz x0, #0, lsl #0
	b 2185f
2184:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2187f
	b 2188f
2187:
2189:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2189b
2188:
	movz x0, #1, lsl #0
2185:
	ldr x0, [sp, #472]
23:
	b 21f
20:
	movz x3, #20, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
2190:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 2191f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #20, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 2193f
	ldr x3, [sp, #112]
	str x3, [sp, #88]
	add x3, x3, x0
	str x3, [sp, #8]
	movz x4, #20, lsl #0
	add x0, x0, x4
	str x0, [sp, #128]
	movz x4, #0, lsl #0
	str x4, [sp, #104]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [sp, #0]
	ldr x3, [sp, #8]
	str x3, [sp, #200]
	movz x3, #20, lsl #0
	str x3, [sp, #208]
	ldr x0, [sp, #208]
	sub x0, x0, #20
	cbz x0, 2195f
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch_sha2}
	b 2196f
2195:
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
2196:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2197f
	b 2198f
2197:
2199:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2199b
2198:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_160}
	add w0, w0, #0
	cbz x0, 2200f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2200:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2201f
	b 2202f
2201:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
2203:
	ldr x3, [x0, #8]
	ldr x4, [sp, #40]
	movz x5, #25024, lsl #0
	add x4, x4, x5
	str x4, [sp, #0]
	str x3, [sp, #16]
	ldr x4, [sp, #24]
	str x4, [sp, #200]
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #0
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #120
	movz x9, #20, lsl #0
	cbnz x9, 2204f
	b 2205f
2204:
2206:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2206b
2205:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #100
	movz x9, #20, lsl #0
	cbnz x9, 2207f
	b 2208f
2207:
2209:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2209b
2208:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #80
	movz x9, #20, lsl #0
	cbnz x9, 2210f
	b 2211f
2210:
2212:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2212b
2211:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #60
	movz x9, #20, lsl #0
	cbnz x9, 2213f
	b 2214f
2213:
2215:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2215b
2214:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #40
	movz x9, #20, lsl #0
	cbnz x9, 2216f
	b 2217f
2216:
2218:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2218b
2217:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #20
	movz x9, #20, lsl #0
	cbnz x9, 2219f
	b 2220f
2219:
2221:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2221b
2220:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch_sha2}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch_sha2}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #0
	movz x9, #20, lsl #0
	cbnz x9, 2222f
	b 2223f
2222:
2224:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2224b
2223:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #12
	movz x9, #128, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2225f
	b 2226f
2225:
2227:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2227b
2226:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #16, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	movz x3, #144, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #25024, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #128, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #20, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #40]
	movz x4, #25856, lsl #0
	add x3, x3, x4
	str x3, [x0, #168]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2228:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2228b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2229:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2230f
	b 2231f
2230:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2231:
	cbnz x2, 2229b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2232:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2232b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2233:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2234f
	b 2235f
2234:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2235:
	cbnz x2, 2233b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
2236:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2236b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
2237:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2237b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2238:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2238b
	add x13, x0, #256
	lsl x3, x12, #3
	add x13, x13, x3
	add x6, x12, #0
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2239:
	sub x13, x13, #8
	ldr x14, [x13, #0]
	movz x15, #0, lsl #0
	movz x9, #64, lsl #0
	adds x14, x14, x14
2240:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adcs x3, x3, x3
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	adcs x3, x3, x3
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	adcs x3, x3, x3
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	adcs x3, x3, x3
	str x3, [x16, #32]
	subs x3, x7, x7
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x8, #0]
	ldr x3, [x16, #8]
	ldr x4, [x17, #8]
	sbcs x3, x3, x4
	str x3, [x8, #8]
	ldr x3, [x16, #16]
	ldr x4, [x17, #16]
	sbcs x3, x3, x4
	str x3, [x8, #16]
	ldr x3, [x16, #24]
	ldr x4, [x17, #24]
	sbcs x3, x3, x4
	str x3, [x8, #24]
	ldr x3, [x16, #32]
	ldr x4, [x17, #32]
	sbcs x3, x3, x4
	str x3, [x8, #32]
	ldr x3, [x16, #0]
	ldr x4, [x8, #0]
	csel x3, x4, x3, hs
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	ldr x4, [x8, #8]
	csel x3, x4, x3, hs
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	ldr x4, [x8, #16]
	csel x3, x4, x3, hs
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	ldr x4, [x8, #24]
	csel x3, x4, x3, hs
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	ldr x4, [x8, #32]
	csel x3, x4, x3, hs
	str x3, [x16, #32]
	adcs x15, x15, x15
	adds x14, x14, x14
	sub x9, x9, #1
	cbnz x9, 2240b
	str x15, [x13, #0]
	sub x6, x6, #1
	cbnz x6, 2239b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2241:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 2241b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	add x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
2242:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2242b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2243:
	and x5, x2, x6
	cbz x5, 2244f
	b 2245f
2244:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2245:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2243b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2246:
	and x5, x2, x6
	cbz x5, 2247f
	b 2248f
2247:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2248:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2246b
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2249f
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_1024}
	add w0, w0, #0
	cbz x0, 2251f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2251:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2250f
2249:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2250:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2252f
	b 2253f
2252:
	ldr x3, [x0, #0]
	add x3, x3, #1
	str x3, [x0, #0]
	ldr x4, [x0, #8]
	add x4, x4, #7
	str x4, [x0, #8]
	movz x4, #4096, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 2254f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2255f
2254:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2255:
2253:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2203b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2256f
	b 2257f
2256:
	ldr x3, [sp, #112]
	ldr x4, [sp, #128]
	ldr x6, [sp, #120]
	add x5, x3, x4
	str x5, [sp, #88]
	sub x3, x6, x4
	movz x5, #16384, lsl #0
	subs x6, x3, x5
	csel x3, x5, x3, hs
	str x3, [sp, #104]
	ldr x0, [sp, #40]
	movz x1, #7168, lsl #0
	ldr x2, [sp, #88]
	ldr x3, [sp, #104]
	bl {vg_dsa_generator_1024}
	lsr x4, x0, #2
	ldr x5, [sp, #128]
	add x5, x5, x4
	str x5, [sp, #128]
	lsl x4, x4, #2
	sub x3, x0, x4
	sub x4, x3, #3
	cbz x4, 2258f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2259f
2258:
	ldr x4, [sp, #104]
	movz x5, #16384, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2259:
2257:
2202:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2260f
	b 2261f
2260:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2261:
	b 2194f
2193:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
2194:
	b 2192f
2191:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
2192:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2190b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2262f
	sub x3, x3, #1
	cbz x3, 2264f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2265f
2264:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2265:
	b 2263f
2262:
	ldr x10, [sp, #120]
	ldr x9, [sp, #472]
	sub x10, x10, x9
	movz x9, #128, lsl #0
	lsl x11, x9, #15
	add x11, x11, x9
	subs x12, x10, x11
	movz x12, #0, lsl #0
	movz x13, #1, lsl #0
	csel x12, x13, x12, hs
	cbz x12, 2266f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2267f
2266:
	lsl x12, x9, #8
	subs x13, x10, x12
	csel x10, x10, x12, hs
	add x10, x10, x10
	subs x13, x10, x11
	csel x10, x11, x10, hs
	ldr x11, [sp, #464]
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #0, lsl #0
	str x9, [sp, #472]
2267:
2263:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2268f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2270:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2270b
	movz x0, #0, lsl #0
	b 2269f
2268:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2271f
	b 2272f
2271:
2273:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2273b
2272:
	movz x0, #1, lsl #0
2269:
	ldr x0, [sp, #472]
21:
	ldr x9, [sp, #384]
	mov v8.d[0], x9
	ldr x9, [sp, #392]
	mov v9.d[0], x9
	ldr x9, [sp, #400]
	mov v10.d[0], x9
	ldr x9, [sp, #408]
	mov v11.d[0], x9
	ldr x9, [sp, #416]
	mov v12.d[0], x9
	ldr x9, [sp, #424]
	mov v13.d[0], x9
	ldr x9, [sp, #432]
	mov v14.d[0], x9
	ldr x9, [sp, #440]
	mov v15.d[0], x9
	ldr x19, [sp, #304]
	ldr x20, [sp, #312]
	ldr x21, [sp, #320]
	ldr x22, [sp, #328]
	ldr x23, [sp, #336]
	ldr x24, [sp, #344]
	ldr x25, [sp, #352]
	ldr x26, [sp, #360]
	ldr x27, [sp, #368]
	ldr x28, [sp, #376]
	ldr x30, [sp, #296]
	add sp, sp, #480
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
2274:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2274b
	add sp, sp, #768
	ret
	.p2align 6

vg_dsa_parameter_search:
	sub sp, sp, #480
	str x19, [sp, #304]
	str x20, [sp, #312]
	str x21, [sp, #320]
	str x22, [sp, #328]
	str x23, [sp, #336]
	str x24, [sp, #344]
	str x25, [sp, #352]
	str x26, [sp, #360]
	str x27, [sp, #368]
	str x28, [sp, #376]
	umov x9, v8.d[0]
	str x9, [sp, #384]
	umov x9, v9.d[0]
	str x9, [sp, #392]
	umov x9, v10.d[0]
	str x9, [sp, #400]
	umov x9, v11.d[0]
	str x9, [sp, #408]
	umov x9, v12.d[0]
	str x9, [sp, #416]
	umov x9, v13.d[0]
	str x9, [sp, #424]
	umov x9, v14.d[0]
	str x9, [sp, #432]
	umov x9, v15.d[0]
	str x9, [sp, #440]
	str x30, [sp, #296]
	ldr x8, [x7, #0]
	ldr x9, [x7, #8]
	str x0, [sp, #48]
	str x1, [sp, #56]
	str x3, [sp, #64]
	str x4, [sp, #72]
	str x3, [sp, #88]
	str x3, [sp, #112]
	str x4, [sp, #120]
	str x5, [sp, #40]
	str x9, [sp, #136]
	movz x3, #0, lsl #0
	str x3, [sp, #80]
	str x3, [sp, #104]
	str x2, [sp, #448]
	str x7, [sp, #456]
	str x8, [sp, #464]
	ldr x3, [sp, #40]
	movz x4, #24576, lsl #0
	add x3, x3, x4
	str x3, [sp, #24]
	ldr x3, [sp, #40]
	movz x4, #24640, lsl #0
	add x3, x3, x4
	str x3, [sp, #32]
	ldr x3, [sp, #40]
	movz x4, #16384, lsl #0
	add x3, x3, x4
	str x3, [sp, #96]
	movz x3, #0, lsl #0
	str x3, [sp, #128]
	ldr x3, [sp, #136]
	sub x4, x3, #128
	cbz x4, 20f
	sub x4, x3, #256
	cbz x4, 22f
	movz x3, #32, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
24:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 25f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #32, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 27f
	ldr x3, [sp, #112]
	str x3, [sp, #88]
	add x3, x3, x0
	str x3, [sp, #8]
	movz x4, #32, lsl #0
	add x0, x0, x4
	str x0, [sp, #128]
	movz x4, #0, lsl #0
	str x4, [sp, #104]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [sp, #0]
	ldr x3, [sp, #8]
	str x3, [sp, #200]
	movz x3, #32, lsl #0
	str x3, [sp, #208]
	ldr x0, [sp, #208]
	sub x0, x0, #20
	cbz x0, 29f
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	b 210f
29:
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
210:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 211f
	b 212f
211:
213:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 213b
212:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_256}
	add w0, w0, #0
	cbz x0, 214f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
214:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 215f
	b 216f
215:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
217:
	ldr x3, [x0, #8]
	ldr x4, [sp, #40]
	movz x5, #25024, lsl #0
	add x4, x4, x5
	str x4, [sp, #0]
	str x3, [sp, #16]
	ldr x4, [sp, #24]
	str x4, [sp, #200]
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #0
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #352
	movz x9, #32, lsl #0
	cbnz x9, 218f
	b 219f
218:
220:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 220b
219:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #320
	movz x9, #32, lsl #0
	cbnz x9, 221f
	b 222f
221:
223:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 223b
222:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #288
	movz x9, #32, lsl #0
	cbnz x9, 224f
	b 225f
224:
226:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 226b
225:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #256
	movz x9, #32, lsl #0
	cbnz x9, 227f
	b 228f
227:
229:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 229b
228:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #224
	movz x9, #32, lsl #0
	cbnz x9, 230f
	b 231f
230:
232:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 232b
231:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #192
	movz x9, #32, lsl #0
	cbnz x9, 233f
	b 234f
233:
235:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 235b
234:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #160
	movz x9, #32, lsl #0
	cbnz x9, 236f
	b 237f
236:
238:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 238b
237:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #7
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #128
	movz x9, #32, lsl #0
	cbnz x9, 239f
	b 240f
239:
241:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 241b
240:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #8
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #96
	movz x9, #32, lsl #0
	cbnz x9, 242f
	b 243f
242:
244:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 244b
243:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #9
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #64
	movz x9, #32, lsl #0
	cbnz x9, 245f
	b 246f
245:
247:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 247b
246:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #10
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #32
	movz x9, #32, lsl #0
	cbnz x9, 248f
	b 249f
248:
250:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 250b
249:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #11
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #0
	movz x9, #32, lsl #0
	cbnz x9, 251f
	b 252f
251:
253:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 253b
252:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #0
	movz x9, #384, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 254f
	b 255f
254:
256:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 256b
255:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #48, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	movz x3, #400, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #25024, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #384, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #32, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #40]
	movz x4, #25856, lsl #0
	add x3, x3, x4
	str x3, [x0, #168]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
257:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 257b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
258:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 259f
	b 260f
259:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
260:
	cbnz x2, 258b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
261:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 261b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
262:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 263f
	b 264f
263:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
264:
	cbnz x2, 262b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
265:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 265b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
266:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 266b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
267:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 267b
	add x13, x0, #256
	lsl x3, x12, #3
	add x13, x13, x3
	add x6, x12, #0
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
268:
	sub x13, x13, #8
	ldr x14, [x13, #0]
	movz x15, #0, lsl #0
	movz x9, #64, lsl #0
	adds x14, x14, x14
269:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adcs x3, x3, x3
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	adcs x3, x3, x3
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	adcs x3, x3, x3
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	adcs x3, x3, x3
	str x3, [x16, #32]
	subs x3, x7, x7
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x8, #0]
	ldr x3, [x16, #8]
	ldr x4, [x17, #8]
	sbcs x3, x3, x4
	str x3, [x8, #8]
	ldr x3, [x16, #16]
	ldr x4, [x17, #16]
	sbcs x3, x3, x4
	str x3, [x8, #16]
	ldr x3, [x16, #24]
	ldr x4, [x17, #24]
	sbcs x3, x3, x4
	str x3, [x8, #24]
	ldr x3, [x16, #32]
	ldr x4, [x17, #32]
	sbcs x3, x3, x4
	str x3, [x8, #32]
	ldr x3, [x16, #0]
	ldr x4, [x8, #0]
	csel x3, x4, x3, hs
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	ldr x4, [x8, #8]
	csel x3, x4, x3, hs
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	ldr x4, [x8, #16]
	csel x3, x4, x3, hs
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	ldr x4, [x8, #24]
	csel x3, x4, x3, hs
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	ldr x4, [x8, #32]
	csel x3, x4, x3, hs
	str x3, [x16, #32]
	adcs x15, x15, x15
	adds x14, x14, x14
	sub x9, x9, #1
	cbnz x9, 269b
	str x15, [x13, #0]
	sub x6, x6, #1
	cbnz x6, 268b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	add x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
271:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 271b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
272:
	and x5, x2, x6
	cbz x5, 273f
	b 274f
273:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
274:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 272b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
275:
	and x5, x2, x6
	cbz x5, 276f
	b 277f
276:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
277:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 275b
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 278f
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_3072}
	add w0, w0, #0
	cbz x0, 280f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
280:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 279f
278:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
279:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 281f
	b 282f
281:
	ldr x3, [x0, #0]
	add x3, x3, #1
	str x3, [x0, #0]
	ldr x4, [x0, #8]
	add x4, x4, #12
	str x4, [x0, #8]
	movz x4, #12288, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 283f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 284f
283:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
284:
282:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 217b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 285f
	b 286f
285:
	ldr x3, [sp, #112]
	ldr x4, [sp, #128]
	ldr x6, [sp, #120]
	add x5, x3, x4
	str x5, [sp, #88]
	sub x3, x6, x4
	movz x5, #49152, lsl #0
	subs x6, x3, x5
	csel x3, x5, x3, hs
	str x3, [sp, #104]
	ldr x0, [sp, #40]
	movz x1, #11264, lsl #0
	ldr x2, [sp, #88]
	ldr x3, [sp, #104]
	bl {vg_dsa_generator_3072}
	lsr x4, x0, #2
	ldr x5, [sp, #128]
	add x5, x5, x4
	str x5, [sp, #128]
	lsl x4, x4, #2
	sub x3, x0, x4
	sub x4, x3, #3
	cbz x4, 287f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 288f
287:
	ldr x4, [sp, #104]
	movz x5, #49152, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
288:
286:
216:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 289f
	b 290f
289:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
290:
	b 28f
27:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
28:
	b 26f
25:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
26:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 24b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 291f
	sub x3, x3, #1
	cbz x3, 293f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 294f
293:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
294:
	b 292f
291:
	ldr x10, [sp, #120]
	ldr x9, [sp, #472]
	sub x10, x10, x9
	movz x9, #384, lsl #0
	lsl x11, x9, #15
	add x11, x11, x9
	subs x12, x10, x11
	movz x12, #0, lsl #0
	movz x13, #1, lsl #0
	csel x12, x13, x12, hs
	cbz x12, 295f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 296f
295:
	lsl x12, x9, #8
	subs x13, x10, x12
	csel x10, x10, x12, hs
	add x10, x10, x10
	subs x13, x10, x11
	csel x10, x11, x10, hs
	ldr x11, [sp, #464]
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #0, lsl #0
	str x9, [sp, #472]
296:
292:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 297f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
299:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 299b
	movz x0, #0, lsl #0
	b 298f
297:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2100f
	b 2101f
2100:
2102:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2102b
2101:
	movz x0, #1, lsl #0
298:
	ldr x0, [sp, #472]
	b 23f
22:
	movz x3, #32, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
2103:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 2104f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #32, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 2106f
	ldr x3, [sp, #112]
	str x3, [sp, #88]
	add x3, x3, x0
	str x3, [sp, #8]
	movz x4, #32, lsl #0
	add x0, x0, x4
	str x0, [sp, #128]
	movz x4, #0, lsl #0
	str x4, [sp, #104]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [sp, #0]
	ldr x3, [sp, #8]
	str x3, [sp, #200]
	movz x3, #32, lsl #0
	str x3, [sp, #208]
	ldr x0, [sp, #208]
	sub x0, x0, #20
	cbz x0, 2108f
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	b 2109f
2108:
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
2109:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2110f
	b 2111f
2110:
2112:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2112b
2111:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_256}
	add w0, w0, #0
	cbz x0, 2113f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2113:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2114f
	b 2115f
2114:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
2116:
	ldr x3, [x0, #8]
	ldr x4, [sp, #40]
	movz x5, #25024, lsl #0
	add x4, x4, x5
	str x4, [sp, #0]
	str x3, [sp, #16]
	ldr x4, [sp, #24]
	str x4, [sp, #200]
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #0
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #224
	movz x9, #32, lsl #0
	cbnz x9, 2117f
	b 2118f
2117:
2119:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2119b
2118:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #192
	movz x9, #32, lsl #0
	cbnz x9, 2120f
	b 2121f
2120:
2122:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2122b
2121:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #160
	movz x9, #32, lsl #0
	cbnz x9, 2123f
	b 2124f
2123:
2125:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2125b
2124:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #128
	movz x9, #32, lsl #0
	cbnz x9, 2126f
	b 2127f
2126:
2128:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2128b
2127:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #96
	movz x9, #32, lsl #0
	cbnz x9, 2129f
	b 2130f
2129:
2131:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2131b
2130:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #64
	movz x9, #32, lsl #0
	cbnz x9, 2132f
	b 2133f
2132:
2134:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2134b
2133:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #32
	movz x9, #32, lsl #0
	cbnz x9, 2135f
	b 2136f
2135:
2137:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2137b
2136:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #7
	ldrb w3, [x1, #31]
	add x0, x0, x3
	strb w0, [x2, #31]
	lsr x0, x0, #8
	ldrb w3, [x1, #30]
	add x0, x0, x3
	strb w0, [x2, #30]
	lsr x0, x0, #8
	ldrb w3, [x1, #29]
	add x0, x0, x3
	strb w0, [x2, #29]
	lsr x0, x0, #8
	ldrb w3, [x1, #28]
	add x0, x0, x3
	strb w0, [x2, #28]
	lsr x0, x0, #8
	ldrb w3, [x1, #27]
	add x0, x0, x3
	strb w0, [x2, #27]
	lsr x0, x0, #8
	ldrb w3, [x1, #26]
	add x0, x0, x3
	strb w0, [x2, #26]
	lsr x0, x0, #8
	ldrb w3, [x1, #25]
	add x0, x0, x3
	strb w0, [x2, #25]
	lsr x0, x0, #8
	ldrb w3, [x1, #24]
	add x0, x0, x3
	strb w0, [x2, #24]
	lsr x0, x0, #8
	ldrb w3, [x1, #23]
	add x0, x0, x3
	strb w0, [x2, #23]
	lsr x0, x0, #8
	ldrb w3, [x1, #22]
	add x0, x0, x3
	strb w0, [x2, #22]
	lsr x0, x0, #8
	ldrb w3, [x1, #21]
	add x0, x0, x3
	strb w0, [x2, #21]
	lsr x0, x0, #8
	ldrb w3, [x1, #20]
	add x0, x0, x3
	strb w0, [x2, #20]
	lsr x0, x0, #8
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #0
	movz x9, #32, lsl #0
	cbnz x9, 2138f
	b 2139f
2138:
2140:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2140b
2139:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #0
	movz x9, #256, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2141f
	b 2142f
2141:
2143:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2143b
2142:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #32, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	movz x3, #272, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #25024, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #256, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #32, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #40]
	movz x4, #25856, lsl #0
	add x3, x3, x4
	str x3, [x0, #168]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2144:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2144b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2145:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2146f
	b 2147f
2146:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2147:
	cbnz x2, 2145b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2148:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2148b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2149:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2150f
	b 2151f
2150:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2151:
	cbnz x2, 2149b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
2152:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2152b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
2153:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2153b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2154:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2154b
	add x13, x0, #256
	lsl x3, x12, #3
	add x13, x13, x3
	add x6, x12, #0
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2155:
	sub x13, x13, #8
	ldr x14, [x13, #0]
	movz x15, #0, lsl #0
	movz x9, #64, lsl #0
	adds x14, x14, x14
2156:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adcs x3, x3, x3
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	adcs x3, x3, x3
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	adcs x3, x3, x3
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	adcs x3, x3, x3
	str x3, [x16, #32]
	subs x3, x7, x7
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x8, #0]
	ldr x3, [x16, #8]
	ldr x4, [x17, #8]
	sbcs x3, x3, x4
	str x3, [x8, #8]
	ldr x3, [x16, #16]
	ldr x4, [x17, #16]
	sbcs x3, x3, x4
	str x3, [x8, #16]
	ldr x3, [x16, #24]
	ldr x4, [x17, #24]
	sbcs x3, x3, x4
	str x3, [x8, #24]
	ldr x3, [x16, #32]
	ldr x4, [x17, #32]
	sbcs x3, x3, x4
	str x3, [x8, #32]
	ldr x3, [x16, #0]
	ldr x4, [x8, #0]
	csel x3, x4, x3, hs
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	ldr x4, [x8, #8]
	csel x3, x4, x3, hs
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	ldr x4, [x8, #16]
	csel x3, x4, x3, hs
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	ldr x4, [x8, #24]
	csel x3, x4, x3, hs
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	ldr x4, [x8, #32]
	csel x3, x4, x3, hs
	str x3, [x16, #32]
	adcs x15, x15, x15
	adds x14, x14, x14
	sub x9, x9, #1
	cbnz x9, 2156b
	str x15, [x13, #0]
	sub x6, x6, #1
	cbnz x6, 2155b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2157:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 2157b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	add x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
2158:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2158b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2159:
	and x5, x2, x6
	cbz x5, 2160f
	b 2161f
2160:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2161:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2159b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2162:
	and x5, x2, x6
	cbz x5, 2163f
	b 2164f
2163:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2164:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2162b
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2165f
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_2048}
	add w0, w0, #0
	cbz x0, 2167f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2167:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2166f
2165:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2166:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2168f
	b 2169f
2168:
	ldr x3, [x0, #0]
	add x3, x3, #1
	str x3, [x0, #0]
	ldr x4, [x0, #8]
	add x4, x4, #8
	str x4, [x0, #8]
	movz x4, #8192, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 2170f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2171f
2170:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2171:
2169:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2116b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2172f
	b 2173f
2172:
	ldr x3, [sp, #112]
	ldr x4, [sp, #128]
	ldr x6, [sp, #120]
	add x5, x3, x4
	str x5, [sp, #88]
	sub x3, x6, x4
	movz x5, #32768, lsl #0
	subs x6, x3, x5
	csel x3, x5, x3, hs
	str x3, [sp, #104]
	ldr x0, [sp, #40]
	movz x1, #9216, lsl #0
	ldr x2, [sp, #88]
	ldr x3, [sp, #104]
	bl {vg_dsa_generator_2048}
	lsr x4, x0, #2
	ldr x5, [sp, #128]
	add x5, x5, x4
	str x5, [sp, #128]
	lsl x4, x4, #2
	sub x3, x0, x4
	sub x4, x3, #3
	cbz x4, 2174f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2175f
2174:
	ldr x4, [sp, #104]
	movz x5, #32768, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2175:
2173:
2115:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2176f
	b 2177f
2176:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2177:
	b 2107f
2106:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
2107:
	b 2105f
2104:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
2105:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2103b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2178f
	sub x3, x3, #1
	cbz x3, 2180f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2181f
2180:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2181:
	b 2179f
2178:
	ldr x10, [sp, #120]
	ldr x9, [sp, #472]
	sub x10, x10, x9
	movz x9, #256, lsl #0
	lsl x11, x9, #15
	add x11, x11, x9
	subs x12, x10, x11
	movz x12, #0, lsl #0
	movz x13, #1, lsl #0
	csel x12, x13, x12, hs
	cbz x12, 2182f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2183f
2182:
	lsl x12, x9, #8
	subs x13, x10, x12
	csel x10, x10, x12, hs
	add x10, x10, x10
	subs x13, x10, x11
	csel x10, x11, x10, hs
	ldr x11, [sp, #464]
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #0, lsl #0
	str x9, [sp, #472]
2183:
2179:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2184f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2186:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2186b
	movz x0, #0, lsl #0
	b 2185f
2184:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2187f
	b 2188f
2187:
2189:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2189b
2188:
	movz x0, #1, lsl #0
2185:
	ldr x0, [sp, #472]
23:
	b 21f
20:
	movz x3, #20, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
2190:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 2191f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #20, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 2193f
	ldr x3, [sp, #112]
	str x3, [sp, #88]
	add x3, x3, x0
	str x3, [sp, #8]
	movz x4, #20, lsl #0
	add x0, x0, x4
	str x0, [sp, #128]
	movz x4, #0, lsl #0
	str x4, [sp, #104]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [sp, #0]
	ldr x3, [sp, #8]
	str x3, [sp, #200]
	movz x3, #20, lsl #0
	str x3, [sp, #208]
	ldr x0, [sp, #208]
	sub x0, x0, #20
	cbz x0, 2195f
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha256_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha256_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha256_finalize_scratch}
	b 2196f
2195:
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
2196:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2197f
	b 2198f
2197:
2199:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2199b
2198:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_160}
	add w0, w0, #0
	cbz x0, 2200f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2200:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2201f
	b 2202f
2201:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
2203:
	ldr x3, [x0, #8]
	ldr x4, [sp, #40]
	movz x5, #25024, lsl #0
	add x4, x4, x5
	str x4, [sp, #0]
	str x3, [sp, #16]
	ldr x4, [sp, #24]
	str x4, [sp, #200]
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #0
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #120
	movz x9, #20, lsl #0
	cbnz x9, 2204f
	b 2205f
2204:
2206:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2206b
2205:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #100
	movz x9, #20, lsl #0
	cbnz x9, 2207f
	b 2208f
2207:
2209:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2209b
2208:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #80
	movz x9, #20, lsl #0
	cbnz x9, 2210f
	b 2211f
2210:
2212:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2212b
2211:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #60
	movz x9, #20, lsl #0
	cbnz x9, 2213f
	b 2214f
2213:
2215:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2215b
2214:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #40
	movz x9, #20, lsl #0
	cbnz x9, 2216f
	b 2217f
2216:
2218:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2218b
2217:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #20
	movz x9, #20, lsl #0
	cbnz x9, 2219f
	b 2220f
2219:
2221:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2221b
2220:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	ldrb w3, [x1, #19]
	add x0, x0, x3
	strb w0, [x2, #19]
	lsr x0, x0, #8
	ldrb w3, [x1, #18]
	add x0, x0, x3
	strb w0, [x2, #18]
	lsr x0, x0, #8
	ldrb w3, [x1, #17]
	add x0, x0, x3
	strb w0, [x2, #17]
	lsr x0, x0, #8
	ldrb w3, [x1, #16]
	add x0, x0, x3
	strb w0, [x2, #16]
	lsr x0, x0, #8
	ldrb w3, [x1, #15]
	add x0, x0, x3
	strb w0, [x2, #15]
	lsr x0, x0, #8
	ldrb w3, [x1, #14]
	add x0, x0, x3
	strb w0, [x2, #14]
	lsr x0, x0, #8
	ldrb w3, [x1, #13]
	add x0, x0, x3
	strb w0, [x2, #13]
	lsr x0, x0, #8
	ldrb w3, [x1, #12]
	add x0, x0, x3
	strb w0, [x2, #12]
	lsr x0, x0, #8
	ldrb w3, [x1, #11]
	add x0, x0, x3
	strb w0, [x2, #11]
	lsr x0, x0, #8
	ldrb w3, [x1, #10]
	add x0, x0, x3
	strb w0, [x2, #10]
	lsr x0, x0, #8
	ldrb w3, [x1, #9]
	add x0, x0, x3
	strb w0, [x2, #9]
	lsr x0, x0, #8
	ldrb w3, [x1, #8]
	add x0, x0, x3
	strb w0, [x2, #8]
	lsr x0, x0, #8
	ldrb w3, [x1, #7]
	add x0, x0, x3
	strb w0, [x2, #7]
	lsr x0, x0, #8
	ldrb w3, [x1, #6]
	add x0, x0, x3
	strb w0, [x2, #6]
	lsr x0, x0, #8
	ldrb w3, [x1, #5]
	add x0, x0, x3
	strb w0, [x2, #5]
	lsr x0, x0, #8
	ldrb w3, [x1, #4]
	add x0, x0, x3
	strb w0, [x2, #4]
	lsr x0, x0, #8
	ldrb w3, [x1, #3]
	add x0, x0, x3
	strb w0, [x2, #3]
	lsr x0, x0, #8
	ldrb w3, [x1, #2]
	add x0, x0, x3
	strb w0, [x2, #2]
	lsr x0, x0, #8
	ldrb w3, [x1, #1]
	add x0, x0, x3
	strb w0, [x2, #1]
	lsr x0, x0, #8
	ldrb w3, [x1, #0]
	add x0, x0, x3
	strb w0, [x2, #0]
	lsr x0, x0, #8
	ldr x0, [sp, #96]
	add x0, x0, #3072
	bl {vg_sha1_init}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	movz x1, #0, lsl #0
	ldr x2, [sp, #200]
	ldr x3, [sp, #208]
	ldr x4, [sp, #96]
	add x4, x4, #3520
	bl {vg_sha1_update_scratch}
	ldr x0, [sp, #96]
	add x0, x0, #3072
	ldr x1, [sp, #208]
	ldr x2, [sp, #96]
	add x2, x2, #3328
	ldr x3, [sp, #96]
	add x3, x3, #3520
	bl {vg_sha1_finalize_scratch}
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x2, [sp, #32]
	add x2, x2, #0
	movz x9, #20, lsl #0
	cbnz x9, 2222f
	b 2223f
2222:
2224:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2224b
2223:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #12
	movz x9, #128, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2225f
	b 2226f
2225:
2227:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2227b
2226:
	ldrb w0, [x13, #0]
	movz x4, #128, lsl #0
	orr x0, x0, x4
	strb w0, [x13, #0]
	add x2, x13, x14
	sub x2, x2, #1
	ldrb w0, [x2, #0]
	movz x4, #1, lsl #0
	orr x0, x0, x4
	strb w0, [x2, #0]
	ldr x0, [sp, #40]
	movz x3, #28672, lsl #0
	add x0, x0, x3
	movz x12, #16, lsl #0
	str x12, [x0, #48]
	movz x3, #0, lsl #0
	str x3, [x0, #56]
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
	movz x3, #144, lsl #0
	str x3, [x0, #224]
	ldr x3, [sp, #40]
	movz x4, #25024, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #128, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #25408, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #20, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #40]
	movz x4, #25856, lsl #0
	add x3, x3, x4
	str x3, [x0, #168]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	str x3, [x0, #176]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2228:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2228b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2229:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2230f
	b 2231f
2230:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2231:
	cbnz x2, 2229b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2232:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2232b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
2233:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 2234f
	b 2235f
2234:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
2235:
	cbnz x2, 2233b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
2236:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2236b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
2237:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2237b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2238:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2238b
	add x13, x0, #256
	lsl x3, x12, #3
	add x13, x13, x3
	add x6, x12, #0
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2239:
	sub x13, x13, #8
	ldr x14, [x13, #0]
	movz x15, #0, lsl #0
	movz x9, #64, lsl #0
	adds x14, x14, x14
2240:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adcs x3, x3, x3
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	adcs x3, x3, x3
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	adcs x3, x3, x3
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	adcs x3, x3, x3
	str x3, [x16, #32]
	subs x3, x7, x7
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x8, #0]
	ldr x3, [x16, #8]
	ldr x4, [x17, #8]
	sbcs x3, x3, x4
	str x3, [x8, #8]
	ldr x3, [x16, #16]
	ldr x4, [x17, #16]
	sbcs x3, x3, x4
	str x3, [x8, #16]
	ldr x3, [x16, #24]
	ldr x4, [x17, #24]
	sbcs x3, x3, x4
	str x3, [x8, #24]
	ldr x3, [x16, #32]
	ldr x4, [x17, #32]
	sbcs x3, x3, x4
	str x3, [x8, #32]
	ldr x3, [x16, #0]
	ldr x4, [x8, #0]
	csel x3, x4, x3, hs
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	ldr x4, [x8, #8]
	csel x3, x4, x3, hs
	str x3, [x16, #8]
	ldr x3, [x16, #16]
	ldr x4, [x8, #16]
	csel x3, x4, x3, hs
	str x3, [x16, #16]
	ldr x3, [x16, #24]
	ldr x4, [x8, #24]
	csel x3, x4, x3, hs
	str x3, [x16, #24]
	ldr x3, [x16, #32]
	ldr x4, [x8, #32]
	csel x3, x4, x3, hs
	str x3, [x16, #32]
	adcs x15, x15, x15
	adds x14, x14, x14
	sub x9, x9, #1
	cbnz x9, 2240b
	str x15, [x13, #0]
	sub x6, x6, #1
	cbnz x6, 2239b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
2241:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 2241b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	add x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	add x16, x0, #256
2242:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2242b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #160]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2243:
	and x5, x2, x6
	cbz x5, 2244f
	b 2245f
2244:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2245:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2243b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #136]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2246:
	and x5, x2, x6
	cbz x5, 2247f
	b 2248f
2247:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2248:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2246b
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2249f
	ldr x0, [sp, #40]
	movz x1, #5120, lsl #0
	ldr x2, [sp, #112]
	ldr x5, [sp, #128]
	add x2, x2, x5
	ldr x3, [sp, #120]
	sub x3, x3, x5
	add x4, sp, #152
	bl {vg_dsa_probable_prime_1024}
	add w0, w0, #0
	cbz x0, 2251f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2251:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2250f
2249:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2250:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2252f
	b 2253f
2252:
	ldr x3, [x0, #0]
	add x3, x3, #1
	str x3, [x0, #0]
	ldr x4, [x0, #8]
	add x4, x4, #7
	str x4, [x0, #8]
	movz x4, #4096, lsl #0
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 2254f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2255f
2254:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2255:
2253:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2203b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2256f
	b 2257f
2256:
	ldr x3, [sp, #112]
	ldr x4, [sp, #128]
	ldr x6, [sp, #120]
	add x5, x3, x4
	str x5, [sp, #88]
	sub x3, x6, x4
	movz x5, #16384, lsl #0
	subs x6, x3, x5
	csel x3, x5, x3, hs
	str x3, [sp, #104]
	ldr x0, [sp, #40]
	movz x1, #7168, lsl #0
	ldr x2, [sp, #88]
	ldr x3, [sp, #104]
	bl {vg_dsa_generator_1024}
	lsr x4, x0, #2
	ldr x5, [sp, #128]
	add x5, x5, x4
	str x5, [sp, #128]
	lsl x4, x4, #2
	sub x3, x0, x4
	sub x4, x3, #3
	cbz x4, 2258f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2259f
2258:
	ldr x4, [sp, #104]
	movz x5, #16384, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2259:
2257:
2202:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2260f
	b 2261f
2260:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2261:
	b 2194f
2193:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
2194:
	b 2192f
2191:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
2192:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2190b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2262f
	sub x3, x3, #1
	cbz x3, 2264f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2265f
2264:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2265:
	b 2263f
2262:
	ldr x10, [sp, #120]
	ldr x9, [sp, #472]
	sub x10, x10, x9
	movz x9, #128, lsl #0
	lsl x11, x9, #15
	add x11, x11, x9
	subs x12, x10, x11
	movz x12, #0, lsl #0
	movz x13, #1, lsl #0
	csel x12, x13, x12, hs
	cbz x12, 2266f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2267f
2266:
	lsl x12, x9, #8
	subs x13, x10, x12
	csel x10, x10, x12, hs
	add x10, x10, x10
	subs x13, x10, x11
	csel x10, x11, x10, hs
	ldr x11, [sp, #464]
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #0, lsl #0
	str x9, [sp, #472]
2267:
2263:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2268f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2270:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2270b
	movz x0, #0, lsl #0
	b 2269f
2268:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2271f
	b 2272f
2271:
2273:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2273b
2272:
	movz x0, #1, lsl #0
2269:
	ldr x0, [sp, #472]
21:
	ldr x9, [sp, #384]
	mov v8.d[0], x9
	ldr x9, [sp, #392]
	mov v9.d[0], x9
	ldr x9, [sp, #400]
	mov v10.d[0], x9
	ldr x9, [sp, #408]
	mov v11.d[0], x9
	ldr x9, [sp, #416]
	mov v12.d[0], x9
	ldr x9, [sp, #424]
	mov v13.d[0], x9
	ldr x9, [sp, #432]
	mov v14.d[0], x9
	ldr x9, [sp, #440]
	mov v15.d[0], x9
	ldr x19, [sp, #304]
	ldr x20, [sp, #312]
	ldr x21, [sp, #320]
	ldr x22, [sp, #328]
	ldr x23, [sp, #336]
	ldr x24, [sp, #344]
	ldr x25, [sp, #352]
	ldr x26, [sp, #360]
	ldr x27, [sp, #368]
	ldr x28, [sp, #376]
	ldr x30, [sp, #296]
	add sp, sp, #480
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
2274:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2274b
	add sp, sp, #768
	ret
	.p2align 6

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
	movi v28.2d, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_domain_shape}
	umov x30, v30.d[1]
	cbz x3, 20f
	mov v30.d[1], x30
	bl {vg_dsa_workspaces}
	umov x30, v30.d[1]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
26:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
27:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 27b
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
28:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 28b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
29:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 210f
	b 211f
210:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
211:
	cbnz x2, 29b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
212:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 212b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
213:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 213b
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
214:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
215:
	and x5, x2, x6
	cbz x5, 216f
	b 217f
216:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
217:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 215b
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
	mov v28.d[0], x30
	bl {vg_dsa_reduce}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
218:
	and x5, x2, x6
	cbz x5, 219f
	b 220f
219:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
220:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 218b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
221:
	ldrb w3, [x1, #0]
	orr x8, x8, x3
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 221b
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
222:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 222b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
223:
	and x5, x2, x6
	cbz x5, 224f
	b 225f
224:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
225:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 223b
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
238:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 238b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 239f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 241f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 242f
241:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
243:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 243b
242:
	b 240f
239:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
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
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
245:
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
246:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 246b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
247:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 247b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
248:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 248b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 245b
240:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
249:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 249b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
250:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 251f
	b 252f
251:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
252:
	cbnz x2, 250b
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
253:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 253b
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #160]
254:
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
255:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 255b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 254b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #264]
	str x3, [x0, #184]
	ldr x3, [x5, #152]
	str x3, [x0, #152]
256:
	ldr x4, [x0, #152]
	sub x4, x4, #1
	ldr x1, [x0, #136]
	add x1, x1, x4
	ldr x2, [x0, #184]
	add x2, x2, x4
	ldrb w5, [x1, #0]
	ldrb w6, [x2, #0]
	movz x3, #3, lsl #0
	cbz x4, 257f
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
	cbz x4, 258f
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
258:
257:
	str x4, [x0, #152]
	str x5, [x0, #168]
	str x6, [x0, #192]
	str x3, [x0, #160]
259:
	ldr x3, [x0, #168]
	movz x4, #7, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 260f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
262:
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
263:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 263b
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
	cbnz x4, 262b
	b 261f
260:
	cbz x4, 264f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
266:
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
267:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 267b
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
	cbnz x4, 266b
	b 265f
264:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
268:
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
269:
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
	cbnz x14, 269b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 268b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
265:
261:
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
270:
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
271:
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
	cbnz x14, 271b
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 270b
	ldr x3, [x0, #192]
	movz x4, #7, lsl #0
	and x3, x3, x4
	cbz x3, 272f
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
274:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
272:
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
	cbnz x3, 259b
	ldr x3, [x0, #152]
	cbnz x3, 256b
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
275:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 275b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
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
	ldr x17, [x0, #72]
	add x14, x12, #0
277:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 277b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
278:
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
279:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 279b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 278b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
280:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 280b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
281:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 281b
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
282:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 282b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
283:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 283b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
284:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 284b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
285:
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
286:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 286b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 285b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
287:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 287b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
288:
	and x5, x2, x6
	cbz x5, 289f
	b 290f
289:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
290:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 288b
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
291:
	ldrb w3, [x1, #0]
	ldrb w10, [x2, #0]
	eor x3, x3, x10
	orr x8, x8, x3
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 291b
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
	movi v28.2d, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_domain_shape}
	umov x30, v30.d[1]
	cbz x3, 20f
	mov v30.d[1], x30
	bl {vg_dsa_workspaces}
	umov x30, v30.d[1]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
26:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
27:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 27b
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
28:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 28b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
29:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 210f
	b 211f
210:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
211:
	cbnz x2, 29b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
212:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 212b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
213:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 213b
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
214:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
215:
	and x5, x2, x6
	cbz x5, 216f
	b 217f
216:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
217:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 215b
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
	mov v28.d[0], x30
	bl {vg_dsa_reduce}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
218:
	and x5, x2, x6
	cbz x5, 219f
	b 220f
219:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
220:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 218b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
221:
	ldrb w3, [x1, #0]
	orr x8, x8, x3
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 221b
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
222:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 222b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
223:
	and x5, x2, x6
	cbz x5, 224f
	b 225f
224:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
225:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 223b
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
	mov v28.d[0], x30
	bl {vg_dsa_public_power}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
226:
	and x5, x2, x6
	cbz x5, 227f
	b 228f
227:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
228:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 226b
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
229:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 229b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
230:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 231f
	b 232f
231:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
232:
	cbnz x2, 230b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
233:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 233b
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
	mov v28.d[0], x30
	bl {vg_dsa_public_power}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
234:
	and x5, x2, x6
	cbz x5, 235f
	b 236f
235:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
236:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 234b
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
237:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 237b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
238:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 239f
	b 240f
239:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
240:
	cbnz x2, 238b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
241:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 241b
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
	movi v28.2d, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_domain_shape}
	umov x30, v30.d[1]
	cbz x3, 20f
	mov v30.d[1], x30
	bl {vg_dsa_workspaces}
	umov x30, v30.d[1]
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
22:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
23:
	and x5, x2, x6
	cbz x5, 24f
	b 25f
24:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
25:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 23b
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
26:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
210:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 210b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
211:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 211b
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
212:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 212b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
213:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 214f
	b 215f
214:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
215:
	cbnz x2, 213b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
216:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 216b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
217:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 217b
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
	mov v28.d[0], x30
	bl {vg_dsa_power}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
218:
	and x5, x2, x6
	cbz x5, 219f
	b 220f
219:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
220:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 218b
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
	mov v28.d[0], x30
	bl {vg_dsa_reduce}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
221:
	and x5, x2, x6
	cbz x5, 222f
	b 223f
222:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
223:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 221b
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
	mov v28.d[0], x30
	bl {vg_dsa_product}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
224:
	and x5, x2, x6
	cbz x5, 225f
	b 226f
225:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
226:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 224b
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
	mov v28.d[0], x30
	bl {vg_dsa_product}
	umov x30, v28.d[0]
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
230:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 230b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 231f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 233f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 234f
233:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
235:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 235b
234:
	b 232f
231:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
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
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
237:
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
238:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 238b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
239:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 239b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
240:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 240b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 237b
232:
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
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
242:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 243f
	b 244f
243:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
244:
	cbnz x2, 242b
	ldr x8, [x0, #104]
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
	ldr x1, [x5, #144]
	ldr x2, [x5, #152]
	ldr x8, [x0, #104]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
246:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 247f
	b 248f
247:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
248:
	cbnz x2, 246b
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
249:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 249b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #120]
	add x14, x12, #0
250:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 250b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #72]
	add x14, x12, #0
251:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 251b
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
252:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 252b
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
253:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 253b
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
254:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 254b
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
255:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 255b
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
256:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 256b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
257:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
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
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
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
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
259:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 259b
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
260:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 260b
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
261:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 261b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
262:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 262b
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
263:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 263b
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
264:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 264b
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
265:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 265b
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
266:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 266b
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
267:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 267b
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
268:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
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
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
269:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 269b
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
270:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 270b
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
271:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 271b
	ldr x12, [x0, #48]
	ldr x16, [x0, #120]
	ldr x17, [x0, #112]
	add x14, x12, #0
272:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 272b
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
273:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 273b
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
274:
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
275:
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
	cbnz x3, 276f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
278:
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
279:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 279b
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
	cbnz x4, 278b
	b 277f
276:
	cbz x4, 280f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
282:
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
283:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 283b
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
	cbnz x4, 282b
	b 281f
280:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
284:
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
285:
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
	cbnz x14, 285b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 284b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
281:
277:
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 275b
	ldr x3, [x0, #152]
	add x3, x3, #1
	str x3, [x0, #152]
	ldr x4, [x0, #144]
	sub x3, x4, x3
	cbnz x3, 274b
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
286:
	and x5, x2, x6
	cbz x5, 287f
	b 288f
287:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
288:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 286b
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
	mov v28.d[0], x30
	bl {vg_dsa_reduce}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
289:
	and x5, x2, x6
	cbz x5, 290f
	b 291f
290:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
291:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 289b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x3, [x0, #296]
	add x2, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
292:
	ldrb w3, [x1, #0]
	ldrb w10, [x2, #0]
	eor x3, x3, x10
	orr x8, x8, x3
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 292b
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
	movi v28.2d, #0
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
	movi v28.2d, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_domain_shape}
	umov x30, v30.d[1]
	cbz x3, 20f
	mov v30.d[1], x30
	bl {vg_dsa_workspaces}
	umov x30, v30.d[1]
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
22:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 22b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
26:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 26b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
27:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 27b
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
28:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 28b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x8, [x0, #64]
	sub x4, x12, #1
	lsl x4, x4, #3
	add x4, x8, x4
	ldr x3, [x4, #0]
	cbz x3, 29f
	ldr x12, [x0, #48]
	ldr x9, [x0, #64]
	lsl x13, x12, #3
	sub x13, x13, #8
	add x13, x9, x13
	ldr x3, [x13, #0]
	lsr x3, x3, #63
	cbz x3, 211f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 212f
211:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
213:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 213b
212:
	b 210f
29:
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #96]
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
	ldr x13, [x0, #48]
	lsl x13, x13, #7
	str x13, [x0, #208]
215:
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
216:
	ldr x3, [x17, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x17, x17, #8
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 216b
	adc x3, x7, x7
	str x3, [x16, #0]
	add x16, x8, #0
	add x17, x10, #0
	add x13, x6, #0
	add x14, x12, #0
	subs x3, x7, x7
217:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 217b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	add x16, x8, #0
	add x14, x12, #0
218:
	ldr x3, [x16, #0]
	ldr x4, [x6, #0]
	csel x3, x4, x3, hs
	str x3, [x5, #0]
	add x16, x16, #8
	add x6, x6, #8
	add x5, x5, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 215b
210:
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
219:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 219b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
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
223:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 223b
	ldr x3, [x0, #120]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #160]
224:
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #208]
	add x14, x12, #0
225:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 225b
	ldr x3, [x0, #208]
	ldr x4, [x0, #48]
	add x4, x4, #2
	lsl x4, x4, #3
	add x3, x3, x4
	str x3, [x0, #208]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 224b
	ldr x5, [x0, #128]
	ldr x3, [x5, #144]
	str x3, [x0, #136]
	ldr x3, [x5, #264]
	str x3, [x0, #184]
	ldr x3, [x5, #152]
	str x3, [x0, #152]
226:
	ldr x4, [x0, #152]
	sub x4, x4, #1
	ldr x1, [x0, #136]
	add x1, x1, x4
	ldr x2, [x0, #184]
	add x2, x2, x4
	ldrb w5, [x1, #0]
	ldrb w6, [x2, #0]
	movz x3, #3, lsl #0
	cbz x4, 227f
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
	cbz x4, 228f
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
228:
227:
	str x4, [x0, #152]
	str x5, [x0, #168]
	str x6, [x0, #192]
	str x3, [x0, #160]
229:
	ldr x3, [x0, #168]
	movz x4, #7, lsl #0
	and x3, x3, x4
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	lsr x3, x12, #3
	movz x4, #7, lsl #0
	and x4, x12, x4
	cbnz x3, 230f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
232:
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
233:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 233b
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
	cbnz x4, 232b
	b 231f
230:
	cbz x4, 234f
	ldr x3, [x0, #200]
	str x3, [x0, #208]
	movz x3, #0, lsl #0
	str x3, [x0, #224]
236:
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
237:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 237b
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
	cbnz x4, 236b
	b 235f
234:
	ldr x12, [x0, #48]
	add x6, x12, #2
	lsl x6, x6, #3
	lsr x13, x12, #3
	ldr x5, [x0, #216]
	dup v22.2d, x5
	movz x2, #1, lsl #0
	dup v24.2d, x2
	ldr x17, [x0, #104]
238:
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
239:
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
	cbnz x14, 239b
	str q16, [x17, #0]
	str q17, [x17, #16]
	str q18, [x17, #32]
	str q19, [x17, #48]
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 238b
	ldr x3, [x0, #200]
	lsl x4, x6, #4
	add x3, x3, x4
	str x3, [x0, #208]
	movz x3, #16, lsl #0
	str x3, [x0, #224]
235:
231:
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
240:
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
241:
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
	cbnz x14, 241b
	add x17, x17, #64
	sub x13, x13, #1
	cbnz x13, 240b
	ldr x3, [x0, #192]
	movz x4, #7, lsl #0
	and x3, x3, x4
	cbz x3, 242f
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
243:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 243b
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
244:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 244b
242:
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
	cbnz x3, 229b
	ldr x3, [x0, #152]
	cbnz x3, 226b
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
245:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 245b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
246:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 246b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
247:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 247b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
248:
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
249:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 249b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 248b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
250:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 250b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	movz x3, #1, lsl #0
	eor x15, x15, x3
	add x16, x16, #8
	sub x14, x12, #1
251:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 251b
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
252:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 252b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
253:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 253b
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #72]
	add x14, x12, #0
254:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 254b
	movz x3, #6, lsl #0
	str x3, [x0, #160]
255:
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
256:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 256b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_1_1_6}
	umov x30, v31.d[0]
	ldr x3, [x0, #160]
	sub x3, x3, #1
	str x3, [x0, #160]
	cbnz x3, 255b
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_7}
	umov x30, v31.d[0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #104]
	ldr x17, [x0, #112]
	add x14, x12, #0
257:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 257b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
258:
	and x5, x2, x6
	cbz x5, 259f
	b 260f
259:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
260:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 258b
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
261:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 261b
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
262:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 262b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
263:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 264f
	b 265f
264:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
265:
	cbnz x2, 263b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
266:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 266b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
267:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 267b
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
268:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 268b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #72]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
269:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 270f
	b 271f
270:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
271:
	cbnz x2, 269b
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
272:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 272b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
273:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 273b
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
274:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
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
	mov v28.d[0], x30
	bl {vg_dsa_reduce}
	umov x30, v28.d[0]
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
278:
	and x5, x2, x6
	cbz x5, 279f
	b 280f
279:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
280:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 278b
	ldr x0, [x0, #128]
	movz x3, #14816, lsl #0
	add x3, x0, x3
	add x1, x3, #0
	ldr x9, [x0, #336]
	movz x8, #0, lsl #0
281:
	ldrb w3, [x1, #0]
	orr x8, x8, x3
	add x1, x1, #1
	sub x9, x9, #1
	cbnz x9, 281b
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
282:
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 282b
	ldr x5, [x0, #128]
	ldr x1, [x5, #160]
	ldr x9, [x5, #168]
	add x1, x1, x9
	ldr x8, [x0, #112]
	movz x15, #0, lsl #0
	sub x15, x15, #1
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
283:
	and x5, x2, x6
	cbz x5, 284f
	b 285f
284:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
285:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 283b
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
286:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 286b
	add x2, x10, x13
	add x2, x2, x13
	add x2, x2, x14
	add x1, x11, #0
	add x9, x13, #0
287:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 287b
	add x2, x10, x13
	add x2, x2, x13
	add x2, x2, x13
	add x2, x2, x14
	add x1, x12, #0
	add x9, x14, #0
288:
	ldrb w3, [x1, #0]
	and x3, x3, x8
	strb w3, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 288b
	ldr x3, [x0, #360]
	movz x0, #1, lsl #0
	and x0, x3, x0
	b 21f
20:
	ldr x1, [x0, #320]
	ldr x2, [x0, #328]
	add x3, x2, x2
	add x2, x3, x2
	ldr x3, [x0, #336]
	add x2, x2, x3
	add x2, x2, x3
	movz x3, #0, lsl #0
289:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 289b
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
	movi v28.2d, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_candidate_build}
	umov x30, v30.d[1]
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 257f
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
	cbz x0, 259f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
259:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 258f
257:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
258:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 260f
	b 261f
260:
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
	cbz x5, 262f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 263f
262:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
263:
261:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 217b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 264f
	b 265f
264:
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
	cbz x4, 266f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 267f
266:
	ldr x4, [sp, #104]
	movz x5, #49152, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
267:
265:
216:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 268f
	b 269f
268:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
269:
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
	cbz x3, 270f
	sub x3, x3, #1
	cbz x3, 272f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 273f
272:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
273:
	b 271f
270:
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
	cbz x12, 274f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 275f
274:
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
275:
271:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 276f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
278:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 278b
	movz x0, #0, lsl #0
	b 277f
276:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 279f
	b 280f
279:
281:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 281b
280:
	movz x0, #1, lsl #0
277:
	ldr x0, [sp, #472]
	b 23f
22:
	movz x3, #32, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
282:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 283f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #32, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 285f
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
	cbz x0, 287f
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
	b 288f
287:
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
288:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 289f
	b 290f
289:
291:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 291b
290:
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
	cbz x0, 292f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
292:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 293f
	b 294f
293:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
295:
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 296f
	b 297f
296:
298:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 298b
297:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 299f
	b 2100f
299:
2101:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2101b
2100:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2102f
	b 2103f
2102:
2104:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2104b
2103:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2105f
	b 2106f
2105:
2107:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2107b
2106:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2108f
	b 2109f
2108:
2110:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2110b
2109:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2111f
	b 2112f
2111:
2113:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2113b
2112:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2114f
	b 2115f
2114:
2116:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2116b
2115:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #7
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #0
	movz x9, #256, lsl #0
	add x13, x2, #0
	add x14, x9, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_candidate_build}
	umov x30, v30.d[1]
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2123f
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
	cbz x0, 2125f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2125:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2124f
2123:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2124:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2126f
	b 2127f
2126:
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
	cbz x5, 2128f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2129f
2128:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2129:
2127:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 295b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2130f
	b 2131f
2130:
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
	cbz x4, 2132f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2133f
2132:
	ldr x4, [sp, #104]
	movz x5, #32768, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2133:
2131:
294:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2134f
	b 2135f
2134:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2135:
	b 286f
285:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
286:
	b 284f
283:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
284:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 282b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2136f
	sub x3, x3, #1
	cbz x3, 2138f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2139f
2138:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2139:
	b 2137f
2136:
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
	cbz x12, 2140f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2141f
2140:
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
2141:
2137:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2142f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2144:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2144b
	movz x0, #0, lsl #0
	b 2143f
2142:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2145f
	b 2146f
2145:
2147:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2147b
2146:
	movz x0, #1, lsl #0
2143:
	ldr x0, [sp, #472]
23:
	b 21f
20:
	movz x3, #20, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
2148:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 2149f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #20, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 2151f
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
	cbz x0, 2153f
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
	b 2154f
2153:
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
2154:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2155f
	b 2156f
2155:
2157:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2157b
2156:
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
	cbz x0, 2158f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2158:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2159f
	b 2160f
2159:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
2161:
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2162f
	b 2163f
2162:
2164:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2164b
2163:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2165f
	b 2166f
2165:
2167:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2167b
2166:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2168f
	b 2169f
2168:
2170:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2170b
2169:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2171f
	b 2172f
2171:
2173:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2173b
2172:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2174f
	b 2175f
2174:
2176:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2176b
2175:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2177f
	b 2178f
2177:
2179:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2179b
2178:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2180f
	b 2181f
2180:
2182:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2182b
2181:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #12
	movz x9, #128, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2183f
	b 2184f
2183:
2185:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2185b
2184:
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
	mov v30.d[1], x30
	bl {vg_dsa_candidate_build}
	umov x30, v30.d[1]
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2186f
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
	cbz x0, 2188f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2188:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2187f
2186:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2187:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2189f
	b 2190f
2189:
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
	cbz x5, 2191f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2192f
2191:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2192:
2190:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2161b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2193f
	b 2194f
2193:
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
	cbz x4, 2195f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2196f
2195:
	ldr x4, [sp, #104]
	movz x5, #16384, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2196:
2194:
2160:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2197f
	b 2198f
2197:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2198:
	b 2152f
2151:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
2152:
	b 2150f
2149:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
2150:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2148b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2199f
	sub x3, x3, #1
	cbz x3, 2201f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2202f
2201:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2202:
	b 2200f
2199:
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
	cbz x12, 2203f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2204f
2203:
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
2204:
2200:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2205f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2207:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2207b
	movz x0, #0, lsl #0
	b 2206f
2205:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2208f
	b 2209f
2208:
2210:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2210b
2209:
	movz x0, #1, lsl #0
2206:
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
2211:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2211b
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	mov v30.d[1], x30
	bl {vg_dsa_candidate_build}
	umov x30, v30.d[1]
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 257f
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
	cbz x0, 259f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
259:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 258f
257:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
258:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 260f
	b 261f
260:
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
	cbz x5, 262f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 263f
262:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
263:
261:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 217b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 264f
	b 265f
264:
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
	cbz x4, 266f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 267f
266:
	ldr x4, [sp, #104]
	movz x5, #49152, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
267:
265:
216:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 268f
	b 269f
268:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
269:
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
	cbz x3, 270f
	sub x3, x3, #1
	cbz x3, 272f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 273f
272:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
273:
	b 271f
270:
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
	cbz x12, 274f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 275f
274:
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
275:
271:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 276f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
278:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 278b
	movz x0, #0, lsl #0
	b 277f
276:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 279f
	b 280f
279:
281:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 281b
280:
	movz x0, #1, lsl #0
277:
	ldr x0, [sp, #472]
	b 23f
22:
	movz x3, #32, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
282:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 283f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #32, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 285f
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
	cbz x0, 287f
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
	b 288f
287:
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
288:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 289f
	b 290f
289:
291:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 291b
290:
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
	cbz x0, 292f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
292:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 293f
	b 294f
293:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
295:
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 296f
	b 297f
296:
298:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 298b
297:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 299f
	b 2100f
299:
2101:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2101b
2100:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2102f
	b 2103f
2102:
2104:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2104b
2103:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2105f
	b 2106f
2105:
2107:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2107b
2106:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2108f
	b 2109f
2108:
2110:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2110b
2109:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2111f
	b 2112f
2111:
2113:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2113b
2112:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	cbnz x9, 2114f
	b 2115f
2114:
2116:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2116b
2115:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #7
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_32}
	umov x30, v30.d[1]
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
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #0
	movz x9, #256, lsl #0
	add x13, x2, #0
	add x14, x9, #0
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
	mov v30.d[1], x30
	bl {vg_dsa_candidate_build}
	umov x30, v30.d[1]
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2123f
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
	cbz x0, 2125f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2125:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2124f
2123:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2124:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2126f
	b 2127f
2126:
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
	cbz x5, 2128f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2129f
2128:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2129:
2127:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 295b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2130f
	b 2131f
2130:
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
	cbz x4, 2132f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2133f
2132:
	ldr x4, [sp, #104]
	movz x5, #32768, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2133:
2131:
294:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2134f
	b 2135f
2134:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2135:
	b 286f
285:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
286:
	b 284f
283:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
284:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 282b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2136f
	sub x3, x3, #1
	cbz x3, 2138f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2139f
2138:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2139:
	b 2137f
2136:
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
	cbz x12, 2140f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2141f
2140:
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
2141:
2137:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2142f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2144:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2144b
	movz x0, #0, lsl #0
	b 2143f
2142:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2145f
	b 2146f
2145:
2147:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2147b
2146:
	movz x0, #1, lsl #0
2143:
	ldr x0, [sp, #472]
23:
	b 21f
20:
	movz x3, #20, lsl #0
	str x3, [sp, #144]
	str x3, [sp, #208]
2148:
	ldr x0, [sp, #128]
	ldr x3, [sp, #464]
	str x0, [sp, #472]
	cbz x3, 2149f
	ldr x3, [sp, #120]
	sub x3, x3, x0
	movz x4, #20, lsl #0
	subs x3, x3, x4
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x3, x5, x4, hs
	cbnz x3, 2151f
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
	cbz x0, 2153f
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
	b 2154f
2153:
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
2154:
	ldr x2, [sp, #0]
	ldr x12, [sp, #96]
	add x12, x12, #3328
	ldr x9, [sp, #208]
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2155f
	b 2156f
2155:
2157:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2157b
2156:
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
	cbz x0, 2158f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2158:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2159f
	b 2160f
2159:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	movz x3, #0, lsl #0
	str x3, [x0, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #8]
2161:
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
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2162f
	b 2163f
2162:
2164:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2164b
2163:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #1
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2165f
	b 2166f
2165:
2167:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2167b
2166:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #2
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2168f
	b 2169f
2168:
2170:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2170b
2169:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #3
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2171f
	b 2172f
2171:
2173:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2173b
2172:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #4
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2174f
	b 2175f
2174:
2176:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2176b
2175:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #5
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2177f
	b 2178f
2177:
2179:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2179b
2178:
	ldr x1, [sp, #8]
	ldr x2, [sp, #24]
	ldr x0, [sp, #16]
	add x0, x0, #6
	mov v30.d[1], x30
	bl {vg_dsa_seed_add_20}
	umov x30, v30.d[1]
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
	cbnz x9, 2180f
	b 2181f
2180:
2182:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2182b
2181:
	ldr x2, [sp, #0]
	ldr x12, [sp, #32]
	add x12, x12, #12
	movz x9, #128, lsl #0
	add x13, x2, #0
	add x14, x9, #0
	cbnz x9, 2183f
	b 2184f
2183:
2185:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2185b
2184:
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
	mov v30.d[1], x30
	bl {vg_dsa_candidate_build}
	umov x30, v30.d[1]
	ldr x1, [x0, #160]
	ldrb w3, [x1, #0]
	lsr x3, x3, #7
	cbz x3, 2186f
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
	cbz x0, 2188f
	ldr x3, [sp, #152]
	ldr x4, [sp, #128]
	add x3, x3, x4
	str x3, [sp, #128]
2188:
	lsr x3, x0, #1
	add x0, x0, x3
	str x0, [sp, #152]
	b 2187f
2186:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
2187:
	ldr x0, [sp, #40]
	movz x3, #27840, lsl #0
	add x0, x0, x3
	ldr x3, [sp, #152]
	str x3, [x0, #16]
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2189f
	b 2190f
2189:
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
	cbz x5, 2191f
	movz x3, #2, lsl #0
	str x3, [x0, #16]
	b 2192f
2191:
	movz x3, #3, lsl #0
	str x3, [x0, #16]
2192:
2190:
	ldr x3, [x0, #16]
	sub x3, x3, #3
	cbz x3, 2161b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2193f
	b 2194f
2193:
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
	cbz x4, 2195f
	add x3, x3, x3
	sub x3, x3, #1
	str x3, [sp, #152]
	b 2196f
2195:
	ldr x4, [sp, #104]
	movz x5, #16384, lsl #0
	subs x4, x4, x5
	movz x4, #3, lsl #0
	movz x5, #0, lsl #0
	csel x3, x4, x5, hs
	str x3, [sp, #152]
2196:
2194:
2160:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2197f
	b 2198f
2197:
	ldr x3, [sp, #464]
	sub x3, x3, #1
	str x3, [sp, #464]
2198:
	b 2152f
2151:
	movz x3, #0, lsl #0
	str x3, [sp, #152]
2152:
	b 2150f
2149:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
2150:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	cbz x0, 2148b
	ldr x14, [sp, #456]
	ldr x15, [sp, #448]
	ldr x3, [sp, #152]
	cbz x3, 2199f
	sub x3, x3, #1
	cbz x3, 2201f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2202f
2201:
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #128]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #1, lsl #0
	str x9, [sp, #472]
2202:
	b 2200f
2199:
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
	cbz x12, 2203f
	movz x11, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x12, [sp, #472]
	str x11, [x14, #0]
	str x10, [x14, #24]
	str x12, [x15, #0]
	movz x9, #3, lsl #0
	str x9, [sp, #472]
	b 2204f
2203:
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
2204:
2200:
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 2205f
	ldr x3, [sp, #48]
	str x3, [sp, #152]
	ldr x3, [sp, #56]
	str x3, [sp, #168]
	ldr x11, [sp, #152]
	ldr x12, [sp, #168]
	movz x13, #0, lsl #0
2207:
	strb w13, [x11, #0]
	add x11, x11, #1
	sub x12, x12, #1
	cbnz x12, 2207b
	movz x0, #0, lsl #0
	b 2206f
2205:
	ldr x12, [sp, #40]
	movz x3, #27008, lsl #0
	add x12, x12, x3
	ldr x2, [sp, #48]
	ldr x9, [sp, #56]
	cbnz x9, 2208f
	b 2209f
2208:
2210:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2210b
2209:
	movz x0, #1, lsl #0
2206:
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
2211:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2211b
	add sp, sp, #768
	ret
	.p2align 6

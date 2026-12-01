// The functions of `src/internal/vg_dsa_probable_prime_3072.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_3072:
	sub sp, sp, #272
	str x0, [sp, #40]
	str x2, [sp, #112]
	str x3, [sp, #120]
	str x4, [sp, #136]
	movz x3, #0, lsl #0
	str x3, [sp, #128]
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
	movz x4, #26624, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #384, lsl #0
	str x3, [x0, #136]
	movz x3, #384, lsl #0
	str x3, [x0, #144]
	movz x3, #128, lsl #0
	str x3, [x0, #152]
	ldr x3, [sp, #40]
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #160]
	ldr x3, [sp, #112]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #192]
	ldr x3, [sp, #120]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #200]
	ldr x3, [sp, #128]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #216]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
20:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 20b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #160]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
21:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 22f
	b 23f
22:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
23:
	cbnz x2, 21b
	mov v28.d[0], x30
	bl {vg_dsa_trial}
	umov x30, v28.d[0]
	cbz x1, 24f
	movz x3, #3, lsl #0
	str x3, [x0, #248]
	b 25f
24:
	mov v28.d[0], x30
	bl {vg_dsa_prime_setup}
	umov x30, v28.d[0]
	movz x3, #1, lsl #0
	str x3, [x0, #160]
	movz x3, #0, lsl #0
	str x3, [x0, #168]
26:
	ldr x3, [x0, #200]
	ldr x4, [x0, #216]
	sub x3, x3, x4
	ldr x4, [x0, #144]
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 27f
	add x17, x0, #0
	ldr x12, [x0, #192]
	ldr x3, [x0, #216]
	add x12, x12, x3
	add x12, x12, #0
	add x3, x3, #384
	str x3, [x0, #216]
	ldr x2, [x0, #128]
	movz x9, #384, lsl #0
	cbnz x9, 29f
	b 210f
29:
211:
	ldrb w0, [x12, #0]
	strb w0, [x2, #0]
	add x12, x12, #1
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 211b
210:
	add x0, x17, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
212:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 212b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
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
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	ldr x5, [x16, #0]
	lsr x5, x5, #1
	add x16, x16, #8
	sub x14, x12, #1
216:
	ldr x3, [x16, #0]
	orr x5, x5, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 216b
	movz x7, #0, lsl #0
	sub x8, x7, #1
	movz x4, #1, lsl #0
	subs x3, x5, x4
	csel x9, x8, x7, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x0, #256
	ldr x3, [x16, #0]
	orr x3, x3, x4
	ldr x4, [x17, #0]
	subs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x12, #1
217:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 217b
	csel x15, x7, x8, hs
	and x9, x9, x15
	str x9, [x0, #0]
	cbz x9, 218f
	b 219f
218:
	ldr x1, [x0, #128]
	ldrb w3, [x1, #0]
	movz x4, #127, lsl #0
	and x3, x3, x4
	strb w3, [x1, #0]
	ldrb w3, [x1, #383]
	movz x4, #2, lsl #0
	orr x3, x3, x4
	strb w3, [x1, #383]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
220:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 220b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
221:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 222f
	b 223f
222:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
223:
	cbnz x2, 221b
219:
	mov v31.d[0], x30
	bl {vg_rsa_mul_5_1_4}
	umov x30, v31.d[0]
	ldr x2, [x0, #120]
	ldr x3, [x0, #48]
	lsl x3, x3, #3
	add x2, x2, x3
	str x19, [x2, #0]
	str x30, [x2, #8]
	add x19, x0, #0
	ldr x1, [x0, #48]
	add x1, x1, #2
	movz x4, #28, lsl #0
	mul x1, x1, x4
	add x1, x1, #32
	bl {vg_dsa_miller_rabin_round}
	add w3, w0, #0
	add x0, x19, #0
	movz x4, #0, lsl #0
	sub x3, x4, x3
	str x3, [x0, #184]
	ldr x2, [x0, #120]
	ldr x3, [x0, #48]
	lsl x3, x3, #3
	add x2, x2, x3
	ldr x30, [x2, #8]
	ldr x19, [x2, #0]
	ldr x3, [x0, #184]
	cbz x3, 224f
	ldr x3, [x0, #160]
	add x3, x3, #1
	str x3, [x0, #160]
	ldr x4, [x0, #0]
	movz x5, #1, lsl #0
	and x4, x4, x5
	ldr x5, [x0, #168]
	add x4, x4, x5
	str x4, [x0, #168]
	movz x9, #4, lsl #0
	movz x10, #1, lsl #0
	movz x5, #17, lsl #0
	subs x6, x3, x5
	csel x13, x10, x9, hs
	ldr x5, [x0, #152]
	subs x6, x4, x5
	csel x13, x13, x9, hs
	str x13, [x0, #248]
	b 225f
224:
	movz x3, #3, lsl #0
	str x3, [x0, #248]
225:
	b 28f
27:
	movz x3, #0, lsl #0
	str x3, [x0, #248]
28:
	ldr x3, [x0, #248]
	sub x3, x3, #4
	cbz x3, 26b
25:
	ldr x3, [x0, #216]
	ldr x4, [sp, #136]
	str x3, [x4, #0]
	ldr x0, [x0, #248]
	lsr x3, x0, #1
	sub x0, x0, x3
	add sp, sp, #272
	ret
	.p2align 6

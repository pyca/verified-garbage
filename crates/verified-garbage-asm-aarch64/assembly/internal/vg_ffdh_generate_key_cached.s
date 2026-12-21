// The functions of `src/internal/vg_ffdh_generate_key_cached.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_cached:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	ldr x8, [sp, #24]
	ldr x9, [sp, #40]
	str x0, [x8, #184]
	str x2, [x8, #192]
	str x4, [x8, #136]
	str x5, [x8, #152]
	str x6, [x8, #144]
	str x7, [x8, #200]
	str x9, [x8, #128]
	add x0, x8, #0
	ldr x10, [x9, #0]
	ldr x11, [x9, #8]
	ldr x12, [x9, #16]
	str x10, [x0, #160]
	str x11, [x0, #168]
	str x12, [x0, #176]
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
	ldr x16, [x0, #128]
	add x16, x16, #24
	ldr x17, [x0, #64]
	ldr x12, [x0, #48]
	add x14, x12, #0
20:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 20b
	ldr x17, [x0, #96]
	ldr x12, [x0, #48]
	add x14, x12, #0
21:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 21b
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
	ldr x3, [x0, #160]
	sub x3, x3, #1
	movz x4, #7, lsl #0
	and x3, x3, x4
	sub x3, x4, x3
	movz x12, #255, lsl #0
	cbz x3, 22f
23:
	lsr x12, x12, #1
	sub x3, x3, #1
	cbnz x3, 23b
22:
	str x12, [x0, #248]
	ldr x10, [x0, #144]
	ldr x11, [x0, #168]
	sub x11, x10, x11
	ldr x2, [x0, #184]
	ldr x1, [x0, #200]
	movz x13, #255, lsl #0
	movz x7, #0, lsl #0
	movz x10, #0, lsl #0
	ldr x14, [x0, #144]
24:
	ldrb w4, [x1, #0]
	subs x5, x10, x11
	csel x6, x13, x7, hs
	eor x5, x10, x11
	movz x8, #1, lsl #0
	subs x5, x5, x8
	csel x6, x6, x12, hs
	and x4, x4, x6
	strb w4, [x2, #0]
	add x1, x1, #1
	add x2, x2, #1
	add x10, x10, #1
	sub x14, x14, #1
	cbnz x14, 24b
	ldr x1, [x0, #184]
	ldr x2, [x0, #144]
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x3, #0, lsl #0
	movz x6, #7, lsl #0
25:
	sub x2, x2, #1
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	and x5, x2, x6
	cbz x5, 26f
	b 27f
26:
	add x5, x8, x2
	str x3, [x5, #0]
	movz x3, #0, lsl #0
27:
	cbnz x2, 25b
	ldr x8, [x0, #72]
	ldr x12, [x0, #48]
	movz x9, #0, lsl #0
28:
	ldr x3, [x8, #0]
	orr x9, x9, x3
	add x8, x8, #8
	sub x12, x12, #1
	cbnz x12, 28b
	movz x3, #0, lsl #0
	movz x4, #1, lsl #0
	subs x9, x9, x3
	csel x9, x3, x4, eq
	str x9, [x0, #224]
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	ldr x3, [x0, #152]
	lsl x4, x2, #1
	sub x3, x3, x4
	cbz x3, 29f
	add x1, x1, x4
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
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
	ldr x12, [x0, #48]
	ldr x16, [x0, #64]
	ldr x17, [x0, #104]
	add x14, x12, #0
214:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x8, [x0, #104]
	ldr x3, [x8, #0]
	sub x3, x3, #1
	str x3, [x8, #0]
210:
	ldr x16, [x0, #72]
	ldr x17, [x0, #104]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
215:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 215b
	movz x4, #1, lsl #0
	csel x9, x7, x4, hs
	ldr x3, [x0, #224]
	and x9, x9, x3
	cbz x9, 216f
	ldr x12, [x0, #48]
	movz x9, #1, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #120]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
218:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 218b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_4_7}
	umov x30, v31.d[0]
	ldr x3, [x0, #176]
	str x3, [x0, #208]
	ldr x3, [x0, #128]
	ldr x4, [x0, #48]
	lsl x4, x4, #4
	add x3, x3, x4
	add x3, x3, #24
	str x3, [x0, #240]
219:
	mov v31.d[0], x30
	bl {vg_rsa_square_6_6}
	umov x30, v31.d[0]
	ldr x1, [x0, #184]
	ldr x2, [x0, #144]
	ldr x9, [x0, #208]
	sub x9, x9, #1
	ldr x4, [x0, #176]
	ldr x5, [x0, #160]
	movz x16, #0, lsl #0
	sub x8, x9, x5
	lsr x8, x8, #63
	cbnz x8, 220f
	movz x11, #0, lsl #0
	b 221f
220:
	lsr x8, x9, #3
	sub x8, x2, x8
	sub x8, x8, #1
	add x8, x1, x8
	ldrb w11, [x8, #0]
	movz x10, #7, lsl #0
	and x10, x9, x10
	cbz x10, 222f
223:
	lsr x11, x11, #1
	sub x10, x10, #1
	cbnz x10, 223b
222:
	movz x10, #1, lsl #0
	and x11, x11, x10
221:
	orr x16, x16, x11
	add x9, x9, x4
	sub x8, x9, x5
	lsr x8, x8, #63
	cbnz x8, 224f
	movz x11, #0, lsl #0
	b 225f
224:
	lsr x8, x9, #3
	sub x8, x2, x8
	sub x8, x8, #1
	add x8, x1, x8
	ldrb w11, [x8, #0]
	movz x10, #7, lsl #0
	and x10, x9, x10
	cbz x10, 226f
227:
	lsr x11, x11, #1
	sub x10, x10, #1
	cbnz x10, 227b
226:
	movz x10, #1, lsl #0
	and x11, x11, x10
225:
	lsl x11, x11, #1
	orr x16, x16, x11
	add x9, x9, x4
	sub x8, x9, x5
	lsr x8, x8, #63
	cbnz x8, 228f
	movz x11, #0, lsl #0
	b 229f
228:
	lsr x8, x9, #3
	sub x8, x2, x8
	sub x8, x8, #1
	add x8, x1, x8
	ldrb w11, [x8, #0]
	movz x10, #7, lsl #0
	and x10, x9, x10
	cbz x10, 230f
231:
	lsr x11, x11, #1
	sub x10, x10, #1
	cbnz x10, 231b
230:
	movz x10, #1, lsl #0
	and x11, x11, x10
229:
	lsl x11, x11, #2
	orr x16, x16, x11
	add x9, x9, x4
	sub x8, x9, x5
	lsr x8, x8, #63
	cbnz x8, 232f
	movz x11, #0, lsl #0
	b 233f
232:
	lsr x8, x9, #3
	sub x8, x2, x8
	sub x8, x8, #1
	add x8, x1, x8
	ldrb w11, [x8, #0]
	movz x10, #7, lsl #0
	and x10, x9, x10
	cbz x10, 234f
235:
	lsr x11, x11, #1
	sub x10, x10, #1
	cbnz x10, 235b
234:
	movz x10, #1, lsl #0
	and x11, x11, x10
233:
	lsl x11, x11, #3
	orr x16, x16, x11
	add x9, x9, x4
	sub x8, x9, x5
	lsr x8, x8, #63
	cbnz x8, 236f
	movz x11, #0, lsl #0
	b 237f
236:
	lsr x8, x9, #3
	sub x8, x2, x8
	sub x8, x8, #1
	add x8, x1, x8
	ldrb w11, [x8, #0]
	movz x10, #7, lsl #0
	and x10, x9, x10
	cbz x10, 238f
239:
	lsr x11, x11, #1
	sub x10, x10, #1
	cbnz x10, 239b
238:
	movz x10, #1, lsl #0
	and x11, x11, x10
237:
	lsl x11, x11, #4
	orr x16, x16, x11
	add x9, x9, x4
	str x16, [x0, #216]
	ldr x12, [x0, #48]
	movz x9, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x8, [x0, #104]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
240:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 240b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x9, [x0, #240]
	ldr x10, [x0, #216]
	movz x11, #0, lsl #0
241:
	ldr x8, [x0, #104]
	ldr x12, [x0, #48]
	eor x3, x10, x11
	movz x7, #0, lsl #0
	subs x3, x3, x7
	sub x6, x7, #1
	csel x6, x6, x7, eq
242:
	ldr x3, [x9, #0]
	ldr x4, [x8, #0]
	and x3, x3, x6
	orr x4, x4, x3
	str x4, [x8, #0]
	add x9, x9, #8
	add x8, x8, #8
	sub x12, x12, #1
	cbnz x12, 242b
	add x11, x11, #1
	sub x3, x11, #32
	cbnz x3, 241b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_5}
	umov x30, v31.d[0]
	ldr x3, [x0, #208]
	sub x3, x3, #1
	str x3, [x0, #208]
	cbnz x3, 219b
	mov v31.d[0], x30
	bl {vg_rsa_mul_6_6_7}
	umov x30, v31.d[0]
	ldr x16, [x0, #120]
	ldr x17, [x0, #112]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
243:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 243b
	movz x4, #1, lsl #0
	csel x9, x7, x4, hs
	str x9, [x0, #224]
	ldr x12, [x0, #48]
	ldr x16, [x0, #112]
	ldr x17, [x0, #72]
	add x14, x12, #0
244:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 244b
	ldr x8, [x0, #72]
	ldr x3, [x8, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x8, #0]
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
245:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 245b
	movz x4, #1, lsl #0
	csel x9, x7, x4, hs
	ldr x3, [x0, #224]
	and x9, x9, x3
	str x9, [x0, #224]
	ldr x1, [x0, #184]
	ldr x2, [x0, #144]
	ldr x3, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, x3
246:
	ldrb w3, [x1, #0]
	and x3, x3, x15
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 246b
	ldr x8, [x0, #112]
	ldr x1, [x0, #192]
	ldr x9, [x0, #144]
	add x1, x1, x9
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
247:
	and x5, x2, x6
	cbz x5, 248f
	b 249f
248:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
249:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 247b
	ldr x9, [x0, #224]
	movz x0, #3, lsl #0
	lsl x9, x9, #1
	sub x0, x0, x9
	b 217f
216:
	ldr x1, [x0, #184]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
250:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 250b
	ldr x1, [x0, #192]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
251:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 251b
	movz x0, #2, lsl #0
217:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

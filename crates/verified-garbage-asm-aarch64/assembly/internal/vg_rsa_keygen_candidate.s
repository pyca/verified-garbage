// The functions of `src/internal/vg_rsa_keygen_candidate.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_candidate:
	ldr x8, [sp, #8]
	str x0, [x8, #128]
	str x1, [x8, #144]
	str x2, [x8, #136]
	str x3, [x8, #152]
	str x4, [x8, #160]
	str x5, [x8, #168]
	str x6, [x8, #184]
	str x7, [x8, #192]
	ldr x9, [sp, #0]
	str x9, [x8, #200]
	add x0, x8, #0
	ldr x1, [x0, #128]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
20:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 20b
	ldr x3, [x0, #200]
	ldr x4, [x0, #144]
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 21f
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
23:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 23b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #192]
	ldr x2, [x0, #144]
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	orr x3, x3, x4
	str x3, [x16, #0]
	lsl x5, x12, #3
	add x5, x16, x5
	sub x5, x5, #8
	ldr x3, [x5, #0]
	movz x4, #49152, lsl #48
	orr x3, x3, x4
	str x3, [x5, #0]
	ldr x3, [x0, #144]
	str x3, [x0, #216]
	ldr x3, [x0, #184]
	movz x15, #0, lsl #0
	cbz x3, 27f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
28:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 28b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #168]
	ldr x2, [x0, #184]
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
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
212:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 212b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	str x15, [x0, #208]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	add x17, x0, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x0
	add x8, x8, #256
213:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 213b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	ldr x15, [x0, #208]
	add x14, x12, #0
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
214:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	ldr x12, [x0, #48]
	movz x9, #4096, lsl #16
	sub x13, x12, #2
	ldr x8, [x0, #112]
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
215:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 215b
	lsl x16, x13, #3
	add x16, x8, x16
	str x9, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
216:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 216b
	sub x4, x7, #1
	csel x15, x4, x7, hs
27:
	cbnz x15, 217f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x9, x11, #0
	add x9, x9, x9
	add x9, x9, x9
	add x9, x9, x11
	add x9, x9, x9
	add x9, x9, x11
	add x9, x9, x0
	add x9, x9, #256
	add x4, x30, #0
	bl {vg_prime_table_write}
	add x30, x4, #0
	movz x3, #128, lsl #0
	movz x4, #256, lsl #0
	movz x5, #17, lsl #0
	subs x6, x12, x5
	csel x10, x4, x3, hs
	movz x1, #0, lsl #0
	movz x7, #0, lsl #0
	sub x8, x7, #1
219:
	ldr x17, [x9, #0]
	add x9, x9, #8
	add x3, x17, #0
	movz x4, #65535, lsl #0
	and x3, x3, x4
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
	add x13, x3, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x14, x12, #0
	movz x2, #0, lsl #0
220:
	ldr x5, [x16, #0]
	add w4, w5, #0
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	lsr x4, x5, #32
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 220b
	movz x4, #1, lsl #0
	subs x3, x2, x4
	csel x5, x7, x8, hs
	eor x3, x2, x13
	subs x3, x3, x4
	csel x6, x7, x8, hs
	orr x5, x5, x6
	orr x1, x1, x5
	lsr x3, x17, #16
	movz x4, #65535, lsl #0
	and x3, x3, x4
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
	add x13, x3, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x14, x12, #0
	movz x2, #0, lsl #0
221:
	ldr x5, [x16, #0]
	add w4, w5, #0
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	lsr x4, x5, #32
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 221b
	movz x4, #1, lsl #0
	subs x3, x2, x4
	csel x5, x7, x8, hs
	eor x3, x2, x13
	subs x3, x3, x4
	csel x6, x7, x8, hs
	orr x5, x5, x6
	orr x1, x1, x5
	lsr x3, x17, #32
	movz x4, #65535, lsl #0
	and x3, x3, x4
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
	add x13, x3, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x14, x12, #0
	movz x2, #0, lsl #0
222:
	ldr x5, [x16, #0]
	add w4, w5, #0
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	lsr x4, x5, #32
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 222b
	movz x4, #1, lsl #0
	subs x3, x2, x4
	csel x5, x7, x8, hs
	eor x3, x2, x13
	subs x3, x3, x4
	csel x6, x7, x8, hs
	orr x5, x5, x6
	orr x1, x1, x5
	lsr x3, x17, #48
	movz x4, #65535, lsl #0
	and x3, x3, x4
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
	add x13, x3, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x14, x12, #0
	movz x2, #0, lsl #0
223:
	ldr x5, [x16, #0]
	add w4, w5, #0
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	lsr x4, x5, #32
	add x4, x4, x2
	mul w6, w4, w15
	mul x6, x6, x13
	add x6, x6, x4
	lsr x2, x6, #32
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 223b
	movz x4, #1, lsl #0
	subs x3, x2, x4
	csel x5, x7, x8, hs
	eor x3, x2, x13
	subs x3, x3, x4
	csel x6, x7, x8, hs
	orr x5, x5, x6
	orr x1, x1, x5
	sub x10, x10, #1
	cbnz x10, 219b
	cbnz x1, 224f
	ldr x1, [x0, #152]
	ldr x2, [x0, #160]
	movz x3, #0, lsl #0
226:
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 226b
	str x3, [x0, #8]
	movz x4, #1, lsl #0
	and x5, x3, x4
	cbz x5, 227f
	sub x5, x3, #1
	cbz x5, 228f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
229:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 229b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	eor x3, x3, x4
	str x3, [x16, #0]
	lsl x5, x12, #3
	add x10, x16, x5
	add x14, x12, #0
	ldr x13, [x0, #8]
	movz x3, #0, lsl #0
	movz x7, #0, lsl #0
	sub x8, x7, #1
230:
	sub x10, x10, #8
	ldr x2, [x10, #0]
	movz x9, #64, lsl #0
231:
	adds x2, x2, x2
	adcs x3, x3, x3
	adc x4, x7, x7
	subs x5, x3, x13
	csel x6, x8, x7, hs
	sub x4, x7, x4
	orr x6, x6, x4
	eor x5, x5, x3
	and x5, x5, x6
	eor x3, x3, x5
	sub x9, x9, #1
	cbnz x9, 231b
	sub x14, x14, #1
	cbnz x14, 230b
	movz x9, #128, lsl #0
232:
	movz x4, #1, lsl #0
	and x4, x3, x4
	sub x4, x7, x4
	subs x5, x3, x13
	csel x6, x7, x8, hs
	eor x5, x5, x6
	sub x5, x5, x6
	eor x10, x3, x13
	and x10, x10, x6
	eor x10, x10, x13
	eor x5, x5, x3
	and x5, x5, x4
	eor x3, x3, x5
	eor x10, x10, x13
	and x10, x10, x4
	eor x13, x13, x10
	lsr x3, x3, #1
	sub x9, x9, #1
	cbnz x9, 232b
	str x13, [x0, #8]
228:
227:
	ldr x3, [x0, #8]
	sub x3, x3, #1
	cbnz x3, 233f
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
235:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 235b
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
	cbz x3, 236f
	mov v30.d[1], x30
	bl {vg_mont_r2}
	umov x30, v30.d[1]
	b 237f
236:
	mov v30.d[1], x30
	bl {vg_mont_r2_start}
	umov x30, v30.d[1]
	movz x13, #6, lsl #0
	str x13, [x0, #208]
238:
	mov v31.d[0], x30
	bl {vg_rsa_square_4_4}
	umov x30, v31.d[0]
	ldr x13, [x0, #208]
	sub x13, x13, #1
	str x13, [x0, #208]
	cbnz x13, 238b
237:
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #120]
	ldr x10, [x0, #64]
	ldr x11, [x0, #96]
	ldr x5, [x0, #112]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x16
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x11
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
239:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 239b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	sub x15, x7, #1
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x11
	add x17, x17, x0
	add x17, x17, #256
	add x8, x11, #0
	add x8, x8, x8
	add x8, x8, x8
	add x8, x8, x11
	add x8, x8, x8
	add x8, x8, x0
	add x8, x8, #256
240:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 240b
	ldr x12, [x0, #48]
	movz x5, #27, lsl #0
	movz x4, #5, lsl #0
	subs x3, x12, x4
	movz x6, #8, lsl #0
	csel x5, x6, x5, hs
	movz x4, #6, lsl #0
	subs x3, x12, x4
	movz x6, #7, lsl #0
	csel x5, x6, x5, hs
	movz x4, #7, lsl #0
	subs x3, x12, x4
	movz x6, #6, lsl #0
	csel x5, x6, x5, hs
	movz x4, #8, lsl #0
	subs x3, x12, x4
	movz x6, #5, lsl #0
	csel x5, x6, x5, hs
	movz x4, #22, lsl #0
	subs x3, x12, x4
	movz x6, #4, lsl #0
	csel x5, x6, x5, hs
	movz x4, #59, lsl #0
	subs x3, x12, x4
	movz x6, #3, lsl #0
	csel x5, x6, x5, hs
	str x5, [x0, #152]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	ldr x5, [x16, #0]
	movz x4, #1, lsl #0
	eor x5, x5, x4
	add x16, x16, #8
	sub x14, x12, #1
	movz x7, #0, lsl #0
	sub x8, x7, #1
241:
	ldr x3, [x16, #0]
	subs x6, x5, x4
	csel x6, x7, x8, hs
	and x3, x3, x6
	orr x5, x5, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 241b
	add x10, x11, #0
	add x10, x10, x10
	add x10, x10, x11
	add x10, x10, x10
	add x10, x10, x10
	add x10, x10, x11
	add x10, x10, x10
	add x10, x10, x11
	add x10, x10, x0
	add x10, x10, #256
	sub x6, x7, x5
	and x6, x6, x5
	lsl x9, x12, #3
	add x9, x10, x9
	str x6, [x9, #0]
	add x15, x8, #0
	add x17, x10, #0
	add x16, x0, #256
	ldr x5, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
242:
	ldr x3, [x16, #0]
	lsl x4, x3, #63
	lsr x6, x5, #1
	orr x6, x6, x4
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x5, x3, #0
	sub x14, x14, #1
	cbnz x14, 242b
	lsr x6, x5, #1
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	movz x4, #56797, lsl #0
	movk x4, #56797, lsl #16
	movk x4, #56797, lsl #32
	movk x4, #56797, lsl #48
	ldr x3, [x9, #0]
	and x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	csel x15, x8, x7, hs
	add x16, x10, #0
	add x17, x10, #0
	ldr x5, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
243:
	ldr x3, [x16, #0]
	lsl x4, x3, #63
	lsr x6, x5, #1
	orr x6, x6, x4
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x5, x3, #0
	sub x14, x14, #1
	cbnz x14, 243b
	lsr x6, x5, #1
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	movz x4, #39321, lsl #0
	movk x4, #39321, lsl #16
	movk x4, #39321, lsl #32
	movk x4, #39321, lsl #48
	ldr x3, [x9, #0]
	and x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	csel x15, x8, x7, hs
	add x16, x10, #0
	add x17, x10, #0
	ldr x5, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
244:
	ldr x3, [x16, #0]
	lsl x4, x3, #63
	lsr x6, x5, #1
	orr x6, x6, x4
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x5, x3, #0
	sub x14, x14, #1
	cbnz x14, 244b
	lsr x6, x5, #1
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	movz x4, #4369, lsl #0
	movk x4, #4369, lsl #16
	movk x4, #4369, lsl #32
	movk x4, #4369, lsl #48
	ldr x3, [x9, #0]
	and x3, x3, x4
	movz x4, #1, lsl #0
	subs x3, x3, x4
	csel x15, x8, x7, hs
	add x16, x10, #0
	add x17, x10, #0
	ldr x5, [x16, #0]
	add x16, x16, #8
	sub x14, x12, #1
245:
	ldr x3, [x16, #0]
	lsl x4, x3, #63
	lsr x6, x5, #1
	orr x6, x6, x4
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x5, x3, #0
	sub x14, x14, #1
	cbnz x14, 245b
	lsr x6, x5, #1
	eor x6, x6, x5
	and x6, x6, x15
	eor x6, x6, x5
	str x6, [x17, #0]
	movz x3, #1, lsl #0
	str x3, [x0, #160]
	movz x3, #0, lsl #0
	str x3, [x0, #168]
246:
	ldr x3, [x0, #200]
	ldr x4, [x0, #216]
	sub x3, x3, x4
	ldr x4, [x0, #144]
	subs x3, x3, x4
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	csel x5, x4, x7, hs
	cbz x5, 247f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
249:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 249b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #192]
	ldr x3, [x0, #216]
	add x1, x1, x3
	ldr x2, [x0, #144]
	add x3, x3, x2
	str x3, [x0, #216]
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	ldr x5, [x16, #0]
	lsr x5, x5, #1
	add x16, x16, #8
	sub x14, x12, #1
253:
	ldr x3, [x16, #0]
	orr x5, x5, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 253b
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
254:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 254b
	csel x15, x7, x8, hs
	and x9, x9, x15
	str x9, [x0, #0]
	eor x9, x9, x8
	add x16, x11, #0
	add x16, x16, x0
	add x16, x16, #256
	movz x4, #2, lsl #0
	and x4, x4, x9
	ldr x3, [x16, #0]
	orr x3, x3, x4
	str x3, [x16, #0]
	lsl x5, x12, #3
	add x16, x16, x5
	sub x16, x16, #8
	movz x4, #32768, lsl #48
	and x4, x4, x9
	eor x4, x4, x8
	ldr x3, [x16, #0]
	and x3, x3, x4
	str x3, [x16, #0]
	mov v30.d[1], x30
	ldr x8, [x0, #80]
	ldr x9, [x0, #96]
	ldr x10, [x0, #64]
	ldr x11, [x0, #72]
	ldr x5, [x0, #104]
	ldr x6, [x0, #88]
	ldr x12, [x0, #48]
	ldr x15, [x0, #56]
	movz x7, #0, lsl #0
	bl {vg_mont_mul_words}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x11, #0
	add x16, x16, x16
	add x16, x16, x16
	add x16, x16, x11
	add x16, x16, x0
	add x16, x16, #256
	add x17, x11, #0
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x17
	add x17, x17, x0
	add x17, x17, #256
	add x14, x12, #0
255:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 255b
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
	bl {vg_miller_rabin_round}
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
	cbz x3, 256f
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
	b 257f
256:
	movz x3, #3, lsl #0
	str x3, [x0, #248]
257:
	b 248f
247:
	movz x3, #0, lsl #0
	str x3, [x0, #248]
248:
	ldr x3, [x0, #248]
	sub x3, x3, #4
	cbz x3, 246b
	ldr x3, [x0, #248]
	cbz x3, 258f
	sub x3, x3, #1
	cbz x3, 260f
	ldr x3, [x0, #216]
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	movz x0, #3, lsl #0
	b 261f
260:
	ldr x3, [x0, #216]
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x9, [x0, #144]
	add x1, x1, x9
	ldr x15, [x0, #176]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
262:
	and x5, x2, x6
	cbz x5, 263f
	b 264f
263:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
264:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 262b
	movz x0, #1, lsl #0
261:
	b 259f
258:
	movz x3, #0, lsl #0
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	movz x0, #0, lsl #0
259:
	b 234f
233:
	ldr x3, [x0, #216]
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	movz x0, #3, lsl #0
234:
	b 225f
224:
	ldr x3, [x0, #216]
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	movz x0, #3, lsl #0
225:
	b 218f
217:
	ldr x3, [x0, #216]
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	movz x0, #2, lsl #0
218:
	b 22f
21:
	movz x3, #0, lsl #0
	ldr x2, [x0, #136]
	str x3, [x2, #0]
	movz x0, #0, lsl #0
22:
	ret
	.p2align 6

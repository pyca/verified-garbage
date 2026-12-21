// The functions of `src/internal/vg_rsa_keygen_key.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_key:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	ldr x8, [sp, #80]
	str x0, [x8, #128]
	str x1, [x8, #144]
	str x2, [x8, #136]
	str x4, [x8, #168]
	str x5, [x8, #184]
	str x6, [x8, #192]
	ldr x9, [sp, #16]
	str x9, [x8, #200]
	ldr x9, [sp, #32]
	str x9, [x8, #208]
	ldr x9, [sp, #48]
	str x9, [x8, #216]
	ldr x9, [sp, #64]
	str x9, [x8, #152]
	ldr x9, [sp, #72]
	str x9, [x8, #160]
	add x0, x8, #0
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
20:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 20b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x2, [x0, #184]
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
24:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 24b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #192]
	ldr x2, [x0, #184]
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
	ldr x1, [x0, #152]
	ldr x2, [x0, #160]
	movz x3, #0, lsl #0
28:
	lsl x3, x3, #8
	ldrb w4, [x1, #0]
	add x3, x3, x4
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 28b
	str x3, [x0, #240]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	add x17, x0, #256
	add x17, x17, x11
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	add x16, x0, #256
	add x17, x0, #256
	add x17, x17, x11
210:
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
	cbnz x14, 210b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
211:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 211b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	movz x17, #4, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
212:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 212b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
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
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	add x16, x0, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
214:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 214b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
215:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 215b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x8, #4, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
216:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 216b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
217:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 217b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #5, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
218:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 218b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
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
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	add x16, x0, #256
	add x16, x16, x11
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
220:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 220b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x4, x7, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
221:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 221b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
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
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x8, #5, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
222:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	and x4, x4, x15
	sbcs x3, x3, x4
	str x3, [x8, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x8, x8, #8
	sub x14, x14, #1
	cbnz x14, 222b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #10, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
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
	movz x9, #5, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	movz x8, #10, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x11, x16, #0
	lsr x12, x12, #1
	add x13, x12, #0
	movz x7, #0, lsl #0
224:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
225:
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
	cbnz x14, 225b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 224b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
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
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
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
	movz x8, #3, lsl #0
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
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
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
	lsl x6, x12, #6
230:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	orr x3, x3, x4
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x3, #1
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
231:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 231b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
232:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 232b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
233:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 233b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
234:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 234b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #8, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
235:
	ldr x3, [x16, #0]
	ldr x4, [x16, #8]
	extr x3, x4, x3, #1
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 235b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #10, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
236:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 236b
	sub x6, x6, #1
	cbnz x6, 230b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x3, #1
	add x14, x12, #0
	add x16, x0, #256
	add x16, x16, x11
	add x16, x16, x11
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
237:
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
	cbnz x14, 237b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
238:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 238b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #2, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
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
	str x15, [x0, #248]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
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
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #3, lsl #0
	str x3, [x16, #0]
	ldr x15, [x0, #248]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
241:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 241b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
242:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 242b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
243:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 243b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
244:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 244b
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
245:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 245b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x3, x12, #21
	cbz x3, 246f
	mov v30.d[1], x30
	bl {vg_rsa_keygen_inverse_bits}
	umov x30, v30.d[1]
	b 247f
246:
	mov v31.d[1], x30
	bl {vg_rsa_keygen_inverse}
	umov x30, v31.d[1]
	movi v31.2d, #0
247:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
248:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 248b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x15, [x0, #248]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
249:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 249b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #12, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
250:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 250b
	lsl x6, x12, #6
251:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
252:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 252b
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
253:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 253b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #3, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #8, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
254:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 254b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #12, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
255:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 255b
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 251b
	ldr x3, [x0, #240]
	cbz x3, 256f
	sub x3, x3, #1
	cbz x3, 258f
	ldr x3, [x0, #240]
	movz x4, #1, lsl #0
	and x3, x3, x4
	cbnz x3, 260f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #15, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
262:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 262b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #15, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x0, #240]
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
263:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 263b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
264:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 264b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
265:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 265b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
266:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 266b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x15, x4
	orr x3, x3, x4
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #11, lsl #0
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
	movz x16, #15, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #11, lsl #0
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
	movz x8, #12, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
269:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 269b
	lsl x6, x12, #6
270:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x16, #11, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
271:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 271b
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
272:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 272b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #8, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
273:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 273b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #12, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
274:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 274b
	movz x16, #11, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 270b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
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
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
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
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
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
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #3, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
278:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 278b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	add x10, x15, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x3, #1
	orr x15, x15, x10
	add x10, x15, #0
	movz x7, #0, lsl #0
	sub x4, x7, #1
	eor x15, x15, x4
	str x15, [x0, #248]
	add x15, x10, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
279:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 279b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
280:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 280b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
281:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 281b
	mov v30.d[1], x30
	bl {vg_rsa_keygen_inverse_start}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x3, x12, #21
	cbz x3, 282f
	mov v30.d[1], x30
	bl {vg_rsa_keygen_inverse_bits}
	umov x30, v30.d[1]
	b 283f
282:
	mov v31.d[1], x30
	bl {vg_rsa_keygen_inverse}
	umov x30, v31.d[1]
	movi v31.2d, #0
283:
	mov v30.d[1], x30
	bl {vg_rsa_keygen_gcd_is_one}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #13, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
284:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 284b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #13, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
285:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 285b
	b 261f
260:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #15, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
286:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 286b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #15, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x0, #240]
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #11, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
287:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 287b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #11, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
288:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 288b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #12, lsl #0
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
	lsl x6, x12, #6
290:
	movz x7, #0, lsl #0
	add x14, x12, #0
	adds x3, x7, x7
	movz x16, #11, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
291:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 291b
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x14, x12, #1
292:
	ldr x3, [x16, #0]
	adcs x3, x3, x3
	str x3, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 292b
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #15, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	movz x13, #8, lsl #0
	madd x13, x13, x11, x0
	add x13, x13, #256
293:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	str x3, [x13, #0]
	add x16, x16, #8
	add x17, x17, #8
	add x13, x13, #8
	sub x14, x14, #1
	cbnz x14, 293b
	ldr x3, [x16, #0]
	sbcs x3, x3, x7
	str x3, [x13, #0]
	sub x4, x7, #1
	csel x15, x4, x7, hs
	movz x16, #8, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #12, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #1
	movz x3, #1, lsl #0
	subs x3, x15, x3
294:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	csel x4, x3, x4, hs
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 294b
	movz x16, #11, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x4, x15
	orr x3, x3, x4
	str x3, [x16, #0]
	sub x6, x6, #1
	cbnz x6, 290b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
295:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 295b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #12, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	add x14, x12, #0
296:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 296b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #15, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
297:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 297b
	mov v30.d[1], x30
	bl {vg_rsa_keygen_inverse_start}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x3, x12, #21
	cbz x3, 298f
	mov v30.d[1], x30
	bl {vg_rsa_keygen_inverse_bits}
	umov x30, v30.d[1]
	b 299f
298:
	mov v31.d[1], x30
	bl {vg_rsa_keygen_inverse}
	umov x30, v31.d[1]
	movi v31.2d, #0
299:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2100:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2100b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #2, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2101:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2101b
	sub x4, x7, #1
	csel x15, x4, x7, hs
	str x15, [x0, #248]
	mov v30.d[1], x30
	bl {vg_rsa_keygen_gcd_is_one}
	umov x30, v30.d[1]
	ldr x3, [x0, #240]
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #7, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #12, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	ldr x1, [x0, #240]
	ldr x3, [x16, #0]
	sub x1, x1, x3
	ldr x3, [x17, #0]
	mul x3, x3, x1
	add x3, x3, #1
	mul x10, x3, x4
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #13, lsl #0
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
	movz x8, #13, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	str x10, [x8, #0]
	movz x9, #11, lsl #0
	madd x9, x9, x11, x0
	add x9, x9, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
2103:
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
	cbnz x14, 2103b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
261:
	b 259f
258:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2104:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2104b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #10, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2105:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2105b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x4, x7, hs
	str x15, [x0, #248]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #13, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2106:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2106b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #13, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
259:
	b 257f
256:
	movz x3, #0, lsl #0
	str x3, [x0, #248]
257:
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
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
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsr x3, x12, #1
	lsl x3, x3, #3
	add x16, x16, x3
	movz x3, #1, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	movz x16, #13, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2108:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2108b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x3, [x0, #248]
	and x15, x15, x3
	cbnz x15, 2109f
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	add x8, x8, x11
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2111:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2111b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	add x17, x0, #256
	add x17, x17, x11
	add x17, x17, x11
	add x14, x12, #0
2112:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2112b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2113:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2113b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #3, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x7, #0, lsl #0
	add x14, x12, #0
	subs x3, x7, x7
	add x16, x0, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2114:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2114b
	sub x4, x7, #1
	csel x15, x7, x4, hs
	add x10, x15, #0
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x3, #1
	orr x15, x15, x10
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2115:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2115b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
2116:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2116b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x14, x12, #0
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2117:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	and x3, x3, x15
	eor x4, x4, x3
	str x4, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2117b
	mov v30.d[1], x30
	bl {vg_rsa_keygen_inverse_start}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	lsr x12, x12, #1
	mov v31.d[1], x30
	bl {vg_rsa_keygen_inverse}
	umov x30, v31.d[1]
	movi v31.2d, #0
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
2118:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2118b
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
2119:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2119b
	add x12, x3, #0
	mov v30.d[1], x30
	bl {vg_rsa_keygen_gcd_is_one}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2120:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2120b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
2121:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2121b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2122:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2122b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #4, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x15, x4
	orr x3, x3, x4
	str x3, [x16, #0]
	mov v30.d[1], x30
	bl {vg_rsa_keygen_mod_d}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2124:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2124b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #3, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #6, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
2125:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2125b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #9, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2126:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2126b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #9, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
	add x14, x12, #0
2127:
	ldr x3, [x16, #0]
	str x3, [x17, #0]
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2127b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #14, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2128:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2128b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #14, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x3, #0, lsl #0
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x9, #0, lsl #0
	add x14, x12, #0
	movz x16, #5, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	movz x17, #14, lsl #0
	madd x17, x17, x11, x0
	add x17, x17, #256
2129:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	eor x3, x3, x4
	orr x9, x9, x3
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 2129b
	movz x7, #0, lsl #0
	movz x4, #1, lsl #0
	subs x3, x9, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #9, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x4, x15, x4
	orr x3, x3, x4
	str x3, [x16, #0]
	mov v30.d[1], x30
	bl {vg_rsa_keygen_mod_d}
	umov x30, v30.d[1]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #11, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
2130:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 2130b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x9, x0, #256
	add x9, x9, x11
	movz x8, #11, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	add x16, x0, #256
	add x11, x16, #0
	lsr x12, x12, #1
	add x13, x12, #0
	movz x7, #0, lsl #0
2131:
	ldr x1, [x11, #0]
	add x11, x11, #8
	add x16, x8, #0
	add x17, x9, #0
	add x14, x12, #0
	adds x2, x7, x7
2132:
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
	cbnz x14, 2132b
	adc x2, x2, x7
	ldr x3, [x16, #0]
	adds x3, x3, x2
	str x3, [x16, #0]
	ldr x3, [x16, #8]
	adc x3, x3, x7
	str x3, [x16, #8]
	add x8, x8, #8
	sub x13, x13, #1
	cbnz x13, 2131b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x16, #11, lsl #0
	madd x16, x16, x11, x0
	add x16, x16, #256
	lsl x3, x12, #3
	add x16, x16, x3
	sub x16, x16, #8
	ldr x3, [x16, #0]
	lsr x3, x3, #63
	movz x7, #0, lsl #0
	sub x10, x7, x3
	ldr x3, [x0, #248]
	and x10, x10, x3
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x7, x3
	and x10, x10, x15
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x16, x0, #256
	add x16, x16, x11
	movz x7, #0, lsl #0
	ldr x3, [x16, #0]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x7, x3
	and x10, x10, x15
	ldr x3, [x0, #240]
	movz x4, #1, lsl #0
	and x3, x3, x4
	sub x15, x7, x3
	and x10, x10, x15
	ldr x3, [x0, #240]
	movz x4, #3, lsl #0
	subs x3, x3, x4
	sub x4, x7, #1
	csel x15, x4, x7, hs
	and x10, x10, x15
	ldr x3, [x0, #240]
	lsr x3, x3, #33
	movz x4, #1, lsl #0
	subs x3, x3, x4
	sub x4, x7, #1
	csel x15, x7, x4, hs
	and x10, x10, x15
	str x10, [x0, #248]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #11, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #128]
	ldr x9, [x0, #144]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2133:
	and x5, x2, x6
	cbz x5, 2134f
	b 2135f
2134:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2135:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2133b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #13, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #136]
	ldr x9, [x0, #144]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2136:
	and x5, x2, x6
	cbz x5, 2137f
	b 2138f
2137:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2138:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2136b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #168]
	ldr x9, [x0, #184]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2139:
	and x5, x2, x6
	cbz x5, 2140f
	b 2141f
2140:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2141:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2139b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	add x8, x8, x11
	ldr x1, [x0, #192]
	ldr x9, [x0, #184]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2142:
	and x5, x2, x6
	cbz x5, 2143f
	b 2144f
2143:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2144:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2142b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #6, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #200]
	ldr x9, [x0, #184]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2145:
	and x5, x2, x6
	cbz x5, 2146f
	b 2147f
2146:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2147:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2145b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #3, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #208]
	ldr x9, [x0, #184]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2148:
	and x5, x2, x6
	cbz x5, 2149f
	b 2150f
2149:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2150:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2148b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	movz x8, #7, lsl #0
	madd x8, x8, x11, x0
	add x8, x8, #256
	ldr x1, [x0, #216]
	ldr x9, [x0, #184]
	add x1, x1, x9
	ldr x15, [x0, #248]
	movz x2, #0, lsl #0
	movz x6, #7, lsl #0
2151:
	and x5, x2, x6
	cbz x5, 2152f
	b 2153f
2152:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
2153:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 2151b
	ldr x3, [x0, #248]
	movz x4, #1, lsl #0
	and x0, x3, x4
	b 2110f
2109:
	ldr x1, [x0, #128]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
2154:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2154b
	ldr x1, [x0, #136]
	ldr x2, [x0, #144]
	movz x3, #0, lsl #0
2155:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2155b
	ldr x1, [x0, #168]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
2156:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2156b
	ldr x1, [x0, #192]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
2157:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2157b
	ldr x1, [x0, #200]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
2158:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2158b
	ldr x1, [x0, #208]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
2159:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2159b
	ldr x1, [x0, #216]
	ldr x2, [x0, #184]
	movz x3, #0, lsl #0
2160:
	strb w3, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
	cbnz x2, 2160b
	movz x0, #2, lsl #0
2110:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

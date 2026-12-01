// The functions of `src/internal/vg_dsa_generator_2048.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_generator_2048:
	sub sp, sp, #272
	str x19, [x0, #27840]
	str x20, [x0, #27848]
	str x21, [x0, #27856]
	str x22, [x0, #27864]
	str x23, [x0, #27872]
	str x24, [x0, #27880]
	str x25, [x0, #27888]
	str x26, [x0, #27896]
	str x27, [x0, #27904]
	str x28, [x0, #27912]
	str x30, [x0, #27920]
	umov x9, v8.d[0]
	str x9, [x0, #27928]
	umov x9, v9.d[0]
	str x9, [x0, #27936]
	umov x9, v10.d[0]
	str x9, [x0, #27944]
	umov x9, v11.d[0]
	str x9, [x0, #27952]
	umov x9, v12.d[0]
	str x9, [x0, #27960]
	umov x9, v13.d[0]
	str x9, [x0, #27968]
	umov x9, v14.d[0]
	str x9, [x0, #27976]
	umov x9, v15.d[0]
	str x9, [x0, #27984]
	str x0, [sp, #40]
	str x2, [sp, #88]
	str x3, [sp, #104]
	movz x4, #16384, lsl #0
	add x4, x0, x4
	str x4, [sp, #96]
	movz x4, #0, lsl #0
	str x4, [sp, #8]
	str x4, [sp, #24]
	str x4, [sp, #32]
	str x4, [sp, #48]
	str x4, [sp, #56]
	str x4, [sp, #64]
	str x4, [sp, #72]
	str x4, [sp, #80]
	str x4, [sp, #112]
	str x4, [sp, #120]
	str x4, [sp, #128]
	str x4, [sp, #136]
	str x4, [sp, #144]
	str x4, [sp, #208]
	movz x0, #0, lsl #0
	add x15, sp, #160
	str x0, [x15, #0]
20:
	ldr x3, [sp, #104]
	ldr x4, [sp, #160]
	sub x3, x3, x4
	movz x5, #256, lsl #0
	subs x3, x3, x5
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	csel x0, x5, x4, hs
	cbnz x0, 21f
	ldr x3, [sp, #88]
	ldr x4, [sp, #160]
	add x3, x3, x4
	movz x5, #256, lsl #0
	add x4, x4, x5
	add x15, sp, #168
	str x3, [x15, #0]
	add x15, sp, #160
	str x4, [x15, #0]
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
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #256, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #168]
	movz x4, #0, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #256, lsl #0
	str x3, [x0, #152]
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
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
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
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
27:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 27b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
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
	ldr x11, [x0, #224]
	add x16, x0, #256
	ldr x3, [x16, #0]
	sub x3, x3, #1
	str x3, [x16, #0]
	ldr x12, [x0, #48]
	ldr x16, [x0, #72]
	ldr x15, [x16, #0]
	lsr x15, x15, #1
	add x16, x16, #8
	sub x14, x12, #1
211:
	ldr x3, [x16, #0]
	orr x15, x15, x3
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 211b
	ldr x16, [x0, #72]
	ldr x17, [x0, #64]
	ldr x14, [x0, #48]
	movz x7, #0, lsl #0
	subs x3, x7, x7
212:
	ldr x3, [x16, #0]
	ldr x4, [x17, #0]
	sbcs x3, x3, x4
	add x16, x16, #8
	add x17, x17, #8
	sub x14, x14, #1
	cbnz x14, 212b
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x5, x3, x4, hs
	tst x15, x15
	movz x3, #0, lsl #0
	sub x4, x3, #1
	csel x3, x4, x3, ne
	and x3, x3, x5
	cbz x3, 213f
	ldr x0, [sp, #40]
	ldr x3, [sp, #168]
	str x3, [x0, #272]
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
	movz x3, #25472, lsl #0
	add x3, x0, x3
	str x3, [x0, #256]
	movz x3, #25856, lsl #0
	add x3, x0, x3
	str x3, [x0, #288]
	movz x3, #256, lsl #0
	str x3, [x0, #328]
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
215:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 215b
	ldr x5, [x0, #128]
	ldr x1, [x5, #128]
	ldr x2, [x5, #136]
	ldr x8, [x0, #64]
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
	ldr x3, [x0, #288]
	str x3, [x0, #144]
	ldr x3, [x0, #328]
	str x3, [x0, #152]
	movz x3, #26240, lsl #0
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
219:
	and x5, x2, x6
	cbz x5, 220f
	b 221f
220:
	add x5, x8, x2
	ldr x3, [x5, #0]
	and x3, x3, x15
221:
	sub x1, x1, #1
	strb w3, [x1, #0]
	lsr x3, x3, #8
	add x2, x2, #1
	sub x9, x9, #1
	cbnz x9, 219b
	ldr x0, [x0, #128]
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
	movz x4, #25472, lsl #0
	add x3, x3, x4
	str x3, [x0, #128]
	movz x3, #256, lsl #0
	str x3, [x0, #136]
	ldr x3, [sp, #40]
	movz x4, #26240, lsl #0
	add x3, x3, x4
	str x3, [x0, #144]
	movz x3, #256, lsl #0
	str x3, [x0, #152]
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	movz x7, #0, lsl #0
	add x16, x8, #0
	add x14, x12, #2
222:
	str x7, [x16, #0]
	add x16, x16, #8
	sub x14, x14, #1
	cbnz x14, 222b
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x0, #256
	ldr x1, [x0, #128]
	ldr x2, [x0, #136]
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
	ldr x12, [x0, #48]
	ldr x11, [x0, #224]
	add x8, x11, #0
	add x8, x8, x0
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
	add x8, x11, #0
	add x8, x8, x0
	add x8, x8, #256
	ldr x1, [x0, #144]
	ldr x2, [x0, #152]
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
	cbz x3, 232f
	movz x3, #1, lsl #0
	str x3, [sp, #152]
	b 233f
232:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
233:
	b 214f
213:
	movz x3, #3, lsl #0
	str x3, [sp, #152]
214:
	ldr x0, [sp, #152]
	sub x0, x0, #3
	b 22f
21:
	movz x0, #3, lsl #0
	add x15, sp, #152
	str x0, [x15, #0]
	movz x0, #1, lsl #0
22:
	cbz x0, 20b
	ldr x3, [sp, #152]
	sub x3, x3, #1
	cbz x3, 234f
	b 235f
234:
	ldr x12, [sp, #40]
	add x2, x12, #0
	movz x3, #25472, lsl #0
	add x12, x12, x3
	movz x3, #27008, lsl #0
	add x2, x2, x3
	movz x9, #256, lsl #0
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
	ldr x12, [sp, #40]
	add x2, x12, #0
	movz x3, #25408, lsl #0
	add x12, x12, x3
	movz x3, #27264, lsl #0
	add x2, x2, x3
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
	ldr x12, [sp, #40]
	add x2, x12, #0
	movz x3, #26240, lsl #0
	add x12, x12, x3
	movz x3, #27296, lsl #0
	add x2, x2, x3
	movz x9, #256, lsl #0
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
	ldr x0, [sp, #40]
	add x4, x0, #0
	movz x3, #27008, lsl #0
	add x0, x0, x3
	movz x3, #40960, lsl #0
	add x4, x4, x3
	movz x2, #256, lsl #0
	movz x3, #32, lsl #0
	bl {vg_dsa_generated_domain_check}
	cbz x0, 245f
	movz x3, #1, lsl #0
	str x3, [sp, #152]
	b 246f
245:
	movz x3, #2, lsl #0
	str x3, [sp, #152]
246:
235:
	ldr x3, [sp, #152]
	ldr x4, [sp, #160]
	lsl x4, x4, #2
	add x0, x3, x4
	ldr x9, [sp, #40]
	ldr x10, [x9, #27928]
	mov v8.d[0], x10
	ldr x10, [x9, #27936]
	mov v9.d[0], x10
	ldr x10, [x9, #27944]
	mov v10.d[0], x10
	ldr x10, [x9, #27952]
	mov v11.d[0], x10
	ldr x10, [x9, #27960]
	mov v12.d[0], x10
	ldr x10, [x9, #27968]
	mov v13.d[0], x10
	ldr x10, [x9, #27976]
	mov v14.d[0], x10
	ldr x10, [x9, #27984]
	mov v15.d[0], x10
	ldr x19, [x9, #27840]
	ldr x20, [x9, #27848]
	ldr x21, [x9, #27856]
	ldr x22, [x9, #27864]
	ldr x23, [x9, #27872]
	ldr x24, [x9, #27880]
	ldr x25, [x9, #27888]
	ldr x26, [x9, #27896]
	ldr x27, [x9, #27904]
	ldr x28, [x9, #27912]
	ldr x30, [x9, #27920]
	add sp, sp, #272
	ret
	.p2align 6

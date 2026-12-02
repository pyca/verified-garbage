// The functions of `src/internal/vg_aes_gcm_open_to_prepared_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_open_to_prepared_core:
	sub sp, sp, #48
	add x16, sp, #0
	ldr x17, [sp, #48]
	str x17, [x16, #0]
	ldr x17, [sp, #56]
	str x17, [x16, #8]
	ldr x17, [sp, #64]
	str x17, [x16, #16]
	ldr x17, [sp, #72]
	str x17, [x16, #24]
	add x17, x0, #256
	str x17, [x16, #32]
	sub sp, sp, #2608
	add x16, sp, #0
	ldr x17, [sp, #2608]
	str x17, [x16, #0]
	ldr x17, [sp, #2616]
	str x17, [x16, #8]
	ldr x17, [sp, #2624]
	str x17, [x16, #16]
	ldr x17, [sp, #2632]
	str x17, [x16, #24]
	add x17, sp, #48
	str x17, [x16, #32]
	ldr x9, [sp, #32]
	stp x20, x21, [x9, #136]
	stp x22, x23, [x9, #152]
	stp x24, x25, [x9, #168]
	stp x26, x27, [x9, #184]
	stp x28, x30, [x9, #200]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x19, #16
	add x21, x0, #0
	add x22, x1, #0
	str x4, [x19, #216]
	str x5, [x19, #224]
	str x6, [x19, #232]
	str x7, [x19, #240]
	add x23, x2, #0
	add x24, x3, #0
	add x26, x3, #0
	movz x27, #0, lsl #0
	ldr x10, [sp, #0]
	str x10, [x19, #320]
	ldr x10, [sp, #24]
	str x10, [x19, #248]
	add x28, x10, #0
	ldr x12, [sp, #16]
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 20f
	lsr x13, x28, #4
	cbz x13, 22f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 23f
22:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 24f
25:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 25b
24:
23:
	sub x9, x24, #12
	cbz x9, 26f
	movz x9, #0, lsl #0
	str x9, [x20, #0]
	str x9, [x20, #8]
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	movz x10, #15, lsl #0
	and x25, x24, x10
	bl {vg_ghash_neon}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 28f
	lsr x14, x13, #2
	cbz x14, 29f
	lsr x14, x13, #3
	cbz x14, 211f
212:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 212b
211:
	lsr x14, x13, #2
	cbz x14, 213f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
213:
	cbz x13, 214f
215:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 215b
214:
	b 210f
29:
216:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 216b
210:
28:
	cbz x25, 217f
	movz x3, #1, lsl #0
	b 218f
217:
	movz x3, #0, lsl #0
218:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	lsl x9, x27, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	movz x3, #1, lsl #0
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	b 27f
26:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
27:
	ldr w9, [x20, #0]
	ldr w10, [x20, #4]
	ldr w11, [x20, #8]
	ldr w12, [x20, #12]
	rev w12, w12
	add w12, w12, #1
	rev w12, w12
	str w9, [x20, #48]
	str w10, [x20, #52]
	str w11, [x20, #56]
	str w12, [x20, #60]
	movz x9, #0, lsl #0
	str x9, [x20, #16]
	str x9, [x20, #24]
	ldr x23, [x19, #216]
	ldr x24, [x19, #224]
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_neon}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 219f
	lsr x14, x13, #2
	cbz x14, 220f
	lsr x14, x13, #3
	cbz x14, 222f
223:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 223b
222:
	lsr x14, x13, #2
	cbz x14, 224f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
224:
	cbz x13, 225f
226:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 226b
225:
	b 221f
220:
227:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 227b
221:
219:
	ldr x9, [x19, #224]
	movz x10, #15, lsl #0
	and x25, x9, x10
	ldr x26, [x19, #240]
	movz x27, #0, lsl #0
	ldr x28, [x19, #232]
	cbz x26, 228f
	cbz x27, 230f
	movz x25, #0, lsl #0
230:
	b 229f
228:
	movz x25, #0, lsl #0
229:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 231f
	lsr x14, x13, #2
	cbz x14, 232f
	lsr x14, x13, #3
	cbz x14, 234f
235:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 235b
234:
	lsr x14, x13, #2
	cbz x14, 236f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
236:
	cbz x13, 237f
238:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 238b
237:
	b 233f
232:
239:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 239b
233:
231:
	cbz x25, 240f
	movz x3, #1, lsl #0
	b 241f
240:
	movz x3, #0, lsl #0
241:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 242f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 243f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 245f
	add x10, x9, #0
	b 246f
245:
	add x10, x24, #0
246:
	b 244f
243:
	add x10, x9, #0
244:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 247f
248:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 248b
247:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 249f
	movz x3, #0, lsl #0
	b 250f
249:
	movz x3, #1, lsl #0
250:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_neon}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_neon}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 251f
	lsr x14, x13, #2
	cbz x14, 252f
	lsr x14, x13, #3
	cbz x14, 254f
255:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 255b
254:
	lsr x14, x13, #2
	cbz x14, 256f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
256:
	cbz x13, 257f
258:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 258b
257:
	b 253f
252:
259:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 259b
253:
251:
242:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
	cbz x27, 260f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 261f
260:
	movz x9, #15, lsl #0
	and x25, x26, x9
261:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 262f
	lsr x14, x13, #2
	cbz x14, 263f
	lsr x14, x13, #3
	cbz x14, 265f
266:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 266b
265:
	lsr x14, x13, #2
	cbz x14, 267f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
267:
	cbz x13, 268f
269:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 269b
268:
	b 264f
263:
270:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 270b
264:
262:
	cbz x25, 271f
	movz x3, #1, lsl #0
	b 272f
271:
	movz x3, #0, lsl #0
272:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x27, #3
	rev x9, x9
	str x9, [x19, #104]
	movz x3, #1, lsl #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	ldr x9, [x20, #16]
	str x9, [x19, #112]
	ldr x9, [x20, #24]
	str x9, [x19, #120]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x19, #112
	movz x4, #1, lsl #0
	add x5, x19, #512
	umov x16, v8.d[0]
	blr x16
	ldr x28, [x19, #248]
	lsr x9, x28, #4
	cbz x9, 273f
	ldr x9, [x19, #112]
	ldr x10, [x19, #0]
	eor x9, x9, x10
	ldr x10, [x19, #120]
	ldr x11, [x19, #8]
	eor x10, x10, x11
	orr x9, x9, x10
	movz x11, #0, lsl #0
	sub x12, x11, #1
	adds x9, x9, x12
	adcs x10, x11, x11
	b 274f
273:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 275f
276:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 276b
275:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 277f
278:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 278b
277:
	ldr x9, [x19, #256]
	ldr x10, [x19, #272]
	eor x9, x9, x10
	ldr x10, [x19, #264]
	ldr x11, [x19, #280]
	eor x10, x10, x11
	orr x9, x9, x10
	movz x11, #0, lsl #0
	sub x12, x11, #1
	adds x9, x9, x12
	adcs x10, x11, x11
274:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 279f
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	movz x25, #0, lsl #0
	ldr x26, [x19, #320]
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	add x6, x26, #0
	add x26, x26, x9
	umov x16, v9.d[0]
	blr x16
	cbz x24, 281f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 282f
281:
	movz x4, #0, lsl #0
282:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	umov x16, v8.d[0]
	blr x16
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 283f
	lsr x14, x13, #2
	cbz x14, 284f
	lsr x14, x13, #3
	cbz x14, 286f
287:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 287b
286:
	lsr x14, x13, #2
	cbz x14, 288f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
288:
	cbz x13, 289f
290:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 290b
289:
	b 285f
284:
291:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 291b
285:
283:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 292f
	lsr x14, x13, #2
	cbz x14, 293f
	lsr x14, x13, #3
	cbz x14, 295f
296:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 296b
295:
	lsr x14, x13, #2
	cbz x14, 297f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
297:
	cbz x13, 298f
299:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 299b
298:
	b 294f
293:
2100:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2100b
294:
292:
	b 280f
279:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2101f
2102:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2102b
2101:
280:
	add x0, x27, #0
	b 21f
20:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2103f
2104:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2104b
2103:
21:
	ldp x20, x21, [x19, #136]
	ldp x22, x23, [x19, #152]
	ldp x24, x25, [x19, #168]
	ldp x26, x27, [x19, #184]
	ldp x28, x30, [x19, #200]
	ldr x19, [x19, #128]
	add sp, sp, #2608
	add sp, sp, #48
	ret
	.p2align 6

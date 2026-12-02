// The functions of `src/gcm.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_seal_gather_prepared_aes_sha3:
	ldr x9, [sp, #8]
	lsr x9, x9, #10
	cbnz x9, 20f
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [x16, #16]
	ldr x17, [sp, #40]
	str x17, [x16, #0]
	ldr x17, [sp, #48]
	str x17, [x16, #8]
	ldr x11, [sp, #32]
	cbz x7, 22f
23:
	ldr x12, [x6, #0]
	ldr x13, [x6, #8]
	add x6, x6, #16
	lsr x14, x13, #4
	cbz x14, 24f
25:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 25b
24:
	movz x15, #15, lsl #0
	and x13, x13, x15
	cbz x13, 26f
	lsr x14, x13, #3
	cbz x14, 27f
28:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 28b
27:
	lsr x14, x13, #2
	cbz x14, 29f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
29:
	cbz x13, 210f
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
210:
26:
	sub x7, x7, #1
	cbnz x7, 23b
22:
	movi v0.2d, #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	ldr x6, [sp, #32]
	add x7, x6, #0
	bl {vg_aes_gcm_seal_contiguous_prepared_aes_sha3}
	ldr x30, [sp, #16]
	add sp, sp, #32
21:
	ret
20:
	sub sp, sp, #1056
	add x16, sp, #0
	ldr x17, [sp, #1056]
	str x17, [x16, #0]
	ldr x17, [sp, #1064]
	str x17, [x16, #8]
	ldr x17, [sp, #1072]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x6, [x19, #336]
	str x7, [x19, #344]
	ldr x9, [sp, #0]
	str x9, [x19, #232]
	ldr x9, [sp, #8]
	str x9, [x19, #240]
	ldr x10, [sp, #16]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 212f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 214f
	lsr x14, x13, #2
	cbz x14, 215f
	lsr x14, x13, #3
	cbz x14, 217f
218:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 218b
217:
	lsr x14, x13, #2
	cbz x14, 219f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
219:
	cbz x13, 220f
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
220:
	b 216f
215:
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
216:
214:
	cbz x25, 223f
	movz x3, #1, lsl #0
	b 224f
223:
	movz x3, #0, lsl #0
224:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 213f
212:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
213:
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
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 225f
	lsr x14, x13, #2
	cbz x14, 226f
	lsr x14, x13, #3
	cbz x14, 228f
229:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 229b
228:
	lsr x14, x13, #2
	cbz x14, 230f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
230:
	cbz x13, 231f
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
231:
	b 227f
226:
233:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 233b
227:
225:
	ldr x25, [x19, #224]
	movz x9, #15, lsl #0
	and x25, x25, x9
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 234f
	lsr x14, x13, #2
	cbz x14, 235f
	lsr x14, x13, #3
	cbz x14, 237f
238:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 238b
237:
	lsr x14, x13, #2
	cbz x14, 239f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
239:
	cbz x13, 240f
241:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 241b
240:
	b 236f
235:
242:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 242b
236:
234:
	cbz x25, 243f
	movz x3, #1, lsl #0
	b 244f
243:
	movz x3, #0, lsl #0
244:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	ldr x27, [x19, #336]
	ldr x28, [x19, #344]
	ldr x26, [x19, #232]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	cbz x28, 245f
246:
	ldr x23, [x27, #0]
	ldr x24, [x27, #8]
	add x27, x27, #16
	cbz x25, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, #64
	add x11, x11, x25
	add x25, x25, x10
	movz x9, #15, lsl #0
	and x25, x25, x9
	cbz x10, 252f
253:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 253b
252:
247:
	add x9, x24, #256
	lsr x9, x9, #10
	cbz x9, 254f
	ldr x2, [x19, #352]
	sub x3, x26, x2
	lsr x3, x3, #4
	cbz x3, 255f
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	bl {vg_ghash_aes}
255:
	add x15, x23, #0
	add x23, x26, #0
	add x26, x24, #0
	add x0, x21, #0
	ldr q6, [x0, #240]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ushr v7.2d, v6.2d, #63
	shl v3.2d, v6.2d, #1
	ext v4.16b, v7.16b, v7.16b, #8
	eor v3.16b, v3.16b, v4.16b
	pmull v5.1q, v7.1d, v1.1d
	eor v24.16b, v3.16b, v5.16b
	ext v16.16b, v24.16b, v24.16b, #8
	pmull v5.1q, v24.1d, v24.1d
	pmull2 v3.1q, v24.2d, v24.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v25.16b, v5.16b, v7.16b
	ext v17.16b, v25.16b, v25.16b, #8
	pmull v5.1q, v25.1d, v24.1d
	pmull2 v3.1q, v25.2d, v24.2d
	pmull v4.1q, v25.1d, v16.1d
	pmull2 v7.1q, v25.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v26.16b, v5.16b, v7.16b
	ext v18.16b, v26.16b, v26.16b, #8
	pmull v5.1q, v25.1d, v25.1d
	pmull2 v3.1q, v25.2d, v25.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v27.16b, v5.16b, v7.16b
	ext v19.16b, v27.16b, v27.16b, #8
	pmull v5.1q, v26.1d, v25.1d
	pmull2 v3.1q, v26.2d, v25.2d
	pmull v4.1q, v26.1d, v17.1d
	pmull2 v7.1q, v26.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v28.16b, v5.16b, v7.16b
	ext v20.16b, v28.16b, v28.16b, #8
	pmull v5.1q, v26.1d, v26.1d
	pmull2 v3.1q, v26.2d, v26.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v29.16b, v5.16b, v7.16b
	ext v21.16b, v29.16b, v29.16b, #8
	pmull v5.1q, v27.1d, v26.1d
	pmull2 v3.1q, v27.2d, v26.2d
	pmull v4.1q, v27.1d, v18.1d
	pmull2 v7.1q, v27.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v30.16b, v5.16b, v7.16b
	ext v22.16b, v30.16b, v30.16b, #8
	pmull v5.1q, v27.1d, v27.1d
	pmull2 v3.1q, v27.2d, v27.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v31.16b, v5.16b, v7.16b
	ext v23.16b, v31.16b, v31.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	bl {vg_aes_gcm_seal_batches_aes_sha3}
	add x26, x9, #0
	add x23, x15, #0
	movz x10, #127, lsl #0
	and x24, x24, x10
	str x26, [x19, #352]
254:
	cbz x24, 256f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 257f
	cbz x24, 258f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 259f
258:
	movz x4, #0, lsl #0
259:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	cbz x10, 260f
261:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 261b
260:
257:
256:
	sub x28, x28, #1
	cbnz x28, 246b
245:
	ldr x23, [x19, #352]
	sub x24, x26, x23
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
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
	add x25, x24, #0
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 271f
	lsr x14, x13, #2
	cbz x14, 272f
	lsr x14, x13, #3
	cbz x14, 274f
275:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 275b
274:
	lsr x14, x13, #2
	cbz x14, 276f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
276:
	cbz x13, 277f
278:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 278b
277:
	b 273f
272:
279:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 279b
273:
271:
	cbz x25, 280f
	movz x3, #1, lsl #0
	b 281f
280:
	movz x3, #0, lsl #0
281:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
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
	bl {vg_ghash_aes}
	ldr x9, [x20, #16]
	str x9, [x19, #0]
	ldr x9, [x20, #24]
	str x9, [x19, #8]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x19, #0
	movz x4, #1, lsl #0
	add x5, x19, #512
	bl {vg_aes_ctr32_aes}
	ldr x28, [x19, #248]
	ldr x9, [x19, #0]
	str x9, [x28, #0]
	ldr x9, [x19, #8]
	str x9, [x28, #8]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #1056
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
	movz x0, #0, lsl #0
	sub sp, sp, #1056
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
282:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 282b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
	b 21b
	.p2align 6

vg_aes_gcm_seal_contiguous_prepared_aes_sha3:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub x10, x3, #12
	movz x9, #17, lsl #0
	subs x11, x5, x9
	csel x10, x9, x10, hs
	cbz x10, 20f
	sub sp, sp, #1056
	add x16, sp, #0
	ldr x17, [sp, #1056]
	str x17, [x16, #0]
	ldr x17, [sp, #1064]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x7, [x19, #336]
	ldr x9, [sp, #0]
	str x9, [x19, #240]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 22f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 24f
	lsr x14, x13, #2
	cbz x14, 25f
	lsr x14, x13, #3
	cbz x14, 27f
28:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 28b
27:
	lsr x14, x13, #2
	cbz x14, 29f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
29:
	cbz x13, 210f
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
210:
	b 26f
25:
212:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 212b
26:
24:
	cbz x25, 213f
	movz x3, #1, lsl #0
	b 214f
213:
	movz x3, #0, lsl #0
214:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 23f
22:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
23:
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
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 215f
	bl {vg_ghash_aes}
215:
	cbz x24, 216f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 217f
	lsr x14, x13, #2
	cbz x14, 218f
	lsr x14, x13, #3
	cbz x14, 220f
221:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 221b
220:
	lsr x14, x13, #2
	cbz x14, 222f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
222:
	cbz x13, 223f
224:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 224b
223:
	b 219f
218:
225:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 225b
219:
217:
	cbz x25, 226f
	movz x3, #1, lsl #0
	b 227f
226:
	movz x3, #0, lsl #0
227:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
216:
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	ldr x26, [x19, #336]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	add x9, x24, #256
	lsr x9, x9, #10
	cbz x9, 228f
	ldr x2, [x19, #352]
	sub x3, x26, x2
	lsr x3, x3, #4
	cbz x3, 229f
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	bl {vg_ghash_aes}
229:
	add x15, x23, #0
	add x23, x26, #0
	add x26, x24, #0
	ldr x5, [sp, #1072]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	bl {vg_aes_gcm_seal_batches_aes_sha3}
	add x26, x9, #0
	add x23, x15, #0
	movz x10, #127, lsl #0
	and x24, x24, x10
	str x26, [x19, #352]
228:
	cbz x24, 230f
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
	cbz x4, 231f
	bl {vg_aes_ctr32_to_aes}
231:
	cbz x24, 232f
	cbz x24, 233f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 234f
233:
	movz x4, #0, lsl #0
234:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 235f
	lsr x12, x24, #2
	cbnz x12, 237f
	cbz x10, 239f
240:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 240b
239:
	b 238f
237:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
238:
	b 236f
235:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
236:
232:
230:
	ldr x23, [x19, #352]
	sub x24, x26, x23
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 241f
	bl {vg_ghash_aes}
241:
	cbz x24, 242f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 243f
	lsr x14, x13, #2
	cbz x14, 244f
	lsr x14, x13, #3
	cbz x14, 246f
247:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 247b
246:
	lsr x14, x13, #2
	cbz x14, 248f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
248:
	cbz x13, 249f
250:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 250b
249:
	b 245f
244:
251:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 251b
245:
243:
	cbz x25, 252f
	movz x3, #1, lsl #0
	b 253f
252:
	movz x3, #0, lsl #0
253:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
242:
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	ldr x26, [x19, #240]
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 254f
	cbz x14, 256f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 257f
256:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
257:
	b 255f
254:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
255:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #1056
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
	movz x0, #0, lsl #0
	sub sp, sp, #1056
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
258:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 258b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
	b 21f
20:
	ldr x10, [sp, #0]
	add x10, x10, #31
	lsr x11, x10, #7
	cbz x11, 259f
	lsr x11, x10, #8
	cbz x11, 261f
	add x11, x10, #225
	lsr x11, x11, #10
	cbz x11, 263f
	sub sp, sp, #1056
	add x16, sp, #0
	ldr x17, [sp, #1056]
	str x17, [x16, #0]
	ldr x17, [sp, #1064]
	str x17, [x16, #8]
	ldr x17, [sp, #1072]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x19, #16
	add x21, x0, #0
	add x22, x1, #0
	str x5, [x19, #224]
	str x6, [x19, #232]
	str x7, [x19, #320]
	ldr x7, [sp, #0]
	str x7, [x19, #240]
	add x23, x2, #0
	ldr x28, [sp, #8]
	ldr x8, [sp, #16]
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	ldr q16, [x8, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 265f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 266f
	lsr x14, x13, #2
	cbz x14, 267f
	lsr x14, x13, #3
	cbz x14, 269f
270:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 270b
269:
	lsr x14, x13, #2
	cbz x14, 271f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
271:
	cbz x13, 272f
273:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 273b
272:
	b 268f
267:
274:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 274b
268:
266:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
265:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	lsr x9, x26, #7
	cbz x9, 275f
	ldr x5, [sp, #16]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	add x15, x23, #0
	ldr x23, [x19, #320]
	bl {vg_aes_gcm_seal_batches_aes_sha3}
	ldr x23, [x19, #232]
275:
	lsl x9, x26, #57
	cbz x9, 276f
	ldr x27, [x19, #320]
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x23, x23, x9
	add x27, x27, x9
	sub x24, x26, x9
	add x26, x27, #0
	movz x25, #0, lsl #0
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
	cbz x4, 278f
	bl {vg_aes_ctr32_to_aes}
278:
	cbz x24, 279f
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 280f
	cbz x14, 282f
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #208]
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
	b 283f
282:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	ldr q29, [x21, #192]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
283:
	b 281f
280:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ldr q29, [x21, #160]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
281:
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 284f
	lsr x12, x24, #2
	cbnz x12, 286f
	cbz x10, 288f
289:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 289b
288:
	b 287f
286:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
287:
	b 285f
284:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
285:
279:
	ldr x26, [x19, #240]
	add x23, x27, #0
	lsr x9, x26, #7
	lsl x9, x9, #7
	sub x24, x26, x9
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 290f
	lsr x9, x3, #1
	cbz x9, 291f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 292f
291:
	bl {vg_ghash_aes}
292:
290:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 293f
	lsr x9, x26, #4
	cbz x9, 294f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 295f
294:
	cbz x13, 296f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 297f
	lsr x14, x13, #2
	cbz x14, 298f
	lsr x14, x13, #3
	cbz x14, 2100f
2101:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2101b
2100:
	lsr x14, x13, #2
	cbz x14, 2102f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2102:
	cbz x13, 2103f
2104:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2104b
2103:
	b 299f
298:
2105:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2105b
299:
297:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
296:
295:
293:
	b 277f
276:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
277:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2106f
	cbz x14, 2108f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 2109f
2108:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2109:
	b 2107f
2106:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2107:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #1056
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
	movz x0, #0, lsl #0
	sub sp, sp, #1056
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
2110:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2110b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
	b 264f
263:
	sub sp, sp, #1056
	add x16, sp, #0
	ldr x17, [sp, #1056]
	str x17, [x16, #0]
	ldr x17, [sp, #1064]
	str x17, [x16, #8]
	ldr x17, [sp, #1072]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x19, #16
	add x21, x0, #0
	add x22, x1, #0
	str x5, [x19, #224]
	str x6, [x19, #232]
	str x7, [x19, #320]
	ldr x7, [sp, #0]
	str x7, [x19, #240]
	add x23, x2, #0
	ldr x28, [sp, #8]
	ldr x8, [sp, #16]
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	ldr q16, [x8, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2111f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2112f
	lsr x14, x13, #2
	cbz x14, 2113f
	lsr x14, x13, #3
	cbz x14, 2115f
2116:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2116b
2115:
	lsr x14, x13, #2
	cbz x14, 2117f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2117:
	cbz x13, 2118f
2119:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2119b
2118:
	b 2114f
2113:
2120:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2120b
2114:
2112:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2111:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	ldr x27, [x19, #320]
	add x24, x26, #0
	add x26, x27, #0
	movz x25, #0, lsl #0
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
	cbz x4, 2121f
	bl {vg_aes_ctr32_to_aes}
2121:
	cbz x24, 2122f
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2123f
	cbz x14, 2125f
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #208]
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
	b 2126f
2125:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	ldr q29, [x21, #192]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
2126:
	b 2124f
2123:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ldr q29, [x21, #160]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
2124:
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 2127f
	lsr x12, x24, #2
	cbnz x12, 2129f
	cbz x10, 2131f
2132:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 2132b
2131:
	b 2130f
2129:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
2130:
	b 2128f
2127:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
2128:
2122:
	ldr x26, [x19, #240]
	add x23, x27, #0
	add x24, x26, #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 2133f
	lsr x9, x3, #1
	cbz x9, 2134f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 2135f
2134:
	bl {vg_ghash_aes}
2135:
2133:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2136f
	lsr x9, x26, #4
	cbz x9, 2137f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2138f
2137:
	cbz x13, 2139f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2140f
	lsr x14, x13, #2
	cbz x14, 2141f
	lsr x14, x13, #3
	cbz x14, 2143f
2144:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2144b
2143:
	lsr x14, x13, #2
	cbz x14, 2145f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2145:
	cbz x13, 2146f
2147:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2147b
2146:
	b 2142f
2141:
2148:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2148b
2142:
2140:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2139:
2138:
2136:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2149f
	cbz x14, 2151f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 2152f
2151:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2152:
	b 2150f
2149:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2150:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #1056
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
	movz x0, #0, lsl #0
	sub sp, sp, #1056
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
2153:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2153b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
264:
	b 262f
261:
	sub sp, sp, #752
	add x9, sp, #0
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x21, x0, #0
	add x22, x1, #0
	add x23, x2, #0
	add x24, x5, #0
	ldr x26, [sp, #752]
	add x25, x26, #15
	lsr x25, x25, #4
	lsl x25, x25, #4
	movi v0.2d, #0
	str q0, [x19, #480]
	str q0, [x19, #496]
	str q0, [x19, #512]
	str q0, [x19, #528]
	str q0, [x19, #544]
	str q0, [x19, #560]
	str q0, [x19, #576]
	str q0, [x19, #592]
	str q0, [x19, #608]
	str q0, [x19, #624]
	str q0, [x19, #640]
	str q0, [x19, #656]
	str q0, [x19, #672]
	str q0, [x19, #688]
	str q0, [x19, #704]
	str q0, [x19, #720]
	str q0, [x19, #736]
	cbz x24, 2154f
	add x11, x19, #704
	sub x11, x11, x25
	add x12, x4, #0
	add x13, x24, #0
	lsr x14, x13, #2
	cbz x14, 2155f
	lsr x14, x13, #3
	cbz x14, 2157f
2158:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2158b
2157:
	lsr x14, x13, #2
	cbz x14, 2159f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2159:
	cbz x13, 2160f
2161:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2161b
2160:
	b 2156f
2155:
2162:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2162b
2156:
2154:
	sub x11, x26, #129
	lsr x11, x11, #63
	cbnz x11, 2163f
	sub x11, x26, #161
	lsr x11, x11, #63
	cbnz x11, 2165f
	add x27, x6, #0
	add x28, x7, #0
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	orr v7.16b, v31.16b, v31.16b
	movz w12, #2048, lsl #16
	mov v7.s[3], w12
	orr v16.16b, v31.16b, v31.16b
	movz w12, #2304, lsl #16
	mov v16.s[3], w12
	orr v17.16b, v31.16b, v31.16b
	movz w12, #2560, lsl #16
	mov v17.s[3], w12
	orr v18.16b, v31.16b, v31.16b
	movz w12, #2816, lsl #16
	mov v18.s[3], w12
	orr v19.16b, v31.16b, v31.16b
	movz w12, #3072, lsl #16
	mov v19.s[3], w12
	orr v20.16b, v31.16b, v31.16b
	movz w12, #3328, lsl #16
	mov v20.s[3], w12
	orr v21.16b, v31.16b, v31.16b
	movz w12, #3584, lsl #16
	mov v21.s[3], w12
	orr v22.16b, v31.16b, v31.16b
	movz w12, #3840, lsl #16
	mov v22.s[3], w12
	add x9, x21, #0
	sub x10, x22, #1
2167:
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	aese v16.16b, v30.16b
	aesmc v16.16b, v16.16b
	aese v17.16b, v30.16b
	aesmc v17.16b, v17.16b
	aese v18.16b, v30.16b
	aesmc v18.16b, v18.16b
	aese v19.16b, v30.16b
	aesmc v19.16b, v19.16b
	aese v20.16b, v30.16b
	aesmc v20.16b, v20.16b
	aese v21.16b, v30.16b
	aesmc v21.16b, v21.16b
	aese v22.16b, v30.16b
	aesmc v22.16b, v22.16b
	add x9, x9, #16
	sub x10, x10, #1
	cbnz x10, 2167b
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	aese v16.16b, v30.16b
	aese v17.16b, v30.16b
	aese v18.16b, v30.16b
	aese v19.16b, v30.16b
	aese v20.16b, v30.16b
	aese v21.16b, v30.16b
	aese v22.16b, v30.16b
	ldr q30, [x9, #16]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #224]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #240]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #256]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #272]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #288]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #304]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #320]
	eor v7.16b, v7.16b, v30.16b
	str q7, [x19, #336]
	eor v16.16b, v16.16b, v30.16b
	str q16, [x19, #352]
	eor v17.16b, v17.16b, v30.16b
	str q17, [x19, #368]
	eor v18.16b, v18.16b, v30.16b
	str q18, [x19, #384]
	eor v19.16b, v19.16b, v30.16b
	str q19, [x19, #400]
	eor v20.16b, v20.16b, v30.16b
	str q20, [x19, #416]
	eor v21.16b, v21.16b, v30.16b
	str q21, [x19, #432]
	eor v22.16b, v22.16b, v30.16b
	str q22, [x19, #448]
	b 2166f
2165:
	add x27, x6, #0
	add x28, x7, #0
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	orr v7.16b, v31.16b, v31.16b
	movz w12, #2048, lsl #16
	mov v7.s[3], w12
	orr v16.16b, v31.16b, v31.16b
	movz w12, #2304, lsl #16
	mov v16.s[3], w12
	orr v17.16b, v31.16b, v31.16b
	movz w12, #2560, lsl #16
	mov v17.s[3], w12
	orr v18.16b, v31.16b, v31.16b
	movz w12, #2816, lsl #16
	mov v18.s[3], w12
	add x9, x21, #0
	sub x10, x22, #1
2168:
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	aese v16.16b, v30.16b
	aesmc v16.16b, v16.16b
	aese v17.16b, v30.16b
	aesmc v17.16b, v17.16b
	aese v18.16b, v30.16b
	aesmc v18.16b, v18.16b
	add x9, x9, #16
	sub x10, x10, #1
	cbnz x10, 2168b
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	aese v16.16b, v30.16b
	aese v17.16b, v30.16b
	aese v18.16b, v30.16b
	ldr q30, [x9, #16]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #224]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #240]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #256]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #272]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #288]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #304]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #320]
	eor v7.16b, v7.16b, v30.16b
	str q7, [x19, #336]
	eor v16.16b, v16.16b, v30.16b
	str q16, [x19, #352]
	eor v17.16b, v17.16b, v30.16b
	str q17, [x19, #368]
	eor v18.16b, v18.16b, v30.16b
	str q18, [x19, #384]
2166:
	b 2164f
2163:
	add x27, x6, #0
	add x28, x7, #0
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	orr v7.16b, v31.16b, v31.16b
	movz w12, #2048, lsl #16
	mov v7.s[3], w12
	orr v16.16b, v31.16b, v31.16b
	movz w12, #2304, lsl #16
	mov v16.s[3], w12
	add x9, x21, #0
	sub x10, x22, #1
2169:
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	aese v16.16b, v30.16b
	aesmc v16.16b, v16.16b
	add x9, x9, #16
	sub x10, x10, #1
	cbnz x10, 2169b
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	aese v16.16b, v30.16b
	ldr q30, [x9, #16]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #224]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #240]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #256]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #272]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #288]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #304]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #320]
	eor v7.16b, v7.16b, v30.16b
	str q7, [x19, #336]
	eor v16.16b, v16.16b, v30.16b
	str q16, [x19, #352]
2164:
	add x1, x19, #240
	add x2, x28, #0
	add x3, x19, #720
	sub x3, x3, x25
	add x0, x27, #0
	add x12, x26, #0
	lsr x13, x12, #4
	movz x14, #15, lsl #0
	and x12, x12, x14
	cbz x13, 2170f
2171:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #0]
	str q0, [x3, #0]
	add x0, x0, #16
	add x1, x1, #16
	add x2, x2, #16
	add x3, x3, #16
	sub x13, x13, #1
	cbnz x13, 2171b
2170:
	cbz x12, 2172f
	lsr x14, x12, #3
	cbnz x14, 2173f
	lsr x14, x12, #2
	cbnz x14, 2175f
2177:
	ldrb w14, [x0, #0]
	ldrb w15, [x1, #0]
	eor w14, w14, w15
	strb w14, [x2, #0]
	strb w14, [x3, #0]
	add x0, x0, #1
	add x1, x1, #1
	add x2, x2, #1
	add x3, x3, #1
	sub x12, x12, #1
	cbnz x12, 2177b
	b 2176f
2175:
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w13, w14, w15
	sub x12, x12, #4
	add x0, x0, x12
	add x1, x1, x12
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x2, #0]
	str w13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str w14, [x2, #0]
	str w14, [x3, #0]
	add x0, x0, #4
	add x1, x1, #4
	add x2, x2, #4
	add x3, x3, #4
2176:
	b 2174f
2173:
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x13, x14, x15
	sub x12, x12, #8
	add x0, x0, x12
	add x1, x1, x12
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x2, #0]
	str x13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str x14, [x2, #0]
	str x14, [x3, #0]
	add x0, x0, #8
	add x1, x1, #8
	add x2, x2, #8
	add x3, x3, #8
2174:
2172:
	ldr x5, [sp, #768]
	lsl x9, x24, #3
	rev x9, x9
	str x9, [x19, #720]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #728]
	add x0, x21, #240
	add x1, x19, #736
	add x2, x19, #480
	movz x3, #16, lsl #0
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x1, #0]
	rev64 v0.16b, v0.16b
	lsr x5, x3, #3
	sub x11, x26, #129
	lsr x11, x11, #63
	cbnz x11, 2178f
	sub x11, x26, #161
	lsr x11, x11, #63
	cbnz x11, 2180f
	cbz x24, 2182f
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #112]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v31.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v31.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v23.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v23.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
	b 2183f
2182:
	sub x11, x26, #193
	lsr x11, x11, #63
	cbnz x11, 2184f
	add x2, x2, #16
	sub x3, x3, #1
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #112
	sub x3, x3, #7
	lsr x5, x3, #3
	b 2185f
2184:
	add x2, x2, #48
	sub x3, x3, #3
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #80
	sub x3, x3, #5
	lsr x5, x3, #3
2185:
2183:
	b 2181f
2180:
	cbz x24, 2186f
	add x2, x2, #64
	sub x3, x3, #4
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #64
	sub x3, x3, #4
	lsr x5, x3, #3
	b 2187f
2186:
	add x2, x2, #80
	sub x3, x3, #5
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #48
	sub x3, x3, #3
	lsr x5, x3, #3
2187:
2181:
	b 2179f
2178:
	cbz x24, 2188f
	add x2, x2, #96
	sub x3, x3, #6
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #32
	sub x3, x3, #2
	lsr x5, x3, #3
	b 2189f
2188:
	sub x11, x26, #113
	lsr x11, x11, #63
	cbnz x11, 2190f
	add x2, x2, #112
	sub x3, x3, #7
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #16
	sub x3, x3, #1
	lsr x5, x3, #3
	b 2191f
2190:
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
2191:
2189:
2179:
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #112]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v31.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v31.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v23.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v23.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
	rev64 v16.16b, v0.16b
	ldr q0, [x19, #224]
	eor v16.16b, v16.16b, v0.16b
	ldr x10, [sp, #760]
	str q16, [x10, #0]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #752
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
	movz x0, #0, lsl #0
	sub sp, sp, #752
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #11, lsl #0
2192:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2192b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #752
262:
	b 260f
259:
	sub sp, sp, #368
	add x9, sp, #0
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x21, x0, #0
	add x22, x1, #0
	add x23, x2, #0
	add x24, x5, #0
	ldr x26, [sp, #368]
	add x25, x26, #15
	lsr x25, x25, #4
	lsl x25, x25, #4
	movi v0.2d, #0
	str q0, [x19, #224]
	str q0, [x19, #240]
	str q0, [x19, #256]
	str q0, [x19, #272]
	str q0, [x19, #288]
	str q0, [x19, #304]
	str q0, [x19, #320]
	str q0, [x19, #336]
	add x11, x19, #320
	sub x11, x11, x25
	add x12, x4, #0
	add x13, x24, #0
	cbz x13, 2193f
	lsr x14, x13, #2
	cbz x14, 2194f
	lsr x14, x13, #3
	cbz x14, 2196f
2197:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2197b
2196:
	lsr x14, x13, #2
	cbz x14, 2198f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2198:
	cbz x13, 2199f
2200:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2200b
2199:
	b 2195f
2194:
2201:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2201b
2195:
2193:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2202f
	cbz x14, 2204f
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #192]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #208]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	ldr q30, [x21, #224]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #0]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #16]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #32]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #48]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #64]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #80]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #96]
	b 2205f
2204:
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	ldr q30, [x21, #192]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #0]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #16]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #32]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #48]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #64]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #80]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #96]
2205:
	b 2203f
2202:
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	ldr q30, [x21, #160]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #0]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #16]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #32]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #48]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #64]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #80]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #96]
2203:
	add x1, x19, #16
	add x2, x7, #0
	add x3, x19, #336
	sub x3, x3, x25
	add x0, x6, #0
	add x12, x26, #0
	lsr x13, x12, #4
	movz x14, #15, lsl #0
	and x12, x12, x14
	cbz x13, 2206f
2207:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #0]
	str q0, [x3, #0]
	add x0, x0, #16
	add x1, x1, #16
	add x2, x2, #16
	add x3, x3, #16
	sub x13, x13, #1
	cbnz x13, 2207b
2206:
	cbz x12, 2208f
	lsr x14, x12, #3
	cbnz x14, 2209f
	lsr x14, x12, #2
	cbnz x14, 2211f
2213:
	ldrb w14, [x0, #0]
	ldrb w15, [x1, #0]
	eor w14, w14, w15
	strb w14, [x2, #0]
	strb w14, [x3, #0]
	add x0, x0, #1
	add x1, x1, #1
	add x2, x2, #1
	add x3, x3, #1
	sub x12, x12, #1
	cbnz x12, 2213b
	b 2212f
2211:
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w13, w14, w15
	sub x12, x12, #4
	add x0, x0, x12
	add x1, x1, x12
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x2, #0]
	str w13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str w14, [x2, #0]
	str w14, [x3, #0]
	add x0, x0, #4
	add x1, x1, #4
	add x2, x2, #4
	add x3, x3, #4
2212:
	b 2210f
2209:
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x13, x14, x15
	sub x12, x12, #8
	add x0, x0, x12
	add x1, x1, x12
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x2, #0]
	str x13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str x14, [x2, #0]
	str x14, [x3, #0]
	add x0, x0, #8
	add x1, x1, #8
	add x2, x2, #8
	add x3, x3, #8
2210:
2208:
	ldr x5, [sp, #384]
	lsl x9, x24, #3
	rev x9, x9
	str x9, [x19, #336]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #344]
	add x0, x21, #240
	add x1, x19, #352
	movi v0.2d, #0
	str q0, [x1, #0]
	add x2, x19, #224
	movz x3, #8, lsl #0
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x1, #0]
	rev64 v0.16b, v0.16b
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #112]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v31.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v31.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v23.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v23.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
	orr v16.16b, v0.16b, v0.16b
	rev64 v16.16b, v16.16b
	ldr q0, [x19, #0]
	eor v16.16b, v16.16b, v0.16b
	ldr x10, [sp, #376]
	str q16, [x10, #0]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #368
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
	movz x0, #0, lsl #0
	sub sp, sp, #368
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
2214:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2214b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #368
260:
21:
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_prepared_aes_sha3:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub sp, sp, #1056
	add x16, sp, #0
	ldr x17, [sp, #1056]
	str x17, [x16, #0]
	ldr x17, [sp, #1064]
	str x17, [x16, #8]
	ldr x17, [sp, #1072]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	ldr x12, [sp, #0]
	movz x10, #0, lsl #0
	lsr x9, x5, #4
	cbz x9, 20f
	sub x9, x5, #16
	cbz x9, 21f
	movz x10, #1, lsl #0
21:
20:
	sub x9, x24, #12
	cbz x9, 22f
	movz x10, #1, lsl #0
22:
	cbz x10, 23f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 25f
	lsr x13, x28, #4
	cbz x13, 27f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 28f
27:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 29f
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
29:
28:
	sub x9, x24, #12
	cbz x9, 211f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 213f
	lsr x14, x13, #2
	cbz x14, 214f
	lsr x14, x13, #3
	cbz x14, 216f
217:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 217b
216:
	lsr x14, x13, #2
	cbz x14, 218f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
218:
	cbz x13, 219f
220:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 220b
219:
	b 215f
214:
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
215:
213:
	cbz x25, 222f
	movz x3, #1, lsl #0
	b 223f
222:
	movz x3, #0, lsl #0
223:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 212f
211:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
212:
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
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 224f
	lsr x14, x13, #2
	cbz x14, 225f
	lsr x14, x13, #3
	cbz x14, 227f
228:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 228b
227:
	lsr x14, x13, #2
	cbz x14, 229f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
229:
	cbz x13, 230f
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
230:
	b 226f
225:
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
226:
224:
	ldr x9, [x19, #224]
	movz x10, #15, lsl #0
	and x25, x9, x10
	ldr x26, [x19, #240]
	movz x27, #0, lsl #0
	ldr x28, [x19, #232]
	cbz x26, 233f
	cbz x27, 235f
	movz x25, #0, lsl #0
235:
	b 234f
233:
	movz x25, #0, lsl #0
234:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 236f
	lsr x14, x13, #2
	cbz x14, 237f
	lsr x14, x13, #3
	cbz x14, 239f
240:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 240b
239:
	lsr x14, x13, #2
	cbz x14, 241f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
241:
	cbz x13, 242f
243:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 243b
242:
	b 238f
237:
244:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 244b
238:
236:
	cbz x25, 245f
	movz x3, #1, lsl #0
	b 246f
245:
	movz x3, #0, lsl #0
246:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 252f
253:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 253b
252:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 254f
	movz x3, #0, lsl #0
	b 255f
254:
	movz x3, #1, lsl #0
255:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 256f
	lsr x14, x13, #2
	cbz x14, 257f
	lsr x14, x13, #3
	cbz x14, 259f
260:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 260b
259:
	lsr x14, x13, #2
	cbz x14, 261f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
261:
	cbz x13, 262f
263:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 263b
262:
	b 258f
257:
264:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 264b
258:
256:
247:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
	cbz x27, 265f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 266f
265:
	movz x9, #15, lsl #0
	and x25, x26, x9
266:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 267f
	lsr x14, x13, #2
	cbz x14, 268f
	lsr x14, x13, #3
	cbz x14, 270f
271:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 271b
270:
	lsr x14, x13, #2
	cbz x14, 272f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
272:
	cbz x13, 273f
274:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 274b
273:
	b 269f
268:
275:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 275b
269:
267:
	cbz x25, 276f
	movz x3, #1, lsl #0
	b 277f
276:
	movz x3, #0, lsl #0
277:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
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
	bl {vg_aes_ctr32_aes}
	ldr x28, [x19, #248]
	lsr x9, x28, #4
	cbz x9, 278f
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
	b 279f
278:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 280f
281:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 281b
280:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 282f
283:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 283b
282:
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
279:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 284f
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 285f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 286f
285:
	movz x4, #0, lsl #0
286:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 287f
	lsr x14, x13, #2
	cbz x14, 288f
	lsr x14, x13, #3
	cbz x14, 290f
291:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 291b
290:
	lsr x14, x13, #2
	cbz x14, 292f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
292:
	cbz x13, 293f
294:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 294b
293:
	b 289f
288:
295:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 295b
289:
287:
284:
	add x0, x27, #0
	b 26f
25:
	movz x0, #0, lsl #0
26:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 24f
23:
	add x9, x7, #31
	lsr x9, x9, #7
	cbz x9, 296f
	add x9, x7, #256
	lsr x9, x9, #10
	cbz x9, 298f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2100f
	lsr x13, x28, #4
	cbz x13, 2102f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2103f
2102:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2104f
2105:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2105b
2104:
2103:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2106f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2107f
	lsr x14, x13, #2
	cbz x14, 2108f
	lsr x14, x13, #3
	cbz x14, 2110f
2111:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2111b
2110:
	lsr x14, x13, #2
	cbz x14, 2112f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2112:
	cbz x13, 2113f
2114:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2114b
2113:
	b 2109f
2108:
2115:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2115b
2109:
2107:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2106:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	ldr q0, [x20, #48]
	str q0, [x19, #320]
	lsr x9, x26, #7
	cbz x9, 2116f
	ldr x5, [sp, #16]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	add x15, x23, #0
	bl {vg_aes_gcm_open_batches_aes_sha3}
2116:
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x23, x23, x9
	sub x24, x26, x9
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2117f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 2118f
2117:
	bl {vg_ghash_aes}
2118:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2119f
	lsr x9, x26, #4
	cbz x9, 2120f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2121f
2120:
	cbz x13, 2122f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2123f
	lsr x14, x13, #2
	cbz x14, 2124f
	lsr x14, x13, #3
	cbz x14, 2126f
2127:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2127b
2126:
	lsr x14, x13, #2
	cbz x14, 2128f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2128:
	cbz x13, 2129f
2130:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2130b
2129:
	b 2125f
2124:
2131:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2131b
2125:
2123:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2122:
2121:
2119:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2132f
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
	b 2133f
2132:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2134f
2135:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2135b
2134:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2136f
2137:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2137b
2136:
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
2133:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2138f
	ldr x23, [x19, #232]
	ldr x26, [x19, #240]
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x23, x23, x9
	sub x24, x26, x9
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 2140f
	movz x4, #1, lsl #0
	movi v0.2d, #0
	str q0, [x20, #64]
	b 2141f
2140:
	movz x4, #0, lsl #0
2141:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	cbz x24, 2142f
	lsr x9, x26, #4
	cbz x9, 2143f
	movz x9, #16, lsl #0
	sub x9, x9, x24
	dup v1.16b, w9
	adrp x10, {VG_GCM_TAIL_IDX}
	add x10, x10, {VG_GCM_TAIL_IDX}
	ldr q0, [x10, #0]
	sub v0.16b, v0.16b, v1.16b
	ldr q2, [x20, #64]
	tbl v2.16b, {v2.16b}, v0.16b
	sub x10, x23, x9
	ldr q3, [x10, #0]
	eor v3.16b, v3.16b, v2.16b
	str q3, [x10, #0]
	b 2144f
2143:
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 2145f
	lsr x14, x13, #2
	cbz x14, 2146f
	lsr x14, x13, #3
	cbz x14, 2148f
2149:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2149b
2148:
	lsr x14, x13, #2
	cbz x14, 2150f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2150:
	cbz x13, 2151f
2152:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2152b
2151:
	b 2147f
2146:
2153:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2153b
2147:
2145:
2144:
2142:
	b 2139f
2138:
	ldr q0, [x19, #320]
	str q0, [x20, #48]
	ldr x23, [x19, #232]
	ldr x26, [x19, #240]
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x24, x9, #0
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 2154f
	movz x4, #1, lsl #0
	movi v0.2d, #0
	str q0, [x20, #64]
	b 2155f
2154:
	movz x4, #0, lsl #0
2155:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	cbz x24, 2156f
	lsr x9, x26, #4
	cbz x9, 2157f
	movz x9, #16, lsl #0
	sub x9, x9, x24
	dup v1.16b, w9
	adrp x10, {VG_GCM_TAIL_IDX}
	add x10, x10, {VG_GCM_TAIL_IDX}
	ldr q0, [x10, #0]
	sub v0.16b, v0.16b, v1.16b
	ldr q2, [x20, #64]
	tbl v2.16b, {v2.16b}, v0.16b
	sub x10, x23, x9
	ldr q3, [x10, #0]
	eor v3.16b, v3.16b, v2.16b
	str q3, [x10, #0]
	b 2158f
2157:
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 2159f
	lsr x14, x13, #2
	cbz x14, 2160f
	lsr x14, x13, #3
	cbz x14, 2162f
2163:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2163b
2162:
	lsr x14, x13, #2
	cbz x14, 2164f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2164:
	cbz x13, 2165f
2166:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2166b
2165:
	b 2161f
2160:
2167:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2167b
2161:
2159:
2158:
2156:
2139:
	add x0, x27, #0
	b 2101f
2100:
	movz x0, #0, lsl #0
2101:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 299f
298:
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2168f
	lsr x13, x28, #4
	cbz x13, 2170f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2171f
2170:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2172f
2173:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2173b
2172:
2171:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2174f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2175f
	lsr x14, x13, #2
	cbz x14, 2176f
	lsr x14, x13, #3
	cbz x14, 2178f
2179:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2179b
2178:
	lsr x14, x13, #2
	cbz x14, 2180f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2180:
	cbz x13, 2181f
2182:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2182b
2181:
	b 2177f
2176:
2183:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2183b
2177:
2175:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2174:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	add x24, x26, #0
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2184f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 2185f
2184:
	bl {vg_ghash_aes}
2185:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2186f
	lsr x9, x26, #4
	cbz x9, 2187f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2188f
2187:
	cbz x13, 2189f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2190f
	lsr x14, x13, #2
	cbz x14, 2191f
	lsr x14, x13, #3
	cbz x14, 2193f
2194:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2194b
2193:
	lsr x14, x13, #2
	cbz x14, 2195f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2195:
	cbz x13, 2196f
2197:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2197b
2196:
	b 2192f
2191:
2198:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2198b
2192:
2190:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2189:
2188:
2186:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2199f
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
	b 2200f
2199:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2201f
2202:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2202b
2201:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2203f
2204:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2204b
2203:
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
2200:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2205f
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 2206f
	movz x4, #1, lsl #0
	movi v0.2d, #0
	str q0, [x20, #64]
	b 2207f
2206:
	movz x4, #0, lsl #0
2207:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	cbz x24, 2208f
	lsr x9, x26, #4
	cbz x9, 2209f
	movz x9, #16, lsl #0
	sub x9, x9, x24
	dup v1.16b, w9
	adrp x10, {VG_GCM_TAIL_IDX}
	add x10, x10, {VG_GCM_TAIL_IDX}
	ldr q0, [x10, #0]
	sub v0.16b, v0.16b, v1.16b
	ldr q2, [x20, #64]
	tbl v2.16b, {v2.16b}, v0.16b
	sub x10, x23, x9
	ldr q3, [x10, #0]
	eor v3.16b, v3.16b, v2.16b
	str q3, [x10, #0]
	b 2210f
2209:
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 2211f
	lsr x14, x13, #2
	cbz x14, 2212f
	lsr x14, x13, #3
	cbz x14, 2214f
2215:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2215b
2214:
	lsr x14, x13, #2
	cbz x14, 2216f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2216:
	cbz x13, 2217f
2218:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2218b
2217:
	b 2213f
2212:
2219:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2219b
2213:
2211:
2210:
2208:
2205:
	add x0, x27, #0
	b 2169f
2168:
	movz x0, #0, lsl #0
2169:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
299:
	b 297f
296:
	add x9, x7, #15
	lsr x9, x9, #5
	cbz x9, 2220f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2222f
	lsr x13, x28, #4
	cbz x13, 2224f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2225f
2224:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2226f
2227:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2227b
2226:
2225:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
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
	add x26, x7, #0
	add x27, x6, #0
	add x24, x5, #0
	add x25, x7, #15
	lsr x25, x25, #4
	lsl x25, x25, #4
	ldr x5, [sp, #16]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	movi v0.2d, #0
	str q0, [x19, #896]
	str q0, [x19, #912]
	str q0, [x19, #928]
	str q0, [x19, #944]
	str q0, [x19, #960]
	str q0, [x19, #976]
	str q0, [x19, #992]
	str q0, [x19, #1008]
	add x9, x19, #864
	sub x9, x9, x25
	str q0, [x9, #0]
	add x11, x19, #880
	sub x11, x11, x25
	add x12, x27, #0
	add x13, x26, #0
	lsr x14, x13, #4
	cbz x14, 2228f
	add x9, x12, x13
	sub x9, x9, #16
	add x10, x11, x13
	sub x10, x10, #16
2230:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 2230b
	ldr q0, [x9, #0]
	str q0, [x10, #0]
	b 2229f
2228:
	cbz x13, 2231f
	lsr x14, x13, #2
	cbz x14, 2232f
	lsr x14, x13, #3
	cbz x14, 2234f
2235:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2235b
2234:
	lsr x14, x13, #2
	cbz x14, 2236f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2236:
	cbz x13, 2237f
2238:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2238b
2237:
	b 2233f
2232:
2239:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2239b
2233:
2231:
2229:
	add x12, x19, #880
	sub x12, x12, x25
	add x11, x19, #1008
	sub x11, x11, x25
	lsr x14, x25, #4
	cbz x14, 2240f
2241:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 2241b
2240:
	add x9, x19, #1008
	sub x9, x9, x25
	add x9, x9, x26
	movi v0.2d, #0
	str q0, [x9, #0]
	add x12, x4, #0
	add x11, x19, #992
	sub x11, x11, x25
	add x13, x24, #0
	cbz x13, 2242f
	lsr x14, x13, #2
	cbz x14, 2243f
	lsr x14, x13, #3
	cbz x14, 2245f
2246:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2246b
2245:
	lsr x14, x13, #2
	cbz x14, 2247f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2247:
	cbz x13, 2248f
2249:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2249b
2248:
	b 2244f
2243:
2250:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2250b
2244:
2242:
	lsl x9, x24, #3
	rev x9, x9
	str x9, [x19, #1008]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #1016]
	movz x12, #49664, lsl #48
	dup v17.2d, x12
	movi v16.2d, #0
	add x9, x19, #896
	ldr q21, [x9, #16]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #32]
	rev64 v22.16b, v22.16b
	ldr q23, [x19, #608]
	ldr q24, [x19, #592]
	ldr q25, [x19, #640]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor v18.16b, v28.16b, v29.16b
	eor v19.16b, v21.16b, v22.16b
	eor v20.16b, v27.16b, v26.16b
	ldr q21, [x9, #48]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #64]
	rev64 v22.16b, v22.16b
	ldr q23, [x19, #576]
	ldr q24, [x19, #560]
	ldr q25, [x19, #656]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor3 v18.16b, v18.16b, v28.16b, v29.16b
	eor3 v19.16b, v19.16b, v21.16b, v22.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	ldr q21, [x9, #80]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #96]
	rev64 v22.16b, v22.16b
	ldr q23, [x19, #544]
	ldr q24, [x19, #528]
	ldr q25, [x19, #672]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor3 v18.16b, v18.16b, v28.16b, v29.16b
	eor3 v19.16b, v19.16b, v21.16b, v22.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	ldr q21, [x9, #112]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #0]
	rev64 v22.16b, v22.16b
	eor v22.16b, v22.16b, v16.16b
	ldr q23, [x19, #512]
	ldr q24, [x19, #624]
	ldr q25, [x19, #688]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor3 v18.16b, v18.16b, v28.16b, v29.16b
	eor3 v19.16b, v19.16b, v21.16b, v22.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	pmull v26.1q, v19.1d, v17.1d
	ext v27.16b, v19.16b, v19.16b, #8
	eor3 v27.16b, v27.16b, v19.16b, v18.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	pmull v26.1q, v20.1d, v17.1d
	ext v18.16b, v18.16b, v18.16b, #8
	ext v26.16b, v26.16b, v26.16b, #8
	eor3 v16.16b, v18.16b, v20.16b, v26.16b
	ldr w10, [x20, #60]
	rev w10, w10
	lsr x9, x25, #4
	add w10, w10, w9
	sub w10, w10, #7
	add x9, x19, #768
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2251f
	cbz x14, 2253f
	add w12, w10, #0
	rev w12, w12
	ldr q0, [x20, #48]
	mov v0.s[3], w12
	add w12, w10, #1
	rev w12, w12
	ldr q1, [x20, #48]
	mov v1.s[3], w12
	add w12, w10, #2
	rev w12, w12
	ldr q2, [x20, #48]
	mov v2.s[3], w12
	add w12, w10, #3
	rev w12, w12
	ldr q3, [x20, #48]
	mov v3.s[3], w12
	add w12, w10, #4
	rev w12, w12
	ldr q4, [x20, #48]
	mov v4.s[3], w12
	add w12, w10, #5
	rev w12, w12
	ldr q5, [x20, #48]
	mov v5.s[3], w12
	add w12, w10, #6
	rev w12, w12
	ldr q6, [x20, #48]
	mov v6.s[3], w12
	add w12, w10, #7
	rev w12, w12
	ldr q7, [x20, #48]
	mov v7.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #192]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #208]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	ldr q30, [x21, #224]
	ldr q31, [x9, #0]
	eor3 v0.16b, v0.16b, v31.16b, v30.16b
	ldr q31, [x9, #16]
	eor3 v1.16b, v1.16b, v31.16b, v30.16b
	ldr q31, [x9, #32]
	eor3 v2.16b, v2.16b, v31.16b, v30.16b
	ldr q31, [x9, #48]
	eor3 v3.16b, v3.16b, v31.16b, v30.16b
	ldr q31, [x9, #64]
	eor3 v4.16b, v4.16b, v31.16b, v30.16b
	ldr q31, [x9, #80]
	eor3 v5.16b, v5.16b, v31.16b, v30.16b
	ldr q31, [x9, #96]
	eor3 v6.16b, v6.16b, v31.16b, v30.16b
	ldr q31, [x9, #112]
	eor3 v7.16b, v7.16b, v31.16b, v30.16b
	add w10, w10, #8
	str q0, [x9, #0]
	str q1, [x9, #16]
	str q2, [x9, #32]
	str q3, [x9, #48]
	str q4, [x9, #64]
	str q5, [x9, #80]
	str q6, [x9, #96]
	str q7, [x9, #112]
	b 2254f
2253:
	add w12, w10, #0
	rev w12, w12
	ldr q0, [x20, #48]
	mov v0.s[3], w12
	add w12, w10, #1
	rev w12, w12
	ldr q1, [x20, #48]
	mov v1.s[3], w12
	add w12, w10, #2
	rev w12, w12
	ldr q2, [x20, #48]
	mov v2.s[3], w12
	add w12, w10, #3
	rev w12, w12
	ldr q3, [x20, #48]
	mov v3.s[3], w12
	add w12, w10, #4
	rev w12, w12
	ldr q4, [x20, #48]
	mov v4.s[3], w12
	add w12, w10, #5
	rev w12, w12
	ldr q5, [x20, #48]
	mov v5.s[3], w12
	add w12, w10, #6
	rev w12, w12
	ldr q6, [x20, #48]
	mov v6.s[3], w12
	add w12, w10, #7
	rev w12, w12
	ldr q7, [x20, #48]
	mov v7.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	ldr q30, [x21, #192]
	ldr q31, [x9, #0]
	eor3 v0.16b, v0.16b, v31.16b, v30.16b
	ldr q31, [x9, #16]
	eor3 v1.16b, v1.16b, v31.16b, v30.16b
	ldr q31, [x9, #32]
	eor3 v2.16b, v2.16b, v31.16b, v30.16b
	ldr q31, [x9, #48]
	eor3 v3.16b, v3.16b, v31.16b, v30.16b
	ldr q31, [x9, #64]
	eor3 v4.16b, v4.16b, v31.16b, v30.16b
	ldr q31, [x9, #80]
	eor3 v5.16b, v5.16b, v31.16b, v30.16b
	ldr q31, [x9, #96]
	eor3 v6.16b, v6.16b, v31.16b, v30.16b
	ldr q31, [x9, #112]
	eor3 v7.16b, v7.16b, v31.16b, v30.16b
	add w10, w10, #8
	str q0, [x9, #0]
	str q1, [x9, #16]
	str q2, [x9, #32]
	str q3, [x9, #48]
	str q4, [x9, #64]
	str q5, [x9, #80]
	str q6, [x9, #96]
	str q7, [x9, #112]
2254:
	b 2252f
2251:
	add w12, w10, #0
	rev w12, w12
	ldr q0, [x20, #48]
	mov v0.s[3], w12
	add w12, w10, #1
	rev w12, w12
	ldr q1, [x20, #48]
	mov v1.s[3], w12
	add w12, w10, #2
	rev w12, w12
	ldr q2, [x20, #48]
	mov v2.s[3], w12
	add w12, w10, #3
	rev w12, w12
	ldr q3, [x20, #48]
	mov v3.s[3], w12
	add w12, w10, #4
	rev w12, w12
	ldr q4, [x20, #48]
	mov v4.s[3], w12
	add w12, w10, #5
	rev w12, w12
	ldr q5, [x20, #48]
	mov v5.s[3], w12
	add w12, w10, #6
	rev w12, w12
	ldr q6, [x20, #48]
	mov v6.s[3], w12
	add w12, w10, #7
	rev w12, w12
	ldr q7, [x20, #48]
	mov v7.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	ldr q30, [x21, #160]
	ldr q31, [x9, #0]
	eor3 v0.16b, v0.16b, v31.16b, v30.16b
	ldr q31, [x9, #16]
	eor3 v1.16b, v1.16b, v31.16b, v30.16b
	ldr q31, [x9, #32]
	eor3 v2.16b, v2.16b, v31.16b, v30.16b
	ldr q31, [x9, #48]
	eor3 v3.16b, v3.16b, v31.16b, v30.16b
	ldr q31, [x9, #64]
	eor3 v4.16b, v4.16b, v31.16b, v30.16b
	ldr q31, [x9, #80]
	eor3 v5.16b, v5.16b, v31.16b, v30.16b
	ldr q31, [x9, #96]
	eor3 v6.16b, v6.16b, v31.16b, v30.16b
	ldr q31, [x9, #112]
	eor3 v7.16b, v7.16b, v31.16b, v30.16b
	add w10, w10, #8
	str q0, [x9, #0]
	str q1, [x9, #16]
	str q2, [x9, #32]
	str q3, [x9, #48]
	str q4, [x9, #64]
	str q5, [x9, #80]
	str q6, [x9, #96]
	str q7, [x9, #112]
2252:
	rev64 v16.16b, v16.16b
	add x9, x19, #864
	sub x9, x9, x25
	ldr q0, [x9, #0]
	eor v16.16b, v16.16b, v0.16b
	str q16, [x19, #112]
	lsr x9, x28, #4
	cbz x9, 2255f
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
	b 2256f
2255:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2257f
2258:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2258b
2257:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2259f
2260:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2260b
2259:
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
2256:
	movz x24, #1, lsl #0
	sub x24, x24, x10
	cbz x24, 2261f
	add x12, x19, #880
	sub x12, x12, x25
	add x11, x27, #0
	add x13, x26, #0
	lsr x14, x13, #4
	cbz x14, 2262f
	add x9, x12, x13
	sub x9, x9, #16
	add x10, x11, x13
	sub x10, x10, #16
2264:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 2264b
	ldr q0, [x9, #0]
	str q0, [x10, #0]
	b 2263f
2262:
	cbz x13, 2265f
	lsr x14, x13, #2
	cbz x14, 2266f
	lsr x14, x13, #3
	cbz x14, 2268f
2269:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2269b
2268:
	lsr x14, x13, #2
	cbz x14, 2270f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2270:
	cbz x13, 2271f
2272:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2272b
2271:
	b 2267f
2266:
2273:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2273b
2267:
2265:
2263:
2261:
	add x0, x24, #0
	b 2223f
2222:
	movz x0, #0, lsl #0
2223:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 2221f
2220:
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2274f
	lsr x13, x28, #4
	cbz x13, 2276f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2277f
2276:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2278f
2279:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2279b
2278:
2277:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2280f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2281f
	lsr x14, x13, #2
	cbz x14, 2282f
	lsr x14, x13, #3
	cbz x14, 2284f
2285:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2285b
2284:
	lsr x14, x13, #2
	cbz x14, 2286f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2286:
	cbz x13, 2287f
2288:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2288b
2287:
	b 2283f
2282:
2289:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2289b
2283:
2281:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2280:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	add x24, x26, #0
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2290f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 2291f
2290:
	bl {vg_ghash_aes}
2291:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2292f
	lsr x9, x26, #4
	cbz x9, 2293f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2294f
2293:
	cbz x13, 2295f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2296f
	lsr x14, x13, #2
	cbz x14, 2297f
	lsr x14, x13, #3
	cbz x14, 2299f
2300:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2300b
2299:
	lsr x14, x13, #2
	cbz x14, 2301f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2301:
	cbz x13, 2302f
2303:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2303b
2302:
	b 2298f
2297:
2304:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2304b
2298:
2296:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2295:
2294:
2292:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2305f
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
	b 2306f
2305:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2307f
2308:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2308b
2307:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2309f
2310:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2310b
2309:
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
2306:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2311f
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 2312f
	movz x4, #1, lsl #0
	movi v0.2d, #0
	str q0, [x20, #64]
	b 2313f
2312:
	movz x4, #0, lsl #0
2313:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	cbz x24, 2314f
	lsr x9, x26, #4
	cbz x9, 2315f
	movz x9, #16, lsl #0
	sub x9, x9, x24
	dup v1.16b, w9
	adrp x10, {VG_GCM_TAIL_IDX}
	add x10, x10, {VG_GCM_TAIL_IDX}
	ldr q0, [x10, #0]
	sub v0.16b, v0.16b, v1.16b
	ldr q2, [x20, #64]
	tbl v2.16b, {v2.16b}, v0.16b
	sub x10, x23, x9
	ldr q3, [x10, #0]
	eor v3.16b, v3.16b, v2.16b
	str q3, [x10, #0]
	b 2316f
2315:
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 2317f
	lsr x14, x13, #2
	cbz x14, 2318f
	lsr x14, x13, #3
	cbz x14, 2320f
2321:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2321b
2320:
	lsr x14, x13, #2
	cbz x14, 2322f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2322:
	cbz x13, 2323f
2324:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2324b
2323:
	b 2319f
2318:
2325:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2325b
2319:
2317:
2316:
2314:
2311:
	add x0, x27, #0
	b 2275f
2274:
	movz x0, #0, lsl #0
2275:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
2221:
297:
24:
	add sp, sp, #1056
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
	sub sp, sp, #1056
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
2326:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2326b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #1056
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_to_prepared_aes_sha3:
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
	sub sp, sp, #1072
	add x16, sp, #0
	ldr x17, [sp, #1072]
	str x17, [x16, #0]
	ldr x17, [sp, #1080]
	str x17, [x16, #8]
	ldr x17, [sp, #1088]
	str x17, [x16, #16]
	ldr x17, [sp, #1096]
	str x17, [x16, #24]
	ldr x17, [sp, #1104]
	str x17, [x16, #32]
	add x17, sp, #48
	str x17, [x16, #40]
	ldr x9, [sp, #40]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	movz x10, #0, lsl #0
	lsr x9, x5, #4
	cbz x9, 20f
	sub x9, x5, #16
	cbz x9, 21f
	movz x10, #1, lsl #0
21:
20:
	sub x9, x24, #12
	cbz x9, 22f
	movz x10, #1, lsl #0
22:
	cbz x10, 23f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 25f
	lsr x13, x28, #4
	cbz x13, 27f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 28f
27:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 29f
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
29:
28:
	sub x9, x24, #12
	cbz x9, 211f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 213f
	lsr x14, x13, #2
	cbz x14, 214f
	lsr x14, x13, #3
	cbz x14, 216f
217:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 217b
216:
	lsr x14, x13, #2
	cbz x14, 218f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
218:
	cbz x13, 219f
220:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 220b
219:
	b 215f
214:
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
215:
213:
	cbz x25, 222f
	movz x3, #1, lsl #0
	b 223f
222:
	movz x3, #0, lsl #0
223:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 212f
211:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
212:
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
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 224f
	lsr x14, x13, #2
	cbz x14, 225f
	lsr x14, x13, #3
	cbz x14, 227f
228:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 228b
227:
	lsr x14, x13, #2
	cbz x14, 229f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
229:
	cbz x13, 230f
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
230:
	b 226f
225:
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
226:
224:
	ldr x9, [x19, #224]
	movz x10, #15, lsl #0
	and x25, x9, x10
	ldr x26, [x19, #240]
	movz x27, #0, lsl #0
	ldr x28, [x19, #232]
	cbz x26, 233f
	cbz x27, 235f
	movz x25, #0, lsl #0
235:
	b 234f
233:
	movz x25, #0, lsl #0
234:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 236f
	lsr x14, x13, #2
	cbz x14, 237f
	lsr x14, x13, #3
	cbz x14, 239f
240:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 240b
239:
	lsr x14, x13, #2
	cbz x14, 241f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
241:
	cbz x13, 242f
243:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 243b
242:
	b 238f
237:
244:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 244b
238:
236:
	cbz x25, 245f
	movz x3, #1, lsl #0
	b 246f
245:
	movz x3, #0, lsl #0
246:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 252f
253:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 253b
252:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 254f
	movz x3, #0, lsl #0
	b 255f
254:
	movz x3, #1, lsl #0
255:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 256f
	lsr x14, x13, #2
	cbz x14, 257f
	lsr x14, x13, #3
	cbz x14, 259f
260:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 260b
259:
	lsr x14, x13, #2
	cbz x14, 261f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
261:
	cbz x13, 262f
263:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 263b
262:
	b 258f
257:
264:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 264b
258:
256:
247:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
	cbz x27, 265f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 266f
265:
	movz x9, #15, lsl #0
	and x25, x26, x9
266:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 267f
	lsr x14, x13, #2
	cbz x14, 268f
	lsr x14, x13, #3
	cbz x14, 270f
271:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 271b
270:
	lsr x14, x13, #2
	cbz x14, 272f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
272:
	cbz x13, 273f
274:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 274b
273:
	b 269f
268:
275:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 275b
269:
267:
	cbz x25, 276f
	movz x3, #1, lsl #0
	b 277f
276:
	movz x3, #0, lsl #0
277:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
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
	bl {vg_aes_ctr32_aes}
	ldr x28, [x19, #248]
	lsr x9, x28, #4
	cbz x9, 278f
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
	b 279f
278:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 280f
281:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 281b
280:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 282f
283:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 283b
282:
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
279:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 284f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 286f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 287f
286:
	movz x4, #0, lsl #0
287:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 288f
	lsr x14, x13, #2
	cbz x14, 289f
	lsr x14, x13, #3
	cbz x14, 291f
292:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 292b
291:
	lsr x14, x13, #2
	cbz x14, 293f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
293:
	cbz x13, 294f
295:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 295b
294:
	b 290f
289:
296:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 296b
290:
288:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 297f
	lsr x14, x13, #2
	cbz x14, 298f
	lsr x14, x13, #3
	cbz x14, 2100f
2101:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2101b
2100:
	lsr x14, x13, #2
	cbz x14, 2102f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2102:
	cbz x13, 2103f
2104:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2104b
2103:
	b 299f
298:
2105:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2105b
299:
297:
	b 285f
284:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2106f
2107:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2107b
2106:
285:
	add x0, x27, #0
	b 26f
25:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2108f
2109:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2109b
2108:
26:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 24f
23:
	add x9, x7, #31
	lsr x9, x9, #7
	cbz x9, 2110f
	add x9, x7, #256
	lsr x9, x9, #10
	cbz x9, 2112f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2114f
	lsr x13, x28, #4
	cbz x13, 2116f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2117f
2116:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2118f
2119:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2119b
2118:
2117:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2120f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2121f
	lsr x14, x13, #2
	cbz x14, 2122f
	lsr x14, x13, #3
	cbz x14, 2124f
2125:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2125b
2124:
	lsr x14, x13, #2
	cbz x14, 2126f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2126:
	cbz x13, 2127f
2128:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2128b
2127:
	b 2123f
2122:
2129:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2129b
2123:
2121:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2120:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	ldr x15, [x19, #320]
	lsr x9, x26, #7
	cbz x9, 2130f
	ldr x5, [sp, #32]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	bl {vg_aes_gcm_open_batches_aes_sha3}
2130:
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x23, x23, x9
	sub x24, x26, x9
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2131f
	ldr x5, [sp, #32]
	bl {vg_ghash_with_powers_aes}
	b 2132f
2131:
	bl {vg_ghash_aes}
2132:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2133f
	lsr x9, x26, #4
	cbz x9, 2134f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2135f
2134:
	cbz x13, 2136f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2137f
	lsr x14, x13, #2
	cbz x14, 2138f
	lsr x14, x13, #3
	cbz x14, 2140f
2141:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2141b
2140:
	lsr x14, x13, #2
	cbz x14, 2142f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2142:
	cbz x13, 2143f
2144:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2144b
2143:
	b 2139f
2138:
2145:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2145b
2139:
2137:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2136:
2135:
2133:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2146f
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
	b 2147f
2146:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2148f
2149:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2149b
2148:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2150f
2151:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2151b
2150:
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
2147:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2152f
	ldr x23, [x19, #232]
	ldr x26, [x19, #240]
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x23, x23, x9
	sub x24, x26, x9
	movz x25, #0, lsl #0
	ldr x26, [x19, #320]
	add x26, x26, x9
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 2154f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 2155f
2154:
	movz x4, #0, lsl #0
2155:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 2156f
	lsr x14, x13, #2
	cbz x14, 2157f
	lsr x14, x13, #3
	cbz x14, 2159f
2160:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2160b
2159:
	lsr x14, x13, #2
	cbz x14, 2161f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2161:
	cbz x13, 2162f
2163:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2163b
2162:
	b 2158f
2157:
2164:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2164b
2158:
2156:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 2165f
	lsr x14, x13, #2
	cbz x14, 2166f
	lsr x14, x13, #3
	cbz x14, 2168f
2169:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2169b
2168:
	lsr x14, x13, #2
	cbz x14, 2170f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2170:
	cbz x13, 2171f
2172:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2172b
2171:
	b 2167f
2166:
2173:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2173b
2167:
2165:
	b 2153f
2152:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2174f
2175:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2175b
2174:
2153:
	add x0, x27, #0
	b 2115f
2114:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2176f
2177:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2177b
2176:
2115:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 2113f
2112:
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2178f
	lsr x13, x28, #4
	cbz x13, 2180f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2181f
2180:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2182f
2183:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2183b
2182:
2181:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2184f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2185f
	lsr x14, x13, #2
	cbz x14, 2186f
	lsr x14, x13, #3
	cbz x14, 2188f
2189:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2189b
2188:
	lsr x14, x13, #2
	cbz x14, 2190f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2190:
	cbz x13, 2191f
2192:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2192b
2191:
	b 2187f
2186:
2193:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2193b
2187:
2185:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2184:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	add x24, x26, #0
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2194f
	ldr x5, [sp, #32]
	bl {vg_ghash_with_powers_aes}
	b 2195f
2194:
	bl {vg_ghash_aes}
2195:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2196f
	lsr x9, x26, #4
	cbz x9, 2197f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2198f
2197:
	cbz x13, 2199f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2200f
	lsr x14, x13, #2
	cbz x14, 2201f
	lsr x14, x13, #3
	cbz x14, 2203f
2204:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2204b
2203:
	lsr x14, x13, #2
	cbz x14, 2205f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2205:
	cbz x13, 2206f
2207:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2207b
2206:
	b 2202f
2201:
2208:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2208b
2202:
2200:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2199:
2198:
2196:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2209f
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
	b 2210f
2209:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2211f
2212:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2212b
2211:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2213f
2214:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2214b
2213:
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
2210:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2215f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 2217f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 2218f
2217:
	movz x4, #0, lsl #0
2218:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 2219f
	lsr x14, x13, #2
	cbz x14, 2220f
	lsr x14, x13, #3
	cbz x14, 2222f
2223:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2223b
2222:
	lsr x14, x13, #2
	cbz x14, 2224f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2224:
	cbz x13, 2225f
2226:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2226b
2225:
	b 2221f
2220:
2227:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2227b
2221:
2219:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 2228f
	lsr x14, x13, #2
	cbz x14, 2229f
	lsr x14, x13, #3
	cbz x14, 2231f
2232:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2232b
2231:
	lsr x14, x13, #2
	cbz x14, 2233f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2233:
	cbz x13, 2234f
2235:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2235b
2234:
	b 2230f
2229:
2236:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2236b
2230:
2228:
	b 2216f
2215:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2237f
2238:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2238b
2237:
2216:
	add x0, x27, #0
	b 2179f
2178:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2239f
2240:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2240b
2239:
2179:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
2113:
	b 2111f
2110:
	add x9, x7, #15
	lsr x9, x9, #5
	cbz x9, 2241f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2243f
	lsr x13, x28, #4
	cbz x13, 2245f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2246f
2245:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2247f
2248:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2248b
2247:
2246:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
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
	add x26, x7, #0
	add x27, x6, #0
	add x24, x5, #0
	add x25, x7, #15
	lsr x25, x25, #4
	lsl x25, x25, #4
	ldr x5, [sp, #32]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	movi v0.2d, #0
	str q0, [x19, #896]
	str q0, [x19, #912]
	str q0, [x19, #928]
	str q0, [x19, #944]
	str q0, [x19, #960]
	str q0, [x19, #976]
	str q0, [x19, #992]
	str q0, [x19, #1008]
	add x9, x19, #864
	sub x9, x9, x25
	str q0, [x9, #0]
	add x11, x19, #880
	sub x11, x11, x25
	add x12, x27, #0
	add x13, x26, #0
	lsr x14, x13, #4
	cbz x14, 2249f
	add x9, x12, x13
	sub x9, x9, #16
	add x10, x11, x13
	sub x10, x10, #16
2251:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 2251b
	ldr q0, [x9, #0]
	str q0, [x10, #0]
	b 2250f
2249:
	cbz x13, 2252f
	lsr x14, x13, #2
	cbz x14, 2253f
	lsr x14, x13, #3
	cbz x14, 2255f
2256:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2256b
2255:
	lsr x14, x13, #2
	cbz x14, 2257f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2257:
	cbz x13, 2258f
2259:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2259b
2258:
	b 2254f
2253:
2260:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2260b
2254:
2252:
2250:
	add x12, x19, #880
	sub x12, x12, x25
	add x11, x19, #1008
	sub x11, x11, x25
	lsr x14, x25, #4
	cbz x14, 2261f
2262:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 2262b
2261:
	add x9, x19, #1008
	sub x9, x9, x25
	add x9, x9, x26
	movi v0.2d, #0
	str q0, [x9, #0]
	add x12, x4, #0
	add x11, x19, #992
	sub x11, x11, x25
	add x13, x24, #0
	cbz x13, 2263f
	lsr x14, x13, #2
	cbz x14, 2264f
	lsr x14, x13, #3
	cbz x14, 2266f
2267:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2267b
2266:
	lsr x14, x13, #2
	cbz x14, 2268f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2268:
	cbz x13, 2269f
2270:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2270b
2269:
	b 2265f
2264:
2271:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2271b
2265:
2263:
	lsl x9, x24, #3
	rev x9, x9
	str x9, [x19, #1008]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #1016]
	movz x12, #49664, lsl #48
	dup v17.2d, x12
	movi v16.2d, #0
	add x9, x19, #896
	ldr q21, [x9, #16]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #32]
	rev64 v22.16b, v22.16b
	ldr q23, [x19, #608]
	ldr q24, [x19, #592]
	ldr q25, [x19, #640]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor v18.16b, v28.16b, v29.16b
	eor v19.16b, v21.16b, v22.16b
	eor v20.16b, v27.16b, v26.16b
	ldr q21, [x9, #48]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #64]
	rev64 v22.16b, v22.16b
	ldr q23, [x19, #576]
	ldr q24, [x19, #560]
	ldr q25, [x19, #656]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor3 v18.16b, v18.16b, v28.16b, v29.16b
	eor3 v19.16b, v19.16b, v21.16b, v22.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	ldr q21, [x9, #80]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #96]
	rev64 v22.16b, v22.16b
	ldr q23, [x19, #544]
	ldr q24, [x19, #528]
	ldr q25, [x19, #672]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor3 v18.16b, v18.16b, v28.16b, v29.16b
	eor3 v19.16b, v19.16b, v21.16b, v22.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	ldr q21, [x9, #112]
	rev64 v21.16b, v21.16b
	ldr q22, [x9, #0]
	rev64 v22.16b, v22.16b
	eor v22.16b, v22.16b, v16.16b
	ldr q23, [x19, #512]
	ldr q24, [x19, #624]
	ldr q25, [x19, #688]
	trn1 v26.2d, v21.2d, v22.2d
	trn2 v27.2d, v21.2d, v22.2d
	eor v26.16b, v26.16b, v27.16b
	pmull v28.1q, v21.1d, v23.1d
	pmull2 v21.1q, v21.2d, v23.2d
	pmull v29.1q, v22.1d, v24.1d
	pmull2 v22.1q, v22.2d, v24.2d
	pmull v27.1q, v26.1d, v25.1d
	pmull2 v26.1q, v26.2d, v25.2d
	eor3 v18.16b, v18.16b, v28.16b, v29.16b
	eor3 v19.16b, v19.16b, v21.16b, v22.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	pmull v26.1q, v19.1d, v17.1d
	ext v27.16b, v19.16b, v19.16b, #8
	eor3 v27.16b, v27.16b, v19.16b, v18.16b
	eor3 v20.16b, v20.16b, v27.16b, v26.16b
	pmull v26.1q, v20.1d, v17.1d
	ext v18.16b, v18.16b, v18.16b, #8
	ext v26.16b, v26.16b, v26.16b, #8
	eor3 v16.16b, v18.16b, v20.16b, v26.16b
	ldr w10, [x20, #60]
	rev w10, w10
	lsr x9, x25, #4
	add w10, w10, w9
	sub w10, w10, #7
	add x9, x19, #768
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2272f
	cbz x14, 2274f
	add w12, w10, #0
	rev w12, w12
	ldr q0, [x20, #48]
	mov v0.s[3], w12
	add w12, w10, #1
	rev w12, w12
	ldr q1, [x20, #48]
	mov v1.s[3], w12
	add w12, w10, #2
	rev w12, w12
	ldr q2, [x20, #48]
	mov v2.s[3], w12
	add w12, w10, #3
	rev w12, w12
	ldr q3, [x20, #48]
	mov v3.s[3], w12
	add w12, w10, #4
	rev w12, w12
	ldr q4, [x20, #48]
	mov v4.s[3], w12
	add w12, w10, #5
	rev w12, w12
	ldr q5, [x20, #48]
	mov v5.s[3], w12
	add w12, w10, #6
	rev w12, w12
	ldr q6, [x20, #48]
	mov v6.s[3], w12
	add w12, w10, #7
	rev w12, w12
	ldr q7, [x20, #48]
	mov v7.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #192]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #208]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	ldr q30, [x21, #224]
	ldr q31, [x9, #0]
	eor3 v0.16b, v0.16b, v31.16b, v30.16b
	ldr q31, [x9, #16]
	eor3 v1.16b, v1.16b, v31.16b, v30.16b
	ldr q31, [x9, #32]
	eor3 v2.16b, v2.16b, v31.16b, v30.16b
	ldr q31, [x9, #48]
	eor3 v3.16b, v3.16b, v31.16b, v30.16b
	ldr q31, [x9, #64]
	eor3 v4.16b, v4.16b, v31.16b, v30.16b
	ldr q31, [x9, #80]
	eor3 v5.16b, v5.16b, v31.16b, v30.16b
	ldr q31, [x9, #96]
	eor3 v6.16b, v6.16b, v31.16b, v30.16b
	ldr q31, [x9, #112]
	eor3 v7.16b, v7.16b, v31.16b, v30.16b
	add w10, w10, #8
	str q0, [x9, #0]
	str q1, [x9, #16]
	str q2, [x9, #32]
	str q3, [x9, #48]
	str q4, [x9, #64]
	str q5, [x9, #80]
	str q6, [x9, #96]
	str q7, [x9, #112]
	b 2275f
2274:
	add w12, w10, #0
	rev w12, w12
	ldr q0, [x20, #48]
	mov v0.s[3], w12
	add w12, w10, #1
	rev w12, w12
	ldr q1, [x20, #48]
	mov v1.s[3], w12
	add w12, w10, #2
	rev w12, w12
	ldr q2, [x20, #48]
	mov v2.s[3], w12
	add w12, w10, #3
	rev w12, w12
	ldr q3, [x20, #48]
	mov v3.s[3], w12
	add w12, w10, #4
	rev w12, w12
	ldr q4, [x20, #48]
	mov v4.s[3], w12
	add w12, w10, #5
	rev w12, w12
	ldr q5, [x20, #48]
	mov v5.s[3], w12
	add w12, w10, #6
	rev w12, w12
	ldr q6, [x20, #48]
	mov v6.s[3], w12
	add w12, w10, #7
	rev w12, w12
	ldr q7, [x20, #48]
	mov v7.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	ldr q30, [x21, #192]
	ldr q31, [x9, #0]
	eor3 v0.16b, v0.16b, v31.16b, v30.16b
	ldr q31, [x9, #16]
	eor3 v1.16b, v1.16b, v31.16b, v30.16b
	ldr q31, [x9, #32]
	eor3 v2.16b, v2.16b, v31.16b, v30.16b
	ldr q31, [x9, #48]
	eor3 v3.16b, v3.16b, v31.16b, v30.16b
	ldr q31, [x9, #64]
	eor3 v4.16b, v4.16b, v31.16b, v30.16b
	ldr q31, [x9, #80]
	eor3 v5.16b, v5.16b, v31.16b, v30.16b
	ldr q31, [x9, #96]
	eor3 v6.16b, v6.16b, v31.16b, v30.16b
	ldr q31, [x9, #112]
	eor3 v7.16b, v7.16b, v31.16b, v30.16b
	add w10, w10, #8
	str q0, [x9, #0]
	str q1, [x9, #16]
	str q2, [x9, #32]
	str q3, [x9, #48]
	str q4, [x9, #64]
	str q5, [x9, #80]
	str q6, [x9, #96]
	str q7, [x9, #112]
2275:
	b 2273f
2272:
	add w12, w10, #0
	rev w12, w12
	ldr q0, [x20, #48]
	mov v0.s[3], w12
	add w12, w10, #1
	rev w12, w12
	ldr q1, [x20, #48]
	mov v1.s[3], w12
	add w12, w10, #2
	rev w12, w12
	ldr q2, [x20, #48]
	mov v2.s[3], w12
	add w12, w10, #3
	rev w12, w12
	ldr q3, [x20, #48]
	mov v3.s[3], w12
	add w12, w10, #4
	rev w12, w12
	ldr q4, [x20, #48]
	mov v4.s[3], w12
	add w12, w10, #5
	rev w12, w12
	ldr q5, [x20, #48]
	mov v5.s[3], w12
	add w12, w10, #6
	rev w12, w12
	ldr q6, [x20, #48]
	mov v6.s[3], w12
	add w12, w10, #7
	rev w12, w12
	ldr q7, [x20, #48]
	mov v7.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	ldr q30, [x21, #160]
	ldr q31, [x9, #0]
	eor3 v0.16b, v0.16b, v31.16b, v30.16b
	ldr q31, [x9, #16]
	eor3 v1.16b, v1.16b, v31.16b, v30.16b
	ldr q31, [x9, #32]
	eor3 v2.16b, v2.16b, v31.16b, v30.16b
	ldr q31, [x9, #48]
	eor3 v3.16b, v3.16b, v31.16b, v30.16b
	ldr q31, [x9, #64]
	eor3 v4.16b, v4.16b, v31.16b, v30.16b
	ldr q31, [x9, #80]
	eor3 v5.16b, v5.16b, v31.16b, v30.16b
	ldr q31, [x9, #96]
	eor3 v6.16b, v6.16b, v31.16b, v30.16b
	ldr q31, [x9, #112]
	eor3 v7.16b, v7.16b, v31.16b, v30.16b
	add w10, w10, #8
	str q0, [x9, #0]
	str q1, [x9, #16]
	str q2, [x9, #32]
	str q3, [x9, #48]
	str q4, [x9, #64]
	str q5, [x9, #80]
	str q6, [x9, #96]
	str q7, [x9, #112]
2273:
	rev64 v16.16b, v16.16b
	add x9, x19, #864
	sub x9, x9, x25
	ldr q0, [x9, #0]
	eor v16.16b, v16.16b, v0.16b
	str q16, [x19, #112]
	lsr x9, x28, #4
	cbz x9, 2276f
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
	b 2277f
2276:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2278f
2279:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2279b
2278:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2280f
2281:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2281b
2280:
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
2277:
	movz x24, #1, lsl #0
	sub x24, x24, x10
	cbz x24, 2282f
	add x12, x19, #880
	sub x12, x12, x25
	ldr x11, [x19, #320]
	add x13, x26, #0
	lsr x14, x13, #4
	cbz x14, 2284f
	add x9, x12, x13
	sub x9, x9, #16
	add x10, x11, x13
	sub x10, x10, #16
2286:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 2286b
	ldr q0, [x9, #0]
	str q0, [x10, #0]
	b 2285f
2284:
	cbz x13, 2287f
	lsr x14, x13, #2
	cbz x14, 2288f
	lsr x14, x13, #3
	cbz x14, 2290f
2291:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2291b
2290:
	lsr x14, x13, #2
	cbz x14, 2292f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2292:
	cbz x13, 2293f
2294:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2294b
2293:
	b 2289f
2288:
2295:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2295b
2289:
2287:
2285:
	b 2283f
2282:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2296f
2297:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2297b
2296:
2283:
	add x0, x24, #0
	b 2244f
2243:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2298f
2299:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2299b
2298:
2244:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 2242f
2241:
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2300f
	lsr x13, x28, #4
	cbz x13, 2302f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2303f
2302:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2304f
2305:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2305b
2304:
2303:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2306f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2307f
	lsr x14, x13, #2
	cbz x14, 2308f
	lsr x14, x13, #3
	cbz x14, 2310f
2311:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2311b
2310:
	lsr x14, x13, #2
	cbz x14, 2312f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2312:
	cbz x13, 2313f
2314:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2314b
2313:
	b 2309f
2308:
2315:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2315b
2309:
2307:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2306:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	add x24, x26, #0
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2316f
	ldr x5, [sp, #32]
	bl {vg_ghash_with_powers_aes}
	b 2317f
2316:
	bl {vg_ghash_aes}
2317:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2318f
	lsr x9, x26, #4
	cbz x9, 2319f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2320f
2319:
	cbz x13, 2321f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2322f
	lsr x14, x13, #2
	cbz x14, 2323f
	lsr x14, x13, #3
	cbz x14, 2325f
2326:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2326b
2325:
	lsr x14, x13, #2
	cbz x14, 2327f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2327:
	cbz x13, 2328f
2329:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2329b
2328:
	b 2324f
2323:
2330:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2330b
2324:
2322:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2321:
2320:
2318:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2331f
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
	b 2332f
2331:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2333f
2334:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2334b
2333:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2335f
2336:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2336b
2335:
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
2332:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2337f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 2339f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 2340f
2339:
	movz x4, #0, lsl #0
2340:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 2341f
	lsr x14, x13, #2
	cbz x14, 2342f
	lsr x14, x13, #3
	cbz x14, 2344f
2345:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2345b
2344:
	lsr x14, x13, #2
	cbz x14, 2346f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2346:
	cbz x13, 2347f
2348:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2348b
2347:
	b 2343f
2342:
2349:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2349b
2343:
2341:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 2350f
	lsr x14, x13, #2
	cbz x14, 2351f
	lsr x14, x13, #3
	cbz x14, 2353f
2354:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2354b
2353:
	lsr x14, x13, #2
	cbz x14, 2355f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2355:
	cbz x13, 2356f
2357:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2357b
2356:
	b 2352f
2351:
2358:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2358b
2352:
2350:
	b 2338f
2337:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2359f
2360:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2360b
2359:
2338:
	add x0, x27, #0
	b 2301f
2300:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2361f
2362:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2362b
2361:
2301:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
2242:
2111:
24:
	add sp, sp, #1072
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
	sub sp, sp, #1072
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
2363:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2363b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #1072
	add sp, sp, #48
	ret
	.p2align 6

vg_aes_gcm_init_aes:
	sub sp, sp, #1024
	add x3, sp, #0
	str x20, [x3, #136]
	str x21, [x3, #144]
	str x22, [x3, #152]
	str x23, [x3, #160]
	str x24, [x3, #168]
	str x25, [x3, #176]
	str x26, [x3, #184]
	str x27, [x3, #192]
	str x28, [x3, #200]
	str x30, [x3, #208]
	str x19, [x3, #128]
	add x19, x3, #0
	add x21, x2, #0
	lsr x22, x1, #2
	add x22, x22, #6
	add x3, x19, #512
	bl {vg_aes_expand_key_scratch_aes}
	movz x9, #0, lsl #0
	str x9, [x21, #240]
	str x9, [x21, #248]
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x19, #96
	add x3, x21, #240
	movz x4, #1, lsl #0
	add x5, x19, #512
	bl {vg_aes_ctr32_aes}
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #1024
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
	movz x0, #0, lsl #0
	sub sp, sp, #1024
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #16, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	add sp, sp, #1024
	ret
	.p2align 6

vg_aes_gcm_stream_init_aes:
	sub sp, sp, #768
	add x4, sp, #0
	str x20, [x4, #136]
	str x21, [x4, #144]
	str x22, [x4, #152]
	str x23, [x4, #160]
	str x24, [x4, #168]
	str x25, [x4, #176]
	str x26, [x4, #184]
	str x27, [x4, #192]
	str x28, [x4, #200]
	str x30, [x4, #208]
	str x19, [x4, #128]
	add x19, x4, #0
	add x20, x3, #0
	add x21, x0, #0
	add x23, x1, #0
	add x24, x2, #0
	add x26, x2, #0
	movz x27, #0, lsl #0
	sub x9, x24, #12
	cbz x9, 20f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 22f
	lsr x14, x13, #2
	cbz x14, 23f
	lsr x14, x13, #3
	cbz x14, 25f
26:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 26b
25:
	lsr x14, x13, #2
	cbz x14, 27f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
27:
	cbz x13, 28f
29:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 29b
28:
	b 24f
23:
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
24:
22:
	cbz x25, 211f
	movz x3, #1, lsl #0
	b 212f
211:
	movz x3, #0, lsl #0
212:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 21f
20:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
21:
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
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #768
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
	movz x0, #0, lsl #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
213:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 213b
	add sp, sp, #768
	ret
	.p2align 6

vg_aes_gcm_stream_aad_aes:
	sub sp, sp, #768
	add x5, sp, #0
	str x20, [x5, #136]
	str x21, [x5, #144]
	str x22, [x5, #152]
	str x23, [x5, #160]
	str x24, [x5, #168]
	str x25, [x5, #176]
	str x26, [x5, #184]
	str x27, [x5, #192]
	str x28, [x5, #200]
	str x30, [x5, #208]
	str x19, [x5, #128]
	add x19, x5, #0
	add x20, x1, #0
	add x21, x0, #0
	add x23, x3, #0
	add x24, x4, #0
	movz x9, #15, lsl #0
	and x25, x2, x9
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 20f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 22f
	add x10, x9, #0
	b 23f
22:
	add x10, x24, #0
23:
	b 21f
20:
	add x10, x9, #0
21:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 24f
25:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 25b
24:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 26f
	movz x3, #0, lsl #0
	b 27f
26:
	movz x3, #1, lsl #0
27:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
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
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #768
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
	movz x0, #0, lsl #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
217:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 217b
	add sp, sp, #768
	ret
	.p2align 6

vg_aes_gcm_stream_encrypt_aes:
	sub sp, sp, #768
	add x7, sp, #0
	str x20, [x7, #136]
	str x21, [x7, #144]
	str x22, [x7, #152]
	str x23, [x7, #160]
	str x24, [x7, #168]
	str x25, [x7, #176]
	str x26, [x7, #184]
	str x27, [x7, #192]
	str x28, [x7, #200]
	str x30, [x7, #208]
	str x19, [x7, #128]
	add x19, x7, #0
	add x20, x2, #0
	add x21, x0, #0
	add x22, x1, #0
	add x26, x6, #0
	add x27, x4, #0
	add x28, x5, #0
	movz x9, #15, lsl #0
	and x25, x3, x9
	cbz x26, 20f
	cbz x27, 22f
	movz x25, #0, lsl #0
22:
	b 21f
20:
	movz x25, #0, lsl #0
21:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 23f
	lsr x14, x13, #2
	cbz x14, 24f
	lsr x14, x13, #3
	cbz x14, 26f
27:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 27b
26:
	lsr x14, x13, #2
	cbz x14, 28f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
28:
	cbz x13, 29f
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
29:
	b 25f
24:
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
25:
23:
	cbz x25, 212f
	movz x3, #1, lsl #0
	b 213f
212:
	movz x3, #0, lsl #0
213:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x25, 214f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 216f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 218f
	add x10, x9, #0
	b 219f
218:
	add x10, x24, #0
219:
	b 217f
216:
	add x10, x9, #0
217:
	b 215f
214:
	movz x10, #0, lsl #0
215:
	add x11, x20, x25
	add x11, x11, #64
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 220f
221:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
220:
	add x23, x23, x10
	sub x24, x24, x10
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 222f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 223f
222:
	movz x4, #0, lsl #0
223:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 224f
	lsr x14, x13, #2
	cbz x14, 225f
	lsr x14, x13, #3
	cbz x14, 227f
228:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 228b
227:
	lsr x14, x13, #2
	cbz x14, 229f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
229:
	cbz x13, 230f
231:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
230:
	b 226f
225:
232:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
226:
224:
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 233f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 234f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 236f
	add x10, x9, #0
	b 237f
236:
	add x10, x24, #0
237:
	b 235f
234:
	add x10, x9, #0
235:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 238f
239:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 239b
238:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 240f
	movz x3, #0, lsl #0
	b 241f
240:
	movz x3, #1, lsl #0
241:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 242f
	lsr x14, x13, #2
	cbz x14, 243f
	lsr x14, x13, #3
	cbz x14, 245f
246:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 246b
245:
	lsr x14, x13, #2
	cbz x14, 247f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
247:
	cbz x13, 248f
249:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 249b
248:
	b 244f
243:
250:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 250b
244:
242:
233:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #768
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
	movz x0, #0, lsl #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
251:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 251b
	add sp, sp, #768
	ret
	.p2align 6

vg_aes_gcm_stream_decrypt_aes:
	sub sp, sp, #768
	add x7, sp, #0
	str x20, [x7, #136]
	str x21, [x7, #144]
	str x22, [x7, #152]
	str x23, [x7, #160]
	str x24, [x7, #168]
	str x25, [x7, #176]
	str x26, [x7, #184]
	str x27, [x7, #192]
	str x28, [x7, #200]
	str x30, [x7, #208]
	str x19, [x7, #128]
	add x19, x7, #0
	add x20, x2, #0
	add x21, x0, #0
	add x22, x1, #0
	add x26, x6, #0
	add x27, x4, #0
	add x28, x5, #0
	movz x9, #15, lsl #0
	and x25, x3, x9
	cbz x26, 20f
	cbz x27, 22f
	movz x25, #0, lsl #0
22:
	b 21f
20:
	movz x25, #0, lsl #0
21:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 23f
	lsr x14, x13, #2
	cbz x14, 24f
	lsr x14, x13, #3
	cbz x14, 26f
27:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 27b
26:
	lsr x14, x13, #2
	cbz x14, 28f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
28:
	cbz x13, 29f
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
29:
	b 25f
24:
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
25:
23:
	cbz x25, 212f
	movz x3, #1, lsl #0
	b 213f
212:
	movz x3, #0, lsl #0
213:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 214f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 215f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 217f
	add x10, x9, #0
	b 218f
217:
	add x10, x24, #0
218:
	b 216f
215:
	add x10, x9, #0
216:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 219f
220:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 220b
219:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 221f
	movz x3, #0, lsl #0
	b 222f
221:
	movz x3, #1, lsl #0
222:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 223f
	lsr x14, x13, #2
	cbz x14, 224f
	lsr x14, x13, #3
	cbz x14, 226f
227:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 227b
226:
	lsr x14, x13, #2
	cbz x14, 228f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
228:
	cbz x13, 229f
230:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 230b
229:
	b 225f
224:
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
225:
223:
214:
	add x23, x28, #0
	add x24, x26, #0
	cbz x25, 232f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 234f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 236f
	add x10, x9, #0
	b 237f
236:
	add x10, x24, #0
237:
	b 235f
234:
	add x10, x9, #0
235:
	b 233f
232:
	movz x10, #0, lsl #0
233:
	add x11, x20, x25
	add x11, x11, #64
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 238f
239:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 239b
238:
	add x23, x23, x10
	sub x24, x24, x10
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 240f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 241f
240:
	movz x4, #0, lsl #0
241:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 242f
	lsr x14, x13, #2
	cbz x14, 243f
	lsr x14, x13, #3
	cbz x14, 245f
246:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 246b
245:
	lsr x14, x13, #2
	cbz x14, 247f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
247:
	cbz x13, 248f
249:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 249b
248:
	b 244f
243:
250:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 250b
244:
242:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #768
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
	movz x0, #0, lsl #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
251:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 251b
	add sp, sp, #768
	ret
	.p2align 6

vg_aes_gcm_stream_finish_aes:
	sub sp, sp, #768
	add x6, sp, #0
	str x20, [x6, #136]
	str x21, [x6, #144]
	str x22, [x6, #152]
	str x23, [x6, #160]
	str x24, [x6, #168]
	str x25, [x6, #176]
	str x26, [x6, #184]
	str x27, [x6, #192]
	str x28, [x6, #200]
	str x30, [x6, #208]
	str x19, [x6, #128]
	add x19, x6, #0
	add x20, x2, #0
	add x21, x0, #0
	add x22, x1, #0
	add x26, x3, #0
	add x27, x4, #0
	add x28, x5, #0
	cbz x27, 20f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 21f
20:
	movz x9, #15, lsl #0
	and x25, x26, x9
21:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 22f
	lsr x14, x13, #2
	cbz x14, 23f
	lsr x14, x13, #3
	cbz x14, 25f
26:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 26b
25:
	lsr x14, x13, #2
	cbz x14, 27f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
27:
	cbz x13, 28f
29:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 29b
28:
	b 24f
23:
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
24:
22:
	cbz x25, 211f
	movz x3, #1, lsl #0
	b 212f
211:
	movz x3, #0, lsl #0
212:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	ldr x9, [x20, #16]
	str x9, [x19, #0]
	ldr x9, [x20, #24]
	str x9, [x19, #8]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x19, #0
	movz x4, #1, lsl #0
	add x5, x19, #512
	bl {vg_aes_ctr32_aes}
	ldr x9, [x19, #0]
	str x9, [x28, #0]
	ldr x9, [x19, #8]
	str x9, [x28, #8]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #768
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
	movz x0, #0, lsl #0
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
213:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 213b
	add sp, sp, #768
	ret
	.p2align 6

vg_aes_gcm_stream_verify_aes:
	sub sp, sp, #768
	add x7, sp, #0
	str x20, [x7, #136]
	str x21, [x7, #144]
	str x22, [x7, #152]
	str x23, [x7, #160]
	str x24, [x7, #168]
	str x25, [x7, #176]
	str x26, [x7, #184]
	str x27, [x7, #192]
	str x28, [x7, #200]
	str x30, [x7, #208]
	str x19, [x7, #128]
	add x19, x7, #0
	add x20, x2, #0
	add x21, x0, #0
	add x22, x1, #0
	add x26, x3, #0
	add x27, x4, #0
	add x28, x6, #0
	add x12, x5, #0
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
	cbz x27, 26f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 27f
26:
	movz x9, #15, lsl #0
	and x25, x26, x9
27:
	add x12, x20, #32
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
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 219f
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
	b 220f
219:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 221f
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
221:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 223f
224:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 224b
223:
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
220:
	movz x0, #1, lsl #0
	sub x0, x0, x10
	b 21f
20:
	movz x0, #0, lsl #0
21:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #768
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
	sub sp, sp, #768
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
225:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 225b
	add sp, sp, #768
	ret
	.p2align 6

vg_aes_gcm_seal_gather_prepared_aes:
	ldr x9, [sp, #8]
	lsr x9, x9, #10
	cbnz x9, 20f
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [x16, #16]
	ldr x17, [sp, #40]
	str x17, [x16, #0]
	ldr x17, [sp, #48]
	str x17, [x16, #8]
	ldr x11, [sp, #32]
	cbz x7, 22f
23:
	ldr x12, [x6, #0]
	ldr x13, [x6, #8]
	add x6, x6, #16
	lsr x14, x13, #4
	cbz x14, 24f
25:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 25b
24:
	movz x15, #15, lsl #0
	and x13, x13, x15
	cbz x13, 26f
	lsr x14, x13, #3
	cbz x14, 27f
28:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 28b
27:
	lsr x14, x13, #2
	cbz x14, 29f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
29:
	cbz x13, 210f
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
210:
26:
	sub x7, x7, #1
	cbnz x7, 23b
22:
	movi v0.2d, #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	ldr x6, [sp, #32]
	add x7, x6, #0
	bl {vg_aes_gcm_seal_contiguous_prepared_aes}
	ldr x30, [sp, #16]
	add sp, sp, #32
21:
	ret
20:
	sub sp, sp, #800
	add x16, sp, #0
	ldr x17, [sp, #800]
	str x17, [x16, #0]
	ldr x17, [sp, #808]
	str x17, [x16, #8]
	ldr x17, [sp, #816]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x6, [x19, #336]
	str x7, [x19, #344]
	ldr x9, [sp, #0]
	str x9, [x19, #232]
	ldr x9, [sp, #8]
	str x9, [x19, #240]
	ldr x10, [sp, #16]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 212f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 214f
	lsr x14, x13, #2
	cbz x14, 215f
	lsr x14, x13, #3
	cbz x14, 217f
218:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 218b
217:
	lsr x14, x13, #2
	cbz x14, 219f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
219:
	cbz x13, 220f
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
220:
	b 216f
215:
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
216:
214:
	cbz x25, 223f
	movz x3, #1, lsl #0
	b 224f
223:
	movz x3, #0, lsl #0
224:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 213f
212:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
213:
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
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 225f
	lsr x14, x13, #2
	cbz x14, 226f
	lsr x14, x13, #3
	cbz x14, 228f
229:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 229b
228:
	lsr x14, x13, #2
	cbz x14, 230f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
230:
	cbz x13, 231f
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
231:
	b 227f
226:
233:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 233b
227:
225:
	ldr x25, [x19, #224]
	movz x9, #15, lsl #0
	and x25, x25, x9
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 234f
	lsr x14, x13, #2
	cbz x14, 235f
	lsr x14, x13, #3
	cbz x14, 237f
238:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 238b
237:
	lsr x14, x13, #2
	cbz x14, 239f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
239:
	cbz x13, 240f
241:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 241b
240:
	b 236f
235:
242:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 242b
236:
234:
	cbz x25, 243f
	movz x3, #1, lsl #0
	b 244f
243:
	movz x3, #0, lsl #0
244:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	ldr x27, [x19, #336]
	ldr x28, [x19, #344]
	ldr x26, [x19, #232]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	cbz x28, 245f
246:
	ldr x23, [x27, #0]
	ldr x24, [x27, #8]
	add x27, x27, #16
	cbz x25, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, #64
	add x11, x11, x25
	add x25, x25, x10
	movz x9, #15, lsl #0
	and x25, x25, x9
	cbz x10, 252f
253:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 253b
252:
247:
	cbz x24, 254f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 255f
	cbz x24, 256f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 257f
256:
	movz x4, #0, lsl #0
257:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	cbz x10, 258f
259:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 259b
258:
255:
254:
	sub x28, x28, #1
	cbnz x28, 246b
245:
	ldr x23, [x19, #352]
	sub x24, x26, x23
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 260f
	lsr x14, x13, #2
	cbz x14, 261f
	lsr x14, x13, #3
	cbz x14, 263f
264:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 264b
263:
	lsr x14, x13, #2
	cbz x14, 265f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
265:
	cbz x13, 266f
267:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 267b
266:
	b 262f
261:
268:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 268b
262:
260:
	add x25, x24, #0
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 269f
	lsr x14, x13, #2
	cbz x14, 270f
	lsr x14, x13, #3
	cbz x14, 272f
273:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 273b
272:
	lsr x14, x13, #2
	cbz x14, 274f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
274:
	cbz x13, 275f
276:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 276b
275:
	b 271f
270:
277:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 277b
271:
269:
	cbz x25, 278f
	movz x3, #1, lsl #0
	b 279f
278:
	movz x3, #0, lsl #0
279:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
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
	bl {vg_ghash_aes}
	ldr x9, [x20, #16]
	str x9, [x19, #0]
	ldr x9, [x20, #24]
	str x9, [x19, #8]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x19, #0
	movz x4, #1, lsl #0
	add x5, x19, #512
	bl {vg_aes_ctr32_aes}
	ldr x28, [x19, #248]
	ldr x9, [x19, #0]
	str x9, [x28, #0]
	ldr x9, [x19, #8]
	str x9, [x28, #8]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #800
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
	movz x0, #0, lsl #0
	sub sp, sp, #800
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
280:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 280b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #800
	b 21b
	.p2align 6

vg_aes_gcm_seal_contiguous_prepared_aes:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub x10, x3, #12
	movz x9, #17, lsl #0
	subs x11, x5, x9
	csel x10, x9, x10, hs
	cbz x10, 20f
	sub sp, sp, #800
	add x16, sp, #0
	ldr x17, [sp, #800]
	str x17, [x16, #0]
	ldr x17, [sp, #808]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x7, [x19, #336]
	ldr x9, [sp, #0]
	str x9, [x19, #240]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 22f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 24f
	lsr x14, x13, #2
	cbz x14, 25f
	lsr x14, x13, #3
	cbz x14, 27f
28:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 28b
27:
	lsr x14, x13, #2
	cbz x14, 29f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
29:
	cbz x13, 210f
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
210:
	b 26f
25:
212:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 212b
26:
24:
	cbz x25, 213f
	movz x3, #1, lsl #0
	b 214f
213:
	movz x3, #0, lsl #0
214:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 23f
22:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
23:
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
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 215f
	bl {vg_ghash_aes}
215:
	cbz x24, 216f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 217f
	lsr x14, x13, #2
	cbz x14, 218f
	lsr x14, x13, #3
	cbz x14, 220f
221:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 221b
220:
	lsr x14, x13, #2
	cbz x14, 222f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
222:
	cbz x13, 223f
224:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 224b
223:
	b 219f
218:
225:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 225b
219:
217:
	cbz x25, 226f
	movz x3, #1, lsl #0
	b 227f
226:
	movz x3, #0, lsl #0
227:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
216:
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	ldr x26, [x19, #336]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	add x9, x24, #256
	lsr x9, x9, #10
	cbz x9, 228f
	ldr x2, [x19, #352]
	sub x3, x26, x2
	lsr x3, x3, #4
	cbz x3, 229f
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	bl {vg_ghash_aes}
229:
	add x15, x23, #0
	add x23, x26, #0
	add x26, x24, #0
	ldr x5, [sp, #816]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	bl {vg_aes_gcm_seal_batches_aes}
	add x26, x9, #0
	add x23, x15, #0
	movz x10, #127, lsl #0
	and x24, x24, x10
	str x26, [x19, #352]
228:
	cbz x24, 230f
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
	cbz x4, 231f
	bl {vg_aes_ctr32_to_aes}
231:
	cbz x24, 232f
	cbz x24, 233f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 234f
233:
	movz x4, #0, lsl #0
234:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 235f
	lsr x12, x24, #2
	cbnz x12, 237f
	cbz x10, 239f
240:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 240b
239:
	b 238f
237:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
238:
	b 236f
235:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
236:
232:
230:
	ldr x23, [x19, #352]
	sub x24, x26, x23
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 241f
	bl {vg_ghash_aes}
241:
	cbz x24, 242f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 243f
	lsr x14, x13, #2
	cbz x14, 244f
	lsr x14, x13, #3
	cbz x14, 246f
247:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 247b
246:
	lsr x14, x13, #2
	cbz x14, 248f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
248:
	cbz x13, 249f
250:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 250b
249:
	b 245f
244:
251:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 251b
245:
243:
	cbz x25, 252f
	movz x3, #1, lsl #0
	b 253f
252:
	movz x3, #0, lsl #0
253:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
242:
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	ldr x26, [x19, #240]
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 254f
	cbz x14, 256f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 257f
256:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
257:
	b 255f
254:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
255:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #800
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
	movz x0, #0, lsl #0
	sub sp, sp, #800
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
258:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 258b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #800
	b 21f
20:
	ldr x10, [sp, #0]
	add x10, x10, #31
	lsr x11, x10, #7
	cbz x11, 259f
	lsr x11, x10, #8
	cbz x11, 261f
	add x11, x10, #225
	lsr x11, x11, #10
	cbz x11, 263f
	sub sp, sp, #800
	add x16, sp, #0
	ldr x17, [sp, #800]
	str x17, [x16, #0]
	ldr x17, [sp, #808]
	str x17, [x16, #8]
	ldr x17, [sp, #816]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x19, #16
	add x21, x0, #0
	add x22, x1, #0
	str x5, [x19, #224]
	str x6, [x19, #232]
	str x7, [x19, #320]
	ldr x7, [sp, #0]
	str x7, [x19, #240]
	add x23, x2, #0
	ldr x28, [sp, #8]
	ldr x8, [sp, #16]
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	ldr q16, [x8, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 265f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 266f
	lsr x14, x13, #2
	cbz x14, 267f
	lsr x14, x13, #3
	cbz x14, 269f
270:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 270b
269:
	lsr x14, x13, #2
	cbz x14, 271f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
271:
	cbz x13, 272f
273:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 273b
272:
	b 268f
267:
274:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 274b
268:
266:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
265:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	lsr x9, x26, #7
	cbz x9, 275f
	ldr x5, [sp, #16]
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	str q24, [x19, #512]
	str q25, [x19, #528]
	str q26, [x19, #544]
	str q27, [x19, #560]
	str q28, [x19, #576]
	str q29, [x19, #592]
	str q30, [x19, #608]
	str q31, [x19, #624]
	eor v2.16b, v30.16b, v22.16b
	eor v3.16b, v29.16b, v21.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #640]
	eor v2.16b, v28.16b, v20.16b
	eor v3.16b, v27.16b, v19.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #656]
	eor v2.16b, v26.16b, v18.16b
	eor v3.16b, v25.16b, v17.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #672]
	eor v2.16b, v24.16b, v16.16b
	eor v3.16b, v31.16b, v23.16b
	ext v4.16b, v2.16b, v3.16b, #8
	str q4, [x19, #688]
	add x15, x23, #0
	ldr x23, [x19, #320]
	bl {vg_aes_gcm_seal_batches_aes}
	ldr x23, [x19, #232]
275:
	lsl x9, x26, #57
	cbz x9, 276f
	ldr x27, [x19, #320]
	lsr x9, x26, #7
	lsl x9, x9, #7
	add x23, x23, x9
	add x27, x27, x9
	sub x24, x26, x9
	add x26, x27, #0
	movz x25, #0, lsl #0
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
	cbz x4, 278f
	bl {vg_aes_ctr32_to_aes}
278:
	cbz x24, 279f
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 280f
	cbz x14, 282f
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #208]
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
	b 283f
282:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	ldr q29, [x21, #192]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
283:
	b 281f
280:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ldr q29, [x21, #160]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
281:
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 284f
	lsr x12, x24, #2
	cbnz x12, 286f
	cbz x10, 288f
289:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 289b
288:
	b 287f
286:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
287:
	b 285f
284:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
285:
279:
	ldr x26, [x19, #240]
	add x23, x27, #0
	lsr x9, x26, #7
	lsl x9, x9, #7
	sub x24, x26, x9
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 290f
	lsr x9, x3, #1
	cbz x9, 291f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 292f
291:
	bl {vg_ghash_aes}
292:
290:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 293f
	lsr x9, x26, #4
	cbz x9, 294f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 295f
294:
	cbz x13, 296f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 297f
	lsr x14, x13, #2
	cbz x14, 298f
	lsr x14, x13, #3
	cbz x14, 2100f
2101:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2101b
2100:
	lsr x14, x13, #2
	cbz x14, 2102f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2102:
	cbz x13, 2103f
2104:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2104b
2103:
	b 299f
298:
2105:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2105b
299:
297:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
296:
295:
293:
	b 277f
276:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
277:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2106f
	cbz x14, 2108f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 2109f
2108:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2109:
	b 2107f
2106:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2107:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #800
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
	movz x0, #0, lsl #0
	sub sp, sp, #800
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
2110:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2110b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #800
	b 264f
263:
	sub sp, sp, #800
	add x16, sp, #0
	ldr x17, [sp, #800]
	str x17, [x16, #0]
	ldr x17, [sp, #808]
	str x17, [x16, #8]
	ldr x17, [sp, #816]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x20, x19, #16
	add x21, x0, #0
	add x22, x1, #0
	str x5, [x19, #224]
	str x6, [x19, #232]
	str x7, [x19, #320]
	ldr x7, [sp, #0]
	str x7, [x19, #240]
	add x23, x2, #0
	ldr x28, [sp, #8]
	ldr x8, [sp, #16]
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	ldr q16, [x8, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2111f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2112f
	lsr x14, x13, #2
	cbz x14, 2113f
	lsr x14, x13, #3
	cbz x14, 2115f
2116:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2116b
2115:
	lsr x14, x13, #2
	cbz x14, 2117f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2117:
	cbz x13, 2118f
2119:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2119b
2118:
	b 2114f
2113:
2120:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2120b
2114:
2112:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2111:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	ldr x27, [x19, #320]
	add x24, x26, #0
	add x26, x27, #0
	movz x25, #0, lsl #0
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
	cbz x4, 2121f
	bl {vg_aes_ctr32_to_aes}
2121:
	cbz x24, 2122f
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2123f
	cbz x14, 2125f
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #208]
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
	b 2126f
2125:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	ldr q29, [x21, #192]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
2126:
	b 2124f
2123:
	ldr q28, [x20, #48]
	ldr q29, [x21, #0]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #112]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ldr q29, [x21, #160]
	eor v28.16b, v28.16b, v29.16b
	str q28, [x20, #64]
2124:
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 2127f
	lsr x12, x24, #2
	cbnz x12, 2129f
	cbz x10, 2131f
2132:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 2132b
2131:
	b 2130f
2129:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
2130:
	b 2128f
2127:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
2128:
2122:
	ldr x26, [x19, #240]
	add x23, x27, #0
	add x24, x26, #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 2133f
	lsr x9, x3, #1
	cbz x9, 2134f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 2135f
2134:
	bl {vg_ghash_aes}
2135:
2133:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2136f
	lsr x9, x26, #4
	cbz x9, 2137f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2138f
2137:
	cbz x13, 2139f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2140f
	lsr x14, x13, #2
	cbz x14, 2141f
	lsr x14, x13, #3
	cbz x14, 2143f
2144:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2144b
2143:
	lsr x14, x13, #2
	cbz x14, 2145f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2145:
	cbz x13, 2146f
2147:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2147b
2146:
	b 2142f
2141:
2148:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2148b
2142:
2140:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2139:
2138:
2136:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2149f
	cbz x14, 2151f
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	lsl x9, x26, #3
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	mov v6.d[1], x9
	ldr q29, [x21, #32]
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	movi v3.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	movi v5.2d, #0
	aese v28.16b, v29.16b
	pmull v7.1q, v6.1d, v24.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #80]
	eor v5.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v24.2d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #96]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v3.1d, v1.1d
	ldr q29, [x21, #144]
	aese v28.16b, v29.16b
	ext v3.16b, v3.16b, v3.16b, #8
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v3.16b
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #176]
	pmull v7.1q, v4.1d, v1.1d
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #192]
	eor v5.16b, v5.16b, v4.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #208]
	eor v0.16b, v5.16b, v7.16b
	aese v28.16b, v29.16b
	ldr q29, [x21, #224]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
	b 2152f
2151:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #16]
	mov v6.d[0], x10
	aese v28.16b, v29.16b
	mov v6.d[1], x9
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	eor v6.16b, v6.16b, v0.16b
	aese v28.16b, v29.16b
	movi v3.2d, #0
	aesmc v28.16b, v28.16b
	movi v4.2d, #0
	ldr q29, [x21, #48]
	aese v28.16b, v29.16b
	movi v5.2d, #0
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v24.1d
	ldr q29, [x21, #64]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v24.2d
	ldr q29, [x21, #80]
	eor v3.16b, v3.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #96]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	aesmc v28.16b, v28.16b
	pmull2 v7.1q, v6.2d, v16.2d
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #128]
	ext v3.16b, v3.16b, v3.16b, #8
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v3.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #144]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull v7.1q, v4.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v5.16b, v5.16b, v5.16b, #8
	ldr q29, [x21, #160]
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v4.16b
	aesmc v28.16b, v28.16b
	ext v7.16b, v7.16b, v7.16b, #8
	ldr q29, [x21, #176]
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #192]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2152:
	b 2150f
2149:
	ldr q28, [x20, #0]
	ldr x10, [x19, #224]
	ldr q29, [x21, #0]
	lsl x10, x10, #3
	aese v28.16b, v29.16b
	lsl x9, x26, #3
	aesmc v28.16b, v28.16b
	mov v6.d[0], x10
	ldr q29, [x21, #16]
	mov v6.d[1], x9
	aese v28.16b, v29.16b
	eor v6.16b, v6.16b, v0.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #32]
	movi v3.2d, #0
	aese v28.16b, v29.16b
	movi v4.2d, #0
	aesmc v28.16b, v28.16b
	movi v5.2d, #0
	ldr q29, [x21, #48]
	pmull v7.1q, v6.1d, v24.1d
	aese v28.16b, v29.16b
	eor v5.16b, v5.16b, v7.16b
	aesmc v28.16b, v28.16b
	ldr q29, [x21, #64]
	pmull2 v7.1q, v6.2d, v24.2d
	aese v28.16b, v29.16b
	eor v3.16b, v3.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v6.1d, v16.1d
	ldr q29, [x21, #80]
	eor v4.16b, v4.16b, v7.16b
	aese v28.16b, v29.16b
	pmull2 v7.1q, v6.2d, v16.2d
	aesmc v28.16b, v28.16b
	eor v4.16b, v4.16b, v7.16b
	ldr q29, [x21, #96]
	aese v28.16b, v29.16b
	pmull v7.1q, v3.1d, v1.1d
	aesmc v28.16b, v28.16b
	ext v3.16b, v3.16b, v3.16b, #8
	ldr q29, [x21, #112]
	eor v4.16b, v4.16b, v3.16b
	aese v28.16b, v29.16b
	eor v4.16b, v4.16b, v7.16b
	aesmc v28.16b, v28.16b
	pmull v7.1q, v4.1d, v1.1d
	ldr q29, [x21, #128]
	aese v28.16b, v29.16b
	ext v5.16b, v5.16b, v5.16b, #8
	aesmc v28.16b, v28.16b
	eor v5.16b, v5.16b, v4.16b
	ldr q29, [x21, #144]
	ext v7.16b, v7.16b, v7.16b, #8
	aese v28.16b, v29.16b
	eor v0.16b, v5.16b, v7.16b
	ldr q29, [x21, #160]
	rev64 v0.16b, v0.16b
	eor v28.16b, v28.16b, v29.16b
	eor v0.16b, v0.16b, v28.16b
	str q0, [x28, #0]
2150:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #800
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
	movz x0, #0, lsl #0
	sub sp, sp, #800
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
2153:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2153b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #800
264:
	b 262f
261:
	sub sp, sp, #752
	add x9, sp, #0
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x21, x0, #0
	add x22, x1, #0
	add x23, x2, #0
	add x24, x5, #0
	ldr x26, [sp, #752]
	add x25, x26, #15
	lsr x25, x25, #4
	lsl x25, x25, #4
	movi v0.2d, #0
	str q0, [x19, #480]
	str q0, [x19, #496]
	str q0, [x19, #512]
	str q0, [x19, #528]
	str q0, [x19, #544]
	str q0, [x19, #560]
	str q0, [x19, #576]
	str q0, [x19, #592]
	str q0, [x19, #608]
	str q0, [x19, #624]
	str q0, [x19, #640]
	str q0, [x19, #656]
	str q0, [x19, #672]
	str q0, [x19, #688]
	str q0, [x19, #704]
	str q0, [x19, #720]
	str q0, [x19, #736]
	cbz x24, 2154f
	add x11, x19, #704
	sub x11, x11, x25
	add x12, x4, #0
	add x13, x24, #0
	lsr x14, x13, #2
	cbz x14, 2155f
	lsr x14, x13, #3
	cbz x14, 2157f
2158:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2158b
2157:
	lsr x14, x13, #2
	cbz x14, 2159f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2159:
	cbz x13, 2160f
2161:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2161b
2160:
	b 2156f
2155:
2162:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2162b
2156:
2154:
	sub x11, x26, #129
	lsr x11, x11, #63
	cbnz x11, 2163f
	sub x11, x26, #161
	lsr x11, x11, #63
	cbnz x11, 2165f
	add x27, x6, #0
	add x28, x7, #0
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	orr v7.16b, v31.16b, v31.16b
	movz w12, #2048, lsl #16
	mov v7.s[3], w12
	orr v16.16b, v31.16b, v31.16b
	movz w12, #2304, lsl #16
	mov v16.s[3], w12
	orr v17.16b, v31.16b, v31.16b
	movz w12, #2560, lsl #16
	mov v17.s[3], w12
	orr v18.16b, v31.16b, v31.16b
	movz w12, #2816, lsl #16
	mov v18.s[3], w12
	orr v19.16b, v31.16b, v31.16b
	movz w12, #3072, lsl #16
	mov v19.s[3], w12
	orr v20.16b, v31.16b, v31.16b
	movz w12, #3328, lsl #16
	mov v20.s[3], w12
	orr v21.16b, v31.16b, v31.16b
	movz w12, #3584, lsl #16
	mov v21.s[3], w12
	orr v22.16b, v31.16b, v31.16b
	movz w12, #3840, lsl #16
	mov v22.s[3], w12
	add x9, x21, #0
	sub x10, x22, #1
2167:
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	aese v16.16b, v30.16b
	aesmc v16.16b, v16.16b
	aese v17.16b, v30.16b
	aesmc v17.16b, v17.16b
	aese v18.16b, v30.16b
	aesmc v18.16b, v18.16b
	aese v19.16b, v30.16b
	aesmc v19.16b, v19.16b
	aese v20.16b, v30.16b
	aesmc v20.16b, v20.16b
	aese v21.16b, v30.16b
	aesmc v21.16b, v21.16b
	aese v22.16b, v30.16b
	aesmc v22.16b, v22.16b
	add x9, x9, #16
	sub x10, x10, #1
	cbnz x10, 2167b
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	aese v16.16b, v30.16b
	aese v17.16b, v30.16b
	aese v18.16b, v30.16b
	aese v19.16b, v30.16b
	aese v20.16b, v30.16b
	aese v21.16b, v30.16b
	aese v22.16b, v30.16b
	ldr q30, [x9, #16]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #224]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #240]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #256]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #272]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #288]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #304]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #320]
	eor v7.16b, v7.16b, v30.16b
	str q7, [x19, #336]
	eor v16.16b, v16.16b, v30.16b
	str q16, [x19, #352]
	eor v17.16b, v17.16b, v30.16b
	str q17, [x19, #368]
	eor v18.16b, v18.16b, v30.16b
	str q18, [x19, #384]
	eor v19.16b, v19.16b, v30.16b
	str q19, [x19, #400]
	eor v20.16b, v20.16b, v30.16b
	str q20, [x19, #416]
	eor v21.16b, v21.16b, v30.16b
	str q21, [x19, #432]
	eor v22.16b, v22.16b, v30.16b
	str q22, [x19, #448]
	b 2166f
2165:
	add x27, x6, #0
	add x28, x7, #0
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	orr v7.16b, v31.16b, v31.16b
	movz w12, #2048, lsl #16
	mov v7.s[3], w12
	orr v16.16b, v31.16b, v31.16b
	movz w12, #2304, lsl #16
	mov v16.s[3], w12
	orr v17.16b, v31.16b, v31.16b
	movz w12, #2560, lsl #16
	mov v17.s[3], w12
	orr v18.16b, v31.16b, v31.16b
	movz w12, #2816, lsl #16
	mov v18.s[3], w12
	add x9, x21, #0
	sub x10, x22, #1
2168:
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	aese v16.16b, v30.16b
	aesmc v16.16b, v16.16b
	aese v17.16b, v30.16b
	aesmc v17.16b, v17.16b
	aese v18.16b, v30.16b
	aesmc v18.16b, v18.16b
	add x9, x9, #16
	sub x10, x10, #1
	cbnz x10, 2168b
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	aese v16.16b, v30.16b
	aese v17.16b, v30.16b
	aese v18.16b, v30.16b
	ldr q30, [x9, #16]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #224]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #240]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #256]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #272]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #288]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #304]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #320]
	eor v7.16b, v7.16b, v30.16b
	str q7, [x19, #336]
	eor v16.16b, v16.16b, v30.16b
	str q16, [x19, #352]
	eor v17.16b, v17.16b, v30.16b
	str q17, [x19, #368]
	eor v18.16b, v18.16b, v30.16b
	str q18, [x19, #384]
2166:
	b 2164f
2163:
	add x27, x6, #0
	add x28, x7, #0
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	orr v7.16b, v31.16b, v31.16b
	movz w12, #2048, lsl #16
	mov v7.s[3], w12
	orr v16.16b, v31.16b, v31.16b
	movz w12, #2304, lsl #16
	mov v16.s[3], w12
	add x9, x21, #0
	sub x10, x22, #1
2169:
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	aese v7.16b, v30.16b
	aesmc v7.16b, v7.16b
	aese v16.16b, v30.16b
	aesmc v16.16b, v16.16b
	add x9, x9, #16
	sub x10, x10, #1
	cbnz x10, 2169b
	ldr q30, [x9, #0]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	aese v7.16b, v30.16b
	aese v16.16b, v30.16b
	ldr q30, [x9, #16]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #224]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #240]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #256]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #272]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #288]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #304]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #320]
	eor v7.16b, v7.16b, v30.16b
	str q7, [x19, #336]
	eor v16.16b, v16.16b, v30.16b
	str q16, [x19, #352]
2164:
	add x1, x19, #240
	add x2, x28, #0
	add x3, x19, #720
	sub x3, x3, x25
	add x0, x27, #0
	add x12, x26, #0
	lsr x13, x12, #4
	movz x14, #15, lsl #0
	and x12, x12, x14
	cbz x13, 2170f
2171:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #0]
	str q0, [x3, #0]
	add x0, x0, #16
	add x1, x1, #16
	add x2, x2, #16
	add x3, x3, #16
	sub x13, x13, #1
	cbnz x13, 2171b
2170:
	cbz x12, 2172f
	lsr x14, x12, #3
	cbnz x14, 2173f
	lsr x14, x12, #2
	cbnz x14, 2175f
2177:
	ldrb w14, [x0, #0]
	ldrb w15, [x1, #0]
	eor w14, w14, w15
	strb w14, [x2, #0]
	strb w14, [x3, #0]
	add x0, x0, #1
	add x1, x1, #1
	add x2, x2, #1
	add x3, x3, #1
	sub x12, x12, #1
	cbnz x12, 2177b
	b 2176f
2175:
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w13, w14, w15
	sub x12, x12, #4
	add x0, x0, x12
	add x1, x1, x12
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x2, #0]
	str w13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str w14, [x2, #0]
	str w14, [x3, #0]
	add x0, x0, #4
	add x1, x1, #4
	add x2, x2, #4
	add x3, x3, #4
2176:
	b 2174f
2173:
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x13, x14, x15
	sub x12, x12, #8
	add x0, x0, x12
	add x1, x1, x12
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x2, #0]
	str x13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str x14, [x2, #0]
	str x14, [x3, #0]
	add x0, x0, #8
	add x1, x1, #8
	add x2, x2, #8
	add x3, x3, #8
2174:
2172:
	ldr x5, [sp, #768]
	lsl x9, x24, #3
	rev x9, x9
	str x9, [x19, #720]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #728]
	add x0, x21, #240
	add x1, x19, #736
	add x2, x19, #480
	movz x3, #16, lsl #0
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x1, #0]
	rev64 v0.16b, v0.16b
	lsr x5, x3, #3
	sub x11, x26, #129
	lsr x11, x11, #63
	cbnz x11, 2178f
	sub x11, x26, #161
	lsr x11, x11, #63
	cbnz x11, 2180f
	cbz x24, 2182f
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #112]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v31.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v31.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v23.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v23.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
	b 2183f
2182:
	sub x11, x26, #193
	lsr x11, x11, #63
	cbnz x11, 2184f
	add x2, x2, #16
	sub x3, x3, #1
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #112
	sub x3, x3, #7
	lsr x5, x3, #3
	b 2185f
2184:
	add x2, x2, #48
	sub x3, x3, #3
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #80
	sub x3, x3, #5
	lsr x5, x3, #3
2185:
2183:
	b 2181f
2180:
	cbz x24, 2186f
	add x2, x2, #64
	sub x3, x3, #4
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #64
	sub x3, x3, #4
	lsr x5, x3, #3
	b 2187f
2186:
	add x2, x2, #80
	sub x3, x3, #5
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #48
	sub x3, x3, #3
	lsr x5, x3, #3
2187:
2181:
	b 2179f
2178:
	cbz x24, 2188f
	add x2, x2, #96
	sub x3, x3, #6
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #32
	sub x3, x3, #2
	lsr x5, x3, #3
	b 2189f
2188:
	sub x11, x26, #113
	lsr x11, x11, #63
	cbnz x11, 2190f
	add x2, x2, #112
	sub x3, x3, #7
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #16
	sub x3, x3, #1
	lsr x5, x3, #3
	b 2191f
2190:
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
2191:
2189:
2179:
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #112]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v31.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v31.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v23.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v23.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
	rev64 v16.16b, v0.16b
	ldr q0, [x19, #224]
	eor v16.16b, v16.16b, v0.16b
	ldr x10, [sp, #760]
	str q16, [x10, #0]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #752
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
	movz x0, #0, lsl #0
	sub sp, sp, #752
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #11, lsl #0
2192:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2192b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #752
262:
	b 260f
259:
	sub sp, sp, #368
	add x9, sp, #0
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
	str x19, [x9, #128]
	add x19, x9, #0
	add x21, x0, #0
	add x22, x1, #0
	add x23, x2, #0
	add x24, x5, #0
	ldr x26, [sp, #368]
	add x25, x26, #15
	lsr x25, x25, #4
	lsl x25, x25, #4
	movi v0.2d, #0
	str q0, [x19, #224]
	str q0, [x19, #240]
	str q0, [x19, #256]
	str q0, [x19, #272]
	str q0, [x19, #288]
	str q0, [x19, #304]
	str q0, [x19, #320]
	str q0, [x19, #336]
	add x11, x19, #320
	sub x11, x11, x25
	add x12, x4, #0
	add x13, x24, #0
	cbz x13, 2193f
	lsr x14, x13, #2
	cbz x14, 2194f
	lsr x14, x13, #3
	cbz x14, 2196f
2197:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2197b
2196:
	lsr x14, x13, #2
	cbz x14, 2198f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2198:
	cbz x13, 2199f
2200:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2200b
2199:
	b 2195f
2194:
2201:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2201b
2195:
2193:
	sub x13, x22, #10
	sub x14, x22, #12
	cbz x13, 2202f
	cbz x14, 2204f
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #192]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #208]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	ldr q30, [x21, #224]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #0]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #16]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #32]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #48]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #64]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #80]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #96]
	b 2205f
2204:
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #160]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #176]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	ldr q30, [x21, #192]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #0]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #16]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #32]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #48]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #64]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #80]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #96]
2205:
	b 2203f
2202:
	ldr x9, [x23, #0]
	ldr w10, [x23, #8]
	mov v31.d[0], x9
	mov v31.s[2], w10
	orr v0.16b, v31.16b, v31.16b
	movz w12, #256, lsl #16
	mov v0.s[3], w12
	orr v1.16b, v31.16b, v31.16b
	movz w12, #512, lsl #16
	mov v1.s[3], w12
	orr v2.16b, v31.16b, v31.16b
	movz w12, #768, lsl #16
	mov v2.s[3], w12
	orr v3.16b, v31.16b, v31.16b
	movz w12, #1024, lsl #16
	mov v3.s[3], w12
	orr v4.16b, v31.16b, v31.16b
	movz w12, #1280, lsl #16
	mov v4.s[3], w12
	orr v5.16b, v31.16b, v31.16b
	movz w12, #1536, lsl #16
	mov v5.s[3], w12
	orr v6.16b, v31.16b, v31.16b
	movz w12, #1792, lsl #16
	mov v6.s[3], w12
	ldr q30, [x21, #0]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #16]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #32]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #48]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #64]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #80]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #96]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #112]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #128]
	aese v0.16b, v30.16b
	aesmc v0.16b, v0.16b
	aese v1.16b, v30.16b
	aesmc v1.16b, v1.16b
	aese v2.16b, v30.16b
	aesmc v2.16b, v2.16b
	aese v3.16b, v30.16b
	aesmc v3.16b, v3.16b
	aese v4.16b, v30.16b
	aesmc v4.16b, v4.16b
	aese v5.16b, v30.16b
	aesmc v5.16b, v5.16b
	aese v6.16b, v30.16b
	aesmc v6.16b, v6.16b
	ldr q30, [x21, #144]
	aese v0.16b, v30.16b
	aese v1.16b, v30.16b
	aese v2.16b, v30.16b
	aese v3.16b, v30.16b
	aese v4.16b, v30.16b
	aese v5.16b, v30.16b
	aese v6.16b, v30.16b
	ldr q30, [x21, #160]
	eor v0.16b, v0.16b, v30.16b
	str q0, [x19, #0]
	eor v1.16b, v1.16b, v30.16b
	str q1, [x19, #16]
	eor v2.16b, v2.16b, v30.16b
	str q2, [x19, #32]
	eor v3.16b, v3.16b, v30.16b
	str q3, [x19, #48]
	eor v4.16b, v4.16b, v30.16b
	str q4, [x19, #64]
	eor v5.16b, v5.16b, v30.16b
	str q5, [x19, #80]
	eor v6.16b, v6.16b, v30.16b
	str q6, [x19, #96]
2203:
	add x1, x19, #16
	add x2, x7, #0
	add x3, x19, #336
	sub x3, x3, x25
	add x0, x6, #0
	add x12, x26, #0
	lsr x13, x12, #4
	movz x14, #15, lsl #0
	and x12, x12, x14
	cbz x13, 2206f
2207:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	eor v0.16b, v0.16b, v1.16b
	str q0, [x2, #0]
	str q0, [x3, #0]
	add x0, x0, #16
	add x1, x1, #16
	add x2, x2, #16
	add x3, x3, #16
	sub x13, x13, #1
	cbnz x13, 2207b
2206:
	cbz x12, 2208f
	lsr x14, x12, #3
	cbnz x14, 2209f
	lsr x14, x12, #2
	cbnz x14, 2211f
2213:
	ldrb w14, [x0, #0]
	ldrb w15, [x1, #0]
	eor w14, w14, w15
	strb w14, [x2, #0]
	strb w14, [x3, #0]
	add x0, x0, #1
	add x1, x1, #1
	add x2, x2, #1
	add x3, x3, #1
	sub x12, x12, #1
	cbnz x12, 2213b
	b 2212f
2211:
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w13, w14, w15
	sub x12, x12, #4
	add x0, x0, x12
	add x1, x1, x12
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x2, #0]
	str w13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str w14, [x2, #0]
	str w14, [x3, #0]
	add x0, x0, #4
	add x1, x1, #4
	add x2, x2, #4
	add x3, x3, #4
2212:
	b 2210f
2209:
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x13, x14, x15
	sub x12, x12, #8
	add x0, x0, x12
	add x1, x1, x12
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x2, #0]
	str x13, [x3, #0]
	add x2, x2, x12
	add x3, x3, x12
	str x14, [x2, #0]
	str x14, [x3, #0]
	add x0, x0, #8
	add x1, x1, #8
	add x2, x2, #8
	add x3, x3, #8
2210:
2208:
	ldr x5, [sp, #384]
	lsl x9, x24, #3
	rev x9, x9
	str x9, [x19, #336]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #344]
	add x0, x21, #240
	add x1, x19, #352
	movi v0.2d, #0
	str q0, [x1, #0]
	add x2, x19, #224
	movz x3, #8, lsl #0
	ldr q16, [x5, #16]
	ext v24.16b, v16.16b, v16.16b, #8
	ldr q17, [x5, #0]
	ext v25.16b, v17.16b, v17.16b, #8
	ldr q18, [x5, #48]
	ext v26.16b, v18.16b, v18.16b, #8
	ldr q19, [x5, #32]
	ext v27.16b, v19.16b, v19.16b, #8
	ldr q20, [x5, #80]
	ext v28.16b, v20.16b, v20.16b, #8
	ldr q21, [x5, #64]
	ext v29.16b, v21.16b, v21.16b, #8
	ldr q22, [x5, #112]
	ext v30.16b, v22.16b, v22.16b, #8
	ldr q23, [x5, #96]
	ext v31.16b, v23.16b, v23.16b, #8
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x1, #0]
	rev64 v0.16b, v0.16b
	lsr x5, x3, #3
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	ldr q6, [x2, #16]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v30.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v30.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v22.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v22.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #32]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v29.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v29.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v21.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v21.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #48]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v28.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v28.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v20.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v20.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #64]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v27.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v27.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v19.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v19.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #80]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v26.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v26.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v18.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #96]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #112]
	rev64 v6.16b, v6.16b
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	ldr q6, [x2, #0]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	pmull v7.1q, v6.1d, v31.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v31.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v23.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v23.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
	orr v16.16b, v0.16b, v0.16b
	rev64 v16.16b, v16.16b
	ldr q0, [x19, #0]
	eor v16.16b, v16.16b, v0.16b
	ldr x10, [sp, #376]
	str q16, [x10, #0]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #368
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
	movz x0, #0, lsl #0
	sub sp, sp, #368
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #5, lsl #0
2214:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2214b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #368
260:
21:
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_prepared_aes:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub sp, sp, #800
	add x16, sp, #0
	ldr x17, [sp, #800]
	str x17, [x16, #0]
	ldr x17, [sp, #808]
	str x17, [x16, #8]
	ldr x17, [sp, #816]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	ldr x12, [sp, #0]
	movz x10, #0, lsl #0
	lsr x9, x5, #4
	cbz x9, 20f
	sub x9, x5, #16
	cbz x9, 21f
	movz x10, #1, lsl #0
21:
20:
	sub x9, x24, #12
	cbz x9, 22f
	movz x10, #1, lsl #0
22:
	cbz x10, 23f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 25f
	lsr x13, x28, #4
	cbz x13, 27f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 28f
27:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 29f
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
29:
28:
	sub x9, x24, #12
	cbz x9, 211f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 213f
	lsr x14, x13, #2
	cbz x14, 214f
	lsr x14, x13, #3
	cbz x14, 216f
217:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 217b
216:
	lsr x14, x13, #2
	cbz x14, 218f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
218:
	cbz x13, 219f
220:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 220b
219:
	b 215f
214:
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
215:
213:
	cbz x25, 222f
	movz x3, #1, lsl #0
	b 223f
222:
	movz x3, #0, lsl #0
223:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 212f
211:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
212:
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
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 224f
	lsr x14, x13, #2
	cbz x14, 225f
	lsr x14, x13, #3
	cbz x14, 227f
228:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 228b
227:
	lsr x14, x13, #2
	cbz x14, 229f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
229:
	cbz x13, 230f
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
230:
	b 226f
225:
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
226:
224:
	ldr x9, [x19, #224]
	movz x10, #15, lsl #0
	and x25, x9, x10
	ldr x26, [x19, #240]
	movz x27, #0, lsl #0
	ldr x28, [x19, #232]
	cbz x26, 233f
	cbz x27, 235f
	movz x25, #0, lsl #0
235:
	b 234f
233:
	movz x25, #0, lsl #0
234:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 236f
	lsr x14, x13, #2
	cbz x14, 237f
	lsr x14, x13, #3
	cbz x14, 239f
240:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 240b
239:
	lsr x14, x13, #2
	cbz x14, 241f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
241:
	cbz x13, 242f
243:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 243b
242:
	b 238f
237:
244:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 244b
238:
236:
	cbz x25, 245f
	movz x3, #1, lsl #0
	b 246f
245:
	movz x3, #0, lsl #0
246:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 252f
253:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 253b
252:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 254f
	movz x3, #0, lsl #0
	b 255f
254:
	movz x3, #1, lsl #0
255:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 256f
	lsr x14, x13, #2
	cbz x14, 257f
	lsr x14, x13, #3
	cbz x14, 259f
260:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 260b
259:
	lsr x14, x13, #2
	cbz x14, 261f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
261:
	cbz x13, 262f
263:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 263b
262:
	b 258f
257:
264:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 264b
258:
256:
247:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
	cbz x27, 265f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 266f
265:
	movz x9, #15, lsl #0
	and x25, x26, x9
266:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 267f
	lsr x14, x13, #2
	cbz x14, 268f
	lsr x14, x13, #3
	cbz x14, 270f
271:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 271b
270:
	lsr x14, x13, #2
	cbz x14, 272f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
272:
	cbz x13, 273f
274:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 274b
273:
	b 269f
268:
275:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 275b
269:
267:
	cbz x25, 276f
	movz x3, #1, lsl #0
	b 277f
276:
	movz x3, #0, lsl #0
277:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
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
	bl {vg_aes_ctr32_aes}
	ldr x28, [x19, #248]
	lsr x9, x28, #4
	cbz x9, 278f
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
	b 279f
278:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 280f
281:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 281b
280:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 282f
283:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 283b
282:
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
279:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 284f
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 285f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 286f
285:
	movz x4, #0, lsl #0
286:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 287f
	lsr x14, x13, #2
	cbz x14, 288f
	lsr x14, x13, #3
	cbz x14, 290f
291:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 291b
290:
	lsr x14, x13, #2
	cbz x14, 292f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
292:
	cbz x13, 293f
294:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 294b
293:
	b 289f
288:
295:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 295b
289:
287:
284:
	add x0, x27, #0
	b 26f
25:
	movz x0, #0, lsl #0
26:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 24f
23:
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 296f
	lsr x13, x28, #4
	cbz x13, 298f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 299f
298:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2100f
2101:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2101b
2100:
299:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2102f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2103f
	lsr x14, x13, #2
	cbz x14, 2104f
	lsr x14, x13, #3
	cbz x14, 2106f
2107:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2107b
2106:
	lsr x14, x13, #2
	cbz x14, 2108f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2108:
	cbz x13, 2109f
2110:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2110b
2109:
	b 2105f
2104:
2111:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2111b
2105:
2103:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2102:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	add x24, x26, #0
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2112f
	ldr x5, [sp, #16]
	bl {vg_ghash_with_powers_aes}
	b 2113f
2112:
	bl {vg_ghash_aes}
2113:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2114f
	lsr x9, x26, #4
	cbz x9, 2115f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2116f
2115:
	cbz x13, 2117f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2118f
	lsr x14, x13, #2
	cbz x14, 2119f
	lsr x14, x13, #3
	cbz x14, 2121f
2122:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2122b
2121:
	lsr x14, x13, #2
	cbz x14, 2123f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2123:
	cbz x13, 2124f
2125:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2125b
2124:
	b 2120f
2119:
2126:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2126b
2120:
2118:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2117:
2116:
2114:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2127f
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
	b 2128f
2127:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2129f
2130:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2130b
2129:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2131f
2132:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2132b
2131:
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
2128:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2133f
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	movz x25, #0, lsl #0
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_aes}
	cbz x24, 2134f
	movz x4, #1, lsl #0
	movi v0.2d, #0
	str q0, [x20, #64]
	b 2135f
2134:
	movz x4, #0, lsl #0
2135:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	cbz x24, 2136f
	lsr x9, x26, #4
	cbz x9, 2137f
	movz x9, #16, lsl #0
	sub x9, x9, x24
	dup v1.16b, w9
	adrp x10, {VG_GCM_TAIL_IDX}
	add x10, x10, {VG_GCM_TAIL_IDX}
	ldr q0, [x10, #0]
	sub v0.16b, v0.16b, v1.16b
	ldr q2, [x20, #64]
	tbl v2.16b, {v2.16b}, v0.16b
	sub x10, x23, x9
	ldr q3, [x10, #0]
	eor v3.16b, v3.16b, v2.16b
	str q3, [x10, #0]
	b 2138f
2137:
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 2139f
	lsr x14, x13, #2
	cbz x14, 2140f
	lsr x14, x13, #3
	cbz x14, 2142f
2143:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2143b
2142:
	lsr x14, x13, #2
	cbz x14, 2144f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2144:
	cbz x13, 2145f
2146:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2146b
2145:
	b 2141f
2140:
2147:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2147b
2141:
2139:
2138:
2136:
2133:
	add x0, x27, #0
	b 297f
296:
	movz x0, #0, lsl #0
297:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
24:
	add sp, sp, #800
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
	sub sp, sp, #800
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
2148:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2148b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #800
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_to_prepared_aes:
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
	sub sp, sp, #816
	add x16, sp, #0
	ldr x17, [sp, #816]
	str x17, [x16, #0]
	ldr x17, [sp, #824]
	str x17, [x16, #8]
	ldr x17, [sp, #832]
	str x17, [x16, #16]
	ldr x17, [sp, #840]
	str x17, [x16, #24]
	ldr x17, [sp, #848]
	str x17, [x16, #32]
	add x17, sp, #48
	str x17, [x16, #40]
	ldr x9, [sp, #40]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	movz x10, #0, lsl #0
	lsr x9, x5, #4
	cbz x9, 20f
	sub x9, x5, #16
	cbz x9, 21f
	movz x10, #1, lsl #0
21:
20:
	sub x9, x24, #12
	cbz x9, 22f
	movz x10, #1, lsl #0
22:
	cbz x10, 23f
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 25f
	lsr x13, x28, #4
	cbz x13, 27f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 28f
27:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 29f
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
29:
28:
	sub x9, x24, #12
	cbz x9, 211f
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
	bl {vg_ghash_aes}
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 213f
	lsr x14, x13, #2
	cbz x14, 214f
	lsr x14, x13, #3
	cbz x14, 216f
217:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 217b
216:
	lsr x14, x13, #2
	cbz x14, 218f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
218:
	cbz x13, 219f
220:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 220b
219:
	b 215f
214:
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
215:
213:
	cbz x25, 222f
	movz x3, #1, lsl #0
	b 223f
222:
	movz x3, #0, lsl #0
223:
	add x0, x21, #240
	add x1, x20, #0
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
	b 212f
211:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
212:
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
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 224f
	lsr x14, x13, #2
	cbz x14, 225f
	lsr x14, x13, #3
	cbz x14, 227f
228:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 228b
227:
	lsr x14, x13, #2
	cbz x14, 229f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
229:
	cbz x13, 230f
231:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 231b
230:
	b 226f
225:
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
226:
224:
	ldr x9, [x19, #224]
	movz x10, #15, lsl #0
	and x25, x9, x10
	ldr x26, [x19, #240]
	movz x27, #0, lsl #0
	ldr x28, [x19, #232]
	cbz x26, 233f
	cbz x27, 235f
	movz x25, #0, lsl #0
235:
	b 234f
233:
	movz x25, #0, lsl #0
234:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 236f
	lsr x14, x13, #2
	cbz x14, 237f
	lsr x14, x13, #3
	cbz x14, 239f
240:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 240b
239:
	lsr x14, x13, #2
	cbz x14, 241f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
241:
	cbz x13, 242f
243:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 243b
242:
	b 238f
237:
244:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 244b
238:
236:
	cbz x25, 245f
	movz x3, #1, lsl #0
	b 246f
245:
	movz x3, #0, lsl #0
246:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
	movz x9, #15, lsl #0
	and x25, x27, x9
	add x23, x28, #0
	add x24, x26, #0
	cbz x26, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, x25
	add x11, x11, #32
	add x12, x23, #0
	add x13, x10, #0
	cbz x13, 252f
253:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 253b
252:
	add x23, x23, x10
	sub x24, x24, x10
	add x9, x25, x10
	sub x9, x9, #16
	cbz x9, 254f
	movz x3, #0, lsl #0
	b 255f
254:
	movz x3, #1, lsl #0
255:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x20, #32
	bl {vg_ghash_aes}
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_ghash_aes}
	add x11, x20, #32
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 256f
	lsr x14, x13, #2
	cbz x14, 257f
	lsr x14, x13, #3
	cbz x14, 259f
260:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 260b
259:
	lsr x14, x13, #2
	cbz x14, 261f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
261:
	cbz x13, 262f
263:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 263b
262:
	b 258f
257:
264:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 264b
258:
256:
247:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
	cbz x27, 265f
	movz x9, #15, lsl #0
	and x25, x27, x9
	b 266f
265:
	movz x9, #15, lsl #0
	and x25, x26, x9
266:
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 267f
	lsr x14, x13, #2
	cbz x14, 268f
	lsr x14, x13, #3
	cbz x14, 270f
271:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 271b
270:
	lsr x14, x13, #2
	cbz x14, 272f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
272:
	cbz x13, 273f
274:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 274b
273:
	b 269f
268:
275:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 275b
269:
267:
	cbz x25, 276f
	movz x3, #1, lsl #0
	b 277f
276:
	movz x3, #0, lsl #0
277:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_aes}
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
	bl {vg_ghash_aes}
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
	bl {vg_aes_ctr32_aes}
	ldr x28, [x19, #248]
	lsr x9, x28, #4
	cbz x9, 278f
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
	b 279f
278:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 280f
281:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 281b
280:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 282f
283:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 283b
282:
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
279:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 284f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 286f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 287f
286:
	movz x4, #0, lsl #0
287:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 288f
	lsr x14, x13, #2
	cbz x14, 289f
	lsr x14, x13, #3
	cbz x14, 291f
292:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 292b
291:
	lsr x14, x13, #2
	cbz x14, 293f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
293:
	cbz x13, 294f
295:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 295b
294:
	b 290f
289:
296:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 296b
290:
288:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 297f
	lsr x14, x13, #2
	cbz x14, 298f
	lsr x14, x13, #3
	cbz x14, 2100f
2101:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2101b
2100:
	lsr x14, x13, #2
	cbz x14, 2102f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2102:
	cbz x13, 2103f
2104:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2104b
2103:
	b 299f
298:
2105:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2105b
299:
297:
	b 285f
284:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2106f
2107:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2107b
2106:
285:
	add x0, x27, #0
	b 26f
25:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2108f
2109:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2109b
2108:
26:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	b 24f
23:
	sub x10, x28, #4
	movz x9, #13, lsl #0
	subs x10, x10, x9
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	csel x9, x9, x10, hs
	cbz x9, 2110f
	lsr x13, x28, #4
	cbz x13, 2112f
	ldr q0, [x12, #0]
	str q0, [x19, #0]
	b 2113f
2112:
	add x11, x19, #0
	add x13, x28, #0
	cbz x13, 2114f
2115:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2115b
2114:
2113:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
	add x25, x5, #0
	add x27, x4, #0
	add x23, x6, #0
	add x26, x7, #0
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
	add x0, x21, #240
	ldr q6, [x0, #0]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	movz x6, #3, lsl #0
	movz x7, #17920, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	mov v25.d[0], x7
	mov v25.d[1], x6
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v25.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v25.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v17.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v24.16b, v5.16b, v7.16b
	ext v16.16b, v24.16b, v24.16b, #8
	str q16, [x19, #288]
	str q24, [x19, #304]
	movi v0.2d, #0
	add x13, x25, #0
	add x12, x27, #0
	cbz x13, 2116f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2117f
	lsr x14, x13, #2
	cbz x14, 2118f
	lsr x14, x13, #3
	cbz x14, 2120f
2121:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2121b
2120:
	lsr x14, x13, #2
	cbz x14, 2122f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2122:
	cbz x13, 2123f
2124:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2124b
2123:
	b 2119f
2118:
2125:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2125b
2119:
2117:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2116:
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
	add x24, x26, #0
	movz x25, #0, lsl #0
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	lsr x9, x3, #1
	cbz x9, 2126f
	ldr x5, [sp, #32]
	bl {vg_ghash_with_powers_aes}
	b 2127f
2126:
	bl {vg_ghash_aes}
2127:
	ldr q16, [x19, #288]
	ldr q24, [x19, #304]
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ldr q0, [x20, #16]
	rev64 v0.16b, v0.16b
	add x13, x24, #0
	add x12, x23, #0
	cbz x13, 2128f
	lsr x9, x26, #4
	cbz x9, 2129f
	movz x9, #16, lsl #0
	sub x9, x9, x13
	dup v6.16b, w9
	adrp x11, {VG_GCM_TAIL_IDX}
	add x11, x11, {VG_GCM_TAIL_IDX}
	ldr q7, [x11, #16]
	add v7.16b, v7.16b, v6.16b
	sub x11, x12, x9
	ldr q6, [x11, #0]
	tbl v6.16b, {v6.16b}, v7.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	b 2130f
2129:
	cbz x13, 2131f
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	cbz x13, 2132f
	lsr x14, x13, #2
	cbz x14, 2133f
	lsr x14, x13, #3
	cbz x14, 2135f
2136:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2136b
2135:
	lsr x14, x13, #2
	cbz x14, 2137f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2137:
	cbz x13, 2138f
2139:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2139b
2138:
	b 2134f
2133:
2140:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2140b
2134:
2132:
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
2131:
2130:
2128:
	ldr x10, [x19, #224]
	lsl x9, x10, #3
	rev x9, x9
	str x9, [x19, #96]
	lsl x9, x26, #3
	rev x9, x9
	str x9, [x19, #104]
	ldr q6, [x19, #96]
	rev64 v6.16b, v6.16b
	eor v6.16b, v6.16b, v0.16b
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	pmull v7.1q, v6.1d, v24.1d
	eor v5.16b, v5.16b, v7.16b
	pmull2 v7.1q, v6.2d, v24.2d
	eor v3.16b, v3.16b, v7.16b
	pmull v7.1q, v6.1d, v16.1d
	eor v4.16b, v4.16b, v7.16b
	pmull2 v7.1q, v6.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v0.16b, v5.16b, v7.16b
	rev64 v0.16b, v0.16b
	str q0, [x20, #16]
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
	bl {vg_aes_ctr32_aes}
	lsr x9, x28, #4
	cbz x9, 2141f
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
	b 2142f
2141:
	movz x9, #0, lsl #0
	str x9, [x19, #256]
	str x9, [x19, #264]
	str x9, [x19, #272]
	str x9, [x19, #280]
	add x11, x19, #272
	add x12, x19, #0
	add x13, x28, #0
	cbz x13, 2143f
2144:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2144b
2143:
	add x11, x19, #256
	add x12, x19, #112
	add x13, x28, #0
	cbz x13, 2145f
2146:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2146b
2145:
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
2142:
	movz x27, #1, lsl #0
	sub x27, x27, x10
	cbz x27, 2147f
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
	bl {vg_aes_ctr32_to_aes}
	cbz x24, 2149f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 2150f
2149:
	movz x4, #0, lsl #0
2150:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_aes}
	add x12, x20, #64
	add x11, x23, #0
	add x13, x24, #0
	cbz x13, 2151f
	lsr x14, x13, #2
	cbz x14, 2152f
	lsr x14, x13, #3
	cbz x14, 2154f
2155:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2155b
2154:
	lsr x14, x13, #2
	cbz x14, 2156f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2156:
	cbz x13, 2157f
2158:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2158b
2157:
	b 2153f
2152:
2159:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2159b
2153:
2151:
	add x11, x26, #0
	add x12, x20, #64
	add x13, x24, #0
	cbz x13, 2160f
	lsr x14, x13, #2
	cbz x14, 2161f
	lsr x14, x13, #3
	cbz x14, 2163f
2164:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 2164b
2163:
	lsr x14, x13, #2
	cbz x14, 2165f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
2165:
	cbz x13, 2166f
2167:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2167b
2166:
	b 2162f
2161:
2168:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 2168b
2162:
2160:
	b 2148f
2147:
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2169f
2170:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2170b
2169:
2148:
	add x0, x27, #0
	b 2111f
2110:
	movz x0, #0, lsl #0
	ldr x9, [x19, #320]
	ldr x10, [x19, #240]
	movz x11, #0, lsl #0
	cbz x10, 2171f
2172:
	strb w11, [x9, #0]
	add x9, x9, #1
	sub x10, x10, #1
	cbnz x10, 2172b
2171:
2111:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
24:
	add sp, sp, #816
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
	sub sp, sp, #816
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #12, lsl #0
2173:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2173b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #816
	add sp, sp, #48
	ret
	.p2align 6

vg_aes_gcm_init_neon:
	sub sp, sp, #16
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v9.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_aes_ctr32_neon}
	add x16, x16, {vg_aes_ctr32_neon}
	mov v9.d[0], x16
	bl {vg_aes_gcm_init_core}
	ldr x16, [sp, #8]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #16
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
	mov v9.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #2576
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #2576
	ret
	.p2align 6

vg_aes_gcm_stream_init_neon:
	sub sp, sp, #16
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	bl {vg_aes_gcm_stream_init_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #16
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
	movz x0, #0, lsl #0
	sub sp, sp, #2576
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #2576
	ret
	.p2align 6

vg_aes_gcm_stream_aad_neon:
	sub sp, sp, #16
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	bl {vg_aes_gcm_stream_aad_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #16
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
	movz x0, #0, lsl #0
	sub sp, sp, #2576
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #2576
	ret
	.p2align 6

vg_aes_gcm_stream_encrypt_neon:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32_neon}
	add x16, x16, {vg_aes_ctr32_neon}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_encrypt_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_stream_decrypt_neon:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32_neon}
	add x16, x16, {vg_aes_ctr32_neon}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_decrypt_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_stream_finish_neon:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32_neon}
	add x16, x16, {vg_aes_ctr32_neon}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_finish_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_stream_verify_neon:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32_neon}
	add x16, x16, {vg_aes_ctr32_neon}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_verify_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	add w0, w0, #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_seal_gather_prepared_neon:
	ldr x9, [sp, #8]
	lsr x9, x9, #10
	cbnz x9, 20f
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [x16, #16]
	ldr x17, [sp, #40]
	str x17, [x16, #0]
	ldr x17, [sp, #48]
	str x17, [x16, #8]
	ldr x11, [sp, #32]
	cbz x7, 22f
23:
	ldr x12, [x6, #0]
	ldr x13, [x6, #8]
	add x6, x6, #16
	lsr x14, x13, #4
	cbz x14, 24f
25:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 25b
24:
	movz x15, #15, lsl #0
	and x13, x13, x15
	cbz x13, 26f
	lsr x14, x13, #3
	cbz x14, 27f
28:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 28b
27:
	lsr x14, x13, #2
	cbz x14, 29f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
29:
	cbz x13, 210f
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
210:
26:
	sub x7, x7, #1
	cbnz x7, 23b
22:
	movi v0.2d, #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	ldr x6, [sp, #32]
	add x7, x6, #0
	bl {vg_aes_gcm_seal_contiguous_prepared_neon}
	ldr x30, [sp, #16]
	add sp, sp, #32
21:
	ret
20:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	ldr x17, [sp, #2608]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x6, [x19, #336]
	str x7, [x19, #344]
	ldr x9, [sp, #0]
	str x9, [x19, #232]
	ldr x9, [sp, #8]
	str x9, [x19, #240]
	ldr x10, [sp, #16]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 212f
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
	cbz x13, 214f
	lsr x14, x13, #2
	cbz x14, 215f
	lsr x14, x13, #3
	cbz x14, 217f
218:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 218b
217:
	lsr x14, x13, #2
	cbz x14, 219f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
219:
	cbz x13, 220f
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
220:
	b 216f
215:
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
216:
214:
	cbz x25, 223f
	movz x3, #1, lsl #0
	b 224f
223:
	movz x3, #0, lsl #0
224:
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
	b 213f
212:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
213:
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
	cbz x13, 225f
	lsr x14, x13, #2
	cbz x14, 226f
	lsr x14, x13, #3
	cbz x14, 228f
229:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 229b
228:
	lsr x14, x13, #2
	cbz x14, 230f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
230:
	cbz x13, 231f
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
231:
	b 227f
226:
233:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 233b
227:
225:
	ldr x25, [x19, #224]
	movz x9, #15, lsl #0
	and x25, x25, x9
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 234f
	lsr x14, x13, #2
	cbz x14, 235f
	lsr x14, x13, #3
	cbz x14, 237f
238:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 238b
237:
	lsr x14, x13, #2
	cbz x14, 239f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
239:
	cbz x13, 240f
241:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 241b
240:
	b 236f
235:
242:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 242b
236:
234:
	cbz x25, 243f
	movz x3, #1, lsl #0
	b 244f
243:
	movz x3, #0, lsl #0
244:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	ldr x27, [x19, #336]
	ldr x28, [x19, #344]
	ldr x26, [x19, #232]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	cbz x28, 245f
246:
	ldr x23, [x27, #0]
	ldr x24, [x27, #8]
	add x27, x27, #16
	cbz x25, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, #64
	add x11, x11, x25
	add x25, x25, x10
	movz x9, #15, lsl #0
	and x25, x25, x9
	cbz x10, 252f
253:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 253b
252:
247:
	cbz x24, 254f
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
	bl {vg_aes_ctr32_to_neon}
	cbz x24, 255f
	cbz x24, 256f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 257f
256:
	movz x4, #0, lsl #0
257:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_neon}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	cbz x10, 258f
259:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 259b
258:
255:
254:
	sub x28, x28, #1
	cbnz x28, 246b
245:
	ldr x23, [x19, #352]
	sub x24, x26, x23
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
	cbz x13, 260f
	lsr x14, x13, #2
	cbz x14, 261f
	lsr x14, x13, #3
	cbz x14, 263f
264:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 264b
263:
	lsr x14, x13, #2
	cbz x14, 265f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
265:
	cbz x13, 266f
267:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 267b
266:
	b 262f
261:
268:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 268b
262:
260:
	add x25, x24, #0
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 269f
	lsr x14, x13, #2
	cbz x14, 270f
	lsr x14, x13, #3
	cbz x14, 272f
273:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 273b
272:
	lsr x14, x13, #2
	cbz x14, 274f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
274:
	cbz x13, 275f
276:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 276b
275:
	b 271f
270:
277:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 277b
271:
269:
	cbz x25, 278f
	movz x3, #1, lsl #0
	b 279f
278:
	movz x3, #0, lsl #0
279:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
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
	str x9, [x19, #0]
	ldr x9, [x20, #24]
	str x9, [x19, #8]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x19, #0
	movz x4, #1, lsl #0
	add x5, x19, #512
	bl {vg_aes_ctr32_neon}
	ldr x28, [x19, #248]
	ldr x9, [x19, #0]
	str x9, [x28, #0]
	ldr x9, [x19, #8]
	str x9, [x28, #8]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
280:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 280b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	b 21b
	.p2align 6

vg_aes_gcm_seal_contiguous_prepared_neon:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x7, [x19, #336]
	ldr x9, [sp, #0]
	str x9, [x19, #240]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 20f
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
	cbz x13, 22f
	lsr x14, x13, #2
	cbz x14, 23f
	lsr x14, x13, #3
	cbz x14, 25f
26:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 26b
25:
	lsr x14, x13, #2
	cbz x14, 27f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
27:
	cbz x13, 28f
29:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 29b
28:
	b 24f
23:
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
24:
22:
	cbz x25, 211f
	movz x3, #1, lsl #0
	b 212f
211:
	movz x3, #0, lsl #0
212:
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
	b 21f
20:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
21:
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
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 213f
	bl {vg_ghash_neon}
213:
	cbz x24, 214f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 215f
	lsr x14, x13, #2
	cbz x14, 216f
	lsr x14, x13, #3
	cbz x14, 218f
219:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 219b
218:
	lsr x14, x13, #2
	cbz x14, 220f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
220:
	cbz x13, 221f
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
221:
	b 217f
216:
223:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 223b
217:
215:
	cbz x25, 224f
	movz x3, #1, lsl #0
	b 225f
224:
	movz x3, #0, lsl #0
225:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
214:
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	ldr x26, [x19, #336]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	cbz x24, 226f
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
	cbz x4, 227f
	bl {vg_aes_ctr32_to_neon}
227:
	cbz x24, 228f
	cbz x24, 229f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 230f
229:
	movz x4, #0, lsl #0
230:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_neon}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 231f
	lsr x12, x24, #2
	cbnz x12, 233f
	cbz x10, 235f
236:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 236b
235:
	b 234f
233:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
234:
	b 232f
231:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
232:
228:
226:
	ldr x23, [x19, #352]
	sub x24, x26, x23
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 237f
	bl {vg_ghash_neon}
237:
	cbz x24, 238f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 239f
	lsr x14, x13, #2
	cbz x14, 240f
	lsr x14, x13, #3
	cbz x14, 242f
243:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 243b
242:
	lsr x14, x13, #2
	cbz x14, 244f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
244:
	cbz x13, 245f
246:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 246b
245:
	b 241f
240:
247:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 247b
241:
239:
	cbz x25, 248f
	movz x3, #1, lsl #0
	b 249f
248:
	movz x3, #0, lsl #0
249:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
238:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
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
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x20, #16
	movz x4, #1, lsl #0
	add x5, x19, #512
	ldr x6, [x19, #248]
	bl {vg_aes_ctr32_to_neon}
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
250:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 250b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_prepared_neon:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	ldr x12, [sp, #0]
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
	bl {vg_aes_ctr32_neon}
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
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32_neon}
	cbz x24, 280f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 281f
280:
	movz x4, #0, lsl #0
281:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32_neon}
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 282f
	lsr x14, x13, #2
	cbz x14, 283f
	lsr x14, x13, #3
	cbz x14, 285f
286:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 286b
285:
	lsr x14, x13, #2
	cbz x14, 287f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
287:
	cbz x13, 288f
289:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 289b
288:
	b 284f
283:
290:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 290b
284:
282:
279:
	add x0, x27, #0
	b 21f
20:
	movz x0, #0, lsl #0
21:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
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
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
291:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 291b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_to_prepared_neon:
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
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	bl {vg_aes_ctr32_neon}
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
	bl {vg_aes_ctr32_to_neon}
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
	bl {vg_aes_ctr32_neon}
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
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2608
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
	sub sp, sp, #2608
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
2105:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2105b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #2608
	add sp, sp, #48
	ret
	.p2align 6

vg_aes_gcm_init:
	sub sp, sp, #16
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v9.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_aes_ctr32}
	add x16, x16, {vg_aes_ctr32}
	mov v9.d[0], x16
	bl {vg_aes_gcm_init_core}
	ldr x16, [sp, #8]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #16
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
	mov v9.d[1], x1
	movz x0, #0, lsl #0
	sub sp, sp, #2576
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #2576
	ret
	.p2align 6

vg_aes_gcm_stream_init:
	sub sp, sp, #16
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	bl {vg_aes_gcm_stream_init_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #16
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
	movz x0, #0, lsl #0
	sub sp, sp, #2576
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #2576
	ret
	.p2align 6

vg_aes_gcm_stream_aad:
	sub sp, sp, #16
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	bl {vg_aes_gcm_stream_aad_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #16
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
	movz x0, #0, lsl #0
	sub sp, sp, #2576
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	add sp, sp, #2576
	ret
	.p2align 6

vg_aes_gcm_stream_encrypt:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32}
	add x16, x16, {vg_aes_ctr32}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_encrypt_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_stream_decrypt:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32}
	add x16, x16, {vg_aes_ctr32}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_decrypt_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_stream_finish:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32}
	add x16, x16, {vg_aes_ctr32}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_finish_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_stream_verify:
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [sp, #0]
	umov x16, v8.d[0]
	str x16, [sp, #8]
	adrp x16, {vg_ghash_neon}
	add x16, x16, {vg_ghash_neon}
	mov v8.d[0], x16
	umov x16, v9.d[0]
	str x16, [sp, #16]
	adrp x16, {vg_aes_ctr32}
	add x16, x16, {vg_aes_ctr32}
	mov v9.d[0], x16
	bl {vg_aes_gcm_stream_verify_core}
	ldr x16, [sp, #8]
	mov v8.d[0], x16
	ldr x16, [sp, #16]
	mov v9.d[0], x16
	ldr x30, [sp, #0]
	add sp, sp, #32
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
	add w0, w0, #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
20:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 20b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	ret
	.p2align 6

vg_aes_gcm_seal_gather_prepared:
	ldr x9, [sp, #8]
	lsr x9, x9, #10
	cbnz x9, 20f
	sub sp, sp, #32
	add x16, sp, #0
	str x30, [x16, #16]
	ldr x17, [sp, #40]
	str x17, [x16, #0]
	ldr x17, [sp, #48]
	str x17, [x16, #8]
	ldr x11, [sp, #32]
	cbz x7, 22f
23:
	ldr x12, [x6, #0]
	ldr x13, [x6, #8]
	add x6, x6, #16
	lsr x14, x13, #4
	cbz x14, 24f
25:
	ldr q0, [x12, #0]
	str q0, [x11, #0]
	add x12, x12, #16
	add x11, x11, #16
	sub x14, x14, #1
	cbnz x14, 25b
24:
	movz x15, #15, lsl #0
	and x13, x13, x15
	cbz x13, 26f
	lsr x14, x13, #3
	cbz x14, 27f
28:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 28b
27:
	lsr x14, x13, #2
	cbz x14, 29f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
29:
	cbz x13, 210f
211:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 211b
210:
26:
	sub x7, x7, #1
	cbnz x7, 23b
22:
	movi v0.2d, #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	ldr x6, [sp, #32]
	add x7, x6, #0
	bl {vg_aes_gcm_seal_contiguous_prepared}
	ldr x30, [sp, #16]
	add sp, sp, #32
21:
	ret
20:
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	ldr x17, [sp, #2608]
	str x17, [x16, #16]
	add x17, sp, #32
	str x17, [x16, #24]
	ldr x9, [sp, #24]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x6, [x19, #336]
	str x7, [x19, #344]
	ldr x9, [sp, #0]
	str x9, [x19, #232]
	ldr x9, [sp, #8]
	str x9, [x19, #240]
	ldr x10, [sp, #16]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 212f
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
	cbz x13, 214f
	lsr x14, x13, #2
	cbz x14, 215f
	lsr x14, x13, #3
	cbz x14, 217f
218:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 218b
217:
	lsr x14, x13, #2
	cbz x14, 219f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
219:
	cbz x13, 220f
221:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 221b
220:
	b 216f
215:
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
216:
214:
	cbz x25, 223f
	movz x3, #1, lsl #0
	b 224f
223:
	movz x3, #0, lsl #0
224:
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
	b 213f
212:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
213:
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
	cbz x13, 225f
	lsr x14, x13, #2
	cbz x14, 226f
	lsr x14, x13, #3
	cbz x14, 228f
229:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 229b
228:
	lsr x14, x13, #2
	cbz x14, 230f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
230:
	cbz x13, 231f
232:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 232b
231:
	b 227f
226:
233:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 233b
227:
225:
	ldr x25, [x19, #224]
	movz x9, #15, lsl #0
	and x25, x25, x9
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 234f
	lsr x14, x13, #2
	cbz x14, 235f
	lsr x14, x13, #3
	cbz x14, 237f
238:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 238b
237:
	lsr x14, x13, #2
	cbz x14, 239f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
239:
	cbz x13, 240f
241:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 241b
240:
	b 236f
235:
242:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 242b
236:
234:
	cbz x25, 243f
	movz x3, #1, lsl #0
	b 244f
243:
	movz x3, #0, lsl #0
244:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	ldr x27, [x19, #336]
	ldr x28, [x19, #344]
	ldr x26, [x19, #232]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	cbz x28, 245f
246:
	ldr x23, [x27, #0]
	ldr x24, [x27, #8]
	add x27, x27, #16
	cbz x25, 247f
	movz x9, #16, lsl #0
	sub x9, x9, x25
	lsr x10, x24, #4
	cbnz x10, 248f
	sub x11, x9, x24
	lsr x11, x11, #63
	cbz x11, 250f
	add x10, x9, #0
	b 251f
250:
	add x10, x24, #0
251:
	b 249f
248:
	add x10, x9, #0
249:
	add x11, x20, #64
	add x11, x11, x25
	add x25, x25, x10
	movz x9, #15, lsl #0
	and x25, x25, x9
	cbz x10, 252f
253:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 253b
252:
247:
	cbz x24, 254f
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
	bl {vg_aes_ctr32_to}
	cbz x24, 255f
	cbz x24, 256f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 257f
256:
	movz x4, #0, lsl #0
257:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	cbz x10, 258f
259:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 259b
258:
255:
254:
	sub x28, x28, #1
	cbnz x28, 246b
245:
	ldr x23, [x19, #352]
	sub x24, x26, x23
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
	cbz x13, 260f
	lsr x14, x13, #2
	cbz x14, 261f
	lsr x14, x13, #3
	cbz x14, 263f
264:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 264b
263:
	lsr x14, x13, #2
	cbz x14, 265f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
265:
	cbz x13, 266f
267:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 267b
266:
	b 262f
261:
268:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 268b
262:
260:
	add x25, x24, #0
	add x12, x20, #32
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 269f
	lsr x14, x13, #2
	cbz x14, 270f
	lsr x14, x13, #3
	cbz x14, 272f
273:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 273b
272:
	lsr x14, x13, #2
	cbz x14, 274f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
274:
	cbz x13, 275f
276:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 276b
275:
	b 271f
270:
277:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 277b
271:
269:
	cbz x25, 278f
	movz x3, #1, lsl #0
	b 279f
278:
	movz x3, #0, lsl #0
279:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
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
	str x9, [x19, #0]
	ldr x9, [x20, #24]
	str x9, [x19, #8]
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x19, #0
	movz x4, #1, lsl #0
	add x5, x19, #512
	bl {vg_aes_ctr32}
	ldr x28, [x19, #248]
	ldr x9, [x19, #0]
	str x9, [x28, #0]
	ldr x9, [x19, #8]
	str x9, [x28, #8]
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
280:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 280b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	b 21b
	.p2align 6

vg_aes_gcm_seal_contiguous_prepared:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	str x7, [x19, #336]
	ldr x9, [sp, #0]
	str x9, [x19, #240]
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	sub x9, x24, #12
	cbz x9, 20f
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
	cbz x13, 22f
	lsr x14, x13, #2
	cbz x14, 23f
	lsr x14, x13, #3
	cbz x14, 25f
26:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 26b
25:
	lsr x14, x13, #2
	cbz x14, 27f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
27:
	cbz x13, 28f
29:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 29b
28:
	b 24f
23:
210:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 210b
24:
22:
	cbz x25, 211f
	movz x3, #1, lsl #0
	b 212f
211:
	movz x3, #0, lsl #0
212:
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
	b 21f
20:
	ldr w9, [x23, #0]
	ldr w10, [x23, #4]
	ldr w11, [x23, #8]
	movz w12, #256, lsl #16
	str w9, [x20, #0]
	str w10, [x20, #4]
	str w11, [x20, #8]
	str w12, [x20, #12]
21:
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
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 213f
	bl {vg_ghash_neon}
213:
	cbz x24, 214f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 215f
	lsr x14, x13, #2
	cbz x14, 216f
	lsr x14, x13, #3
	cbz x14, 218f
219:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 219b
218:
	lsr x14, x13, #2
	cbz x14, 220f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
220:
	cbz x13, 221f
222:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 222b
221:
	b 217f
216:
223:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 223b
217:
215:
	cbz x25, 224f
	movz x3, #1, lsl #0
	b 225f
224:
	movz x3, #0, lsl #0
225:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
214:
	ldr x23, [x19, #232]
	ldr x24, [x19, #240]
	ldr x26, [x19, #336]
	str x26, [x19, #352]
	movz x25, #0, lsl #0
	cbz x24, 226f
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
	cbz x4, 227f
	bl {vg_aes_ctr32_to}
227:
	cbz x24, 228f
	cbz x24, 229f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 230f
229:
	movz x4, #0, lsl #0
230:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32}
	add x10, x24, #0
	add x25, x24, #0
	add x11, x20, #64
	lsr x12, x24, #3
	cbnz x12, 231f
	lsr x12, x24, #2
	cbnz x12, 233f
	cbz x10, 235f
236:
	ldrb w13, [x23, #0]
	ldrb w14, [x11, #0]
	eor w13, w13, w14
	strb w13, [x26, #0]
	add x23, x23, #1
	add x11, x11, #1
	add x26, x26, #1
	sub x24, x24, #1
	sub x10, x10, #1
	cbnz x10, 236b
235:
	b 234f
233:
	sub x12, x24, #4
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr w13, [x23, #0]
	ldr w14, [x11, #0]
	eor w13, w13, w14
	ldr w14, [x0, #0]
	ldr w15, [x1, #0]
	eor w14, w14, w15
	str w13, [x26, #0]
	str w14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
234:
	b 232f
231:
	sub x12, x24, #8
	add x0, x23, x12
	add x1, x11, x12
	add x2, x26, x12
	ldr x13, [x23, #0]
	ldr x14, [x11, #0]
	eor x13, x13, x14
	ldr x14, [x0, #0]
	ldr x15, [x1, #0]
	eor x14, x14, x15
	str x13, [x26, #0]
	str x14, [x2, #0]
	add x23, x23, x24
	add x26, x26, x24
	movz x24, #0, lsl #0
232:
228:
226:
	ldr x23, [x19, #352]
	sub x24, x26, x23
	lsr x3, x24, #4
	add x2, x23, #0
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	lsl x9, x3, #4
	add x23, x23, x9
	sub x24, x24, x9
	cbz x3, 237f
	bl {vg_ghash_neon}
237:
	cbz x24, 238f
	add x25, x24, #0
	add x12, x23, #0
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	str x9, [x19, #104]
	add x11, x19, #96
	add x13, x25, #0
	cbz x13, 239f
	lsr x14, x13, #2
	cbz x14, 240f
	lsr x14, x13, #3
	cbz x14, 242f
243:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 243b
242:
	lsr x14, x13, #2
	cbz x14, 244f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
244:
	cbz x13, 245f
246:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 246b
245:
	b 241f
240:
247:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 247b
241:
239:
	cbz x25, 248f
	movz x3, #1, lsl #0
	b 249f
248:
	movz x3, #0, lsl #0
249:
	add x0, x21, #240
	add x1, x20, #16
	add x4, x19, #512
	add x2, x19, #96
	bl {vg_ghash_neon}
238:
	ldr x26, [x19, #224]
	ldr x27, [x19, #240]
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
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #0
	add x3, x20, #16
	movz x4, #1, lsl #0
	add x5, x19, #512
	ldr x6, [x19, #248]
	bl {vg_aes_ctr32_to}
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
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
	movz x0, #0, lsl #0
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
250:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 250b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_prepared:
	sub sp, sp, #32
	add x16, sp, #0
	ldr x17, [sp, #32]
	str x17, [x16, #0]
	ldr x17, [sp, #40]
	str x17, [x16, #8]
	add x17, x0, #256
	str x17, [x16, #16]
	sub sp, sp, #2592
	add x16, sp, #0
	ldr x17, [sp, #2592]
	str x17, [x16, #0]
	ldr x17, [sp, #2600]
	str x17, [x16, #8]
	add x17, sp, #32
	str x17, [x16, #16]
	ldr x9, [sp, #16]
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	ldr x10, [sp, #8]
	str x10, [x19, #248]
	add x28, x10, #0
	ldr x12, [sp, #0]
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
	bl {vg_aes_ctr32}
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
	lsr x4, x24, #4
	add x3, x23, #0
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	lsl x9, x4, #4
	add x23, x23, x9
	sub x24, x24, x9
	bl {vg_aes_ctr32}
	cbz x24, 280f
	movz x4, #1, lsl #0
	movz x9, #0, lsl #0
	str x9, [x20, #64]
	str x9, [x20, #72]
	b 281f
280:
	movz x4, #0, lsl #0
281:
	add x0, x21, #0
	add x1, x22, #0
	add x2, x20, #48
	add x5, x19, #512
	add x3, x20, #64
	bl {vg_aes_ctr32}
	add x11, x20, #64
	add x12, x23, #0
	add x13, x24, #0
	cbz x13, 282f
	lsr x14, x13, #2
	cbz x14, 283f
	lsr x14, x13, #3
	cbz x14, 285f
286:
	ldr x14, [x12, #0]
	ldr x15, [x11, #0]
	eor x14, x14, x15
	str x14, [x12, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 286b
285:
	lsr x14, x13, #2
	cbz x14, 287f
	ldr w14, [x12, #0]
	ldr w15, [x11, #0]
	eor w14, w14, w15
	str w14, [x12, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
287:
	cbz x13, 288f
289:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 289b
288:
	b 284f
283:
290:
	ldrb w14, [x12, #0]
	ldrb w15, [x11, #0]
	eor w14, w14, w15
	strb w14, [x12, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 290b
284:
282:
279:
	add x0, x27, #0
	b 21f
20:
	movz x0, #0, lsl #0
21:
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2592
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
	sub sp, sp, #2592
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
291:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 291b
	str q31, [x9, #0]
	str q31, [x9, #16]
	add sp, sp, #2592
	add sp, sp, #32
	ret
	.p2align 6

vg_aes_gcm_open_to_prepared:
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
	str x20, [x9, #136]
	str x21, [x9, #144]
	str x22, [x9, #152]
	str x23, [x9, #160]
	str x24, [x9, #168]
	str x25, [x9, #176]
	str x26, [x9, #184]
	str x27, [x9, #192]
	str x28, [x9, #200]
	str x30, [x9, #208]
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
	bl {vg_aes_ctr32}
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
	bl {vg_aes_ctr32_to}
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
	bl {vg_aes_ctr32}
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
	ldr x20, [x19, #136]
	ldr x21, [x19, #144]
	ldr x22, [x19, #152]
	ldr x23, [x19, #160]
	ldr x24, [x19, #168]
	ldr x25, [x19, #176]
	ldr x26, [x19, #184]
	ldr x27, [x19, #192]
	ldr x28, [x19, #200]
	ldr x30, [x19, #208]
	ldr x19, [x19, #128]
	add sp, sp, #2608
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
	sub sp, sp, #2608
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #40, lsl #0
2105:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 2105b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #2608
	add sp, sp, #48
	ret
	.p2align 6

vg_aes_gcm_prepare:
	movz x9, #8, lsl #0
	str x9, [x0, #384]
	add x1, x0, #256
	ldr q1, [x0, #240]
	rev64 v1.16b, v1.16b
	ushr v3.2d, v1.2d, #63
	shl v2.2d, v1.2d, #1
	ext v4.16b, v3.16b, v3.16b, #8
	eor v2.16b, v2.16b, v4.16b
	sshr v5.2d, v1.2d, #63
	movz x5, #49664, lsl #48
	movi v6.2d, #0
	mov v6.d[0], x5
	and v5.16b, v5.16b, v6.16b
	eor v19.16b, v2.16b, v5.16b
	ext v27.16b, v19.16b, v19.16b, #8
	eor v27.16b, v19.16b, v27.16b
	shl v16.2d, v19.2d, #24
	shl v17.2d, v19.2d, #16
	shl v18.2d, v19.2d, #8
	ushr v20.2d, v19.2d, #8
	ushr v21.2d, v19.2d, #16
	ushr v22.2d, v19.2d, #24
	ushr v23.2d, v19.2d, #32
	shl v24.2d, v27.2d, #24
	shl v25.2d, v27.2d, #16
	shl v26.2d, v27.2d, #8
	ushr v28.2d, v27.2d, #8
	ushr v29.2d, v27.2d, #16
	ushr v30.2d, v27.2d, #24
	ushr v31.2d, v27.2d, #32
	mov v0.16b, v19.16b
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #16]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #0]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #48]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #32]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #80]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #64]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #112]
	mov v1.16b, v0.16b
	pmull v4.8h, v1.8b, v19.8b
	pmull2 v5.8h, v1.16b, v19.16b
	pmull v6.8h, v1.8b, v20.8b
	pmull2 v7.8h, v1.16b, v20.16b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v18.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v19.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v19.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v17.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v18.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v18.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v16.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v17.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v17.16b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v16.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v16.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v20.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v21.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v20.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v21.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v22.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v21.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v22.8b
	eor v4.16b, v4.16b, v3.16b
	pmull v3.8h, v2.8b, v23.8b
	eor v6.16b, v6.16b, v3.16b
	pmull2 v3.8h, v2.16b, v22.16b
	eor v5.16b, v5.16b, v3.16b
	pmull2 v3.8h, v2.16b, v23.16b
	eor v7.16b, v7.16b, v3.16b
	ext v6.16b, v6.16b, v6.16b, #15
	eor v4.16b, v4.16b, v6.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v5.16b, v5.16b, v7.16b
	ext v2.16b, v1.16b, v1.16b, #8
	eor v1.16b, v1.16b, v2.16b
	pmull v6.8h, v1.8b, v27.8b
	pmull v7.8h, v1.8b, v28.8b
	ushr v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v26.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v27.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v25.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v26.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v24.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v25.8b
	eor v7.16b, v7.16b, v3.16b
	ushr v2.2d, v1.2d, #32
	pmull v3.8h, v2.8b, v24.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #8
	pmull v3.8h, v2.8b, v28.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v29.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #16
	pmull v3.8h, v2.8b, v29.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v30.8b
	eor v7.16b, v7.16b, v3.16b
	shl v2.2d, v1.2d, #24
	pmull v3.8h, v2.8b, v30.8b
	eor v6.16b, v6.16b, v3.16b
	pmull v3.8h, v2.8b, v31.8b
	eor v7.16b, v7.16b, v3.16b
	ext v7.16b, v7.16b, v7.16b, #15
	eor v6.16b, v6.16b, v7.16b
	eor v6.16b, v6.16b, v4.16b
	eor v6.16b, v6.16b, v5.16b
	movi v2.2d, #0
	ext v3.16b, v2.16b, v6.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v6.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	shl v1.2d, v5.2d, #63
	shl v3.2d, v5.2d, #62
	eor v1.16b, v1.16b, v3.16b
	shl v3.2d, v5.2d, #57
	eor v1.16b, v1.16b, v3.16b
	ext v3.16b, v2.16b, v1.16b, #8
	eor v5.16b, v5.16b, v3.16b
	ext v3.16b, v1.16b, v2.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v5.16b
	ushr v3.2d, v5.2d, #1
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #2
	eor v4.16b, v4.16b, v3.16b
	ushr v3.2d, v5.2d, #7
	eor v4.16b, v4.16b, v3.16b
	ext v0.16b, v4.16b, v4.16b, #8
	ext v3.16b, v0.16b, v0.16b, #8
	str q3, [x1, #96]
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
	ret
	.p2align 6

vg_aes_gcm_prepare_aes:
	movz x9, #8, lsl #0
	str x9, [x0, #384]
	add x1, x0, #256
	ldr q6, [x0, #240]
	rev64 v6.16b, v6.16b
	movz x5, #49664, lsl #48
	dup v1.2d, x5
	ushr v7.2d, v6.2d, #63
	shl v3.2d, v6.2d, #1
	ext v4.16b, v7.16b, v7.16b, #8
	eor v3.16b, v3.16b, v4.16b
	pmull v5.1q, v7.1d, v1.1d
	eor v24.16b, v3.16b, v5.16b
	ext v16.16b, v24.16b, v24.16b, #8
	pmull v5.1q, v24.1d, v24.1d
	pmull2 v3.1q, v24.2d, v24.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v25.16b, v5.16b, v7.16b
	ext v17.16b, v25.16b, v25.16b, #8
	pmull v5.1q, v25.1d, v24.1d
	pmull2 v3.1q, v25.2d, v24.2d
	pmull v4.1q, v25.1d, v16.1d
	pmull2 v7.1q, v25.2d, v16.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v26.16b, v5.16b, v7.16b
	ext v18.16b, v26.16b, v26.16b, #8
	pmull v5.1q, v25.1d, v25.1d
	pmull2 v3.1q, v25.2d, v25.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v27.16b, v5.16b, v7.16b
	ext v19.16b, v27.16b, v27.16b, #8
	pmull v5.1q, v26.1d, v25.1d
	pmull2 v3.1q, v26.2d, v25.2d
	pmull v4.1q, v26.1d, v17.1d
	pmull2 v7.1q, v26.2d, v17.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v28.16b, v5.16b, v7.16b
	ext v20.16b, v28.16b, v28.16b, #8
	pmull v5.1q, v26.1d, v26.1d
	pmull2 v3.1q, v26.2d, v26.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v29.16b, v5.16b, v7.16b
	ext v21.16b, v29.16b, v29.16b, #8
	pmull v5.1q, v27.1d, v26.1d
	pmull2 v3.1q, v27.2d, v26.2d
	pmull v4.1q, v27.1d, v18.1d
	pmull2 v7.1q, v27.2d, v18.2d
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v4.16b, v3.16b
	eor v4.16b, v4.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v30.16b, v5.16b, v7.16b
	ext v22.16b, v30.16b, v30.16b, #8
	pmull v5.1q, v27.1d, v27.1d
	pmull2 v3.1q, v27.2d, v27.2d
	pmull v7.1q, v3.1d, v1.1d
	ext v3.16b, v3.16b, v3.16b, #8
	eor v4.16b, v3.16b, v7.16b
	pmull v7.1q, v4.1d, v1.1d
	ext v5.16b, v5.16b, v5.16b, #8
	eor v5.16b, v5.16b, v4.16b
	ext v7.16b, v7.16b, v7.16b, #8
	eor v31.16b, v5.16b, v7.16b
	ext v23.16b, v31.16b, v31.16b, #8
	str q16, [x1, #16]
	str q17, [x1, #0]
	str q18, [x1, #48]
	str q19, [x1, #32]
	str q20, [x1, #80]
	str q21, [x1, #64]
	str q22, [x1, #112]
	str q23, [x1, #96]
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
	ret
	.p2align 6

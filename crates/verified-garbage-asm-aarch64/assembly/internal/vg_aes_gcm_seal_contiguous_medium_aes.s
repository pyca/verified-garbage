// The functions of `src/internal/vg_aes_gcm_seal_contiguous_medium_aes.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_seal_contiguous_medium_aes:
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
	cbz x24, 20f
	add x11, x19, #704
	sub x11, x11, x25
	add x12, x4, #0
	add x13, x24, #0
	lsr x14, x13, #2
	cbz x14, 21f
	lsr x14, x13, #3
	cbz x14, 23f
24:
	ldr x14, [x12, #0]
	str x14, [x11, #0]
	add x12, x12, #8
	add x11, x11, #8
	sub x13, x13, #8
	lsr x14, x13, #3
	cbnz x14, 24b
23:
	lsr x14, x13, #2
	cbz x14, 25f
	ldr w14, [x12, #0]
	str w14, [x11, #0]
	add x12, x12, #4
	add x11, x11, #4
	sub x13, x13, #4
25:
	cbz x13, 26f
27:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 27b
26:
	b 22f
21:
28:
	ldrb w14, [x12, #0]
	strb w14, [x11, #0]
	add x12, x12, #1
	add x11, x11, #1
	sub x13, x13, #1
	cbnz x13, 28b
22:
20:
	sub x11, x26, #129
	lsr x11, x11, #63
	cbnz x11, 29f
	sub x11, x26, #161
	lsr x11, x11, #63
	cbnz x11, 211f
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
213:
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
	cbnz x10, 213b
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
	b 212f
211:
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
214:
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
	cbnz x10, 214b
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
212:
	b 210f
29:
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
215:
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
	cbnz x10, 215b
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
210:
	add x1, x19, #240
	add x2, x28, #0
	add x3, x19, #720
	sub x3, x3, x25
	add x0, x27, #0
	add x12, x26, #0
	lsr x13, x12, #4
	movz x14, #15, lsl #0
	and x12, x12, x14
	cbz x13, 216f
217:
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
	cbnz x13, 217b
216:
	cbz x12, 218f
	lsr x14, x12, #3
	cbnz x14, 219f
	lsr x14, x12, #2
	cbnz x14, 221f
223:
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
	cbnz x12, 223b
	b 222f
221:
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
222:
	b 220f
219:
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
220:
218:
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
	cbnz x11, 224f
	sub x11, x26, #161
	lsr x11, x11, #63
	cbnz x11, 226f
	cbz x24, 228f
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
	b 229f
228:
	sub x11, x26, #193
	lsr x11, x11, #63
	cbnz x11, 230f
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
	b 231f
230:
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
231:
229:
	b 227f
226:
	cbz x24, 232f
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
	b 233f
232:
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
233:
227:
	b 225f
224:
	cbz x24, 234f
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
	b 235f
234:
	sub x11, x26, #113
	lsr x11, x11, #63
	cbnz x11, 236f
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
	b 237f
236:
	add x2, x2, #128
	sub x3, x3, #8
	lsr x5, x3, #3
237:
235:
225:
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
	ret
	.p2align 6

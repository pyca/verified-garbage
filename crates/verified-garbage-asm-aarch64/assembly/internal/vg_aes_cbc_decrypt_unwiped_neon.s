// The functions of `src/internal/vg_aes_cbc_decrypt_unwiped_neon.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_cbc_decrypt_unwiped_neon:
	sub x6, x4, #1
	cbz x6, 20f
	cbz x4, 22f
	movz x6, #1280, lsl #0
	movk x6, #3850, lsl #16
	movk x6, #2308, lsl #32
	movk x6, #782, lsl #48
	movz x7, #3336, lsl #0
	movk x7, #1794, lsl #16
	movk x7, #268, lsl #32
	movk x7, #2822, lsl #48
	mov v0.d[0], x6
	mov v0.d[1], x7
	str q0, [x5, #64]
	movz x6, #2565, lsl #0
	movk x6, #15, lsl #16
	movk x6, #3593, lsl #32
	movk x6, #1027, lsl #48
	movz x7, #525, lsl #0
	movk x7, #2055, lsl #16
	movk x7, #1537, lsl #32
	movk x7, #3083, lsl #48
	mov v0.d[0], x6
	mov v0.d[1], x7
	str q0, [x5, #80]
	movz x6, #3328, lsl #0
	movk x6, #1802, lsl #16
	movk x6, #260, lsl #32
	movk x6, #2830, lsl #48
	movz x7, #1288, lsl #0
	movk x7, #3842, lsl #16
	movk x7, #2316, lsl #32
	movk x7, #774, lsl #48
	mov v0.d[0], x6
	mov v0.d[1], x7
	str q0, [x5, #96]
	movz x6, #513, lsl #0
	movk x6, #3, lsl #16
	movk x6, #1541, lsl #32
	movk x6, #1031, lsl #48
	movz x7, #2569, lsl #0
	movk x7, #2059, lsl #16
	movk x7, #3597, lsl #32
	movk x7, #3087, lsl #48
	mov v0.d[0], x6
	mov v0.d[1], x7
	str q0, [x5, #112]
	movz x6, #65280, lsl #0
	movk x6, #65280, lsl #16
	movk x6, #65280, lsl #32
	movk x6, #65280, lsl #48
	movz x7, #65280, lsl #0
	movk x7, #65280, lsl #16
	movk x7, #65280, lsl #32
	movk x7, #65280, lsl #48
	mov v16.d[0], x6
	mov v16.d[1], x7
	movz x6, #0, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #0, lsl #32
	movk x6, #65535, lsl #48
	movz x7, #0, lsl #0
	movk x7, #65535, lsl #16
	movk x7, #0, lsl #32
	movk x7, #65535, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	movz x6, #0, lsl #0
	movk x6, #0, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	movz x7, #0, lsl #0
	movk x7, #0, lsl #16
	movk x7, #65535, lsl #32
	movk x7, #65535, lsl #48
	mov v18.d[0], x6
	mov v18.d[1], x7
	movz x6, #0, lsl #0
	movk x6, #0, lsl #16
	movk x6, #0, lsl #32
	movk x6, #0, lsl #48
	movz x7, #65535, lsl #0
	movk x7, #65535, lsl #16
	movk x7, #65535, lsl #32
	movk x7, #65535, lsl #48
	mov v19.d[0], x6
	mov v19.d[1], x7
	movz x6, #3855, lsl #0
	movk x6, #3855, lsl #16
	movk x6, #3855, lsl #32
	movk x6, #3855, lsl #48
	movz x7, #3855, lsl #0
	movk x7, #3855, lsl #16
	movk x7, #3855, lsl #32
	movk x7, #3855, lsl #48
	mov v20.d[0], x6
	mov v20.d[1], x7
	movz x6, #25443, lsl #0
	movk x6, #25443, lsl #16
	movk x6, #25443, lsl #32
	movk x6, #25443, lsl #48
	movz x7, #25443, lsl #0
	movk x7, #25443, lsl #16
	movk x7, #25443, lsl #32
	movk x7, #25443, lsl #48
	mov v21.d[0], x6
	mov v21.d[1], x7
	movz x6, #0, lsl #0
	movk x6, #0, lsl #16
	movk x6, #0, lsl #32
	movk x6, #0, lsl #48
	movz x7, #0, lsl #0
	movk x7, #0, lsl #16
	movk x7, #0, lsl #32
	movk x7, #0, lsl #48
	mov v22.d[0], x6
	mov v22.d[1], x7
	add x7, x5, #128
	add x8, x1, #1
23:
	ldr q0, [x0, #0]
	eor v0.16b, v0.16b, v22.16b
	and v1.16b, v0.16b, v20.16b
	ushr v0.16b, v0.16b, #4
	tbl v2.16b, {v16.16b}, v1.16b
	str q2, [x7, #0]
	tbl v3.16b, {v16.16b}, v0.16b
	str q3, [x7, #64]
	tbl v2.16b, {v17.16b}, v1.16b
	str q2, [x7, #16]
	tbl v3.16b, {v17.16b}, v0.16b
	str q3, [x7, #80]
	tbl v2.16b, {v18.16b}, v1.16b
	str q2, [x7, #32]
	tbl v3.16b, {v18.16b}, v0.16b
	str q3, [x7, #96]
	tbl v2.16b, {v19.16b}, v1.16b
	str q2, [x7, #48]
	tbl v3.16b, {v19.16b}, v0.16b
	str q3, [x7, #112]
	mov v22.16b, v21.16b
	add x0, x0, #16
	add x7, x7, #128
	sub x8, x8, #1
	cbnz x8, 23b
24:
	ldr q0, [x3, #0]
	sub x6, x4, #1
	cbnz x6, 25f
	b 26f
25:
	ldr q1, [x3, #16]
	sub x6, x4, #2
	cbnz x6, 27f
	b 28f
27:
	ldr q2, [x3, #32]
	sub x6, x4, #3
	cbnz x6, 29f
	b 210f
29:
	ldr q3, [x3, #48]
	sub x6, x4, #4
	cbnz x6, 211f
	b 212f
211:
	ldr q4, [x3, #64]
	sub x6, x4, #5
	cbnz x6, 213f
	b 214f
213:
	ldr q5, [x3, #80]
	sub x6, x4, #6
	cbnz x6, 215f
	b 216f
215:
	ldr q6, [x3, #96]
	sub x6, x4, #7
	cbnz x6, 217f
	b 218f
217:
	ldr q7, [x3, #112]
218:
216:
214:
212:
210:
28:
26:
	add x11, x30, #0
	bl {vg_aes_neon_decrypt8}
	add x30, x11, #0
	ldr q31, [x2, #0]
	eor v16.16b, v16.16b, v31.16b
	ldr q31, [x3, #0]
	str q16, [x3, #0]
	sub x6, x4, #1
	cbnz x6, 219f
	b 220f
219:
	eor v17.16b, v17.16b, v31.16b
	ldr q31, [x3, #16]
	str q17, [x3, #16]
	sub x6, x4, #2
	cbnz x6, 221f
	b 222f
221:
	eor v18.16b, v18.16b, v31.16b
	ldr q31, [x3, #32]
	str q18, [x3, #32]
	sub x6, x4, #3
	cbnz x6, 223f
	b 224f
223:
	eor v19.16b, v19.16b, v31.16b
	ldr q31, [x3, #48]
	str q19, [x3, #48]
	sub x6, x4, #4
	cbnz x6, 225f
	b 226f
225:
	eor v20.16b, v20.16b, v31.16b
	ldr q31, [x3, #64]
	str q20, [x3, #64]
	sub x6, x4, #5
	cbnz x6, 227f
	b 228f
227:
	eor v21.16b, v21.16b, v31.16b
	ldr q31, [x3, #80]
	str q21, [x3, #80]
	sub x6, x4, #6
	cbnz x6, 229f
	b 230f
229:
	eor v22.16b, v22.16b, v31.16b
	ldr q31, [x3, #96]
	str q22, [x3, #96]
	sub x6, x4, #7
	cbnz x6, 231f
	b 232f
231:
	eor v23.16b, v23.16b, v31.16b
	ldr q31, [x3, #112]
	str q23, [x3, #112]
232:
230:
228:
226:
224:
222:
220:
	str q31, [x2, #0]
	sub x6, x4, #1
	lsr x6, x6, #3
	cbnz x6, 233f
	movz x4, #0, lsl #0
	b 234f
233:
	add x3, x3, #128
	sub x4, x4, #8
234:
	cbnz x4, 24b
22:
	b 21f
20:
	ldr q0, [x3, #0]
	lsl x6, x1, #4
	add x0, x0, x6
	adrp x6, {VG_AES_VPERM_DEC}
	add x6, x6, {VG_AES_VPERM_DEC}
	ldr q16, [x6, #0]
	ldr q17, [x6, #16]
	ldr q18, [x6, #32]
	ldr q19, [x6, #48]
	ldr q20, [x6, #64]
	ldr q21, [x6, #80]
	ldr q22, [x6, #96]
	ldr q23, [x6, #112]
	ldr q24, [x6, #128]
	ldr q25, [x6, #144]
	ldr q26, [x6, #160]
	ldr q27, [x6, #176]
	ldr q28, [x6, #192]
	ldr q29, [x6, #208]
	ldr q30, [x6, #224]
	ldr q5, [x0, #0]
	eor v0.16b, v0.16b, v5.16b
	ldr q2, [x6, #416]
	ldr q3, [x6, #432]
	and v1.16b, v0.16b, v16.16b
	ushr v0.16b, v0.16b, #4
	tbl v1.16b, {v2.16b}, v1.16b
	tbl v0.16b, {v3.16b}, v0.16b
	eor v0.16b, v0.16b, v1.16b
	sub x1, x1, #1
235:
	sub x0, x0, #16
	ldr q5, [x0, #0]
	and v6.16b, v5.16b, v16.16b
	ushr v5.16b, v5.16b, #4
	ldr q1, [x6, #240]
	ldr q2, [x6, #256]
	tbl v1.16b, {v1.16b}, v6.16b
	tbl v2.16b, {v2.16b}, v5.16b
	eor v7.16b, v1.16b, v2.16b
	ldr q1, [x6, #272]
	ldr q2, [x6, #288]
	tbl v1.16b, {v1.16b}, v6.16b
	tbl v2.16b, {v2.16b}, v5.16b
	eor v1.16b, v1.16b, v2.16b
	ldr q2, [x6, #368]
	tbl v1.16b, {v1.16b}, v2.16b
	eor v7.16b, v7.16b, v1.16b
	ldr q1, [x6, #304]
	ldr q2, [x6, #320]
	tbl v1.16b, {v1.16b}, v6.16b
	tbl v2.16b, {v2.16b}, v5.16b
	eor v1.16b, v1.16b, v2.16b
	ldr q2, [x6, #384]
	tbl v1.16b, {v1.16b}, v2.16b
	eor v7.16b, v7.16b, v1.16b
	ldr q1, [x6, #336]
	ldr q2, [x6, #352]
	tbl v1.16b, {v1.16b}, v6.16b
	tbl v2.16b, {v2.16b}, v5.16b
	eor v1.16b, v1.16b, v2.16b
	ldr q2, [x6, #400]
	tbl v1.16b, {v1.16b}, v2.16b
	eor v7.16b, v7.16b, v1.16b
	and v1.16b, v0.16b, v16.16b
	ushr v0.16b, v0.16b, #4
	tbl v2.16b, {v18.16b}, v1.16b
	eor v1.16b, v1.16b, v0.16b
	tbl v3.16b, {v17.16b}, v0.16b
	tbl v4.16b, {v17.16b}, v1.16b
	eor v3.16b, v3.16b, v2.16b
	eor v4.16b, v4.16b, v2.16b
	tbl v2.16b, {v17.16b}, v3.16b
	tbl v3.16b, {v17.16b}, v4.16b
	eor v2.16b, v2.16b, v1.16b
	eor v3.16b, v3.16b, v0.16b
	tbl v0.16b, {v19.16b}, v2.16b
	tbl v1.16b, {v20.16b}, v3.16b
	eor v0.16b, v0.16b, v1.16b
	tbl v0.16b, {v0.16b}, v27.16b
	tbl v1.16b, {v21.16b}, v2.16b
	tbl v4.16b, {v22.16b}, v3.16b
	eor v1.16b, v1.16b, v4.16b
	tbl v1.16b, {v1.16b}, v28.16b
	tbl v4.16b, {v23.16b}, v2.16b
	tbl v5.16b, {v24.16b}, v3.16b
	eor v4.16b, v4.16b, v5.16b
	tbl v4.16b, {v4.16b}, v29.16b
	tbl v5.16b, {v25.16b}, v2.16b
	tbl v6.16b, {v26.16b}, v3.16b
	eor v5.16b, v5.16b, v6.16b
	tbl v5.16b, {v5.16b}, v30.16b
	eor v0.16b, v0.16b, v1.16b
	eor v4.16b, v4.16b, v5.16b
	eor v0.16b, v0.16b, v7.16b
	eor v0.16b, v0.16b, v4.16b
	sub x1, x1, #1
	cbnz x1, 235b
	sub x0, x0, #16
	ldr q5, [x0, #0]
	and v1.16b, v0.16b, v16.16b
	ushr v0.16b, v0.16b, #4
	tbl v2.16b, {v18.16b}, v1.16b
	eor v1.16b, v1.16b, v0.16b
	tbl v3.16b, {v17.16b}, v0.16b
	tbl v4.16b, {v17.16b}, v1.16b
	eor v3.16b, v3.16b, v2.16b
	eor v4.16b, v4.16b, v2.16b
	tbl v2.16b, {v17.16b}, v3.16b
	tbl v3.16b, {v17.16b}, v4.16b
	eor v2.16b, v2.16b, v1.16b
	eor v3.16b, v3.16b, v0.16b
	ldr q0, [x6, #448]
	ldr q1, [x6, #464]
	tbl v0.16b, {v0.16b}, v2.16b
	tbl v1.16b, {v1.16b}, v3.16b
	eor v0.16b, v0.16b, v1.16b
	tbl v0.16b, {v0.16b}, v27.16b
	eor v0.16b, v0.16b, v5.16b
	ldr q1, [x2, #0]
	eor v0.16b, v0.16b, v1.16b
	ldr q1, [x3, #0]
	str q0, [x3, #0]
	str q1, [x2, #0]
21:
	ret
	.p2align 6

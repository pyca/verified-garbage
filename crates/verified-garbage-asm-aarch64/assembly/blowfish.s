// The functions of `src/blowfish.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key:
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	adrp x9, {VG_BLOWFISH_INIT}
	add x9, x9, {VG_BLOWFISH_INIT}
	add x12, x2, #0
	movz x11, #64, lsl #0
20:
	ldr q28, [x9, #0]
	ldr q29, [x9, #16]
	ldr q30, [x9, #32]
	ldr q31, [x9, #48]
	str q28, [x12, #0]
	str q29, [x12, #16]
	str q30, [x12, #32]
	str q31, [x12, #48]
	add x9, x9, #64
	add x12, x12, #64
	sub x11, x11, #1
	cbnz x11, 20b
	movz x10, #0, lsl #0
	movz x11, #18, lsl #0
21:
	movz x8, #0, lsl #0
	add x13, x0, x10
	ldrb w14, [x13, #0]
	lsl w8, w8, #8
	orr w8, w8, w14
	add x10, x10, #1
	sub x13, x10, x1
	cbz x13, 22f
	b 23f
22:
	movz x10, #0, lsl #0
23:
	add x13, x0, x10
	ldrb w14, [x13, #0]
	lsl w8, w8, #8
	orr w8, w8, w14
	add x10, x10, #1
	sub x13, x10, x1
	cbz x13, 24f
	b 25f
24:
	movz x10, #0, lsl #0
25:
	add x13, x0, x10
	ldrb w14, [x13, #0]
	lsl w8, w8, #8
	orr w8, w8, w14
	add x10, x10, #1
	sub x13, x10, x1
	cbz x13, 26f
	b 27f
26:
	movz x10, #0, lsl #0
27:
	add x13, x0, x10
	ldrb w14, [x13, #0]
	lsl w8, w8, #8
	orr w8, w8, w14
	add x10, x10, #1
	sub x13, x10, x1
	cbz x13, 28f
	b 29f
28:
	movz x10, #0, lsl #0
29:
	ldr w14, [x9, #0]
	eor w14, w14, w8
	str w14, [x12, #0]
	add x9, x9, #4
	add x12, x12, #4
	sub x11, x11, #1
	cbnz x11, 21b
	umov x0, v8.d[0]
	umov x1, v9.d[0]
	umov x3, v10.d[0]
	umov x4, v11.d[0]
	umov x11, v12.d[0]
	umov x16, v13.d[0]
	umov x17, v14.d[0]
	mov v27.16b, v15.16b
	movi v4.2d, #0
	movi v8.2d, #0
	movi v5.2d, #0
	movi v9.2d, #0
	movi v6.2d, #0
	movi v10.2d, #0
	movi v7.2d, #0
	movi v11.2d, #0
	movz x9, #9, lsl #0
	add x12, x2, #2048
	add x12, x12, #2048
	add x14, x2, #0
	movz x10, #256, lsl #0
	movz x15, #521, lsl #0
210:
	add x5, x2, #0
	movz x7, #16, lsl #0
211:
	ldr w6, [x5, #4096]
	dup v0.4s, w6
	eor v4.16b, v4.16b, v0.16b
	eor v5.16b, v5.16b, v0.16b
	eor v6.16b, v6.16b, v0.16b
	eor v7.16b, v7.16b, v0.16b
	uzp1 v0.16b, v4.16b, v5.16b
	uzp2 v1.16b, v4.16b, v5.16b
	uzp1 v20.16b, v6.16b, v7.16b
	uzp2 v21.16b, v6.16b, v7.16b
	uzp1 v19.16b, v0.16b, v20.16b
	uzp2 v17.16b, v0.16b, v20.16b
	uzp1 v18.16b, v1.16b, v21.16b
	uzp2 v16.16b, v1.16b, v21.16b
	movi v12.2d, #0
	movi v13.2d, #0
	movi v14.2d, #0
	movi v15.2d, #0
	add x13, x2, #0
	movz x6, #2, lsl #0
	add x5, x5, #4
212:
	eor v24.16b, v16.16b, v2.16b
	eor v25.16b, v16.16b, v3.16b
	eor v26.16b, v24.16b, v3.16b
	ldr q28, [x13, #0]
	ldr q29, [x13, #16]
	ldr q30, [x13, #32]
	ldr q31, [x13, #48]
	tbl v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x13, #64]
	ldr q29, [x13, #80]
	ldr q30, [x13, #96]
	ldr q31, [x13, #112]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #128]
	ldr q29, [x13, #144]
	ldr q30, [x13, #160]
	ldr q31, [x13, #176]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #192]
	ldr q29, [x13, #208]
	ldr q30, [x13, #224]
	ldr q31, [x13, #240]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x13, #256]
	ldr q29, [x13, #272]
	ldr q30, [x13, #288]
	ldr q31, [x13, #304]
	tbl v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x13, #320]
	ldr q29, [x13, #336]
	ldr q30, [x13, #352]
	ldr q31, [x13, #368]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #384]
	ldr q29, [x13, #400]
	ldr q30, [x13, #416]
	ldr q31, [x13, #432]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #448]
	ldr q29, [x13, #464]
	ldr q30, [x13, #480]
	ldr q31, [x13, #496]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x13, #512]
	ldr q29, [x13, #528]
	ldr q30, [x13, #544]
	ldr q31, [x13, #560]
	tbl v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x13, #576]
	ldr q29, [x13, #592]
	ldr q30, [x13, #608]
	ldr q31, [x13, #624]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #640]
	ldr q29, [x13, #656]
	ldr q30, [x13, #672]
	ldr q31, [x13, #688]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #704]
	ldr q29, [x13, #720]
	ldr q30, [x13, #736]
	ldr q31, [x13, #752]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x13, #768]
	ldr q29, [x13, #784]
	ldr q30, [x13, #800]
	ldr q31, [x13, #816]
	tbl v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x13, #832]
	ldr q29, [x13, #848]
	ldr q30, [x13, #864]
	ldr q31, [x13, #880]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #896]
	ldr q29, [x13, #912]
	ldr q30, [x13, #928]
	ldr q31, [x13, #944]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #960]
	ldr q29, [x13, #976]
	ldr q30, [x13, #992]
	ldr q31, [x13, #1008]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	zip1 v0.16b, v20.16b, v22.16b
	zip2 v1.16b, v20.16b, v22.16b
	zip1 v20.16b, v21.16b, v23.16b
	zip2 v22.16b, v21.16b, v23.16b
	zip1 v21.16b, v0.16b, v20.16b
	zip2 v23.16b, v0.16b, v20.16b
	zip1 v0.16b, v1.16b, v22.16b
	zip2 v1.16b, v1.16b, v22.16b
	eor v12.16b, v12.16b, v21.16b
	eor v13.16b, v13.16b, v23.16b
	eor v14.16b, v14.16b, v0.16b
	eor v15.16b, v15.16b, v1.16b
	eor v24.16b, v17.16b, v2.16b
	eor v25.16b, v17.16b, v3.16b
	eor v26.16b, v24.16b, v3.16b
	ldr q28, [x13, #1024]
	ldr q29, [x13, #1040]
	ldr q30, [x13, #1056]
	ldr q31, [x13, #1072]
	tbl v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x13, #1088]
	ldr q29, [x13, #1104]
	ldr q30, [x13, #1120]
	ldr q31, [x13, #1136]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #1152]
	ldr q29, [x13, #1168]
	ldr q30, [x13, #1184]
	ldr q31, [x13, #1200]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #1216]
	ldr q29, [x13, #1232]
	ldr q30, [x13, #1248]
	ldr q31, [x13, #1264]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x13, #1280]
	ldr q29, [x13, #1296]
	ldr q30, [x13, #1312]
	ldr q31, [x13, #1328]
	tbl v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x13, #1344]
	ldr q29, [x13, #1360]
	ldr q30, [x13, #1376]
	ldr q31, [x13, #1392]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #1408]
	ldr q29, [x13, #1424]
	ldr q30, [x13, #1440]
	ldr q31, [x13, #1456]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #1472]
	ldr q29, [x13, #1488]
	ldr q30, [x13, #1504]
	ldr q31, [x13, #1520]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x13, #1536]
	ldr q29, [x13, #1552]
	ldr q30, [x13, #1568]
	ldr q31, [x13, #1584]
	tbl v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x13, #1600]
	ldr q29, [x13, #1616]
	ldr q30, [x13, #1632]
	ldr q31, [x13, #1648]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #1664]
	ldr q29, [x13, #1680]
	ldr q30, [x13, #1696]
	ldr q31, [x13, #1712]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #1728]
	ldr q29, [x13, #1744]
	ldr q30, [x13, #1760]
	ldr q31, [x13, #1776]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x13, #1792]
	ldr q29, [x13, #1808]
	ldr q30, [x13, #1824]
	ldr q31, [x13, #1840]
	tbl v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x13, #1856]
	ldr q29, [x13, #1872]
	ldr q30, [x13, #1888]
	ldr q31, [x13, #1904]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x13, #1920]
	ldr q29, [x13, #1936]
	ldr q30, [x13, #1952]
	ldr q31, [x13, #1968]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x13, #1984]
	ldr q29, [x13, #2000]
	ldr q30, [x13, #2016]
	ldr q31, [x13, #2032]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	zip1 v0.16b, v20.16b, v22.16b
	zip2 v1.16b, v20.16b, v22.16b
	zip1 v20.16b, v21.16b, v23.16b
	zip2 v22.16b, v21.16b, v23.16b
	zip1 v21.16b, v0.16b, v20.16b
	zip2 v23.16b, v0.16b, v20.16b
	zip1 v0.16b, v1.16b, v22.16b
	zip2 v1.16b, v1.16b, v22.16b
	add v12.4s, v12.4s, v21.4s
	add v13.4s, v13.4s, v23.4s
	add v14.4s, v14.4s, v0.4s
	add v15.4s, v15.4s, v1.4s
	mov v16.16b, v18.16b
	mov v17.16b, v19.16b
	add x13, x13, #2048
	sub x6, x6, #1
	cbnz x6, 212b
	eor v12.16b, v8.16b, v12.16b
	mov v8.16b, v4.16b
	mov v4.16b, v12.16b
	eor v13.16b, v9.16b, v13.16b
	mov v9.16b, v5.16b
	mov v5.16b, v13.16b
	eor v14.16b, v10.16b, v14.16b
	mov v10.16b, v6.16b
	mov v6.16b, v14.16b
	eor v15.16b, v11.16b, v15.16b
	mov v11.16b, v7.16b
	mov v7.16b, v15.16b
	sub x7, x7, #1
	cbnz x7, 211b
	ldr w6, [x5, #4096]
	dup v0.4s, w6
	eor v4.16b, v4.16b, v0.16b
	eor v5.16b, v5.16b, v0.16b
	eor v6.16b, v6.16b, v0.16b
	eor v7.16b, v7.16b, v0.16b
	add x5, x5, #4
	ldr w6, [x5, #4096]
	dup v0.4s, w6
	eor v8.16b, v8.16b, v0.16b
	eor v9.16b, v9.16b, v0.16b
	eor v10.16b, v10.16b, v0.16b
	eor v11.16b, v11.16b, v0.16b
	umov w6, v8.s[0]
	umov w8, v4.s[0]
	cbnz x9, 213f
	strb w6, [x14, #0]
	lsr w13, w6, #8
	strb w13, [x14, #256]
	lsr w13, w6, #16
	strb w13, [x14, #512]
	lsr w13, w6, #24
	strb w13, [x14, #768]
	strb w8, [x14, #1]
	lsr w13, w8, #8
	strb w13, [x14, #257]
	lsr w13, w8, #16
	strb w13, [x14, #513]
	lsr w13, w8, #24
	strb w13, [x14, #769]
	add x14, x14, #2
	sub x10, x10, #2
	cbz x10, 215f
	b 216f
215:
	add x14, x14, #768
	movz x10, #256, lsl #0
216:
	b 214f
213:
	str w6, [x12, #0]
	str w8, [x12, #4]
	add x12, x12, #8
	sub x9, x9, #1
214:
	mov v0.16b, v4.16b
	mov v4.16b, v8.16b
	mov v8.16b, v0.16b
	sub x15, x15, #1
	cbnz x15, 210b
	dup v8.2d, x0
	dup v9.2d, x1
	dup v10.2d, x3
	dup v11.2d, x4
	dup v12.2d, x11
	dup v13.2d, x16
	dup v14.2d, x17
	mov v15.16b, v27.16b
	movz x6, #0, lsl #0
	movz x8, #0, lsl #0
	movz x13, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	ret
	.p2align 6

vg_blowfish_ecb_encrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #256
	ldr xzr, [sp]
	add x3, sp, #0
	str q8, [x3, #128]
	str q9, [x3, #144]
	str q10, [x3, #160]
	str q11, [x3, #176]
	str q12, [x3, #192]
	str q13, [x3, #208]
	str q14, [x3, #224]
	str q15, [x3, #240]
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	lsr x8, x2, #4
	cbz x8, 20f
21:
	add x4, x1, #0
	add x5, x0, #0
	movz x7, #4, lsl #0
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	add x1, x1, #128
	sub x2, x2, #16
	lsr x8, x2, #4
	cbnz x8, 21b
20:
	cbz x2, 22f
	add x11, x1, #0
	add x12, x3, #0
	add x13, x2, #0
23:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 23b
	add x4, x3, #0
	add x5, x0, #0
	movz x7, #4, lsl #0
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	add x11, x3, #0
	add x12, x1, #0
	add x13, x2, #0
24:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 24b
22:
	ldr q8, [x3, #128]
	ldr q9, [x3, #144]
	ldr q10, [x3, #160]
	ldr q11, [x3, #176]
	ldr q12, [x3, #192]
	ldr q13, [x3, #208]
	ldr q14, [x3, #224]
	ldr q15, [x3, #240]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	add sp, sp, #256
	movz x6, #0, lsl #0
	movz x10, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	mov v8.d[1], x6
	mov v9.d[1], x6
	mov v10.d[1], x6
	mov v11.d[1], x6
	mov v12.d[1], x6
	mov v13.d[1], x6
	mov v14.d[1], x6
	mov v15.d[1], x6
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_blowfish_ecb_decrypt:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #256
	ldr xzr, [sp]
	add x3, sp, #0
	str q8, [x3, #128]
	str q9, [x3, #144]
	str q10, [x3, #160]
	str q11, [x3, #176]
	str q12, [x3, #192]
	str q13, [x3, #208]
	str q14, [x3, #224]
	str q15, [x3, #240]
	movz x6, #64, lsl #0
	dup v2.16b, w6
	movz x6, #128, lsl #0
	dup v3.16b, w6
	lsr x8, x2, #4
	cbz x8, 20f
21:
	add x4, x1, #0
	add x5, x0, #68
	movz x7, #0, lsl #0
	sub x7, x7, #4
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	add x1, x1, #128
	sub x2, x2, #16
	lsr x8, x2, #4
	cbnz x8, 21b
20:
	cbz x2, 22f
	add x11, x1, #0
	add x12, x3, #0
	add x13, x2, #0
23:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 23b
	add x4, x3, #0
	add x5, x0, #68
	movz x7, #0, lsl #0
	sub x7, x7, #4
	dup v27.2d, x30
	bl {vg_blowfish_batch}
	umov x30, v27.d[0]
	add x11, x3, #0
	add x12, x1, #0
	add x13, x2, #0
24:
	ldr x10, [x11, #0]
	str x10, [x12, #0]
	add x11, x11, #8
	add x12, x12, #8
	sub x13, x13, #1
	cbnz x13, 24b
22:
	ldr q8, [x3, #128]
	ldr q9, [x3, #144]
	ldr q10, [x3, #160]
	ldr q11, [x3, #176]
	ldr q12, [x3, #192]
	ldr q13, [x3, #208]
	ldr q14, [x3, #224]
	ldr q15, [x3, #240]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	add sp, sp, #256
	movz x6, #0, lsl #0
	movz x10, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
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
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	mov v8.d[1], x6
	mov v9.d[1], x6
	mov v10.d[1], x6
	mov v11.d[1], x6
	mov v12.d[1], x6
	mov v13.d[1], x6
	mov v14.d[1], x6
	mov v15.d[1], x6
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

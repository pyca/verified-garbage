// The functions of `src/rc4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rc4_init:
	sub x4, x1, #1
	lsr x4, x4, #8
	cbnz x4, 20f
	umov x10, v8.d[0]
	umov x11, v9.d[0]
	umov x14, v10.d[0]
	umov x15, v11.d[0]
	umov x16, v12.d[0]
	umov x17, v13.d[0]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #1284, lsl #32
	movk x6, #1798, lsl #48
	movz x7, #2312, lsl #0
	movk x7, #2826, lsl #16
	movk x7, #3340, lsl #32
	movk x7, #3854, lsl #48
	mov v8.d[0], x6
	mov v8.d[1], x7
	movz x6, #16, lsl #0
	dup v7.16b, w6
	add v9.16b, v8.16b, v7.16b
	add v10.16b, v9.16b, v7.16b
	add v11.16b, v10.16b, v7.16b
	movz x6, #64, lsl #0
	dup v12.16b, w6
	movz x6, #128, lsl #0
	dup v13.16b, w6
	mov v16.16b, v8.16b
	mov v17.16b, v9.16b
	mov v18.16b, v10.16b
	mov v19.16b, v11.16b
	eor v20.16b, v8.16b, v12.16b
	eor v21.16b, v9.16b, v12.16b
	eor v22.16b, v10.16b, v12.16b
	eor v23.16b, v11.16b, v12.16b
	eor v24.16b, v8.16b, v13.16b
	eor v25.16b, v9.16b, v13.16b
	eor v26.16b, v10.16b, v13.16b
	eor v27.16b, v11.16b, v13.16b
	eor v28.16b, v20.16b, v13.16b
	eor v29.16b, v21.16b, v13.16b
	eor v30.16b, v22.16b, v13.16b
	eor v31.16b, v23.16b, v13.16b
	movi v0.2d, #0
	movi v4.2d, #0
	add x7, x0, #0
	add x5, x1, #0
	movz x4, #16, lsl #0
	movz x8, #0, lsl #0
22:
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 23f
	b 24f
23:
	add x7, x0, #0
	add x5, x1, #0
24:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[1]
	mov v16.b[0], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 25f
	b 26f
25:
	add x7, x0, #0
	add x5, x1, #0
26:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[2]
	mov v16.b[1], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 27f
	b 28f
27:
	add x7, x0, #0
	add x5, x1, #0
28:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[3]
	mov v16.b[2], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 29f
	b 210f
29:
	add x7, x0, #0
	add x5, x1, #0
210:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[4]
	mov v16.b[3], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 211f
	b 212f
211:
	add x7, x0, #0
	add x5, x1, #0
212:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[5]
	mov v16.b[4], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 213f
	b 214f
213:
	add x7, x0, #0
	add x5, x1, #0
214:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[6]
	mov v16.b[5], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 215f
	b 216f
215:
	add x7, x0, #0
	add x5, x1, #0
216:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[7]
	mov v16.b[6], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 217f
	b 218f
217:
	add x7, x0, #0
	add x5, x1, #0
218:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[8]
	mov v16.b[7], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 219f
	b 220f
219:
	add x7, x0, #0
	add x5, x1, #0
220:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[9]
	mov v16.b[8], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 221f
	b 222f
221:
	add x7, x0, #0
	add x5, x1, #0
222:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[10]
	mov v16.b[9], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 223f
	b 224f
223:
	add x7, x0, #0
	add x5, x1, #0
224:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[11]
	mov v16.b[10], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 225f
	b 226f
225:
	add x7, x0, #0
	add x5, x1, #0
226:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[12]
	mov v16.b[11], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 227f
	b 228f
227:
	add x7, x0, #0
	add x5, x1, #0
228:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[13]
	mov v16.b[12], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 229f
	b 230f
229:
	add x7, x0, #0
	add x5, x1, #0
230:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[14]
	mov v16.b[13], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 231f
	b 232f
231:
	add x7, x0, #0
	add x5, x1, #0
232:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v16.b[15]
	mov v16.b[14], v5.b[0]
	ldrb w6, [x7, #0]
	dup v6.16b, w6
	add v0.16b, v0.16b, v6.16b
	add x7, x7, #1
	sub x5, x5, #1
	cbz x5, 233f
	b 234f
233:
	add x7, x0, #0
	add x5, x1, #0
234:
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	dup v4.16b, v17.b[0]
	mov v16.b[15], v5.b[0]
	sub v7.16b, v9.16b, v8.16b
	sub v0.16b, v0.16b, v7.16b
	mov v7.16b, v16.16b
	mov v16.16b, v17.16b
	mov v17.16b, v18.16b
	mov v18.16b, v19.16b
	mov v19.16b, v20.16b
	mov v20.16b, v21.16b
	mov v21.16b, v22.16b
	mov v22.16b, v23.16b
	mov v23.16b, v24.16b
	mov v24.16b, v25.16b
	mov v25.16b, v26.16b
	mov v26.16b, v27.16b
	mov v27.16b, v28.16b
	mov v28.16b, v29.16b
	mov v29.16b, v30.16b
	mov v30.16b, v31.16b
	mov v31.16b, v7.16b
	add x8, x8, #16
	sub x4, x4, #1
	cbnz x4, 22b
	add x0, x2, #0
	movz x9, #255, lsl #0
	add x6, x8, #0
	and x6, x6, x9
	add x7, x0, x6
	str q16, [x7, #0]
	add x6, x8, #16
	and x6, x6, x9
	add x7, x0, x6
	str q17, [x7, #0]
	add x6, x8, #32
	and x6, x6, x9
	add x7, x0, x6
	str q18, [x7, #0]
	add x6, x8, #48
	and x6, x6, x9
	add x7, x0, x6
	str q19, [x7, #0]
	add x6, x8, #64
	and x6, x6, x9
	add x7, x0, x6
	str q20, [x7, #0]
	add x6, x8, #80
	and x6, x6, x9
	add x7, x0, x6
	str q21, [x7, #0]
	add x6, x8, #96
	and x6, x6, x9
	add x7, x0, x6
	str q22, [x7, #0]
	add x6, x8, #112
	and x6, x6, x9
	add x7, x0, x6
	str q23, [x7, #0]
	add x6, x8, #128
	and x6, x6, x9
	add x7, x0, x6
	str q24, [x7, #0]
	add x6, x8, #144
	and x6, x6, x9
	add x7, x0, x6
	str q25, [x7, #0]
	add x6, x8, #160
	and x6, x6, x9
	add x7, x0, x6
	str q26, [x7, #0]
	add x6, x8, #176
	and x6, x6, x9
	add x7, x0, x6
	str q27, [x7, #0]
	add x6, x8, #192
	and x6, x6, x9
	add x7, x0, x6
	str q28, [x7, #0]
	add x6, x8, #208
	and x6, x6, x9
	add x7, x0, x6
	str q29, [x7, #0]
	add x6, x8, #224
	and x6, x6, x9
	add x7, x0, x6
	str q30, [x7, #0]
	add x6, x8, #240
	and x6, x6, x9
	add x7, x0, x6
	str q31, [x7, #0]
	movz w6, #0, lsl #0
	strb w6, [x0, #256]
	strb w6, [x0, #257]
	movz w0, #0, lsl #0
	mov v8.d[0], x10
	mov v9.d[0], x11
	mov v10.d[0], x14
	mov v11.d[0], x15
	mov v12.d[0], x16
	mov v13.d[0], x17
	b 21f
20:
	movz w0, #1, lsl #0
21:
	movz x9, #0, lsl #0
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
	mov v8.d[1], x9
	mov v9.d[1], x9
	mov v10.d[1], x9
	mov v11.d[1], x9
	mov v12.d[1], x9
	mov v13.d[1], x9
	ret
	.p2align 6

vg_rc4_apply:
	cbz x2, 20f
	umov x10, v8.d[0]
	umov x11, v9.d[0]
	umov x14, v10.d[0]
	umov x15, v11.d[0]
	umov x16, v12.d[0]
	umov x17, v13.d[0]
	umov x3, v14.d[0]
	ldrb w12, [x0, #256]
	ldrb w13, [x0, #257]
	movz x9, #255, lsl #0
	add x4, x12, x2
	add x6, x12, #1
	and x6, x6, x9
	movz x7, #15, lsl #0
	and x5, x6, x7
	sub x8, x6, x5
	add x6, x8, #0
	and x6, x6, x9
	add x7, x0, x6
	ldr q16, [x7, #0]
	add x6, x8, #16
	and x6, x6, x9
	add x7, x0, x6
	ldr q17, [x7, #0]
	add x6, x8, #32
	and x6, x6, x9
	add x7, x0, x6
	ldr q18, [x7, #0]
	add x6, x8, #48
	and x6, x6, x9
	add x7, x0, x6
	ldr q19, [x7, #0]
	add x6, x8, #64
	and x6, x6, x9
	add x7, x0, x6
	ldr q20, [x7, #0]
	add x6, x8, #80
	and x6, x6, x9
	add x7, x0, x6
	ldr q21, [x7, #0]
	add x6, x8, #96
	and x6, x6, x9
	add x7, x0, x6
	ldr q22, [x7, #0]
	add x6, x8, #112
	and x6, x6, x9
	add x7, x0, x6
	ldr q23, [x7, #0]
	add x6, x8, #128
	and x6, x6, x9
	add x7, x0, x6
	ldr q24, [x7, #0]
	add x6, x8, #144
	and x6, x6, x9
	add x7, x0, x6
	ldr q25, [x7, #0]
	add x6, x8, #160
	and x6, x6, x9
	add x7, x0, x6
	ldr q26, [x7, #0]
	add x6, x8, #176
	and x6, x6, x9
	add x7, x0, x6
	ldr q27, [x7, #0]
	add x6, x8, #192
	and x6, x6, x9
	add x7, x0, x6
	ldr q28, [x7, #0]
	add x6, x8, #208
	and x6, x6, x9
	add x7, x0, x6
	ldr q29, [x7, #0]
	add x6, x8, #224
	and x6, x6, x9
	add x7, x0, x6
	ldr q30, [x7, #0]
	add x6, x8, #240
	and x6, x6, x9
	add x7, x0, x6
	ldr q31, [x7, #0]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #1284, lsl #32
	movk x6, #1798, lsl #48
	movz x7, #2312, lsl #0
	movk x7, #2826, lsl #16
	movk x7, #3340, lsl #32
	movk x7, #3854, lsl #48
	mov v8.d[0], x6
	mov v8.d[1], x7
	movz x6, #16, lsl #0
	dup v7.16b, w6
	add v9.16b, v8.16b, v7.16b
	add v10.16b, v9.16b, v7.16b
	add v11.16b, v10.16b, v7.16b
	movz x6, #64, lsl #0
	dup v12.16b, w6
	movz x6, #128, lsl #0
	dup v13.16b, w6
	sub x6, x13, x8
	dup v0.16b, w6
	sub x6, x9, x8
	add x6, x6, #1
	dup v14.16b, w6
	dup v7.16b, w5
	tbl v4.16b, {v16.16b}, v7.16b
21:
	cbnz x5, 22f
	cbz x2, 24f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[1]
	mov v16.b[0], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
24:
	b 23f
22:
	sub x5, x5, #1
23:
	cbnz x5, 25f
	cbz x2, 27f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[2]
	mov v16.b[1], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
27:
	b 26f
25:
	sub x5, x5, #1
26:
	cbnz x5, 28f
	cbz x2, 210f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[3]
	mov v16.b[2], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
210:
	b 29f
28:
	sub x5, x5, #1
29:
	cbnz x5, 211f
	cbz x2, 213f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[4]
	mov v16.b[3], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
213:
	b 212f
211:
	sub x5, x5, #1
212:
	cbnz x5, 214f
	cbz x2, 216f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[5]
	mov v16.b[4], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
216:
	b 215f
214:
	sub x5, x5, #1
215:
	cbnz x5, 217f
	cbz x2, 219f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[6]
	mov v16.b[5], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
219:
	b 218f
217:
	sub x5, x5, #1
218:
	cbnz x5, 220f
	cbz x2, 222f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[7]
	mov v16.b[6], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
222:
	b 221f
220:
	sub x5, x5, #1
221:
	cbnz x5, 223f
	cbz x2, 225f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[8]
	mov v16.b[7], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
225:
	b 224f
223:
	sub x5, x5, #1
224:
	cbnz x5, 226f
	cbz x2, 228f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[9]
	mov v16.b[8], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
228:
	b 227f
226:
	sub x5, x5, #1
227:
	cbnz x5, 229f
	cbz x2, 231f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[10]
	mov v16.b[9], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
231:
	b 230f
229:
	sub x5, x5, #1
230:
	cbnz x5, 232f
	cbz x2, 234f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[11]
	mov v16.b[10], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
234:
	b 233f
232:
	sub x5, x5, #1
233:
	cbnz x5, 235f
	cbz x2, 237f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[12]
	mov v16.b[11], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
237:
	b 236f
235:
	sub x5, x5, #1
236:
	cbnz x5, 238f
	cbz x2, 240f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[13]
	mov v16.b[12], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
240:
	b 239f
238:
	sub x5, x5, #1
239:
	cbnz x5, 241f
	cbz x2, 243f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[14]
	mov v16.b[13], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
243:
	b 242f
241:
	sub x5, x5, #1
242:
	cbnz x5, 244f
	cbz x2, 246f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v16.b[15]
	mov v16.b[14], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
246:
	b 245f
244:
	sub x5, x5, #1
245:
	cbnz x5, 247f
	cbz x2, 249f
	add v0.16b, v0.16b, v4.16b
	eor v1.16b, v0.16b, v12.16b
	eor v2.16b, v0.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v5.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbx v5.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v6.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v6.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v5.16b, v5.16b, v6.16b
	cmeq v7.16b, v8.16b, v0.16b
	bit v16.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v0.16b
	bit v17.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v0.16b
	bit v18.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v0.16b
	bit v19.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v1.16b
	bit v20.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v1.16b
	bit v21.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v1.16b
	bit v22.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v1.16b
	bit v23.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v2.16b
	bit v24.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v2.16b
	bit v25.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v2.16b
	bit v26.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v2.16b
	bit v27.16b, v4.16b, v7.16b
	cmeq v7.16b, v8.16b, v3.16b
	bit v28.16b, v4.16b, v7.16b
	cmeq v7.16b, v9.16b, v3.16b
	bit v29.16b, v4.16b, v7.16b
	cmeq v7.16b, v10.16b, v3.16b
	bit v30.16b, v4.16b, v7.16b
	cmeq v7.16b, v11.16b, v3.16b
	bit v31.16b, v4.16b, v7.16b
	add v6.16b, v4.16b, v5.16b
	add v6.16b, v6.16b, v14.16b
	dup v4.16b, v17.b[0]
	mov v16.b[15], v5.b[0]
	eor v1.16b, v6.16b, v12.16b
	eor v2.16b, v6.16b, v13.16b
	eor v3.16b, v1.16b, v13.16b
	tbl v7.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v6.16b
	tbx v7.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v1.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbx v1.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v7.16b, v7.16b, v1.16b
	umov w6, v7.s[0]
	ldrb w7, [x1, #0]
	eor w7, w7, w6
	strb w7, [x1, #0]
	add x1, x1, #1
	sub x2, x2, #1
249:
	b 248f
247:
	sub x5, x5, #1
248:
	sub v7.16b, v9.16b, v8.16b
	sub v0.16b, v0.16b, v7.16b
	sub v14.16b, v14.16b, v7.16b
	mov v7.16b, v16.16b
	mov v16.16b, v17.16b
	mov v17.16b, v18.16b
	mov v18.16b, v19.16b
	mov v19.16b, v20.16b
	mov v20.16b, v21.16b
	mov v21.16b, v22.16b
	mov v22.16b, v23.16b
	mov v23.16b, v24.16b
	mov v24.16b, v25.16b
	mov v25.16b, v26.16b
	mov v26.16b, v27.16b
	mov v27.16b, v28.16b
	mov v28.16b, v29.16b
	mov v29.16b, v30.16b
	mov v30.16b, v31.16b
	mov v31.16b, v7.16b
	add x8, x8, #16
	cbnz x2, 21b
	add x6, x8, #0
	and x6, x6, x9
	add x7, x0, x6
	str q16, [x7, #0]
	add x6, x8, #16
	and x6, x6, x9
	add x7, x0, x6
	str q17, [x7, #0]
	add x6, x8, #32
	and x6, x6, x9
	add x7, x0, x6
	str q18, [x7, #0]
	add x6, x8, #48
	and x6, x6, x9
	add x7, x0, x6
	str q19, [x7, #0]
	add x6, x8, #64
	and x6, x6, x9
	add x7, x0, x6
	str q20, [x7, #0]
	add x6, x8, #80
	and x6, x6, x9
	add x7, x0, x6
	str q21, [x7, #0]
	add x6, x8, #96
	and x6, x6, x9
	add x7, x0, x6
	str q22, [x7, #0]
	add x6, x8, #112
	and x6, x6, x9
	add x7, x0, x6
	str q23, [x7, #0]
	add x6, x8, #128
	and x6, x6, x9
	add x7, x0, x6
	str q24, [x7, #0]
	add x6, x8, #144
	and x6, x6, x9
	add x7, x0, x6
	str q25, [x7, #0]
	add x6, x8, #160
	and x6, x6, x9
	add x7, x0, x6
	str q26, [x7, #0]
	add x6, x8, #176
	and x6, x6, x9
	add x7, x0, x6
	str q27, [x7, #0]
	add x6, x8, #192
	and x6, x6, x9
	add x7, x0, x6
	str q28, [x7, #0]
	add x6, x8, #208
	and x6, x6, x9
	add x7, x0, x6
	str q29, [x7, #0]
	add x6, x8, #224
	and x6, x6, x9
	add x7, x0, x6
	str q30, [x7, #0]
	add x6, x8, #240
	and x6, x6, x9
	add x7, x0, x6
	str q31, [x7, #0]
	strb w4, [x0, #256]
	umov w6, v0.s[0]
	add x6, x6, x8
	strb w6, [x0, #257]
	mov v8.d[0], x10
	mov v9.d[0], x11
	mov v10.d[0], x14
	mov v11.d[0], x15
	mov v12.d[0], x16
	mov v13.d[0], x17
	mov v14.d[0], x3
20:
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x8, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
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
	mov v9.d[1], x4
	mov v10.d[1], x4
	mov v11.d[1], x4
	mov v14.d[1], x4
	ret
	.p2align 6

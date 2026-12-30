// The functions of `src/internal/vg_argon2_compress.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_compress:
	add x17, x3, #1024
	stp x19, x20, [x17, #0]
	stp x21, x22, [x17, #16]
	stp x23, x24, [x17, #32]
	stp x25, x26, [x17, #48]
	str x27, [x17, #64]
	add x20, x0, #0
	add x21, x1, #0
	add x22, x2, #0
	add x27, x2, #0
	cbz x4, 20f
	b 21f
20:
	add x27, x3, #2048
	movi v0.2d, #0
	stp q0, q0, [x27, #0]
	stp q0, q0, [x27, #32]
	stp q0, q0, [x27, #64]
	stp q0, q0, [x27, #96]
	stp q0, q0, [x27, #128]
	stp q0, q0, [x27, #160]
	stp q0, q0, [x27, #192]
	stp q0, q0, [x27, #224]
	stp q0, q0, [x27, #256]
	stp q0, q0, [x27, #288]
	stp q0, q0, [x27, #320]
	stp q0, q0, [x27, #352]
	stp q0, q0, [x27, #384]
	stp q0, q0, [x27, #416]
	stp q0, q0, [x27, #448]
	stp q0, q0, [x27, #480]
	stp q0, q0, [x27, #512]
	stp q0, q0, [x27, #544]
	stp q0, q0, [x27, #576]
	stp q0, q0, [x27, #608]
	stp q0, q0, [x27, #640]
	stp q0, q0, [x27, #672]
	stp q0, q0, [x27, #704]
	stp q0, q0, [x27, #736]
	stp q0, q0, [x27, #768]
	stp q0, q0, [x27, #800]
	stp q0, q0, [x27, #832]
	stp q0, q0, [x27, #864]
	stp q0, q0, [x27, #896]
	stp q0, q0, [x27, #928]
	stp q0, q0, [x27, #960]
	stp q0, q0, [x27, #992]
21:
	movz x17, #1027, lsl #0
	movk x17, #1541, lsl #16
	movk x17, #7, lsl #32
	movk x17, #513, lsl #48
	dup v30.2d, x17
	movz x17, #3083, lsl #0
	movk x17, #3597, lsl #16
	movk x17, #2063, lsl #32
	movk x17, #2569, lsl #48
	mov v30.d[1], x17
	movz x17, #770, lsl #0
	movk x17, #1284, lsl #16
	movk x17, #1798, lsl #32
	movk x17, #256, lsl #48
	dup v31.2d, x17
	movz x17, #2826, lsl #0
	movk x17, #3340, lsl #16
	movk x17, #3854, lsl #32
	movk x17, #2312, lsl #48
	mov v31.d[1], x17
	movz x19, #2, lsl #0
22:
	ldp x0, x1, [x20, #0]
	ldp q0, q1, [x20, #256]
	ldp x17, x23, [x21, #0]
	ldp q24, q25, [x21, #256]
	eor x0, x0, x17
	eor x1, x1, x23
	eor v0.16b, v0.16b, v24.16b
	ldp x2, x4, [x20, #16]
	eor v1.16b, v1.16b, v25.16b
	ldp x17, x23, [x21, #16]
	eor x2, x2, x17
	ldp q2, q3, [x20, #288]
	eor x4, x4, x23
	ldp q24, q25, [x21, #288]
	ldp x5, x6, [x20, #32]
	ldp x17, x23, [x21, #32]
	eor v2.16b, v2.16b, v24.16b
	eor x5, x5, x17
	eor x6, x6, x23
	eor v3.16b, v3.16b, v25.16b
	ldp x7, x8, [x20, #48]
	ldp q4, q5, [x20, #320]
	ldp x17, x23, [x21, #48]
	eor x7, x7, x17
	ldp q24, q25, [x21, #320]
	eor x8, x8, x23
	eor v4.16b, v4.16b, v24.16b
	ldp x9, x10, [x20, #64]
	ldp x17, x23, [x21, #64]
	eor v5.16b, v5.16b, v25.16b
	eor x9, x9, x17
	ldp q6, q7, [x20, #352]
	eor x10, x10, x23
	ldp x11, x12, [x20, #80]
	ldp q24, q25, [x21, #352]
	ldp x17, x23, [x21, #80]
	eor x11, x11, x17
	eor v6.16b, v6.16b, v24.16b
	eor x12, x12, x23
	eor v7.16b, v7.16b, v25.16b
	ldp x13, x14, [x20, #96]
	ldp x17, x23, [x21, #96]
	ldp q16, q17, [x20, #384]
	eor x13, x13, x17
	ldp q24, q25, [x21, #384]
	eor x14, x14, x23
	ldp x15, x16, [x20, #112]
	eor v16.16b, v16.16b, v24.16b
	ldp x17, x23, [x21, #112]
	eor v17.16b, v17.16b, v25.16b
	eor x15, x15, x17
	eor x16, x16, x23
	ldp q18, q19, [x20, #416]
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	ldp q24, q25, [x21, #416]
	add x0, x0, x17
	eor v18.16b, v18.16b, v24.16b
	umull x17, w1, w6
	add x1, x1, x6
	eor v19.16b, v19.16b, v25.16b
	add x1, x1, x17
	ldp q20, q21, [x20, #448]
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	ldp q24, q25, [x21, #448]
	umaddl x2, w2, w7, x2
	eor v20.16b, v20.16b, v24.16b
	add x2, x2, x17
	umull x17, w4, w8
	eor v21.16b, v21.16b, v25.16b
	add x4, x4, x8
	add x4, x4, x17
	ldp q22, q23, [x20, #480]
	add x4, x4, x17
	ldp q24, q25, [x21, #480]
	eor x13, x13, x0
	ror x13, x13, #32
	eor v22.16b, v22.16b, v24.16b
	eor x14, x14, x1
	eor v23.16b, v23.16b, v25.16b
	ror x14, x14, #32
	eor x15, x15, x2
	uzp1 v24.4s, v0.4s, v1.4s
	ror x15, x15, #32
	eor x16, x16, x4
	uzp1 v27.4s, v16.4s, v17.4s
	ror x16, x16, #32
	uzp1 v25.4s, v2.4s, v3.4s
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	uzp1 v28.4s, v18.4s, v19.4s
	add x9, x9, x17
	add v0.2d, v0.2d, v2.2d
	umull x17, w10, w14
	add x10, x10, x14
	add v16.2d, v16.2d, v18.2d
	add x10, x10, x17
	add v1.2d, v1.2d, v3.2d
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	add v17.2d, v17.2d, v19.2d
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umlal v0.2d, v24.2s, v25.2s
	umull x17, w12, w16
	umlal v16.2d, v27.2s, v28.2s
	add x12, x12, x16
	add x12, x12, x17
	umlal2 v1.2d, v24.4s, v25.4s
	add x12, x12, x17
	umlal2 v17.2d, v27.4s, v28.4s
	eor x5, x5, x9
	ror x5, x5, #24
	umlal v0.2d, v24.2s, v25.2s
	eor x6, x6, x10
	umlal v16.2d, v27.2s, v28.2s
	ror x6, x6, #24
	eor x7, x7, x11
	umlal2 v1.2d, v24.4s, v25.4s
	ror x7, x7, #24
	eor x8, x8, x12
	umlal2 v17.2d, v27.4s, v28.4s
	ror x8, x8, #24
	eor v6.16b, v6.16b, v0.16b
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	eor v22.16b, v22.16b, v16.16b
	add x0, x0, x17
	eor v7.16b, v7.16b, v1.16b
	umull x17, w1, w6
	add x1, x1, x6
	eor v23.16b, v23.16b, v17.16b
	add x1, x1, x17
	rev64 v6.4s, v6.4s
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	rev64 v22.4s, v22.4s
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	rev64 v7.4s, v7.4s
	umull x17, w4, w8
	rev64 v23.4s, v23.4s
	add x4, x4, x8
	add x4, x4, x17
	uzp1 v24.4s, v4.4s, v5.4s
	add x4, x4, x17
	uzp1 v27.4s, v20.4s, v21.4s
	eor x13, x13, x0
	ror x13, x13, #16
	uzp1 v25.4s, v6.4s, v7.4s
	eor x14, x14, x1
	uzp1 v28.4s, v22.4s, v23.4s
	ror x14, x14, #16
	eor x15, x15, x2
	add v4.2d, v4.2d, v6.2d
	ror x15, x15, #16
	eor x16, x16, x4
	add v20.2d, v20.2d, v22.2d
	ror x16, x16, #16
	add v5.2d, v5.2d, v7.2d
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	add v21.2d, v21.2d, v23.2d
	add x9, x9, x17
	umlal v4.2d, v24.2s, v25.2s
	umull x17, w10, w14
	add x10, x10, x14
	umlal v20.2d, v27.2s, v28.2s
	add x10, x10, x17
	add x10, x10, x17
	umlal2 v5.2d, v24.4s, v25.4s
	umaddl x17, w11, w15, x15
	umlal2 v21.2d, v27.4s, v28.4s
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umlal v4.2d, v24.2s, v25.2s
	umull x17, w12, w16
	umlal v20.2d, v27.2s, v28.2s
	add x12, x12, x16
	add x12, x12, x17
	umlal2 v5.2d, v24.4s, v25.4s
	add x12, x12, x17
	umlal2 v21.2d, v27.4s, v28.4s
	eor x5, x5, x9
	ror x5, x5, #63
	eor v2.16b, v2.16b, v4.16b
	eor x6, x6, x10
	ror x6, x6, #63
	eor v18.16b, v18.16b, v20.16b
	eor x7, x7, x11
	eor v3.16b, v3.16b, v5.16b
	ror x7, x7, #63
	eor x8, x8, x12
	eor v19.16b, v19.16b, v21.16b
	ror x8, x8, #63
	tbl v2.16b, {v2.16b}, v30.16b
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	tbl v18.16b, {v18.16b}, v30.16b
	add x0, x0, x17
	tbl v3.16b, {v3.16b}, v30.16b
	umull x17, w1, w7
	add x1, x1, x7
	tbl v19.16b, {v19.16b}, v30.16b
	add x1, x1, x17
	add x1, x1, x17
	uzp1 v24.4s, v0.4s, v1.4s
	umaddl x17, w2, w8, x8
	uzp1 v27.4s, v16.4s, v17.4s
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	uzp1 v25.4s, v2.4s, v3.4s
	umull x17, w4, w5
	uzp1 v28.4s, v18.4s, v19.4s
	add x4, x4, x5
	add x4, x4, x17
	add v0.2d, v0.2d, v2.2d
	add x4, x4, x17
	add v16.2d, v16.2d, v18.2d
	eor x16, x16, x0
	ror x16, x16, #32
	add v1.2d, v1.2d, v3.2d
	eor x13, x13, x1
	ror x13, x13, #32
	add v17.2d, v17.2d, v19.2d
	eor x14, x14, x2
	umlal v0.2d, v24.2s, v25.2s
	ror x14, x14, #32
	eor x15, x15, x4
	umlal v16.2d, v27.2s, v28.2s
	ror x15, x15, #32
	umlal2 v1.2d, v24.4s, v25.4s
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	umlal2 v17.2d, v27.4s, v28.4s
	add x11, x11, x17
	umlal v0.2d, v24.2s, v25.2s
	umull x17, w12, w13
	add x12, x12, x13
	umlal v16.2d, v27.2s, v28.2s
	add x12, x12, x17
	add x12, x12, x17
	umlal2 v1.2d, v24.4s, v25.4s
	umaddl x17, w9, w14, x14
	umlal2 v17.2d, v27.4s, v28.4s
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	eor v6.16b, v6.16b, v0.16b
	umull x17, w10, w15
	eor v22.16b, v22.16b, v16.16b
	add x10, x10, x15
	add x10, x10, x17
	eor v7.16b, v7.16b, v1.16b
	add x10, x10, x17
	eor x6, x6, x11
	eor v23.16b, v23.16b, v17.16b
	ror x6, x6, #24
	tbl v6.16b, {v6.16b}, v31.16b
	eor x7, x7, x12
	ror x7, x7, #24
	tbl v22.16b, {v22.16b}, v31.16b
	eor x8, x8, x9
	tbl v7.16b, {v7.16b}, v31.16b
	ror x8, x8, #24
	eor x5, x5, x10
	tbl v23.16b, {v23.16b}, v31.16b
	ror x5, x5, #24
	uzp1 v24.4s, v4.4s, v5.4s
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	uzp1 v27.4s, v20.4s, v21.4s
	add x0, x0, x17
	umull x17, w1, w7
	uzp1 v25.4s, v6.4s, v7.4s
	add x1, x1, x7
	uzp1 v28.4s, v22.4s, v23.4s
	add x1, x1, x17
	add x1, x1, x17
	add v4.2d, v4.2d, v6.2d
	umaddl x17, w2, w8, x8
	add v20.2d, v20.2d, v22.2d
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	add v5.2d, v5.2d, v7.2d
	umull x17, w4, w5
	add v21.2d, v21.2d, v23.2d
	add x4, x4, x5
	add x4, x4, x17
	umlal v4.2d, v24.2s, v25.2s
	add x4, x4, x17
	eor x16, x16, x0
	umlal v20.2d, v27.2s, v28.2s
	ror x16, x16, #16
	umlal2 v5.2d, v24.4s, v25.4s
	eor x13, x13, x1
	ror x13, x13, #16
	umlal2 v21.2d, v27.4s, v28.4s
	eor x14, x14, x2
	umlal v4.2d, v24.2s, v25.2s
	ror x14, x14, #16
	eor x15, x15, x4
	umlal v20.2d, v27.2s, v28.2s
	ror x15, x15, #16
	umlal2 v5.2d, v24.4s, v25.4s
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	umlal2 v21.2d, v27.4s, v28.4s
	add x11, x11, x17
	umull x17, w12, w13
	eor v24.16b, v2.16b, v4.16b
	add x12, x12, x13
	eor v27.16b, v18.16b, v20.16b
	add x12, x12, x17
	add x12, x12, x17
	eor v25.16b, v3.16b, v5.16b
	umaddl x17, w9, w14, x14
	eor v28.16b, v19.16b, v21.16b
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	add v2.2d, v24.2d, v24.2d
	umull x17, w10, w15
	add v18.2d, v27.2d, v27.2d
	add x10, x10, x15
	add x10, x10, x17
	add v3.2d, v25.2d, v25.2d
	add x10, x10, x17
	eor x6, x6, x11
	add v19.2d, v28.2d, v28.2d
	ror x6, x6, #63
	sri v2.2d, v24.2d, #63
	eor x7, x7, x12
	ror x7, x7, #63
	sri v18.2d, v27.2d, #63
	eor x8, x8, x9
	sri v3.2d, v25.2d, #63
	ror x8, x8, #63
	eor x5, x5, x10
	sri v19.2d, v28.2d, #63
	ror x5, x5, #63
	stp x0, x1, [x3, #0]
	ext v24.16b, v2.16b, v3.16b, #8
	stp x2, x4, [x3, #16]
	ext v27.16b, v18.16b, v19.16b, #8
	stp x5, x6, [x3, #32]
	stp x7, x8, [x3, #48]
	ext v3.16b, v3.16b, v2.16b, #8
	stp x9, x10, [x3, #64]
	stp x11, x12, [x3, #80]
	ext v19.16b, v19.16b, v18.16b, #8
	stp x13, x14, [x3, #96]
	stp x15, x16, [x3, #112]
	ext v25.16b, v7.16b, v6.16b, #8
	ldp x0, x1, [x20, #128]
	ldp x17, x23, [x21, #128]
	ext v28.16b, v23.16b, v22.16b, #8
	eor x0, x0, x17
	eor x1, x1, x23
	ext v7.16b, v6.16b, v7.16b, #8
	ldp x2, x4, [x20, #144]
	ldp x17, x23, [x21, #144]
	ext v23.16b, v22.16b, v23.16b, #8
	eor x2, x2, x17
	eor x4, x4, x23
	uzp1 v2.4s, v0.4s, v1.4s
	ldp x5, x6, [x20, #160]
	ldp x17, x23, [x21, #160]
	uzp1 v18.4s, v16.4s, v17.4s
	eor x5, x5, x17
	eor x6, x6, x23
	uzp1 v6.4s, v24.4s, v3.4s
	ldp x7, x8, [x20, #176]
	ldp x17, x23, [x21, #176]
	uzp1 v22.4s, v27.4s, v19.4s
	eor x7, x7, x17
	eor x8, x8, x23
	add v0.2d, v0.2d, v24.2d
	ldp x9, x10, [x20, #192]
	ldp x17, x23, [x21, #192]
	add v16.2d, v16.2d, v27.2d
	eor x9, x9, x17
	eor x10, x10, x23
	add v1.2d, v1.2d, v3.2d
	ldp x11, x12, [x20, #208]
	add v17.2d, v17.2d, v19.2d
	ldp x17, x23, [x21, #208]
	eor x11, x11, x17
	umlal v0.2d, v2.2s, v6.2s
	eor x12, x12, x23
	ldp x13, x14, [x20, #224]
	umlal v16.2d, v18.2s, v22.2s
	ldp x17, x23, [x21, #224]
	eor x13, x13, x17
	umlal2 v1.2d, v2.4s, v6.4s
	eor x14, x14, x23
	ldp x15, x16, [x20, #240]
	umlal2 v17.2d, v18.4s, v22.4s
	ldp x17, x23, [x21, #240]
	eor x15, x15, x17
	umlal v0.2d, v2.2s, v6.2s
	eor x16, x16, x23
	umaddl x17, w0, w5, x5
	umlal v16.2d, v18.2s, v22.2s
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umlal2 v1.2d, v2.4s, v6.4s
	umull x17, w1, w6
	add x1, x1, x6
	umlal2 v17.2d, v18.4s, v22.4s
	add x1, x1, x17
	add x1, x1, x17
	eor v25.16b, v25.16b, v0.16b
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	eor v28.16b, v28.16b, v16.16b
	add x2, x2, x17
	umull x17, w4, w8
	eor v7.16b, v7.16b, v1.16b
	add x4, x4, x8
	add x4, x4, x17
	eor v23.16b, v23.16b, v17.16b
	add x4, x4, x17
	eor x13, x13, x0
	rev64 v25.4s, v25.4s
	ror x13, x13, #32
	eor x14, x14, x1
	rev64 v28.4s, v28.4s
	ror x14, x14, #32
	rev64 v7.4s, v7.4s
	eor x15, x15, x2
	ror x15, x15, #32
	rev64 v23.4s, v23.4s
	eor x16, x16, x4
	ror x16, x16, #32
	uzp1 v2.4s, v5.4s, v4.4s
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	uzp1 v18.4s, v21.4s, v20.4s
	add x9, x9, x17
	umull x17, w10, w14
	uzp1 v6.4s, v25.4s, v7.4s
	add x10, x10, x14
	add x10, x10, x17
	uzp1 v22.4s, v28.4s, v23.4s
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	add v5.2d, v5.2d, v25.2d
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	add v21.2d, v21.2d, v28.2d
	umull x17, w12, w16
	add x12, x12, x16
	add v4.2d, v4.2d, v7.2d
	add x12, x12, x17
	add x12, x12, x17
	add v20.2d, v20.2d, v23.2d
	eor x5, x5, x9
	ror x5, x5, #24
	umlal v5.2d, v2.2s, v6.2s
	eor x6, x6, x10
	ror x6, x6, #24
	umlal v21.2d, v18.2s, v22.2s
	eor x7, x7, x11
	ror x7, x7, #24
	umlal2 v4.2d, v2.4s, v6.4s
	eor x8, x8, x12
	ror x8, x8, #24
	umlal2 v20.2d, v18.4s, v22.4s
	umaddl x17, w0, w5, x5
	umlal v5.2d, v2.2s, v6.2s
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umlal v21.2d, v18.2s, v22.2s
	umull x17, w1, w6
	add x1, x1, x6
	umlal2 v4.2d, v2.4s, v6.4s
	add x1, x1, x17
	add x1, x1, x17
	umlal2 v20.2d, v18.4s, v22.4s
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	eor v24.16b, v24.16b, v5.16b
	add x2, x2, x17
	umull x17, w4, w8
	eor v27.16b, v27.16b, v21.16b
	add x4, x4, x8
	add x4, x4, x17
	eor v3.16b, v3.16b, v4.16b
	add x4, x4, x17
	eor x13, x13, x0
	eor v19.16b, v19.16b, v20.16b
	ror x13, x13, #16
	eor x14, x14, x1
	tbl v24.16b, {v24.16b}, v30.16b
	ror x14, x14, #16
	eor x15, x15, x2
	tbl v27.16b, {v27.16b}, v30.16b
	ror x15, x15, #16
	eor x16, x16, x4
	tbl v3.16b, {v3.16b}, v30.16b
	ror x16, x16, #16
	umaddl x17, w9, w13, x13
	tbl v19.16b, {v19.16b}, v30.16b
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	uzp1 v2.4s, v0.4s, v1.4s
	umull x17, w10, w14
	add x10, x10, x14
	uzp1 v18.4s, v16.4s, v17.4s
	add x10, x10, x17
	add x10, x10, x17
	uzp1 v6.4s, v24.4s, v3.4s
	umaddl x17, w11, w15, x15
	uzp1 v22.4s, v27.4s, v19.4s
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	add v0.2d, v0.2d, v24.2d
	umull x17, w12, w16
	add x12, x12, x16
	add v16.2d, v16.2d, v27.2d
	add x12, x12, x17
	add x12, x12, x17
	add v1.2d, v1.2d, v3.2d
	eor x5, x5, x9
	ror x5, x5, #63
	add v17.2d, v17.2d, v19.2d
	eor x6, x6, x10
	ror x6, x6, #63
	umlal v0.2d, v2.2s, v6.2s
	eor x7, x7, x11
	ror x7, x7, #63
	umlal v16.2d, v18.2s, v22.2s
	eor x8, x8, x12
	ror x8, x8, #63
	umlal2 v1.2d, v2.4s, v6.4s
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	umlal2 v17.2d, v18.4s, v22.4s
	add x0, x0, x17
	umull x17, w1, w7
	umlal v0.2d, v2.2s, v6.2s
	add x1, x1, x7
	add x1, x1, x17
	umlal v16.2d, v18.2s, v22.2s
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	umlal2 v1.2d, v2.4s, v6.4s
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umlal2 v17.2d, v18.4s, v22.4s
	umull x17, w4, w5
	add x4, x4, x5
	eor v25.16b, v25.16b, v0.16b
	add x4, x4, x17
	eor v28.16b, v28.16b, v16.16b
	add x4, x4, x17
	eor x16, x16, x0
	eor v7.16b, v7.16b, v1.16b
	ror x16, x16, #32
	eor x13, x13, x1
	eor v23.16b, v23.16b, v17.16b
	ror x13, x13, #32
	eor x14, x14, x2
	tbl v25.16b, {v25.16b}, v31.16b
	ror x14, x14, #32
	eor x15, x15, x4
	tbl v28.16b, {v28.16b}, v31.16b
	ror x15, x15, #32
	umaddl x17, w11, w16, x16
	tbl v7.16b, {v7.16b}, v31.16b
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	tbl v23.16b, {v23.16b}, v31.16b
	umull x17, w12, w13
	add x12, x12, x13
	uzp1 v2.4s, v5.4s, v4.4s
	add x12, x12, x17
	add x12, x12, x17
	uzp1 v18.4s, v21.4s, v20.4s
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	uzp1 v6.4s, v25.4s, v7.4s
	add x9, x9, x17
	umull x17, w10, w15
	uzp1 v22.4s, v28.4s, v23.4s
	add x10, x10, x15
	add x10, x10, x17
	add v5.2d, v5.2d, v25.2d
	add x10, x10, x17
	eor x6, x6, x11
	add v21.2d, v21.2d, v28.2d
	ror x6, x6, #24
	eor x7, x7, x12
	add v4.2d, v4.2d, v7.2d
	ror x7, x7, #24
	eor x8, x8, x9
	add v20.2d, v20.2d, v23.2d
	ror x8, x8, #24
	umlal v5.2d, v2.2s, v6.2s
	eor x5, x5, x10
	ror x5, x5, #24
	umlal v21.2d, v18.2s, v22.2s
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	umlal2 v4.2d, v2.4s, v6.4s
	add x0, x0, x17
	umull x17, w1, w7
	umlal2 v20.2d, v18.4s, v22.4s
	add x1, x1, x7
	add x1, x1, x17
	umlal v5.2d, v2.2s, v6.2s
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	umlal v21.2d, v18.2s, v22.2s
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umlal2 v4.2d, v2.4s, v6.4s
	umull x17, w4, w5
	add x4, x4, x5
	umlal2 v20.2d, v18.4s, v22.4s
	add x4, x4, x17
	add x4, x4, x17
	eor v2.16b, v24.16b, v5.16b
	eor x16, x16, x0
	ror x16, x16, #16
	eor v18.16b, v27.16b, v21.16b
	eor x13, x13, x1
	ror x13, x13, #16
	eor v6.16b, v3.16b, v4.16b
	eor x14, x14, x2
	ror x14, x14, #16
	eor v22.16b, v19.16b, v20.16b
	eor x15, x15, x4
	ror x15, x15, #16
	add v24.2d, v2.2d, v2.2d
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	add v27.2d, v18.2d, v18.2d
	add x11, x11, x17
	add v3.2d, v6.2d, v6.2d
	umull x17, w12, w13
	add x12, x12, x13
	add v19.2d, v22.2d, v22.2d
	add x12, x12, x17
	add x12, x12, x17
	sri v24.2d, v2.2d, #63
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	sri v27.2d, v18.2d, #63
	add x9, x9, x17
	umull x17, w10, w15
	sri v3.2d, v6.2d, #63
	add x10, x10, x15
	add x10, x10, x17
	sri v19.2d, v22.2d, #63
	add x10, x10, x17
	eor x6, x6, x11
	ext v2.16b, v3.16b, v24.16b, #8
	ror x6, x6, #63
	eor x7, x7, x12
	ext v18.16b, v19.16b, v27.16b, #8
	ror x7, x7, #63
	eor x8, x8, x9
	ext v3.16b, v24.16b, v3.16b, #8
	ror x8, x8, #63
	eor x5, x5, x10
	ext v19.16b, v27.16b, v19.16b, #8
	ror x5, x5, #63
	stp x0, x1, [x3, #128]
	ext v6.16b, v25.16b, v7.16b, #8
	stp x2, x4, [x3, #144]
	stp x5, x6, [x3, #160]
	ext v22.16b, v28.16b, v23.16b, #8
	stp x7, x8, [x3, #176]
	stp x9, x10, [x3, #192]
	ext v7.16b, v7.16b, v25.16b, #8
	stp x11, x12, [x3, #208]
	stp x13, x14, [x3, #224]
	ext v23.16b, v23.16b, v28.16b, #8
	stp x15, x16, [x3, #240]
	stp q0, q1, [x3, #256]
	stp q2, q3, [x3, #288]
	stp q4, q5, [x3, #320]
	stp q6, q7, [x3, #352]
	stp q16, q17, [x3, #384]
	stp q18, q19, [x3, #416]
	stp q20, q21, [x3, #448]
	stp q22, q23, [x3, #480]
	add x3, x3, #512
	add x20, x20, #512
	add x21, x21, #512
	sub x19, x19, #1
	cbnz x19, 22b
	sub x3, x3, #1024
	sub x20, x20, #1024
	sub x21, x21, #1024
	movz x19, #2, lsl #0
23:
	add x24, x20, #512
	add x25, x21, #512
	add x26, x27, #512
	add x17, x3, #512
	ldp q0, q16, [x3, #32]
	ldp x0, x1, [x3, #0]
	ldp q1, q17, [x3, #160]
	ldp x2, x4, [x3, #128]
	ldp x5, x6, [x3, #256]
	ldp q2, q18, [x3, #288]
	ldp x7, x8, [x3, #384]
	ldp x9, x10, [x17, #0]
	ldp q3, q19, [x3, #416]
	ldp x11, x12, [x17, #128]
	ldp q4, q20, [x3, #544]
	ldp x13, x14, [x17, #256]
	ldp x15, x16, [x17, #384]
	ldp q5, q21, [x3, #672]
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	ldp q6, q22, [x3, #800]
	add x0, x0, x17
	ldp q7, q23, [x3, #928]
	umull x17, w1, w6
	add x1, x1, x6
	uzp1 v24.4s, v0.4s, v1.4s
	add x1, x1, x17
	add x1, x1, x17
	uzp1 v27.4s, v16.4s, v17.4s
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	uzp1 v25.4s, v2.4s, v3.4s
	add x2, x2, x17
	uzp1 v28.4s, v18.4s, v19.4s
	umull x17, w4, w8
	add x4, x4, x8
	add v0.2d, v0.2d, v2.2d
	add x4, x4, x17
	add x4, x4, x17
	add v16.2d, v16.2d, v18.2d
	eor x13, x13, x0
	add v1.2d, v1.2d, v3.2d
	ror x13, x13, #32
	eor x14, x14, x1
	add v17.2d, v17.2d, v19.2d
	ror x14, x14, #32
	eor x15, x15, x2
	umlal v0.2d, v24.2s, v25.2s
	ror x15, x15, #32
	eor x16, x16, x4
	umlal v16.2d, v27.2s, v28.2s
	ror x16, x16, #32
	umlal2 v1.2d, v24.4s, v25.4s
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	umlal2 v17.2d, v27.4s, v28.4s
	add x9, x9, x17
	umull x17, w10, w14
	umlal v0.2d, v24.2s, v25.2s
	add x10, x10, x14
	umlal v16.2d, v27.2s, v28.2s
	add x10, x10, x17
	add x10, x10, x17
	umlal2 v1.2d, v24.4s, v25.4s
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	umlal2 v17.2d, v27.4s, v28.4s
	add x11, x11, x17
	umull x17, w12, w16
	eor v6.16b, v6.16b, v0.16b
	add x12, x12, x16
	eor v22.16b, v22.16b, v16.16b
	add x12, x12, x17
	add x12, x12, x17
	eor v7.16b, v7.16b, v1.16b
	eor x5, x5, x9
	ror x5, x5, #24
	eor v23.16b, v23.16b, v17.16b
	eor x6, x6, x10
	rev64 v6.4s, v6.4s
	ror x6, x6, #24
	eor x7, x7, x11
	rev64 v22.4s, v22.4s
	ror x7, x7, #24
	eor x8, x8, x12
	rev64 v7.4s, v7.4s
	ror x8, x8, #24
	umaddl x17, w0, w5, x5
	rev64 v23.4s, v23.4s
	umaddl x0, w0, w5, x0
	uzp1 v24.4s, v4.4s, v5.4s
	add x0, x0, x17
	umull x17, w1, w6
	uzp1 v27.4s, v20.4s, v21.4s
	add x1, x1, x6
	add x1, x1, x17
	uzp1 v25.4s, v6.4s, v7.4s
	add x1, x1, x17
	uzp1 v28.4s, v22.4s, v23.4s
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	add v4.2d, v4.2d, v6.2d
	add x2, x2, x17
	umull x17, w4, w8
	add v20.2d, v20.2d, v22.2d
	add x4, x4, x8
	add x4, x4, x17
	add v5.2d, v5.2d, v7.2d
	add x4, x4, x17
	add v21.2d, v21.2d, v23.2d
	eor x13, x13, x0
	ror x13, x13, #16
	umlal v4.2d, v24.2s, v25.2s
	eor x14, x14, x1
	ror x14, x14, #16
	umlal v20.2d, v27.2s, v28.2s
	eor x15, x15, x2
	umlal2 v5.2d, v24.4s, v25.4s
	ror x15, x15, #16
	eor x16, x16, x4
	umlal2 v21.2d, v27.4s, v28.4s
	ror x16, x16, #16
	umaddl x17, w9, w13, x13
	umlal v4.2d, v24.2s, v25.2s
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	umlal v20.2d, v27.2s, v28.2s
	umull x17, w10, w14
	umlal2 v5.2d, v24.4s, v25.4s
	add x10, x10, x14
	add x10, x10, x17
	umlal2 v21.2d, v27.4s, v28.4s
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	eor v2.16b, v2.16b, v4.16b
	umaddl x11, w11, w15, x11
	eor v18.16b, v18.16b, v20.16b
	add x11, x11, x17
	umull x17, w12, w16
	eor v3.16b, v3.16b, v5.16b
	add x12, x12, x16
	add x12, x12, x17
	eor v19.16b, v19.16b, v21.16b
	add x12, x12, x17
	eor x5, x5, x9
	tbl v2.16b, {v2.16b}, v30.16b
	ror x5, x5, #63
	tbl v18.16b, {v18.16b}, v30.16b
	eor x6, x6, x10
	ror x6, x6, #63
	tbl v3.16b, {v3.16b}, v30.16b
	eor x7, x7, x11
	ror x7, x7, #63
	tbl v19.16b, {v19.16b}, v30.16b
	eor x8, x8, x12
	uzp1 v24.4s, v0.4s, v1.4s
	ror x8, x8, #63
	umaddl x17, w0, w6, x6
	uzp1 v27.4s, v16.4s, v17.4s
	umaddl x0, w0, w6, x0
	add x0, x0, x17
	uzp1 v25.4s, v2.4s, v3.4s
	umull x17, w1, w7
	add x1, x1, x7
	uzp1 v28.4s, v18.4s, v19.4s
	add x1, x1, x17
	add v0.2d, v0.2d, v2.2d
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	add v16.2d, v16.2d, v18.2d
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	add v1.2d, v1.2d, v3.2d
	umull x17, w4, w5
	add v17.2d, v17.2d, v19.2d
	add x4, x4, x5
	add x4, x4, x17
	umlal v0.2d, v24.2s, v25.2s
	add x4, x4, x17
	eor x16, x16, x0
	umlal v16.2d, v27.2s, v28.2s
	ror x16, x16, #32
	eor x13, x13, x1
	umlal2 v1.2d, v24.4s, v25.4s
	ror x13, x13, #32
	umlal2 v17.2d, v27.4s, v28.4s
	eor x14, x14, x2
	ror x14, x14, #32
	umlal v0.2d, v24.2s, v25.2s
	eor x15, x15, x4
	ror x15, x15, #32
	umlal v16.2d, v27.2s, v28.2s
	umaddl x17, w11, w16, x16
	umlal2 v1.2d, v24.4s, v25.4s
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	umlal2 v17.2d, v27.4s, v28.4s
	umull x17, w12, w13
	add x12, x12, x13
	eor v6.16b, v6.16b, v0.16b
	add x12, x12, x17
	add x12, x12, x17
	eor v22.16b, v22.16b, v16.16b
	umaddl x17, w9, w14, x14
	eor v7.16b, v7.16b, v1.16b
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	eor v23.16b, v23.16b, v17.16b
	umull x17, w10, w15
	add x10, x10, x15
	tbl v6.16b, {v6.16b}, v31.16b
	add x10, x10, x17
	tbl v22.16b, {v22.16b}, v31.16b
	add x10, x10, x17
	eor x6, x6, x11
	tbl v7.16b, {v7.16b}, v31.16b
	ror x6, x6, #24
	eor x7, x7, x12
	tbl v23.16b, {v23.16b}, v31.16b
	ror x7, x7, #24
	eor x8, x8, x9
	uzp1 v24.4s, v4.4s, v5.4s
	ror x8, x8, #24
	uzp1 v27.4s, v20.4s, v21.4s
	eor x5, x5, x10
	ror x5, x5, #24
	uzp1 v25.4s, v6.4s, v7.4s
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	uzp1 v28.4s, v22.4s, v23.4s
	add x0, x0, x17
	add v4.2d, v4.2d, v6.2d
	umull x17, w1, w7
	add x1, x1, x7
	add v20.2d, v20.2d, v22.2d
	add x1, x1, x17
	add x1, x1, x17
	add v5.2d, v5.2d, v7.2d
	umaddl x17, w2, w8, x8
	umaddl x2, w2, w8, x2
	add v21.2d, v21.2d, v23.2d
	add x2, x2, x17
	umlal v4.2d, v24.2s, v25.2s
	umull x17, w4, w5
	add x4, x4, x5
	umlal v20.2d, v27.2s, v28.2s
	add x4, x4, x17
	add x4, x4, x17
	umlal2 v5.2d, v24.4s, v25.4s
	eor x16, x16, x0
	umlal2 v21.2d, v27.4s, v28.4s
	ror x16, x16, #16
	eor x13, x13, x1
	umlal v4.2d, v24.2s, v25.2s
	ror x13, x13, #16
	eor x14, x14, x2
	umlal v20.2d, v27.2s, v28.2s
	ror x14, x14, #16
	eor x15, x15, x4
	umlal2 v5.2d, v24.4s, v25.4s
	ror x15, x15, #16
	umlal2 v21.2d, v27.4s, v28.4s
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	eor v24.16b, v2.16b, v4.16b
	add x11, x11, x17
	umull x17, w12, w13
	eor v27.16b, v18.16b, v20.16b
	add x12, x12, x13
	eor v25.16b, v3.16b, v5.16b
	add x12, x12, x17
	add x12, x12, x17
	eor v28.16b, v19.16b, v21.16b
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add v2.2d, v24.2d, v24.2d
	add x9, x9, x17
	umull x17, w10, w15
	add v18.2d, v27.2d, v27.2d
	add x10, x10, x15
	add v3.2d, v25.2d, v25.2d
	add x10, x10, x17
	add x10, x10, x17
	add v19.2d, v28.2d, v28.2d
	eor x6, x6, x11
	ror x6, x6, #63
	sri v2.2d, v24.2d, #63
	eor x7, x7, x12
	sri v18.2d, v27.2d, #63
	ror x7, x7, #63
	eor x8, x8, x9
	sri v3.2d, v25.2d, #63
	ror x8, x8, #63
	eor x5, x5, x10
	sri v19.2d, v28.2d, #63
	ror x5, x5, #63
	ldp x17, x23, [x20, #0]
	ext v24.16b, v2.16b, v3.16b, #8
	eor x0, x0, x17
	eor x1, x1, x23
	ldp x17, x23, [x21, #0]
	ext v27.16b, v18.16b, v19.16b, #8
	eor x0, x0, x17
	eor x1, x1, x23
	ldp x17, x23, [x27, #0]
	ext v3.16b, v3.16b, v2.16b, #8
	eor x0, x0, x17
	eor x1, x1, x23
	stp x0, x1, [x22, #0]
	ext v19.16b, v19.16b, v18.16b, #8
	ldp x17, x23, [x20, #128]
	eor x2, x2, x17
	eor x4, x4, x23
	ext v25.16b, v7.16b, v6.16b, #8
	ldp x17, x23, [x21, #128]
	eor x2, x2, x17
	eor x4, x4, x23
	ext v28.16b, v23.16b, v22.16b, #8
	ldp x17, x23, [x27, #128]
	eor x2, x2, x17
	eor x4, x4, x23
	ext v7.16b, v6.16b, v7.16b, #8
	stp x2, x4, [x22, #128]
	ldp x17, x23, [x20, #256]
	eor x5, x5, x17
	ext v23.16b, v22.16b, v23.16b, #8
	eor x6, x6, x23
	ldp x17, x23, [x21, #256]
	eor x5, x5, x17
	uzp1 v2.4s, v0.4s, v1.4s
	eor x6, x6, x23
	ldp x17, x23, [x27, #256]
	eor x5, x5, x17
	uzp1 v18.4s, v16.4s, v17.4s
	eor x6, x6, x23
	stp x5, x6, [x22, #256]
	ldp x17, x23, [x20, #384]
	uzp1 v6.4s, v24.4s, v3.4s
	eor x7, x7, x17
	eor x8, x8, x23
	ldp x17, x23, [x21, #384]
	uzp1 v22.4s, v27.4s, v19.4s
	eor x7, x7, x17
	eor x8, x8, x23
	ldp x17, x23, [x27, #384]
	add v0.2d, v0.2d, v24.2d
	eor x7, x7, x17
	eor x8, x8, x23
	stp x7, x8, [x22, #384]
	add v16.2d, v16.2d, v27.2d
	ldp x17, x23, [x24, #0]
	eor x9, x9, x17
	eor x10, x10, x23
	add v1.2d, v1.2d, v3.2d
	ldp x17, x23, [x25, #0]
	eor x9, x9, x17
	eor x10, x10, x23
	add v17.2d, v17.2d, v19.2d
	ldp x17, x23, [x26, #0]
	eor x9, x9, x17
	eor x10, x10, x23
	umlal v0.2d, v2.2s, v6.2s
	str x9, [x22, #512]
	str x10, [x22, #520]
	ldp x17, x23, [x24, #128]
	umlal v16.2d, v18.2s, v22.2s
	eor x11, x11, x17
	eor x12, x12, x23
	ldp x17, x23, [x25, #128]
	umlal2 v1.2d, v2.4s, v6.4s
	eor x11, x11, x17
	eor x12, x12, x23
	ldp x17, x23, [x26, #128]
	umlal2 v17.2d, v18.4s, v22.4s
	eor x11, x11, x17
	eor x12, x12, x23
	str x11, [x22, #640]
	umlal v0.2d, v2.2s, v6.2s
	str x12, [x22, #648]
	ldp x17, x23, [x24, #256]
	eor x13, x13, x17
	umlal v16.2d, v18.2s, v22.2s
	eor x14, x14, x23
	ldp x17, x23, [x25, #256]
	eor x13, x13, x17
	umlal2 v1.2d, v2.4s, v6.4s
	eor x14, x14, x23
	ldp x17, x23, [x26, #256]
	eor x13, x13, x17
	umlal2 v17.2d, v18.4s, v22.4s
	eor x14, x14, x23
	str x13, [x22, #768]
	str x14, [x22, #776]
	ldp x17, x23, [x24, #384]
	eor v25.16b, v25.16b, v0.16b
	eor x15, x15, x17
	eor x16, x16, x23
	ldp x17, x23, [x25, #384]
	eor v28.16b, v28.16b, v16.16b
	eor x15, x15, x17
	eor x16, x16, x23
	ldp x17, x23, [x26, #384]
	eor v7.16b, v7.16b, v1.16b
	eor x15, x15, x17
	eor x16, x16, x23
	str x15, [x22, #896]
	eor v23.16b, v23.16b, v17.16b
	str x16, [x22, #904]
	add x17, x3, #512
	ldp x0, x1, [x3, #16]
	rev64 v25.4s, v25.4s
	ldp x2, x4, [x3, #144]
	ldp x5, x6, [x3, #272]
	ldp x7, x8, [x3, #400]
	rev64 v28.4s, v28.4s
	ldp x9, x10, [x17, #16]
	ldp x11, x12, [x17, #144]
	ldp x13, x14, [x17, #272]
	rev64 v7.4s, v7.4s
	ldp x15, x16, [x17, #400]
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	rev64 v23.4s, v23.4s
	add x0, x0, x17
	umull x17, w1, w6
	add x1, x1, x6
	uzp1 v2.4s, v5.4s, v4.4s
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w7, x7
	uzp1 v18.4s, v21.4s, v20.4s
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	umull x17, w4, w8
	uzp1 v6.4s, v25.4s, v7.4s
	add x4, x4, x8
	add x4, x4, x17
	add x4, x4, x17
	uzp1 v22.4s, v28.4s, v23.4s
	eor x13, x13, x0
	ror x13, x13, #32
	eor x14, x14, x1
	add v5.2d, v5.2d, v25.2d
	ror x14, x14, #32
	eor x15, x15, x2
	ror x15, x15, #32
	add v21.2d, v21.2d, v28.2d
	eor x16, x16, x4
	ror x16, x16, #32
	umaddl x17, w9, w13, x13
	add v4.2d, v4.2d, v7.2d
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	umull x17, w10, w14
	add v20.2d, v20.2d, v23.2d
	add x10, x10, x14
	add x10, x10, x17
	add x10, x10, x17
	umlal v5.2d, v2.2s, v6.2s
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	add x11, x11, x17
	umlal v21.2d, v18.2s, v22.2s
	umull x17, w12, w16
	add x12, x12, x16
	add x12, x12, x17
	umlal2 v4.2d, v2.4s, v6.4s
	add x12, x12, x17
	eor x5, x5, x9
	ror x5, x5, #24
	umlal2 v20.2d, v18.4s, v22.4s
	eor x6, x6, x10
	ror x6, x6, #24
	eor x7, x7, x11
	umlal v5.2d, v2.2s, v6.2s
	ror x7, x7, #24
	eor x8, x8, x12
	ror x8, x8, #24
	umlal v21.2d, v18.2s, v22.2s
	umaddl x17, w0, w5, x5
	umaddl x0, w0, w5, x0
	add x0, x0, x17
	umlal2 v4.2d, v2.4s, v6.4s
	umull x17, w1, w6
	add x1, x1, x6
	add x1, x1, x17
	add x1, x1, x17
	umlal2 v20.2d, v18.4s, v22.4s
	umaddl x17, w2, w7, x7
	umaddl x2, w2, w7, x2
	add x2, x2, x17
	eor v24.16b, v24.16b, v5.16b
	umull x17, w4, w8
	add x4, x4, x8
	add x4, x4, x17
	eor v27.16b, v27.16b, v21.16b
	add x4, x4, x17
	eor x13, x13, x0
	ror x13, x13, #16
	eor v3.16b, v3.16b, v4.16b
	eor x14, x14, x1
	ror x14, x14, #16
	eor x15, x15, x2
	eor v19.16b, v19.16b, v20.16b
	ror x15, x15, #16
	eor x16, x16, x4
	ror x16, x16, #16
	tbl v24.16b, {v24.16b}, v30.16b
	umaddl x17, w9, w13, x13
	umaddl x9, w9, w13, x9
	add x9, x9, x17
	tbl v27.16b, {v27.16b}, v30.16b
	umull x17, w10, w14
	add x10, x10, x14
	add x10, x10, x17
	tbl v3.16b, {v3.16b}, v30.16b
	add x10, x10, x17
	umaddl x17, w11, w15, x15
	umaddl x11, w11, w15, x11
	tbl v19.16b, {v19.16b}, v30.16b
	add x11, x11, x17
	umull x17, w12, w16
	add x12, x12, x16
	uzp1 v2.4s, v0.4s, v1.4s
	add x12, x12, x17
	add x12, x12, x17
	eor x5, x5, x9
	uzp1 v18.4s, v16.4s, v17.4s
	ror x5, x5, #63
	eor x6, x6, x10
	ror x6, x6, #63
	uzp1 v6.4s, v24.4s, v3.4s
	eor x7, x7, x11
	ror x7, x7, #63
	eor x8, x8, x12
	uzp1 v22.4s, v27.4s, v19.4s
	ror x8, x8, #63
	umaddl x17, w0, w6, x6
	umaddl x0, w0, w6, x0
	add v0.2d, v0.2d, v24.2d
	add x0, x0, x17
	umull x17, w1, w7
	add x1, x1, x7
	add v16.2d, v16.2d, v27.2d
	add x1, x1, x17
	add x1, x1, x17
	umaddl x17, w2, w8, x8
	add v1.2d, v1.2d, v3.2d
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	umull x17, w4, w5
	add v17.2d, v17.2d, v19.2d
	add x4, x4, x5
	add x4, x4, x17
	add x4, x4, x17
	umlal v0.2d, v2.2s, v6.2s
	eor x16, x16, x0
	ror x16, x16, #32
	eor x13, x13, x1
	umlal v16.2d, v18.2s, v22.2s
	ror x13, x13, #32
	eor x14, x14, x2
	ror x14, x14, #32
	umlal2 v1.2d, v2.4s, v6.4s
	eor x15, x15, x4
	ror x15, x15, #32
	umaddl x17, w11, w16, x16
	umlal2 v17.2d, v18.4s, v22.4s
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	umull x17, w12, w13
	umlal v0.2d, v2.2s, v6.2s
	add x12, x12, x13
	add x12, x12, x17
	add x12, x12, x17
	umlal v16.2d, v18.2s, v22.2s
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add x9, x9, x17
	umull x17, w10, w15
	umlal2 v1.2d, v2.4s, v6.4s
	add x10, x10, x15
	add x10, x10, x17
	add x10, x10, x17
	umlal2 v17.2d, v18.4s, v22.4s
	eor x6, x6, x11
	ror x6, x6, #24
	eor x7, x7, x12
	eor v25.16b, v25.16b, v0.16b
	ror x7, x7, #24
	eor x8, x8, x9
	ror x8, x8, #24
	eor v28.16b, v28.16b, v16.16b
	eor x5, x5, x10
	ror x5, x5, #24
	umaddl x17, w0, w6, x6
	eor v7.16b, v7.16b, v1.16b
	umaddl x0, w0, w6, x0
	add x0, x0, x17
	umull x17, w1, w7
	eor v23.16b, v23.16b, v17.16b
	add x1, x1, x7
	add x1, x1, x17
	add x1, x1, x17
	tbl v25.16b, {v25.16b}, v31.16b
	umaddl x17, w2, w8, x8
	umaddl x2, w2, w8, x2
	add x2, x2, x17
	tbl v28.16b, {v28.16b}, v31.16b
	umull x17, w4, w5
	add x4, x4, x5
	add x4, x4, x17
	tbl v7.16b, {v7.16b}, v31.16b
	add x4, x4, x17
	eor x16, x16, x0
	ror x16, x16, #16
	tbl v23.16b, {v23.16b}, v31.16b
	eor x13, x13, x1
	ror x13, x13, #16
	eor x14, x14, x2
	uzp1 v2.4s, v5.4s, v4.4s
	ror x14, x14, #16
	eor x15, x15, x4
	ror x15, x15, #16
	uzp1 v18.4s, v21.4s, v20.4s
	umaddl x17, w11, w16, x16
	umaddl x11, w11, w16, x11
	add x11, x11, x17
	uzp1 v6.4s, v25.4s, v7.4s
	umull x17, w12, w13
	add x12, x12, x13
	add x12, x12, x17
	uzp1 v22.4s, v28.4s, v23.4s
	add x12, x12, x17
	umaddl x17, w9, w14, x14
	umaddl x9, w9, w14, x9
	add v5.2d, v5.2d, v25.2d
	add x9, x9, x17
	umull x17, w10, w15
	add x10, x10, x15
	add v21.2d, v21.2d, v28.2d
	add x10, x10, x17
	add x10, x10, x17
	eor x6, x6, x11
	add v4.2d, v4.2d, v7.2d
	ror x6, x6, #63
	eor x7, x7, x12
	ror x7, x7, #63
	add v20.2d, v20.2d, v23.2d
	eor x8, x8, x9
	ror x8, x8, #63
	eor x5, x5, x10
	umlal v5.2d, v2.2s, v6.2s
	ror x5, x5, #63
	ldp x17, x23, [x20, #16]
	eor x0, x0, x17
	umlal v21.2d, v18.2s, v22.2s
	eor x1, x1, x23
	ldp x17, x23, [x21, #16]
	eor x0, x0, x17
	umlal2 v4.2d, v2.4s, v6.4s
	eor x1, x1, x23
	ldp x17, x23, [x27, #16]
	eor x0, x0, x17
	umlal2 v20.2d, v18.4s, v22.4s
	eor x1, x1, x23
	stp x0, x1, [x22, #16]
	ldp x17, x23, [x20, #144]
	umlal v5.2d, v2.2s, v6.2s
	eor x2, x2, x17
	eor x4, x4, x23
	ldp x17, x23, [x21, #144]
	eor x2, x2, x17
	umlal v21.2d, v18.2s, v22.2s
	eor x4, x4, x23
	ldp x17, x23, [x27, #144]
	eor x2, x2, x17
	umlal2 v4.2d, v2.4s, v6.4s
	eor x4, x4, x23
	stp x2, x4, [x22, #144]
	ldp x17, x23, [x20, #272]
	umlal2 v20.2d, v18.4s, v22.4s
	eor x5, x5, x17
	eor x6, x6, x23
	ldp x17, x23, [x21, #272]
	eor v2.16b, v24.16b, v5.16b
	eor x5, x5, x17
	eor x6, x6, x23
	ldp x17, x23, [x27, #272]
	eor v18.16b, v27.16b, v21.16b
	eor x5, x5, x17
	eor x6, x6, x23
	stp x5, x6, [x22, #272]
	eor v6.16b, v3.16b, v4.16b
	ldp x17, x23, [x20, #400]
	eor x7, x7, x17
	eor x8, x8, x23
	eor v22.16b, v19.16b, v20.16b
	ldp x17, x23, [x21, #400]
	eor x7, x7, x17
	eor x8, x8, x23
	add v24.2d, v2.2d, v2.2d
	ldp x17, x23, [x27, #400]
	eor x7, x7, x17
	eor x8, x8, x23
	add v27.2d, v18.2d, v18.2d
	stp x7, x8, [x22, #400]
	ldp x17, x23, [x24, #16]
	eor x9, x9, x17
	add v3.2d, v6.2d, v6.2d
	eor x10, x10, x23
	ldp x17, x23, [x25, #16]
	eor x9, x9, x17
	add v19.2d, v22.2d, v22.2d
	eor x10, x10, x23
	ldp x17, x23, [x26, #16]
	eor x9, x9, x17
	sri v24.2d, v2.2d, #63
	eor x10, x10, x23
	str x9, [x22, #528]
	str x10, [x22, #536]
	sri v27.2d, v18.2d, #63
	ldp x17, x23, [x24, #144]
	eor x11, x11, x17
	eor x12, x12, x23
	sri v3.2d, v6.2d, #63
	ldp x17, x23, [x25, #144]
	eor x11, x11, x17
	eor x12, x12, x23
	sri v19.2d, v22.2d, #63
	ldp x17, x23, [x26, #144]
	eor x11, x11, x17
	eor x12, x12, x23
	ext v2.16b, v3.16b, v24.16b, #8
	str x11, [x22, #656]
	str x12, [x22, #664]
	ldp x17, x23, [x24, #272]
	ext v18.16b, v19.16b, v27.16b, #8
	eor x13, x13, x17
	eor x14, x14, x23
	ldp x17, x23, [x25, #272]
	ext v3.16b, v24.16b, v3.16b, #8
	eor x13, x13, x17
	eor x14, x14, x23
	ldp x17, x23, [x26, #272]
	ext v19.16b, v27.16b, v19.16b, #8
	eor x13, x13, x17
	eor x14, x14, x23
	str x13, [x22, #784]
	ext v6.16b, v25.16b, v7.16b, #8
	str x14, [x22, #792]
	ldp x17, x23, [x24, #400]
	eor x15, x15, x17
	ext v22.16b, v28.16b, v23.16b, #8
	eor x16, x16, x23
	ldp x17, x23, [x25, #400]
	eor x15, x15, x17
	ext v7.16b, v7.16b, v25.16b, #8
	eor x16, x16, x23
	ldp x17, x23, [x26, #400]
	eor x15, x15, x17
	ext v23.16b, v23.16b, v28.16b, #8
	eor x16, x16, x23
	str x15, [x22, #912]
	str x16, [x22, #920]
	ldp q24, q25, [x20, #32]
	eor v0.16b, v0.16b, v24.16b
	eor v16.16b, v16.16b, v25.16b
	ldp q26, q27, [x21, #32]
	eor v0.16b, v0.16b, v26.16b
	eor v16.16b, v16.16b, v27.16b
	ldp q28, q29, [x27, #32]
	eor v0.16b, v0.16b, v28.16b
	eor v16.16b, v16.16b, v29.16b
	stp q0, q16, [x22, #32]
	ldp q24, q25, [x20, #160]
	eor v1.16b, v1.16b, v24.16b
	eor v17.16b, v17.16b, v25.16b
	ldp q26, q27, [x21, #160]
	eor v1.16b, v1.16b, v26.16b
	eor v17.16b, v17.16b, v27.16b
	ldp q28, q29, [x27, #160]
	eor v1.16b, v1.16b, v28.16b
	eor v17.16b, v17.16b, v29.16b
	stp q1, q17, [x22, #160]
	ldp q24, q25, [x20, #288]
	eor v2.16b, v2.16b, v24.16b
	eor v18.16b, v18.16b, v25.16b
	ldp q26, q27, [x21, #288]
	eor v2.16b, v2.16b, v26.16b
	eor v18.16b, v18.16b, v27.16b
	ldp q28, q29, [x27, #288]
	eor v2.16b, v2.16b, v28.16b
	eor v18.16b, v18.16b, v29.16b
	stp q2, q18, [x22, #288]
	ldp q24, q25, [x20, #416]
	eor v3.16b, v3.16b, v24.16b
	eor v19.16b, v19.16b, v25.16b
	ldp q26, q27, [x21, #416]
	eor v3.16b, v3.16b, v26.16b
	eor v19.16b, v19.16b, v27.16b
	ldp q28, q29, [x27, #416]
	eor v3.16b, v3.16b, v28.16b
	eor v19.16b, v19.16b, v29.16b
	stp q3, q19, [x22, #416]
	ldp q24, q25, [x20, #544]
	eor v4.16b, v4.16b, v24.16b
	eor v20.16b, v20.16b, v25.16b
	ldp q26, q27, [x21, #544]
	eor v4.16b, v4.16b, v26.16b
	eor v20.16b, v20.16b, v27.16b
	ldp q28, q29, [x27, #544]
	eor v4.16b, v4.16b, v28.16b
	eor v20.16b, v20.16b, v29.16b
	stp q4, q20, [x22, #544]
	ldp q24, q25, [x20, #672]
	eor v5.16b, v5.16b, v24.16b
	eor v21.16b, v21.16b, v25.16b
	ldp q26, q27, [x21, #672]
	eor v5.16b, v5.16b, v26.16b
	eor v21.16b, v21.16b, v27.16b
	ldp q28, q29, [x27, #672]
	eor v5.16b, v5.16b, v28.16b
	eor v21.16b, v21.16b, v29.16b
	stp q5, q21, [x22, #672]
	ldp q24, q25, [x20, #800]
	eor v6.16b, v6.16b, v24.16b
	eor v22.16b, v22.16b, v25.16b
	ldp q26, q27, [x21, #800]
	eor v6.16b, v6.16b, v26.16b
	eor v22.16b, v22.16b, v27.16b
	ldp q28, q29, [x27, #800]
	eor v6.16b, v6.16b, v28.16b
	eor v22.16b, v22.16b, v29.16b
	stp q6, q22, [x22, #800]
	ldp q24, q25, [x20, #928]
	eor v7.16b, v7.16b, v24.16b
	eor v23.16b, v23.16b, v25.16b
	ldp q26, q27, [x21, #928]
	eor v7.16b, v7.16b, v26.16b
	eor v23.16b, v23.16b, v27.16b
	ldp q28, q29, [x27, #928]
	eor v7.16b, v7.16b, v28.16b
	eor v23.16b, v23.16b, v29.16b
	stp q7, q23, [x22, #928]
	add x3, x3, #64
	add x20, x20, #64
	add x21, x21, #64
	add x22, x22, #64
	add x27, x27, #64
	sub x19, x19, #1
	cbnz x19, 23b
	add x17, x3, #896
	ldp x19, x20, [x17, #0]
	ldp x21, x22, [x17, #16]
	ldp x23, x24, [x17, #32]
	ldp x25, x26, [x17, #48]
	ldr x27, [x17, #64]
	ret
	.p2align 6

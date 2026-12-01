// The functions of `src/internal/vg_camellia_encrypt_prepared.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_encrypt_prepared:
	add x5, x1, #0
	add x1, x0, #0
	ldr q16, [x5, #0]
	ldr q17, [x5, #16]
	ldr q18, [x5, #32]
	ldr q19, [x5, #48]
	ldr q20, [x5, #64]
	ldr q21, [x5, #80]
	ldr q22, [x5, #96]
	ldr q23, [x5, #112]
	ldr q24, [x5, #128]
	ldr q25, [x5, #144]
	ldr q26, [x5, #160]
	ldr q27, [x5, #176]
	ldr q28, [x5, #192]
	ldr q29, [x5, #208]
	ldr q30, [x5, #224]
	ldr q31, [x5, #240]
	movz w15, #64, lsl #0
	dup v4.16b, w15
	movz w15, #128, lsl #0
	dup v5.16b, w15
	movz w15, #192, lsl #0
	dup v6.16b, w15
	movz x0, #255, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65280, lsl #32
	movk x0, #65535, lsl #48
	movz x3, #65024, lsl #0
	movk x3, #254, lsl #32
	movz x4, #256, lsl #0
	movk x4, #1, lsl #32
	movz x9, #65535, lsl #0
	movk x9, #255, lsl #32
	movk x9, #65280, lsl #48
	movz x13, #0, lsl #0
	movk x13, #65024, lsl #16
	movk x13, #254, lsl #48
	movz x14, #0, lsl #0
	movk x14, #256, lsl #16
	movk x14, #1, lsl #48
	movz x15, #0, lsl #0
	movk x15, #127, lsl #16
	movk x15, #32512, lsl #32
	add x2, x5, #0
	ldr x6, [x5, #768]
	rev x6, x6
	ldr x7, [x5, #776]
	rev x7, x7
	ldr x10, [x2, #256]
	rev x10, x10
	eor x6, x6, x10
	ldr x10, [x2, #264]
	rev x10, x10
	eor x7, x7, x10
20:
	ldr x8, [x2, #272]
	rev x8, x8
	eor x10, x6, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x7, x7, x10
	ldr x8, [x2, #280]
	rev x8, x8
	eor x10, x7, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x6, x6, x10
	ldr x8, [x2, #288]
	rev x8, x8
	eor x10, x6, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x7, x7, x10
	ldr x8, [x2, #296]
	rev x8, x8
	eor x10, x7, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x6, x6, x10
	ldr x8, [x2, #304]
	rev x8, x8
	eor x10, x6, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x7, x7, x10
	ldr x8, [x2, #312]
	rev x8, x8
	eor x10, x7, x8
	and x11, x10, x0
	and x12, x3, x10, ror #63
	and x16, x4, x10, ror #7
	orr x11, x11, x12
	orr x10, x11, x16
	dup v0.2d, x10
	eor v1.16b, v0.16b, v4.16b
	eor v2.16b, v0.16b, v5.16b
	eor v3.16b, v0.16b, v6.16b
	tbl v0.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v0.16b
	tbl v1.16b, {v20.16b, v21.16b, v22.16b, v23.16b}, v1.16b
	tbl v2.16b, {v24.16b, v25.16b, v26.16b, v27.16b}, v2.16b
	tbl v3.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v3.16b
	orr v2.16b, v2.16b, v3.16b
	orr v0.16b, v0.16b, v1.16b
	orr v0.16b, v0.16b, v2.16b
	umov x10, v0.d[0]
	and x11, x10, x9
	and x12, x13, x10, ror #63
	and x16, x14, x10, ror #7
	and x17, x15, x10, ror #1
	and x10, x4, x10, ror #8
	orr x17, x17, x10, ror #49
	orr x11, x11, x12
	orr x11, x11, x16
	orr x10, x11, x17
	lsr x11, x10, #32
	add w12, w10, #0
	eor w16, w11, w11, ror #8
	eor w16, w16, w11, ror #16
	extr w17, w12, w12, #8
	eor w17, w17, w12, ror #16
	eor w17, w17, w12, ror #24
	eor w16, w16, w17
	eor w12, w11, w11, ror #24
	eor w12, w12, w17
	lsl x10, x16, #32
	orr x10, x10, x12
	eor x6, x6, x10
	lsr x8, x1, #3
	lsl x8, x8, #6
	add x8, x8, x5
	sub x8, x8, x2
	cbnz x8, 21f
	b 22f
21:
	ldr x8, [x2, #320]
	rev x8, x8
	lsr x10, x6, #32
	add w12, w6, #0
	lsr x16, x8, #32
	and w11, w10, w16
	extr w11, w11, w11, #31
	eor w12, w12, w11
	orr w11, w12, w8
	eor w10, w10, w11
	lsl x6, x10, #32
	orr x6, x6, x12
	ldr x8, [x2, #328]
	rev x8, x8
	lsr x10, x7, #32
	add w12, w7, #0
	lsr x16, x8, #32
	orr w11, w12, w8
	eor w10, w10, w11
	and w11, w10, w16
	extr w11, w11, w11, #31
	eor w12, w12, w11
	lsl x7, x10, #32
	orr x7, x7, x12
	add x2, x2, #64
	movz x8, #1, lsl #0
22:
	cbnz x8, 20b
	ldr x10, [x2, #320]
	rev x10, x10
	eor x7, x7, x10
	ldr x10, [x2, #328]
	rev x10, x10
	eor x6, x6, x10
	rev x7, x7
	rev x6, x6
	str x7, [x5, #768]
	str x6, [x5, #776]
	ret
	.p2align 6

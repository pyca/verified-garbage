// The functions of `src/internal/vg_mldsa_rej_bounded_parse3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_parse3:
	adrp x5, {VG_MLDSA_SECRET_TABLES}
	add x5, x5, {VG_MLDSA_SECRET_TABLES}
	movi v22.2d, #0
	ldr q16, [x5, #0]
	ldr q18, [x5, #16]
	ldr q23, [x5, #32]
	ldr q25, [x5, #48]
	ldr q26, [x5, #64]
	ldr q27, [x5, #80]
	ldr q28, [x5, #96]
	ldr q29, [x5, #112]
	ldr q30, [x5, #128]
	movz x11, #7, lsl #0
	movz x9, #0, lsl #0
	movz x10, #3, lsl #0
	movz x12, #1, lsl #0
	add x8, x2, #256
	cbz x4, 20f
	ldr q17, [x5, #208]
	ldr q19, [x5, #224]
	ldr q20, [x5, #240]
	ldr q21, [x5, #256]
	b 21f
20:
	ldr q17, [x5, #144]
	ldr q19, [x5, #160]
	ldr q20, [x5, #176]
	ldr q21, [x5, #192]
21:
22:
	add x5, x0, #0
	add x6, x2, #0
	add x7, x3, #0
23:
	ldr q0, [x5, #0]
	add x5, x5, #16
	and v1.16b, v0.16b, v16.16b
	ushr v2.16b, v0.16b, #4
	zip1 v3.16b, v1.16b, v2.16b
	zip2 v4.16b, v1.16b, v2.16b
	cmhi v5.16b, v17.16b, v3.16b
	and v5.16b, v5.16b, v18.16b
	mul v5.4s, v5.4s, v23.4s
	ushr v5.4s, v5.4s, #24
	tbl v6.16b, {v27.16b}, v5.16b
	mul v5.4s, v5.4s, v23.4s
	orr v5.16b, v5.16b, v25.16b
	tbl v5.16b, {v28.16b, v29.16b, v30.16b}, v5.16b
	orr v5.16b, v5.16b, v26.16b
	tbl v5.16b, {v3.16b}, v5.16b
	umov x13, v5.d[0]
	umov x14, v5.d[1]
	umov x15, v6.d[0]
	umov x16, v6.d[1]
	str w13, [x6, #0]
	lsr x13, x13, #32
	and x17, x15, x11
	lsr x15, x15, #32
	add x6, x6, x17
	str w13, [x6, #0]
	add x6, x6, x15
	str w14, [x6, #0]
	lsr x14, x14, #32
	and x17, x16, x11
	lsr x16, x16, #32
	add x6, x6, x17
	str w14, [x6, #0]
	add x6, x6, x16
	cmhi v5.16b, v17.16b, v4.16b
	and v5.16b, v5.16b, v18.16b
	mul v5.4s, v5.4s, v23.4s
	ushr v5.4s, v5.4s, #24
	tbl v6.16b, {v27.16b}, v5.16b
	mul v5.4s, v5.4s, v23.4s
	orr v5.16b, v5.16b, v25.16b
	tbl v5.16b, {v28.16b, v29.16b, v30.16b}, v5.16b
	orr v5.16b, v5.16b, v26.16b
	tbl v5.16b, {v4.16b}, v5.16b
	umov x13, v5.d[0]
	umov x14, v5.d[1]
	umov x15, v6.d[0]
	umov x16, v6.d[1]
	str w13, [x6, #0]
	lsr x13, x13, #32
	and x17, x15, x11
	lsr x15, x15, #32
	add x6, x6, x17
	str w13, [x6, #0]
	add x6, x6, x15
	str w14, [x6, #0]
	lsr x14, x14, #32
	and x17, x16, x11
	lsr x16, x16, #32
	add x6, x6, x17
	str w14, [x6, #0]
	add x6, x6, x16
	sub x7, x7, #1
	subs x13, x6, x8
	csel x13, x9, x7, hs
	cbnz x13, 23b
	subs x13, x6, x8
	csel x13, x12, x9, hs
	add x12, x13, #0
	add x6, x2, #0
	movz x7, #16, lsl #0
24:
	ldr q0, [x6, #0]
	add x6, x6, #16
	tbl v1.16b, {v19.16b}, v0.16b
	tbl v2.16b, {v20.16b}, v0.16b
	tbl v3.16b, {v21.16b}, v0.16b
	zip1 v4.16b, v1.16b, v2.16b
	zip2 v5.16b, v1.16b, v2.16b
	zip1 v6.16b, v3.16b, v22.16b
	zip2 v7.16b, v3.16b, v22.16b
	zip1 v0.8h, v4.8h, v6.8h
	zip2 v1.8h, v4.8h, v6.8h
	zip1 v2.8h, v5.8h, v7.8h
	zip2 v3.8h, v5.8h, v7.8h
	stp q0, q1, [x1, #0]
	stp q2, q3, [x1, #32]
	add x1, x1, #64
	sub x7, x7, #1
	cbnz x7, 24b
	add x0, x0, #680
	add x2, x2, #256
	add x8, x8, #256
	sub x10, x10, #1
	cbnz x10, 22b
	add x0, x12, #0
	ret
	.p2align 6

// The functions of `src/internal/vg_mldsa_hint_t0.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_hint_t0:
	movz x9, #1027, lsl #0
	movk x9, #65285, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #65286, lsl #48
	dup v24.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2055, lsl #32
	movk x9, #65289, lsl #48
	mov v24.d[1], x9
	movz x9, #2569, lsl #0
	movk x9, #65291, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #65293, lsl #48
	dup v25.2d, x9
	movz x9, #3340, lsl #0
	movk x9, #65294, lsl #16
	movk x9, #3854, lsl #32
	movk x9, #65535, lsl #48
	mov v25.d[1], x9
	movz x9, #0, lsl #0
	movk x9, #8, lsl #16
	dup v26.4s, w9
	movz x9, #16384, lsl #0
	mov v26.s[1], w9
	movz x9, #0, lsl #0
	movk x9, #2, lsl #16
	mov v26.s[2], w9
	movz x9, #4096, lsl #0
	mov v26.s[3], w9
	movz x9, #32768, lsl #0
	dup v27.4s, w9
	movz x9, #0, lsl #0
	movk x9, #4, lsl #16
	mov v27.s[1], w9
	movz x9, #8192, lsl #0
	mov v27.s[2], w9
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	mov v27.s[3], w9
	movz x9, #8192, lsl #0
	dup v28.8h, w9
	movz x10, #32, lsl #0
20:
	ldr q0, [x0, #0]
	tbl v1.16b, {v0.16b}, v24.16b
	tbl v2.16b, {v0.16b}, v25.16b
	mul v1.4s, v1.4s, v26.4s
	mul v2.4s, v2.4s, v27.4s
	ushr v1.4s, v1.4s, #19
	ushr v2.4s, v2.4s, #19
	uzp1 v1.8h, v1.8h, v2.8h
	sub v2.8h, v28.8h, v1.8h
	str q1, [x2, #0]
	str q2, [x2, #512]
	str q1, [x2, #1024]
	add x0, x0, #13
	add x2, x2, #16
	sub x10, x10, #1
	cbnz x10, 20b
	sub x2, x2, #512
	lsl x9, x3, #12
	add x7, x9, x4
	dup v24.4s, w7
	sub x7, x9, x4
	dup v26.4s, w7
	sub x7, x4, x9
	sub x7, x7, #1
	dup v27.4s, w7
	add x7, x4, x4
	sub x7, x7, #1
	dup v28.4s, w7
	movi v25.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movz x4, #7, lsl #0
	movz x10, #8, lsl #0
21:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
	add x8, x3, #0
22:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
23:
	ldr w9, [x1, #0]
	add x1, x1, #4
	add x9, x9, x9
	add x9, x9, x2
	ldp q4, q5, [x9, #0]
	ldp q6, q7, [x9, #32]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 23b
	add v16.4s, v16.4s, v0.4s
	usra v20.4s, v0.4s, #16
	add v17.4s, v17.4s, v1.4s
	usra v21.4s, v1.4s, #16
	add v18.4s, v18.4s, v2.4s
	usra v22.4s, v2.4s, #16
	add v19.4s, v19.4s, v3.4s
	usra v23.4s, v3.4s, #16
	cbnz x8, 22b
	shl v0.4s, v20.4s, #16
	sub v0.4s, v16.4s, v0.4s
	zip1 v16.4s, v0.4s, v20.4s
	zip2 v20.4s, v0.4s, v20.4s
	shl v0.4s, v21.4s, #16
	sub v0.4s, v17.4s, v0.4s
	zip1 v17.4s, v0.4s, v21.4s
	zip2 v21.4s, v0.4s, v21.4s
	shl v0.4s, v22.4s, #16
	sub v0.4s, v18.4s, v0.4s
	zip1 v18.4s, v0.4s, v22.4s
	zip2 v22.4s, v0.4s, v22.4s
	shl v0.4s, v23.4s, #16
	sub v0.4s, v19.4s, v0.4s
	zip1 v19.4s, v0.4s, v23.4s
	zip2 v23.4s, v0.4s, v23.4s
	add v0.4s, v16.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #0]
	ldr q2, [x6, #0]
	add v3.4s, v16.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #0]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v20.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #16]
	ldr q2, [x6, #16]
	add v3.4s, v20.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #16]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v17.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #32]
	ldr q2, [x6, #32]
	add v3.4s, v17.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #32]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v21.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #48]
	ldr q2, [x6, #48]
	add v3.4s, v21.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #48]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v18.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #64]
	ldr q2, [x6, #64]
	add v3.4s, v18.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #64]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v22.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #80]
	ldr q2, [x6, #80]
	add v3.4s, v22.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #80]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v19.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #96]
	ldr q2, [x6, #96]
	add v3.4s, v19.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #96]
	add v29.4s, v29.4s, v4.4s
	add v0.4s, v23.4s, v27.4s
	cmhs v0.4s, v0.4s, v28.4s
	orr v30.16b, v30.16b, v0.16b
	ldr q1, [x5, #112]
	ldr q2, [x6, #112]
	add v3.4s, v23.4s, v1.4s
	sub v4.4s, v24.4s, v3.4s
	sub v5.4s, v3.4s, v26.4s
	orr v4.16b, v4.16b, v5.16b
	sshr v4.4s, v4.4s, #31
	cmeq v5.4s, v3.4s, v26.4s
	cmeq v2.4s, v2.4s, v25.4s
	bic v5.16b, v5.16b, v2.16b
	orr v4.16b, v4.16b, v5.16b
	ushr v4.4s, v4.4s, #31
	str q4, [x5, #112]
	add v29.4s, v29.4s, v4.4s
	add x5, x5, #128
	add x6, x6, #128
	lsl x9, x3, #2
	sub x1, x1, x9
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 21b
	umov w0, v30.s[0]
	umov w9, v30.s[1]
	orr w0, w0, w9
	umov w9, v30.s[2]
	orr w0, w0, w9
	umov w9, v30.s[3]
	orr w0, w0, w9
	add w0, w0, #1
	lsl x0, x0, #32
	umov w9, v29.s[0]
	umov w10, v29.s[1]
	add w9, w9, w10
	umov w10, v29.s[2]
	add w9, w9, w10
	umov w10, v29.s[3]
	add w9, w9, w10
	orr x0, x0, x9
	ret
	.p2align 6

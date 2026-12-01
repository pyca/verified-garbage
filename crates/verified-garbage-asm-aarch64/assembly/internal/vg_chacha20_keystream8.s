// The functions of `src/internal/vg_chacha20_keystream8.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_keystream8:
	add x19, x2, #0
	add x26, x1, #0
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	ldr w4, [x0, #48]
	add w4, w4, #0
	mov v3.s[0], w4
	ldr q4, [x0, #0]
	ldr q5, [x0, #16]
	ldr q6, [x0, #32]
	ldr q7, [x0, #48]
	ldr w4, [x0, #48]
	add w4, w4, #1
	mov v7.s[0], w4
	ldr q16, [x0, #0]
	ldr q17, [x0, #16]
	ldr q18, [x0, #32]
	ldr q19, [x0, #48]
	ldr w4, [x0, #48]
	add w4, w4, #2
	mov v19.s[0], w4
	ldr q20, [x0, #0]
	ldr q21, [x0, #16]
	ldr q22, [x0, #32]
	ldr q23, [x0, #48]
	ldr w4, [x0, #48]
	add w4, w4, #3
	mov v23.s[0], w4
	ldr q24, [x0, #0]
	ldr q25, [x0, #16]
	ldr q26, [x0, #32]
	ldr q27, [x0, #48]
	ldr w4, [x0, #48]
	add w4, w4, #4
	mov v27.s[0], w4
	ldr q28, [x0, #0]
	ldr q29, [x0, #16]
	ldr q8, [x0, #32]
	ldr q9, [x0, #48]
	ldr w4, [x0, #48]
	add w4, w4, #5
	mov v9.s[0], w4
	movz x4, #3, lsl #0
	movk x4, #513, lsl #16
	movk x4, #1031, lsl #32
	movk x4, #1541, lsl #48
	dup v30.2d, x4
	movz x4, #2059, lsl #0
	movk x4, #2569, lsl #16
	movk x4, #3087, lsl #32
	movk x4, #3597, lsl #48
	mov v30.d[1], x4
	ldr w4, [x0, #48]
	add w4, w4, #6
	str w4, [x0, #48]
	ldr w2, [x0, #0]
	ldr w3, [x0, #4]
	ldr w4, [x0, #8]
	ldr w5, [x0, #12]
	ldr w6, [x0, #16]
	ldr w7, [x0, #20]
	ldr w8, [x0, #24]
	ldr w9, [x0, #28]
	ldr w10, [x0, #32]
	ldr w11, [x0, #36]
	ldr w12, [x0, #40]
	ldr w13, [x0, #44]
	ldr w14, [x0, #48]
	ldr w15, [x0, #52]
	ldr w16, [x0, #56]
	ldr w17, [x0, #60]
	movz x1, #5, lsl #0
20:
	add v0.4s, v0.4s, v1.4s
	add w2, w2, w6
	add v4.4s, v4.4s, v5.4s
	add w3, w3, w7
	add v16.4s, v16.4s, v17.4s
	add w4, w4, w8
	add v20.4s, v20.4s, v21.4s
	add w5, w5, w9
	add v24.4s, v24.4s, v25.4s
	eor w14, w14, w2
	ror w14, w14, #16
	add v28.4s, v28.4s, v29.4s
	eor w15, w15, w3
	ror w15, w15, #16
	eor v31.16b, v3.16b, v0.16b
	rev32 v3.8h, v31.8h
	eor w16, w16, w4
	ror w16, w16, #16
	eor v31.16b, v7.16b, v4.16b
	rev32 v7.8h, v31.8h
	eor w17, w17, w5
	ror w17, w17, #16
	eor v31.16b, v19.16b, v16.16b
	rev32 v19.8h, v31.8h
	add w10, w10, w14
	eor v31.16b, v23.16b, v20.16b
	rev32 v23.8h, v31.8h
	add w11, w11, w15
	eor v31.16b, v27.16b, v24.16b
	rev32 v27.8h, v31.8h
	add w12, w12, w16
	eor v31.16b, v9.16b, v28.16b
	rev32 v9.8h, v31.8h
	add w13, w13, w17
	add v2.4s, v2.4s, v3.4s
	eor w6, w6, w10
	ror w6, w6, #20
	add v6.4s, v6.4s, v7.4s
	eor w7, w7, w11
	ror w7, w7, #20
	add v18.4s, v18.4s, v19.4s
	eor w8, w8, w12
	ror w8, w8, #20
	add v22.4s, v22.4s, v23.4s
	eor w9, w9, w13
	ror w9, w9, #20
	add v26.4s, v26.4s, v27.4s
	add w2, w2, w6
	add v8.4s, v8.4s, v9.4s
	add w3, w3, w7
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #20
	sli v1.4s, v31.4s, #12
	add w4, w4, w8
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #20
	sli v5.4s, v31.4s, #12
	add w5, w5, w9
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #20
	sli v17.4s, v31.4s, #12
	eor w14, w14, w2
	ror w14, w14, #24
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #20
	sli v21.4s, v31.4s, #12
	eor w15, w15, w3
	ror w15, w15, #24
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #20
	sli v25.4s, v31.4s, #12
	eor w16, w16, w4
	ror w16, w16, #24
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #20
	sli v29.4s, v31.4s, #12
	eor w17, w17, w5
	ror w17, w17, #24
	add v0.4s, v0.4s, v1.4s
	add w10, w10, w14
	add v4.4s, v4.4s, v5.4s
	add w11, w11, w15
	add v16.4s, v16.4s, v17.4s
	add w12, w12, w16
	add v20.4s, v20.4s, v21.4s
	add w13, w13, w17
	add v24.4s, v24.4s, v25.4s
	eor w6, w6, w10
	ror w6, w6, #25
	add v28.4s, v28.4s, v29.4s
	eor w7, w7, w11
	ror w7, w7, #25
	eor v31.16b, v3.16b, v0.16b
	tbl v3.16b, {v31.16b}, v30.16b
	eor w8, w8, w12
	ror w8, w8, #25
	eor v31.16b, v7.16b, v4.16b
	tbl v7.16b, {v31.16b}, v30.16b
	eor w9, w9, w13
	ror w9, w9, #25
	eor v31.16b, v19.16b, v16.16b
	tbl v19.16b, {v31.16b}, v30.16b
	add w2, w2, w7
	eor v31.16b, v23.16b, v20.16b
	tbl v23.16b, {v31.16b}, v30.16b
	add w3, w3, w8
	eor v31.16b, v27.16b, v24.16b
	tbl v27.16b, {v31.16b}, v30.16b
	add w4, w4, w9
	eor v31.16b, v9.16b, v28.16b
	tbl v9.16b, {v31.16b}, v30.16b
	add w5, w5, w6
	add v2.4s, v2.4s, v3.4s
	eor w17, w17, w2
	ror w17, w17, #16
	add v6.4s, v6.4s, v7.4s
	eor w14, w14, w3
	ror w14, w14, #16
	add v18.4s, v18.4s, v19.4s
	eor w15, w15, w4
	ror w15, w15, #16
	add v22.4s, v22.4s, v23.4s
	eor w16, w16, w5
	ror w16, w16, #16
	add v26.4s, v26.4s, v27.4s
	add w12, w12, w17
	add v8.4s, v8.4s, v9.4s
	add w13, w13, w14
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #25
	sli v1.4s, v31.4s, #7
	add w10, w10, w15
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #25
	sli v5.4s, v31.4s, #7
	add w11, w11, w16
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #25
	sli v17.4s, v31.4s, #7
	eor w7, w7, w12
	ror w7, w7, #20
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #25
	sli v21.4s, v31.4s, #7
	eor w8, w8, w13
	ror w8, w8, #20
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #25
	sli v25.4s, v31.4s, #7
	eor w9, w9, w10
	ror w9, w9, #20
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #25
	sli v29.4s, v31.4s, #7
	eor w6, w6, w11
	ror w6, w6, #20
	ext v1.16b, v1.16b, v1.16b, #4
	add w2, w2, w7
	ext v5.16b, v5.16b, v5.16b, #4
	add w3, w3, w8
	ext v17.16b, v17.16b, v17.16b, #4
	add w4, w4, w9
	ext v21.16b, v21.16b, v21.16b, #4
	add w5, w5, w6
	ext v25.16b, v25.16b, v25.16b, #4
	eor w17, w17, w2
	ror w17, w17, #24
	ext v29.16b, v29.16b, v29.16b, #4
	eor w14, w14, w3
	ror w14, w14, #24
	ext v2.16b, v2.16b, v2.16b, #8
	eor w15, w15, w4
	ror w15, w15, #24
	ext v6.16b, v6.16b, v6.16b, #8
	eor w16, w16, w5
	ror w16, w16, #24
	ext v18.16b, v18.16b, v18.16b, #8
	add w12, w12, w17
	ext v22.16b, v22.16b, v22.16b, #8
	add w13, w13, w14
	ext v26.16b, v26.16b, v26.16b, #8
	add w10, w10, w15
	ext v8.16b, v8.16b, v8.16b, #8
	add w11, w11, w16
	ext v3.16b, v3.16b, v3.16b, #12
	eor w7, w7, w12
	ror w7, w7, #25
	ext v7.16b, v7.16b, v7.16b, #12
	eor w8, w8, w13
	ror w8, w8, #25
	ext v19.16b, v19.16b, v19.16b, #12
	eor w9, w9, w10
	ror w9, w9, #25
	ext v23.16b, v23.16b, v23.16b, #12
	eor w6, w6, w11
	ror w6, w6, #25
	ext v27.16b, v27.16b, v27.16b, #12
	add w2, w2, w6
	ext v9.16b, v9.16b, v9.16b, #12
	add w3, w3, w7
	add v0.4s, v0.4s, v1.4s
	add w4, w4, w8
	add v4.4s, v4.4s, v5.4s
	add w5, w5, w9
	add v16.4s, v16.4s, v17.4s
	eor w14, w14, w2
	ror w14, w14, #16
	add v20.4s, v20.4s, v21.4s
	eor w15, w15, w3
	ror w15, w15, #16
	add v24.4s, v24.4s, v25.4s
	eor w16, w16, w4
	ror w16, w16, #16
	add v28.4s, v28.4s, v29.4s
	eor w17, w17, w5
	ror w17, w17, #16
	eor v31.16b, v3.16b, v0.16b
	rev32 v3.8h, v31.8h
	add w10, w10, w14
	eor v31.16b, v7.16b, v4.16b
	rev32 v7.8h, v31.8h
	add w11, w11, w15
	eor v31.16b, v19.16b, v16.16b
	rev32 v19.8h, v31.8h
	add w12, w12, w16
	eor v31.16b, v23.16b, v20.16b
	rev32 v23.8h, v31.8h
	add w13, w13, w17
	eor v31.16b, v27.16b, v24.16b
	rev32 v27.8h, v31.8h
	eor w6, w6, w10
	ror w6, w6, #20
	eor v31.16b, v9.16b, v28.16b
	rev32 v9.8h, v31.8h
	eor w7, w7, w11
	ror w7, w7, #20
	add v2.4s, v2.4s, v3.4s
	eor w8, w8, w12
	ror w8, w8, #20
	add v6.4s, v6.4s, v7.4s
	eor w9, w9, w13
	ror w9, w9, #20
	add v18.4s, v18.4s, v19.4s
	add w2, w2, w6
	add v22.4s, v22.4s, v23.4s
	add w3, w3, w7
	add v26.4s, v26.4s, v27.4s
	add w4, w4, w8
	add v8.4s, v8.4s, v9.4s
	add w5, w5, w9
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #20
	sli v1.4s, v31.4s, #12
	eor w14, w14, w2
	ror w14, w14, #24
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #20
	sli v5.4s, v31.4s, #12
	eor w15, w15, w3
	ror w15, w15, #24
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #20
	sli v17.4s, v31.4s, #12
	eor w16, w16, w4
	ror w16, w16, #24
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #20
	sli v21.4s, v31.4s, #12
	eor w17, w17, w5
	ror w17, w17, #24
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #20
	sli v25.4s, v31.4s, #12
	add w10, w10, w14
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #20
	sli v29.4s, v31.4s, #12
	add w11, w11, w15
	add v0.4s, v0.4s, v1.4s
	add w12, w12, w16
	add v4.4s, v4.4s, v5.4s
	add w13, w13, w17
	add v16.4s, v16.4s, v17.4s
	eor w6, w6, w10
	ror w6, w6, #25
	add v20.4s, v20.4s, v21.4s
	eor w7, w7, w11
	ror w7, w7, #25
	add v24.4s, v24.4s, v25.4s
	eor w8, w8, w12
	ror w8, w8, #25
	add v28.4s, v28.4s, v29.4s
	eor w9, w9, w13
	ror w9, w9, #25
	eor v31.16b, v3.16b, v0.16b
	tbl v3.16b, {v31.16b}, v30.16b
	add w2, w2, w7
	eor v31.16b, v7.16b, v4.16b
	tbl v7.16b, {v31.16b}, v30.16b
	add w3, w3, w8
	eor v31.16b, v19.16b, v16.16b
	tbl v19.16b, {v31.16b}, v30.16b
	add w4, w4, w9
	eor v31.16b, v23.16b, v20.16b
	tbl v23.16b, {v31.16b}, v30.16b
	add w5, w5, w6
	eor v31.16b, v27.16b, v24.16b
	tbl v27.16b, {v31.16b}, v30.16b
	eor w17, w17, w2
	ror w17, w17, #16
	eor v31.16b, v9.16b, v28.16b
	tbl v9.16b, {v31.16b}, v30.16b
	eor w14, w14, w3
	ror w14, w14, #16
	add v2.4s, v2.4s, v3.4s
	eor w15, w15, w4
	ror w15, w15, #16
	add v6.4s, v6.4s, v7.4s
	eor w16, w16, w5
	ror w16, w16, #16
	add v18.4s, v18.4s, v19.4s
	add w12, w12, w17
	add v22.4s, v22.4s, v23.4s
	add w13, w13, w14
	add v26.4s, v26.4s, v27.4s
	add w10, w10, w15
	add v8.4s, v8.4s, v9.4s
	add w11, w11, w16
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #25
	sli v1.4s, v31.4s, #7
	eor w7, w7, w12
	ror w7, w7, #20
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #25
	sli v5.4s, v31.4s, #7
	eor w8, w8, w13
	ror w8, w8, #20
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #25
	sli v17.4s, v31.4s, #7
	eor w9, w9, w10
	ror w9, w9, #20
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #25
	sli v21.4s, v31.4s, #7
	eor w6, w6, w11
	ror w6, w6, #20
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #25
	sli v25.4s, v31.4s, #7
	add w2, w2, w7
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #25
	sli v29.4s, v31.4s, #7
	add w3, w3, w8
	ext v1.16b, v1.16b, v1.16b, #12
	add w4, w4, w9
	ext v5.16b, v5.16b, v5.16b, #12
	add w5, w5, w6
	ext v17.16b, v17.16b, v17.16b, #12
	eor w17, w17, w2
	ror w17, w17, #24
	ext v21.16b, v21.16b, v21.16b, #12
	eor w14, w14, w3
	ror w14, w14, #24
	ext v25.16b, v25.16b, v25.16b, #12
	eor w15, w15, w4
	ror w15, w15, #24
	ext v29.16b, v29.16b, v29.16b, #12
	eor w16, w16, w5
	ror w16, w16, #24
	ext v2.16b, v2.16b, v2.16b, #8
	add w12, w12, w17
	ext v6.16b, v6.16b, v6.16b, #8
	add w13, w13, w14
	ext v18.16b, v18.16b, v18.16b, #8
	add w10, w10, w15
	ext v22.16b, v22.16b, v22.16b, #8
	add w11, w11, w16
	ext v26.16b, v26.16b, v26.16b, #8
	eor w7, w7, w12
	ror w7, w7, #25
	ext v8.16b, v8.16b, v8.16b, #8
	eor w8, w8, w13
	ror w8, w8, #25
	ext v3.16b, v3.16b, v3.16b, #4
	eor w9, w9, w10
	ror w9, w9, #25
	ext v7.16b, v7.16b, v7.16b, #4
	eor w6, w6, w11
	ror w6, w6, #25
	ext v19.16b, v19.16b, v19.16b, #4
	ext v23.16b, v23.16b, v23.16b, #4
	ext v27.16b, v27.16b, v27.16b, #4
	ext v9.16b, v9.16b, v9.16b, #4
	sub x1, x1, #1
	cbnz x1, 20b
	add x1, x26, #0
	add x1, x20, #0
	str w2, [x1, #0]
	ldr w2, [x0, #4]
	add w3, w3, w2
	str w3, [x1, #4]
	ldr w2, [x0, #8]
	add w4, w4, w2
	str w4, [x1, #8]
	ldr w2, [x0, #12]
	add w5, w5, w2
	str w5, [x1, #12]
	ldr w2, [x0, #16]
	add w6, w6, w2
	str w6, [x1, #16]
	ldr w2, [x0, #20]
	add w7, w7, w2
	str w7, [x1, #20]
	ldr w2, [x0, #24]
	add w8, w8, w2
	str w8, [x1, #24]
	ldr w2, [x0, #28]
	add w9, w9, w2
	str w9, [x1, #28]
	ldr w2, [x0, #32]
	add w10, w10, w2
	str w10, [x1, #32]
	ldr w2, [x0, #36]
	add w11, w11, w2
	str w11, [x1, #36]
	ldr w2, [x0, #40]
	add w12, w12, w2
	str w12, [x1, #40]
	ldr w2, [x0, #44]
	add w13, w13, w2
	str w13, [x1, #44]
	ldr w2, [x0, #48]
	add w14, w14, w2
	str w14, [x1, #48]
	ldr w2, [x0, #52]
	add w15, w15, w2
	str w15, [x1, #52]
	ldr w2, [x0, #56]
	add w16, w16, w2
	str w16, [x1, #56]
	ldr w2, [x0, #60]
	add w17, w17, w2
	str w17, [x1, #60]
	ldr w2, [x0, #0]
	ldr w3, [x1, #0]
	add w2, w3, w2
	str w2, [x1, #0]
	ldr w4, [x0, #48]
	add w4, w4, #1
	str w4, [x0, #48]
	ldr w2, [x0, #0]
	ldr w3, [x0, #4]
	ldr w4, [x0, #8]
	ldr w5, [x0, #12]
	ldr w6, [x0, #16]
	ldr w7, [x0, #20]
	ldr w8, [x0, #24]
	ldr w9, [x0, #28]
	ldr w10, [x0, #32]
	ldr w11, [x0, #36]
	ldr w12, [x0, #40]
	ldr w13, [x0, #44]
	ldr w14, [x0, #48]
	ldr w15, [x0, #52]
	ldr w16, [x0, #56]
	ldr w17, [x0, #60]
	movz x1, #5, lsl #0
21:
	add v0.4s, v0.4s, v1.4s
	add w2, w2, w6
	add v4.4s, v4.4s, v5.4s
	add w3, w3, w7
	add v16.4s, v16.4s, v17.4s
	add w4, w4, w8
	add v20.4s, v20.4s, v21.4s
	add w5, w5, w9
	add v24.4s, v24.4s, v25.4s
	eor w14, w14, w2
	ror w14, w14, #16
	add v28.4s, v28.4s, v29.4s
	eor w15, w15, w3
	ror w15, w15, #16
	eor v31.16b, v3.16b, v0.16b
	rev32 v3.8h, v31.8h
	eor w16, w16, w4
	ror w16, w16, #16
	eor v31.16b, v7.16b, v4.16b
	rev32 v7.8h, v31.8h
	eor w17, w17, w5
	ror w17, w17, #16
	eor v31.16b, v19.16b, v16.16b
	rev32 v19.8h, v31.8h
	add w10, w10, w14
	eor v31.16b, v23.16b, v20.16b
	rev32 v23.8h, v31.8h
	add w11, w11, w15
	eor v31.16b, v27.16b, v24.16b
	rev32 v27.8h, v31.8h
	add w12, w12, w16
	eor v31.16b, v9.16b, v28.16b
	rev32 v9.8h, v31.8h
	add w13, w13, w17
	add v2.4s, v2.4s, v3.4s
	eor w6, w6, w10
	ror w6, w6, #20
	add v6.4s, v6.4s, v7.4s
	eor w7, w7, w11
	ror w7, w7, #20
	add v18.4s, v18.4s, v19.4s
	eor w8, w8, w12
	ror w8, w8, #20
	add v22.4s, v22.4s, v23.4s
	eor w9, w9, w13
	ror w9, w9, #20
	add v26.4s, v26.4s, v27.4s
	add w2, w2, w6
	add v8.4s, v8.4s, v9.4s
	add w3, w3, w7
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #20
	sli v1.4s, v31.4s, #12
	add w4, w4, w8
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #20
	sli v5.4s, v31.4s, #12
	add w5, w5, w9
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #20
	sli v17.4s, v31.4s, #12
	eor w14, w14, w2
	ror w14, w14, #24
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #20
	sli v21.4s, v31.4s, #12
	eor w15, w15, w3
	ror w15, w15, #24
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #20
	sli v25.4s, v31.4s, #12
	eor w16, w16, w4
	ror w16, w16, #24
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #20
	sli v29.4s, v31.4s, #12
	eor w17, w17, w5
	ror w17, w17, #24
	add v0.4s, v0.4s, v1.4s
	add w10, w10, w14
	add v4.4s, v4.4s, v5.4s
	add w11, w11, w15
	add v16.4s, v16.4s, v17.4s
	add w12, w12, w16
	add v20.4s, v20.4s, v21.4s
	add w13, w13, w17
	add v24.4s, v24.4s, v25.4s
	eor w6, w6, w10
	ror w6, w6, #25
	add v28.4s, v28.4s, v29.4s
	eor w7, w7, w11
	ror w7, w7, #25
	eor v31.16b, v3.16b, v0.16b
	tbl v3.16b, {v31.16b}, v30.16b
	eor w8, w8, w12
	ror w8, w8, #25
	eor v31.16b, v7.16b, v4.16b
	tbl v7.16b, {v31.16b}, v30.16b
	eor w9, w9, w13
	ror w9, w9, #25
	eor v31.16b, v19.16b, v16.16b
	tbl v19.16b, {v31.16b}, v30.16b
	add w2, w2, w7
	eor v31.16b, v23.16b, v20.16b
	tbl v23.16b, {v31.16b}, v30.16b
	add w3, w3, w8
	eor v31.16b, v27.16b, v24.16b
	tbl v27.16b, {v31.16b}, v30.16b
	add w4, w4, w9
	eor v31.16b, v9.16b, v28.16b
	tbl v9.16b, {v31.16b}, v30.16b
	add w5, w5, w6
	add v2.4s, v2.4s, v3.4s
	eor w17, w17, w2
	ror w17, w17, #16
	add v6.4s, v6.4s, v7.4s
	eor w14, w14, w3
	ror w14, w14, #16
	add v18.4s, v18.4s, v19.4s
	eor w15, w15, w4
	ror w15, w15, #16
	add v22.4s, v22.4s, v23.4s
	eor w16, w16, w5
	ror w16, w16, #16
	add v26.4s, v26.4s, v27.4s
	add w12, w12, w17
	add v8.4s, v8.4s, v9.4s
	add w13, w13, w14
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #25
	sli v1.4s, v31.4s, #7
	add w10, w10, w15
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #25
	sli v5.4s, v31.4s, #7
	add w11, w11, w16
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #25
	sli v17.4s, v31.4s, #7
	eor w7, w7, w12
	ror w7, w7, #20
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #25
	sli v21.4s, v31.4s, #7
	eor w8, w8, w13
	ror w8, w8, #20
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #25
	sli v25.4s, v31.4s, #7
	eor w9, w9, w10
	ror w9, w9, #20
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #25
	sli v29.4s, v31.4s, #7
	eor w6, w6, w11
	ror w6, w6, #20
	ext v1.16b, v1.16b, v1.16b, #4
	add w2, w2, w7
	ext v5.16b, v5.16b, v5.16b, #4
	add w3, w3, w8
	ext v17.16b, v17.16b, v17.16b, #4
	add w4, w4, w9
	ext v21.16b, v21.16b, v21.16b, #4
	add w5, w5, w6
	ext v25.16b, v25.16b, v25.16b, #4
	eor w17, w17, w2
	ror w17, w17, #24
	ext v29.16b, v29.16b, v29.16b, #4
	eor w14, w14, w3
	ror w14, w14, #24
	ext v2.16b, v2.16b, v2.16b, #8
	eor w15, w15, w4
	ror w15, w15, #24
	ext v6.16b, v6.16b, v6.16b, #8
	eor w16, w16, w5
	ror w16, w16, #24
	ext v18.16b, v18.16b, v18.16b, #8
	add w12, w12, w17
	ext v22.16b, v22.16b, v22.16b, #8
	add w13, w13, w14
	ext v26.16b, v26.16b, v26.16b, #8
	add w10, w10, w15
	ext v8.16b, v8.16b, v8.16b, #8
	add w11, w11, w16
	ext v3.16b, v3.16b, v3.16b, #12
	eor w7, w7, w12
	ror w7, w7, #25
	ext v7.16b, v7.16b, v7.16b, #12
	eor w8, w8, w13
	ror w8, w8, #25
	ext v19.16b, v19.16b, v19.16b, #12
	eor w9, w9, w10
	ror w9, w9, #25
	ext v23.16b, v23.16b, v23.16b, #12
	eor w6, w6, w11
	ror w6, w6, #25
	ext v27.16b, v27.16b, v27.16b, #12
	add w2, w2, w6
	ext v9.16b, v9.16b, v9.16b, #12
	add w3, w3, w7
	add v0.4s, v0.4s, v1.4s
	add w4, w4, w8
	add v4.4s, v4.4s, v5.4s
	add w5, w5, w9
	add v16.4s, v16.4s, v17.4s
	eor w14, w14, w2
	ror w14, w14, #16
	add v20.4s, v20.4s, v21.4s
	eor w15, w15, w3
	ror w15, w15, #16
	add v24.4s, v24.4s, v25.4s
	eor w16, w16, w4
	ror w16, w16, #16
	add v28.4s, v28.4s, v29.4s
	eor w17, w17, w5
	ror w17, w17, #16
	eor v31.16b, v3.16b, v0.16b
	rev32 v3.8h, v31.8h
	add w10, w10, w14
	eor v31.16b, v7.16b, v4.16b
	rev32 v7.8h, v31.8h
	add w11, w11, w15
	eor v31.16b, v19.16b, v16.16b
	rev32 v19.8h, v31.8h
	add w12, w12, w16
	eor v31.16b, v23.16b, v20.16b
	rev32 v23.8h, v31.8h
	add w13, w13, w17
	eor v31.16b, v27.16b, v24.16b
	rev32 v27.8h, v31.8h
	eor w6, w6, w10
	ror w6, w6, #20
	eor v31.16b, v9.16b, v28.16b
	rev32 v9.8h, v31.8h
	eor w7, w7, w11
	ror w7, w7, #20
	add v2.4s, v2.4s, v3.4s
	eor w8, w8, w12
	ror w8, w8, #20
	add v6.4s, v6.4s, v7.4s
	eor w9, w9, w13
	ror w9, w9, #20
	add v18.4s, v18.4s, v19.4s
	add w2, w2, w6
	add v22.4s, v22.4s, v23.4s
	add w3, w3, w7
	add v26.4s, v26.4s, v27.4s
	add w4, w4, w8
	add v8.4s, v8.4s, v9.4s
	add w5, w5, w9
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #20
	sli v1.4s, v31.4s, #12
	eor w14, w14, w2
	ror w14, w14, #24
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #20
	sli v5.4s, v31.4s, #12
	eor w15, w15, w3
	ror w15, w15, #24
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #20
	sli v17.4s, v31.4s, #12
	eor w16, w16, w4
	ror w16, w16, #24
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #20
	sli v21.4s, v31.4s, #12
	eor w17, w17, w5
	ror w17, w17, #24
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #20
	sli v25.4s, v31.4s, #12
	add w10, w10, w14
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #20
	sli v29.4s, v31.4s, #12
	add w11, w11, w15
	add v0.4s, v0.4s, v1.4s
	add w12, w12, w16
	add v4.4s, v4.4s, v5.4s
	add w13, w13, w17
	add v16.4s, v16.4s, v17.4s
	eor w6, w6, w10
	ror w6, w6, #25
	add v20.4s, v20.4s, v21.4s
	eor w7, w7, w11
	ror w7, w7, #25
	add v24.4s, v24.4s, v25.4s
	eor w8, w8, w12
	ror w8, w8, #25
	add v28.4s, v28.4s, v29.4s
	eor w9, w9, w13
	ror w9, w9, #25
	eor v31.16b, v3.16b, v0.16b
	tbl v3.16b, {v31.16b}, v30.16b
	add w2, w2, w7
	eor v31.16b, v7.16b, v4.16b
	tbl v7.16b, {v31.16b}, v30.16b
	add w3, w3, w8
	eor v31.16b, v19.16b, v16.16b
	tbl v19.16b, {v31.16b}, v30.16b
	add w4, w4, w9
	eor v31.16b, v23.16b, v20.16b
	tbl v23.16b, {v31.16b}, v30.16b
	add w5, w5, w6
	eor v31.16b, v27.16b, v24.16b
	tbl v27.16b, {v31.16b}, v30.16b
	eor w17, w17, w2
	ror w17, w17, #16
	eor v31.16b, v9.16b, v28.16b
	tbl v9.16b, {v31.16b}, v30.16b
	eor w14, w14, w3
	ror w14, w14, #16
	add v2.4s, v2.4s, v3.4s
	eor w15, w15, w4
	ror w15, w15, #16
	add v6.4s, v6.4s, v7.4s
	eor w16, w16, w5
	ror w16, w16, #16
	add v18.4s, v18.4s, v19.4s
	add w12, w12, w17
	add v22.4s, v22.4s, v23.4s
	add w13, w13, w14
	add v26.4s, v26.4s, v27.4s
	add w10, w10, w15
	add v8.4s, v8.4s, v9.4s
	add w11, w11, w16
	eor v31.16b, v1.16b, v2.16b
	ushr v1.4s, v31.4s, #25
	sli v1.4s, v31.4s, #7
	eor w7, w7, w12
	ror w7, w7, #20
	eor v31.16b, v5.16b, v6.16b
	ushr v5.4s, v31.4s, #25
	sli v5.4s, v31.4s, #7
	eor w8, w8, w13
	ror w8, w8, #20
	eor v31.16b, v17.16b, v18.16b
	ushr v17.4s, v31.4s, #25
	sli v17.4s, v31.4s, #7
	eor w9, w9, w10
	ror w9, w9, #20
	eor v31.16b, v21.16b, v22.16b
	ushr v21.4s, v31.4s, #25
	sli v21.4s, v31.4s, #7
	eor w6, w6, w11
	ror w6, w6, #20
	eor v31.16b, v25.16b, v26.16b
	ushr v25.4s, v31.4s, #25
	sli v25.4s, v31.4s, #7
	add w2, w2, w7
	eor v31.16b, v29.16b, v8.16b
	ushr v29.4s, v31.4s, #25
	sli v29.4s, v31.4s, #7
	add w3, w3, w8
	ext v1.16b, v1.16b, v1.16b, #12
	add w4, w4, w9
	ext v5.16b, v5.16b, v5.16b, #12
	add w5, w5, w6
	ext v17.16b, v17.16b, v17.16b, #12
	eor w17, w17, w2
	ror w17, w17, #24
	ext v21.16b, v21.16b, v21.16b, #12
	eor w14, w14, w3
	ror w14, w14, #24
	ext v25.16b, v25.16b, v25.16b, #12
	eor w15, w15, w4
	ror w15, w15, #24
	ext v29.16b, v29.16b, v29.16b, #12
	eor w16, w16, w5
	ror w16, w16, #24
	ext v2.16b, v2.16b, v2.16b, #8
	add w12, w12, w17
	ext v6.16b, v6.16b, v6.16b, #8
	add w13, w13, w14
	ext v18.16b, v18.16b, v18.16b, #8
	add w10, w10, w15
	ext v22.16b, v22.16b, v22.16b, #8
	add w11, w11, w16
	ext v26.16b, v26.16b, v26.16b, #8
	eor w7, w7, w12
	ror w7, w7, #25
	ext v8.16b, v8.16b, v8.16b, #8
	eor w8, w8, w13
	ror w8, w8, #25
	ext v3.16b, v3.16b, v3.16b, #4
	eor w9, w9, w10
	ror w9, w9, #25
	ext v7.16b, v7.16b, v7.16b, #4
	eor w6, w6, w11
	ror w6, w6, #25
	ext v19.16b, v19.16b, v19.16b, #4
	ext v23.16b, v23.16b, v23.16b, #4
	ext v27.16b, v27.16b, v27.16b, #4
	ext v9.16b, v9.16b, v9.16b, #4
	sub x1, x1, #1
	cbnz x1, 21b
	add x1, x20, #0
	add x1, x20, #64
	str w2, [x1, #0]
	ldr w2, [x0, #4]
	add w3, w3, w2
	str w3, [x1, #4]
	ldr w2, [x0, #8]
	add w4, w4, w2
	str w4, [x1, #8]
	ldr w2, [x0, #12]
	add w5, w5, w2
	str w5, [x1, #12]
	ldr w2, [x0, #16]
	add w6, w6, w2
	str w6, [x1, #16]
	ldr w2, [x0, #20]
	add w7, w7, w2
	str w7, [x1, #20]
	ldr w2, [x0, #24]
	add w8, w8, w2
	str w8, [x1, #24]
	ldr w2, [x0, #28]
	add w9, w9, w2
	str w9, [x1, #28]
	ldr w2, [x0, #32]
	add w10, w10, w2
	str w10, [x1, #32]
	ldr w2, [x0, #36]
	add w11, w11, w2
	str w11, [x1, #36]
	ldr w2, [x0, #40]
	add w12, w12, w2
	str w12, [x1, #40]
	ldr w2, [x0, #44]
	add w13, w13, w2
	str w13, [x1, #44]
	ldr w2, [x0, #48]
	add w14, w14, w2
	str w14, [x1, #48]
	ldr w2, [x0, #52]
	add w15, w15, w2
	str w15, [x1, #52]
	ldr w2, [x0, #56]
	add w16, w16, w2
	str w16, [x1, #56]
	ldr w2, [x0, #60]
	add w17, w17, w2
	str w17, [x1, #60]
	ldr w2, [x0, #0]
	ldr w3, [x1, #0]
	add w2, w3, w2
	str w2, [x1, #0]
	ret
	.p2align 6

// The functions of `src/internal/vg_chachapoly_phase.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chachapoly_phase:
	mov v14.d[1], x30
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
	ldr x25, [x20, #0]
	ldr x27, [x20, #8]
	movz x28, #1, lsl #0
	adds x21, x21, x25
	adcs x22, x22, x27
	adc x23, x23, x28
	ldr x24, [x0, #224]
	mul x25, x21, x24
	umulh x27, x21, x24
	mul x28, x22, x24
	umulh x30, x22, x24
	adds x27, x27, x28
	mul x28, x23, x24
	adc x28, x28, x30
	ldr x24, [x0, #232]
	mul x30, x21, x24
	umulh x21, x21, x24
	adds x27, x27, x30
	mul x30, x22, x24
	umulh x22, x22, x24
	adcs x30, x30, x21
	mul x23, x23, x24
	adc x23, x23, x22
	adds x28, x28, x30
	movz x22, #0, lsl #0
	adc x30, x23, x22
	movz x21, #3, lsl #0
	and x23, x28, x21
	sub x21, x28, x23
	extr x28, x30, x28, #2
	adds x21, x21, x25
	lsr x25, x30, #2
	adc x22, x30, x25
	adds x21, x21, x28
	adcs x22, x22, x27
	movz x25, #0, lsl #0
	adc x23, x23, x25
	add x20, x20, #16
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
	ldr x25, [x20, #0]
	ldr x27, [x20, #8]
	movz x28, #1, lsl #0
	adds x21, x21, x25
	adcs x22, x22, x27
	adc x23, x23, x28
	ldr x24, [x0, #224]
	mul x25, x21, x24
	umulh x27, x21, x24
	mul x28, x22, x24
	umulh x30, x22, x24
	adds x27, x27, x28
	mul x28, x23, x24
	adc x28, x28, x30
	ldr x24, [x0, #232]
	mul x30, x21, x24
	umulh x21, x21, x24
	adds x27, x27, x30
	mul x30, x22, x24
	umulh x22, x22, x24
	adcs x30, x30, x21
	mul x23, x23, x24
	adc x23, x23, x22
	adds x28, x28, x30
	movz x22, #0, lsl #0
	adc x30, x23, x22
	movz x21, #3, lsl #0
	and x23, x28, x21
	sub x21, x28, x23
	extr x28, x30, x28, #2
	adds x21, x21, x25
	lsr x25, x30, #2
	adc x22, x30, x25
	adds x21, x21, x28
	adcs x22, x22, x27
	movz x25, #0, lsl #0
	adc x23, x23, x25
	add x20, x20, #16
	ldr x25, [x20, #0]
	ldr x27, [x20, #8]
	movz x28, #1, lsl #0
	adds x21, x21, x25
	adcs x22, x22, x27
	adc x23, x23, x28
	ldr x24, [x0, #224]
	mul x25, x21, x24
	umulh x27, x21, x24
	mul x28, x22, x24
	umulh x30, x22, x24
	adds x27, x27, x28
	mul x28, x23, x24
	adc x28, x28, x30
	ldr x24, [x0, #232]
	mul x30, x21, x24
	umulh x21, x21, x24
	adds x27, x27, x30
	mul x30, x22, x24
	umulh x22, x22, x24
	adcs x30, x30, x21
	mul x23, x23, x24
	adc x23, x23, x22
	adds x28, x28, x30
	movz x22, #0, lsl #0
	adc x30, x23, x22
	movz x21, #3, lsl #0
	and x23, x28, x21
	sub x21, x28, x23
	extr x28, x30, x28, #2
	adds x21, x21, x25
	lsr x25, x30, #2
	adc x22, x30, x25
	adds x21, x21, x28
	adcs x22, x22, x27
	movz x25, #0, lsl #0
	adc x23, x23, x25
	add x20, x20, #16
	ldr x25, [x20, #0]
	ldr x27, [x20, #8]
	movz x28, #1, lsl #0
	adds x21, x21, x25
	adcs x22, x22, x27
	adc x23, x23, x28
	ldr x24, [x0, #224]
	mul x25, x21, x24
	umulh x27, x21, x24
	mul x28, x22, x24
	umulh x30, x22, x24
	adds x27, x27, x28
	mul x28, x23, x24
	adc x28, x28, x30
	ldr x24, [x0, #232]
	mul x30, x21, x24
	umulh x21, x21, x24
	adds x27, x27, x30
	mul x30, x22, x24
	umulh x22, x22, x24
	adcs x30, x30, x21
	mul x23, x23, x24
	adc x23, x23, x22
	adds x28, x28, x30
	movz x22, #0, lsl #0
	adc x30, x23, x22
	movz x21, #3, lsl #0
	and x23, x28, x21
	sub x21, x28, x23
	extr x28, x30, x28, #2
	adds x21, x21, x25
	lsr x25, x30, #2
	adc x22, x30, x25
	adds x21, x21, x28
	adcs x22, x22, x27
	movz x25, #0, lsl #0
	adc x23, x23, x25
	add x20, x20, #16
	sub x1, x1, #1
	cbnz x1, 20b
	umov x30, v14.d[1]
	ret
	.p2align 6

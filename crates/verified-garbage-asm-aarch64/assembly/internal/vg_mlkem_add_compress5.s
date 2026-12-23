// The functions of `src/internal/vg_mlkem_add_compress5.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_add_compress5:
	movz x9, #20158, lsl #0
	movk x9, #20158, lsl #16
	movk x9, #20158, lsl #32
	movk x9, #20158, lsl #48
	dup v16.2d, x9
	movz x9, #3329, lsl #0
	movk x9, #3329, lsl #16
	movk x9, #3329, lsl #32
	movk x9, #3329, lsl #48
	dup v17.2d, x9
	movz x9, #128, lsl #0
	movk x9, #128, lsl #16
	movk x9, #128, lsl #32
	movk x9, #128, lsl #48
	dup v18.2d, x9
	movz x9, #1664, lsl #0
	movk x9, #1664, lsl #16
	movk x9, #1664, lsl #32
	movk x9, #1664, lsl #48
	dup v19.2d, x9
	movz x9, #1027, lsl #0
	movk x9, #1541, lsl #16
	movk x9, #2823, lsl #32
	movk x9, #3340, lsl #48
	dup v20.2d, x9
	movz x9, #3854, lsl #0
	movk x9, #5139, lsl #16
	movk x9, #5653, lsl #32
	movk x9, #6935, lsl #48
	mov v20.d[1], x9
	movz x9, #2823, lsl #0
	movk x9, #3340, lsl #16
	movk x9, #3854, lsl #32
	movk x9, #5139, lsl #48
	dup v21.2d, x9
	movz x9, #5653, lsl #0
	movk x9, #6935, lsl #16
	movk x9, #7452, lsl #32
	movk x9, #7966, lsl #48
	mov v21.d[1], x9
	movz x11, #8, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	ldr q4, [x1, #0]
	ldr q5, [x1, #16]
	ldr q6, [x1, #32]
	ldr q7, [x1, #48]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	add v22.8h, v0.8h, v0.8h
	add v22.8h, v22.8h, v22.8h
	sqdmulh v22.8h, v22.8h, v16.8h
	add v22.8h, v22.8h, v18.8h
	ushr v22.8h, v22.8h, #8
	shl v24.8h, v0.8h, #5
	sub v24.8h, v19.8h, v24.8h
	mla v24.8h, v22.8h, v17.8h
	usra v22.8h, v24.8h, #15
	add v23.8h, v1.8h, v1.8h
	add v23.8h, v23.8h, v23.8h
	sqdmulh v23.8h, v23.8h, v16.8h
	add v23.8h, v23.8h, v18.8h
	ushr v23.8h, v23.8h, #8
	shl v25.8h, v1.8h, #5
	sub v25.8h, v19.8h, v25.8h
	mla v25.8h, v23.8h, v17.8h
	usra v23.8h, v25.8h, #15
	add v24.8h, v2.8h, v2.8h
	add v24.8h, v24.8h, v24.8h
	sqdmulh v24.8h, v24.8h, v16.8h
	add v24.8h, v24.8h, v18.8h
	ushr v24.8h, v24.8h, #8
	shl v26.8h, v2.8h, #5
	sub v26.8h, v19.8h, v26.8h
	mla v26.8h, v24.8h, v17.8h
	usra v24.8h, v26.8h, #15
	add v25.8h, v3.8h, v3.8h
	add v25.8h, v25.8h, v25.8h
	sqdmulh v25.8h, v25.8h, v16.8h
	add v25.8h, v25.8h, v18.8h
	ushr v25.8h, v25.8h, #8
	shl v26.8h, v3.8h, #5
	sub v26.8h, v19.8h, v26.8h
	mla v26.8h, v25.8h, v17.8h
	usra v25.8h, v26.8h, #15
	uzp1 v22.16b, v22.16b, v23.16b
	shl v22.16b, v22.16b, #3
	trn1 v26.16b, v22.16b, v22.16b
	sri v22.8h, v26.8h, #5
	trn1 v26.8h, v22.8h, v22.8h
	sri v22.4s, v26.4s, #10
	trn1 v26.4s, v22.4s, v22.4s
	sri v22.2d, v26.2d, #20
	uzp1 v23.16b, v24.16b, v25.16b
	shl v23.16b, v23.16b, #3
	trn1 v26.16b, v23.16b, v23.16b
	sri v23.8h, v26.8h, #5
	trn1 v26.8h, v23.8h, v23.8h
	sri v23.4s, v26.4s, #10
	trn1 v26.4s, v23.4s, v23.4s
	sri v23.2d, v26.2d, #20
	tbl v0.16b, {v22.16b, v23.16b}, v20.16b
	tbl v1.16b, {v22.16b, v23.16b}, v21.16b
	str q0, [x2, #0]
	add x9, x2, #4
	str q1, [x9, #0]
	add x0, x0, #64
	add x1, x1, #64
	add x2, x2, #20
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

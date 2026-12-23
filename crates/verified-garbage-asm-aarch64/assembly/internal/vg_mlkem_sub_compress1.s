// The functions of `src/internal/vg_mlkem_sub_compress1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_sub_compress1:
	movz x9, #20159, lsl #0
	movk x9, #20159, lsl #16
	movk x9, #20159, lsl #32
	movk x9, #20159, lsl #48
	dup v16.2d, x9
	movz x9, #512, lsl #0
	movk x9, #512, lsl #16
	movk x9, #512, lsl #32
	movk x9, #512, lsl #48
	dup v18.2d, x9
	movz x9, #3329, lsl #0
	movk x9, #3329, lsl #16
	movk x9, #3329, lsl #32
	movk x9, #3329, lsl #48
	dup v17.2d, x9
	movz x9, #3847, lsl #0
	movk x9, #7959, lsl #16
	dup v20.2d, x9
	movz x9, #0, lsl #0
	mov v20.d[1], x9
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
	add v0.8h, v0.8h, v17.8h
	add v1.8h, v1.8h, v17.8h
	add v2.8h, v2.8h, v17.8h
	add v3.8h, v3.8h, v17.8h
	sub v0.8h, v0.8h, v4.8h
	sub v1.8h, v1.8h, v5.8h
	sub v2.8h, v2.8h, v6.8h
	sub v3.8h, v3.8h, v7.8h
	sqdmulh v22.8h, v0.8h, v16.8h
	add v22.8h, v22.8h, v18.8h
	ushr v22.8h, v22.8h, #10
	sqdmulh v23.8h, v1.8h, v16.8h
	add v23.8h, v23.8h, v18.8h
	ushr v23.8h, v23.8h, #10
	sqdmulh v24.8h, v2.8h, v16.8h
	add v24.8h, v24.8h, v18.8h
	ushr v24.8h, v24.8h, #10
	sqdmulh v25.8h, v3.8h, v16.8h
	add v25.8h, v25.8h, v18.8h
	ushr v25.8h, v25.8h, #10
	uzp1 v22.16b, v22.16b, v23.16b
	shl v22.16b, v22.16b, #7
	trn1 v26.16b, v22.16b, v22.16b
	sri v22.8h, v26.8h, #1
	trn1 v26.8h, v22.8h, v22.8h
	sri v22.4s, v26.4s, #2
	trn1 v26.4s, v22.4s, v22.4s
	sri v22.2d, v26.2d, #4
	uzp1 v23.16b, v24.16b, v25.16b
	shl v23.16b, v23.16b, #7
	trn1 v26.16b, v23.16b, v23.16b
	sri v23.8h, v26.8h, #1
	trn1 v26.8h, v23.8h, v23.8h
	sri v23.4s, v26.4s, #2
	trn1 v26.4s, v23.4s, v23.4s
	sri v23.2d, v26.2d, #4
	tbl v0.16b, {v22.16b, v23.16b}, v20.16b
	umov w9, v0.s[0]
	str w9, [x2, #0]
	add x0, x0, #64
	add x1, x1, #64
	add x2, x2, #4
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

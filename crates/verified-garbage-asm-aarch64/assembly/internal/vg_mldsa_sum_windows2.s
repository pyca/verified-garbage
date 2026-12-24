// The functions of `src/internal/vg_mldsa_sum_windows2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_sum_windows2:
	movz w9, #4096, lsl #0
	dup v24.4s, w9
	movi v25.2d, #0
	add x11, x0, #1024
	movz x10, #8, lsl #0
20:
	ldp q16, q17, [x5, #0]
	ldp q18, q19, [x5, #32]
	mov v20.16b, v16.16b
	mov v21.16b, v17.16b
	mov v22.16b, v18.16b
	mov v23.16b, v19.16b
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	subs x9, x8, x4
	csel x7, x4, x8, hs
	sub x8, x8, x7
22:
	ldr w6, [x1, #0]
	add x1, x1, #4
	add x6, x6, x2
	ldr w9, [x1, #0]
	add x1, x1, #4
	add x9, x9, x2
	ldp q4, q5, [x6, #0]
	ldp q6, q7, [x9, #0]
	add v4.16b, v4.16b, v6.16b
	add v5.16b, v5.16b, v7.16b
	add v0.16b, v0.16b, v4.16b
	usra v2.16b, v4.16b, #4
	add v1.16b, v1.16b, v5.16b
	usra v3.16b, v5.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	shl v4.16b, v2.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	shl v4.16b, v3.16b, #4
	sub v1.16b, v1.16b, v4.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	cbnz x8, 21b
	zip1 v4.8h, v16.8h, v25.8h
	zip2 v5.8h, v16.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #0]
	zip1 v4.8h, v17.8h, v25.8h
	zip2 v5.8h, v17.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #32]
	zip1 v4.8h, v18.8h, v25.8h
	zip2 v5.8h, v18.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #64]
	zip1 v4.8h, v19.8h, v25.8h
	zip2 v5.8h, v19.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x0, #96]
	zip1 v4.8h, v20.8h, v25.8h
	zip2 v5.8h, v20.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #0]
	zip1 v4.8h, v21.8h, v25.8h
	zip2 v5.8h, v21.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #32]
	zip1 v4.8h, v22.8h, v25.8h
	zip2 v5.8h, v22.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #64]
	zip1 v4.8h, v23.8h, v25.8h
	zip2 v5.8h, v23.8h, v25.8h
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	stp q4, q5, [x11, #96]
	lsl x6, x3, #3
	sub x1, x1, x6
	add x2, x2, #32
	add x5, x5, #64
	add x0, x0, #128
	add x11, x11, #128
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6

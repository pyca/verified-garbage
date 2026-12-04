// The functions of `src/internal/vg_mldsa_sum_windows.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_sum_windows:
	dup v24.4s, w5
	movi v25.2d, #0
	movz x10, #4, lsl #0
20:
	movi v16.2d, #0
	movi v20.2d, #0
	movi v17.2d, #0
	movi v21.2d, #0
	movi v18.2d, #0
	movi v22.2d, #0
	movi v19.2d, #0
	movi v23.2d, #0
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
	ldp q4, q5, [x6, #0]
	ldp q6, q7, [x6, #32]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v2.8h, v2.8h, v6.8h
	add v3.8h, v3.8h, v7.8h
	sub x7, x7, #1
	cbnz x7, 22b
	add v16.8h, v16.8h, v0.8h
	ushr v0.8h, v0.8h, #8
	add v20.8h, v20.8h, v0.8h
	add v17.8h, v17.8h, v1.8h
	ushr v1.8h, v1.8h, #8
	add v21.8h, v21.8h, v1.8h
	add v18.8h, v18.8h, v2.8h
	ushr v2.8h, v2.8h, #8
	add v22.8h, v22.8h, v2.8h
	add v19.8h, v19.8h, v3.8h
	ushr v3.8h, v3.8h, #8
	add v23.8h, v23.8h, v3.8h
	cbnz x8, 21b
	shl v0.8h, v20.8h, #8
	sub v0.8h, v16.8h, v0.8h
	zip1 v1.8h, v0.8h, v20.8h
	zip2 v2.8h, v0.8h, v20.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #0]
	stp q5, q6, [x0, #32]
	shl v0.8h, v21.8h, #8
	sub v0.8h, v17.8h, v0.8h
	zip1 v1.8h, v0.8h, v21.8h
	zip2 v2.8h, v0.8h, v21.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #64]
	stp q5, q6, [x0, #96]
	shl v0.8h, v22.8h, #8
	sub v0.8h, v18.8h, v0.8h
	zip1 v1.8h, v0.8h, v22.8h
	zip2 v2.8h, v0.8h, v22.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #128]
	stp q5, q6, [x0, #160]
	shl v0.8h, v23.8h, #8
	sub v0.8h, v19.8h, v0.8h
	zip1 v1.8h, v0.8h, v23.8h
	zip2 v2.8h, v0.8h, v23.8h
	zip1 v3.8h, v1.8h, v25.8h
	zip2 v4.8h, v1.8h, v25.8h
	zip1 v5.8h, v2.8h, v25.8h
	zip2 v6.8h, v2.8h, v25.8h
	sub v3.4s, v3.4s, v24.4s
	sub v4.4s, v4.4s, v24.4s
	sub v5.4s, v5.4s, v24.4s
	sub v6.4s, v6.4s, v24.4s
	stp q3, q4, [x0, #192]
	stp q5, q6, [x0, #224]
	lsl x6, x3, #2
	sub x1, x1, x6
	add x2, x2, #64
	add x0, x0, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6

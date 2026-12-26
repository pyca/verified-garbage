// The functions of `src/internal/vg_mldsa_sum_windows2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_sum_windows2:
	add x11, x0, #1024
	movz x10, #4, lsl #0
20:
	ldp q16, q17, [x5, #0]
	ldp q18, q19, [x5, #32]
	ldp q20, q21, [x5, #64]
	ldp q22, q23, [x5, #96]
	ldp q24, q25, [x5, #0]
	ldp q26, q27, [x5, #32]
	ldp q28, q29, [x5, #64]
	ldp q30, q31, [x5, #96]
	stp q24, q25, [x11, #0]
	stp q26, q27, [x11, #32]
	stp q28, q29, [x11, #64]
	stp q30, q31, [x11, #96]
	add x8, x3, #0
21:
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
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
	ldp q24, q25, [x6, #0]
	ldp q26, q27, [x6, #32]
	ldp q28, q29, [x9, #0]
	ldp q30, q31, [x9, #32]
	add v24.16b, v24.16b, v28.16b
	add v25.16b, v25.16b, v29.16b
	add v26.16b, v26.16b, v30.16b
	add v27.16b, v27.16b, v31.16b
	add v0.16b, v0.16b, v24.16b
	usra v4.16b, v24.16b, #4
	add v1.16b, v1.16b, v25.16b
	usra v5.16b, v25.16b, #4
	add v2.16b, v2.16b, v26.16b
	usra v6.16b, v26.16b, #4
	add v3.16b, v3.16b, v27.16b
	usra v7.16b, v27.16b, #4
	sub x7, x7, #1
	cbnz x7, 22b
	ldp q24, q25, [x11, #0]
	ldp q26, q27, [x11, #32]
	ldp q28, q29, [x11, #64]
	ldp q30, q31, [x11, #96]
	uaddw v24.8h, v24.8h, v4.8b
	uaddw2 v25.8h, v25.8h, v4.16b
	shl v4.16b, v4.16b, #4
	sub v0.16b, v0.16b, v4.16b
	uaddw v16.8h, v16.8h, v0.8b
	uaddw2 v17.8h, v17.8h, v0.16b
	uaddw v26.8h, v26.8h, v5.8b
	uaddw2 v27.8h, v27.8h, v5.16b
	shl v5.16b, v5.16b, #4
	sub v1.16b, v1.16b, v5.16b
	uaddw v18.8h, v18.8h, v1.8b
	uaddw2 v19.8h, v19.8h, v1.16b
	uaddw v28.8h, v28.8h, v6.8b
	uaddw2 v29.8h, v29.8h, v6.16b
	shl v6.16b, v6.16b, #4
	sub v2.16b, v2.16b, v6.16b
	uaddw v20.8h, v20.8h, v2.8b
	uaddw2 v21.8h, v21.8h, v2.16b
	uaddw v30.8h, v30.8h, v7.8b
	uaddw2 v31.8h, v31.8h, v7.16b
	shl v7.16b, v7.16b, #4
	sub v3.16b, v3.16b, v7.16b
	uaddw v22.8h, v22.8h, v3.8b
	uaddw2 v23.8h, v23.8h, v3.16b
	stp q24, q25, [x11, #0]
	stp q26, q27, [x11, #32]
	stp q28, q29, [x11, #64]
	stp q30, q31, [x11, #96]
	cbnz x8, 21b
	movz w9, #4096, lsl #0
	dup v2.4s, w9
	movi v3.2d, #0
	zip1 v0.8h, v16.8h, v3.8h
	zip2 v1.8h, v16.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #0]
	zip1 v0.8h, v17.8h, v3.8h
	zip2 v1.8h, v17.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #32]
	zip1 v0.8h, v18.8h, v3.8h
	zip2 v1.8h, v18.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #64]
	zip1 v0.8h, v19.8h, v3.8h
	zip2 v1.8h, v19.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #96]
	zip1 v0.8h, v20.8h, v3.8h
	zip2 v1.8h, v20.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #128]
	zip1 v0.8h, v21.8h, v3.8h
	zip2 v1.8h, v21.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #160]
	zip1 v0.8h, v22.8h, v3.8h
	zip2 v1.8h, v22.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #192]
	zip1 v0.8h, v23.8h, v3.8h
	zip2 v1.8h, v23.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x0, #224]
	zip1 v0.8h, v24.8h, v3.8h
	zip2 v1.8h, v24.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #0]
	zip1 v0.8h, v25.8h, v3.8h
	zip2 v1.8h, v25.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #32]
	zip1 v0.8h, v26.8h, v3.8h
	zip2 v1.8h, v26.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #64]
	zip1 v0.8h, v27.8h, v3.8h
	zip2 v1.8h, v27.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #96]
	zip1 v0.8h, v28.8h, v3.8h
	zip2 v1.8h, v28.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #128]
	zip1 v0.8h, v29.8h, v3.8h
	zip2 v1.8h, v29.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #160]
	zip1 v0.8h, v30.8h, v3.8h
	zip2 v1.8h, v30.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #192]
	zip1 v0.8h, v31.8h, v3.8h
	zip2 v1.8h, v31.8h, v3.8h
	sub v0.4s, v0.4s, v2.4s
	sub v1.4s, v1.4s, v2.4s
	stp q0, q1, [x11, #224]
	lsl x6, x3, #3
	sub x1, x1, x6
	add x2, x2, #64
	add x5, x5, #128
	add x0, x0, #256
	add x11, x11, #256
	sub x10, x10, #1
	cbnz x10, 20b
	ret
	.p2align 6

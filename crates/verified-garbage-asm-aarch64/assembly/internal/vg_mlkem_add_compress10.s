// The functions of `src/internal/vg_mlkem_add_compress10.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_add_compress10:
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
	movz x9, #4, lsl #0
	movk x9, #4, lsl #16
	movk x9, #4, lsl #32
	movk x9, #4, lsl #48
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
	movz x11, #16, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q4, [x1, #0]
	ldr q5, [x1, #16]
	add v0.8h, v0.8h, v4.8h
	add v1.8h, v1.8h, v5.8h
	add v22.8h, v0.8h, v0.8h
	add v22.8h, v22.8h, v22.8h
	sqdmulh v22.8h, v22.8h, v16.8h
	add v22.8h, v22.8h, v18.8h
	ushr v22.8h, v22.8h, #3
	shl v24.8h, v0.8h, #10
	sub v24.8h, v19.8h, v24.8h
	mla v24.8h, v22.8h, v17.8h
	usra v22.8h, v24.8h, #15
	add v23.8h, v1.8h, v1.8h
	add v23.8h, v23.8h, v23.8h
	sqdmulh v23.8h, v23.8h, v16.8h
	add v23.8h, v23.8h, v18.8h
	ushr v23.8h, v23.8h, #3
	shl v25.8h, v1.8h, #10
	sub v25.8h, v19.8h, v25.8h
	mla v25.8h, v23.8h, v17.8h
	usra v23.8h, v25.8h, #15
	shl v22.8h, v22.8h, #6
	trn1 v24.8h, v22.8h, v22.8h
	sri v22.4s, v24.4s, #10
	trn1 v24.4s, v22.4s, v22.4s
	sri v22.2d, v24.2d, #20
	shl v23.8h, v23.8h, #6
	trn1 v24.8h, v23.8h, v23.8h
	sri v23.4s, v24.4s, #10
	trn1 v24.4s, v23.4s, v23.4s
	sri v23.2d, v24.2d, #20
	tbl v0.16b, {v22.16b, v23.16b}, v20.16b
	tbl v1.16b, {v22.16b, v23.16b}, v21.16b
	str q0, [x2, #0]
	add x9, x2, #4
	str q1, [x9, #0]
	add x0, x0, #32
	add x1, x1, #32
	add x2, x2, #20
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

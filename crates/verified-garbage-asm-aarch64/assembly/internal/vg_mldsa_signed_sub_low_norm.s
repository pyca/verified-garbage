// The functions of `src/internal/vg_mldsa_signed_sub_low_norm.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_signed_sub_low_norm:
	add w3, w3, #0
	movz w5, #65280, lsl #0
	movk w5, #3, lsl #16
	sub x5, x3, x5
	cbz x5, 20f
	movz w9, #57345, lsl #0
	movk w9, #127, lsl #16
	dup v16.4s, w9
	movz w9, #127, lsl #0
	movk w9, #0, lsl #16
	dup v17.4s, w9
	movz w9, #11275, lsl #0
	movk w9, #0, lsl #16
	dup v18.4s, w9
	movz w9, #0, lsl #0
	movk w9, #128, lsl #16
	dup v19.4s, w9
	movz w9, #44, lsl #0
	movk w9, #0, lsl #16
	dup v20.4s, w9
	movz w9, #59392, lsl #0
	movk w9, #2, lsl #16
	dup v21.4s, w9
	movz w9, #1, lsl #0
	movk w9, #0, lsl #16
	dup v22.4s, w9
	movi v23.2d, #0
	movz w9, #0, lsl #0
	movk w9, #64, lsl #16
	dup v25.4s, w9
	movz w9, #61440, lsl #0
	movk w9, #63, lsl #16
	dup v26.4s, w9
	dup v24.4s, w4
	movi v31.2d, #0
	movz w9, #1, lsl #0
	movk w9, #0, lsl #16
	dup v27.4s, w9
	sub v27.4s, v24.4s, v27.4s
	add v24.4s, v24.4s, v27.4s
	movz x10, #16, lsl #0
22:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #24
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #0]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #0]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	ldr q0, [x0, #16]
	ldr q1, [x1, #16]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #24
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #16]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #16]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	ldr q0, [x0, #32]
	ldr q1, [x1, #32]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #24
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #32]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #32]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	ldr q0, [x0, #48]
	ldr q1, [x1, #48]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #24
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #48]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #48]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	add x0, x0, #64
	add x1, x1, #64
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 22b
	umov w0, v31.s[0]
	umov w9, v31.s[1]
	orr w0, w0, w9
	umov w9, v31.s[2]
	orr w0, w0, w9
	umov w9, v31.s[3]
	orr w0, w0, w9
	add w0, w0, #1
	b 21f
20:
	movz w9, #57345, lsl #0
	movk w9, #127, lsl #16
	dup v16.4s, w9
	movz w9, #127, lsl #0
	movk w9, #0, lsl #16
	dup v17.4s, w9
	movz w9, #1025, lsl #0
	movk w9, #0, lsl #16
	dup v18.4s, w9
	movz w9, #0, lsl #0
	movk w9, #32, lsl #16
	dup v19.4s, w9
	movz w9, #16, lsl #0
	movk w9, #0, lsl #16
	dup v20.4s, w9
	movz w9, #65024, lsl #0
	movk w9, #7, lsl #16
	dup v21.4s, w9
	movz w9, #1, lsl #0
	movk w9, #0, lsl #16
	dup v22.4s, w9
	movi v23.2d, #0
	movz w9, #0, lsl #0
	movk w9, #64, lsl #16
	dup v25.4s, w9
	movz w9, #61440, lsl #0
	movk w9, #63, lsl #16
	dup v26.4s, w9
	dup v24.4s, w4
	movi v31.2d, #0
	movz w9, #1, lsl #0
	movk w9, #0, lsl #16
	dup v27.4s, w9
	sub v27.4s, v24.4s, v27.4s
	add v24.4s, v24.4s, v27.4s
	movz x10, #16, lsl #0
23:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #22
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #0]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #0]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	ldr q0, [x0, #16]
	ldr q1, [x1, #16]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #22
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #16]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #16]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	ldr q0, [x0, #32]
	ldr q1, [x1, #32]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #22
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #32]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #32]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	ldr q0, [x0, #48]
	ldr q1, [x1, #48]
	sub v0.4s, v0.4s, v1.4s
	add v6.4s, v0.4s, v25.4s
	sshr v6.4s, v6.4s, #23
	mls v0.4s, v6.4s, v16.4s
	sshr v7.4s, v0.4s, #31
	and v7.16b, v7.16b, v16.16b
	add v0.4s, v0.4s, v7.4s
	add v1.4s, v0.4s, v17.4s
	ushr v1.4s, v1.4s, #7
	mul v1.4s, v1.4s, v18.4s
	add v1.4s, v1.4s, v19.4s
	ushr v1.4s, v1.4s, #22
	sub v7.4s, v1.4s, v20.4s
	sshr v7.4s, v7.4s, #31
	and v1.16b, v1.16b, v7.16b
	str q1, [x0, #48]
	mls v0.4s, v1.4s, v21.4s
	sub v6.4s, v26.4s, v0.4s
	sshr v6.4s, v6.4s, #31
	and v6.16b, v6.16b, v16.16b
	sub v0.4s, v0.4s, v6.4s
	str q0, [x2, #48]
	add v2.4s, v0.4s, v27.4s
	umin v2.4s, v2.4s, v24.4s
	cmeq v2.4s, v2.4s, v24.4s
	orr v31.16b, v31.16b, v2.16b
	add x0, x0, #64
	add x1, x1, #64
	add x2, x2, #64
	sub x10, x10, #1
	cbnz x10, 23b
	umov w0, v31.s[0]
	umov w9, v31.s[1]
	orr w0, w0, w9
	umov w9, v31.s[2]
	orr w0, w0, w9
	umov w9, v31.s[3]
	orr w0, w0, w9
	add w0, w0, #1
21:
	ret
	.p2align 6

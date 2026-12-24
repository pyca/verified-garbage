// The functions of `src/internal/vg_mldsa_windows.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_windows:
	movz x6, #513, lsl #0
	movk x6, #2052, lsl #16
	movk x6, #8208, lsl #32
	movk x6, #32832, lsl #48
	dup v6.2d, x6
	movi v7.2d, #0
	movi v2.2d, #0
	movi v4.2d, #0
	add x5, x2, #256
	movz x8, #256, lsl #0
	movz x10, #256, lsl #0
20:
	ldp q0, q1, [x0, #0]
	ldp q3, q5, [x0, #32]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v3.8h, v3.8h, v5.8h
	uzp1 v1.16b, v0.16b, v3.16b
	uzp2 v3.16b, v0.16b, v3.16b
	sshr v3.16b, v3.16b, #7
	sub v16.16b, v3.16b, v1.16b
	add v2.16b, v2.16b, v3.16b
	add v0.16b, v1.16b, v3.16b
	ext v1.16b, v7.16b, v0.16b, #15
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #14
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #12
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #8
	add v0.16b, v0.16b, v1.16b
	add v4.16b, v4.16b, v0.16b
	str q4, [x5, #0]
	dup v4.16b, v4.b[15]
	ldp q0, q1, [x0, #64]
	ldp q3, q5, [x0, #96]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v3.8h, v3.8h, v5.8h
	uzp1 v1.16b, v0.16b, v3.16b
	uzp2 v3.16b, v0.16b, v3.16b
	sshr v3.16b, v3.16b, #7
	sub v17.16b, v3.16b, v1.16b
	add v2.16b, v2.16b, v3.16b
	add v0.16b, v1.16b, v3.16b
	ext v1.16b, v7.16b, v0.16b, #15
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #14
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #12
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #8
	add v0.16b, v0.16b, v1.16b
	add v4.16b, v4.16b, v0.16b
	str q4, [x5, #16]
	dup v4.16b, v4.b[15]
	ldp q0, q1, [x0, #128]
	ldp q3, q5, [x0, #160]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v3.8h, v3.8h, v5.8h
	uzp1 v1.16b, v0.16b, v3.16b
	uzp2 v3.16b, v0.16b, v3.16b
	sshr v3.16b, v3.16b, #7
	sub v18.16b, v3.16b, v1.16b
	add v2.16b, v2.16b, v3.16b
	add v0.16b, v1.16b, v3.16b
	ext v1.16b, v7.16b, v0.16b, #15
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #14
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #12
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #8
	add v0.16b, v0.16b, v1.16b
	add v4.16b, v4.16b, v0.16b
	str q4, [x5, #32]
	dup v4.16b, v4.b[15]
	ldp q0, q1, [x0, #192]
	ldp q3, q5, [x0, #224]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v3.8h, v3.8h, v5.8h
	uzp1 v1.16b, v0.16b, v3.16b
	uzp2 v3.16b, v0.16b, v3.16b
	sshr v3.16b, v3.16b, #7
	sub v19.16b, v3.16b, v1.16b
	add v2.16b, v2.16b, v3.16b
	add v0.16b, v1.16b, v3.16b
	ext v1.16b, v7.16b, v0.16b, #15
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #14
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #12
	add v0.16b, v0.16b, v1.16b
	ext v1.16b, v7.16b, v0.16b, #8
	add v0.16b, v0.16b, v1.16b
	add v4.16b, v4.16b, v0.16b
	str q4, [x5, #48]
	dup v4.16b, v4.b[15]
	and v16.16b, v16.16b, v6.16b
	and v17.16b, v17.16b, v6.16b
	and v18.16b, v18.16b, v6.16b
	and v19.16b, v19.16b, v6.16b
	uzp1 v0.16b, v16.16b, v17.16b
	uzp2 v1.16b, v16.16b, v17.16b
	add v16.16b, v0.16b, v1.16b
	uzp1 v0.16b, v18.16b, v19.16b
	uzp2 v1.16b, v18.16b, v19.16b
	add v18.16b, v0.16b, v1.16b
	uzp1 v0.16b, v16.16b, v18.16b
	uzp2 v1.16b, v16.16b, v18.16b
	add v16.16b, v0.16b, v1.16b
	uzp1 v0.16b, v16.16b, v16.16b
	uzp2 v1.16b, v16.16b, v16.16b
	add v16.16b, v0.16b, v1.16b
	umov x6, v16.d[0]
	cbz x6, 21f
22:
	rbit x7, x6
	clz x7, x7
	sub x9, x6, #1
	and x6, x6, x9
	ldr w9, [x0, x7, lsl #2]
	sub x7, x8, x7
	lsr x9, x9, #14
	and x9, x9, x10
	add x7, x7, x9
	str w7, [x1, #0]
	add x1, x1, #4
	cbnz x6, 22b
21:
	add x0, x0, #256
	add x5, x5, #64
	sub x8, x8, #64
	cbnz x8, 20b
	movz x6, #768, lsl #0
	str w6, [x1, #0]
	addv b2, v2.16b
	dup v2.16b, v2.b[0]
	dup v3.8h, w3
	dup v5.8h, w4
	add x5, x2, #256
	movz x8, #16, lsl #0
23:
	ldr q0, [x5, #0]
	sub v0.16b, v0.16b, v2.16b
	zip1 v1.16b, v0.16b, v7.16b
	zip2 v0.16b, v0.16b, v7.16b
	mov v4.16b, v3.16b
	mls v4.8h, v1.8h, v5.8h
	mov v6.16b, v3.16b
	mls v6.8h, v0.8h, v5.8h
	stp q4, q6, [x2, #0]
	add x2, x2, #32
	add x5, x5, #16
	sub x8, x8, #1
	cbnz x8, 23b
	ret
	.p2align 6

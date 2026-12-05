// The functions of `src/internal/vg_mldsa_usehint_pack.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_usehint_pack:
	add x4, x1, #0
	add x1, x0, #0
	add x0, x2, #0
	add w3, w3, #0
	movz w6, #65280, lsl #0
	movk w6, #3, lsl #16
	sub x6, x3, x6
	cbz x6, 20f
	movz x9, #1, lsl #0
	dup v16.4s, w9
	movz x9, #513, lsl #0
	movk x9, #1541, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #3597, lsl #48
	dup v17.2d, x9
	movz x9, #4625, lsl #0
	movk x9, #5653, lsl #16
	movk x9, #6681, lsl #32
	movk x9, #7709, lsl #48
	mov v17.d[1], x9
	movz x9, #22550, lsl #0
	movk x9, #22550, lsl #16
	dup v18.4s, w9
	movz x9, #771, lsl #0
	movk x9, #771, lsl #16
	dup v19.4s, w9
	movz x9, #43, lsl #0
	movk x9, #513, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #1541, lsl #48
	dup v20.2d, x9
	movz x9, #2055, lsl #0
	movk x9, #2569, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #3597, lsl #48
	mov v20.d[1], x9
	movz x9, #4111, lsl #0
	movk x9, #4625, lsl #16
	movk x9, #5139, lsl #32
	movk x9, #5653, lsl #48
	dup v21.2d, x9
	movz x9, #6167, lsl #0
	movk x9, #6681, lsl #16
	movk x9, #7195, lsl #32
	movk x9, #7709, lsl #48
	mov v21.d[1], x9
	movz x9, #8223, lsl #0
	movk x9, #8737, lsl #16
	movk x9, #9251, lsl #32
	movk x9, #9765, lsl #48
	dup v22.2d, x9
	movz x9, #10279, lsl #0
	movk x9, #10793, lsl #16
	movk x9, #43, lsl #32
	mov v22.d[1], x9
	movz x9, #256, lsl #0
	movk x9, #1026, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #2312, lsl #48
	dup v23.2d, x9
	movz x9, #3082, lsl #0
	movk x9, #3597, lsl #16
	movk x9, #4368, lsl #32
	movk x9, #5138, lsl #48
	mov v23.d[1], x9
	movz x9, #1541, lsl #0
	movk x9, #2312, lsl #16
	movk x9, #3082, lsl #32
	movk x9, #3597, lsl #48
	dup v24.2d, x9
	movz x9, #65535, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #65535, lsl #32
	movk x9, #65535, lsl #48
	mov v24.d[1], x9
	movz x11, #8, lsl #0
22:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	sub v0.4s, v0.4s, v16.4s
	sub v1.4s, v1.4s, v16.4s
	sub v2.4s, v2.4s, v16.4s
	sub v3.4s, v3.4s, v16.4s
	tbl v0.16b, {v0.16b, v1.16b}, v17.16b
	tbl v2.16b, {v2.16b, v3.16b}, v17.16b
	sqrdmulh v0.8h, v0.8h, v18.8h
	sqrdmulh v2.8h, v2.8h, v18.8h
	uzp2 v4.16b, v0.16b, v2.16b
	ldr q0, [x4, #0]
	ldr q1, [x4, #16]
	ldr q2, [x4, #32]
	ldr q3, [x4, #48]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v2.8h, v2.8h, v3.8h
	uzp1 v0.16b, v0.16b, v2.16b
	eor v4.16b, v4.16b, v0.16b
	add v4.16b, v4.16b, v19.16b
	ushr v4.16b, v4.16b, #1
	tbl v4.16b, {v20.16b, v21.16b, v22.16b}, v4.16b
	ushr v0.8h, v4.8h, #8
	sli v4.8h, v0.8h, #6
	ushr v0.4s, v4.4s, #16
	sli v4.4s, v0.4s, #12
	ldr q0, [x0, #64]
	ldr q1, [x0, #80]
	ldr q2, [x0, #96]
	ldr q3, [x0, #112]
	sub v0.4s, v0.4s, v16.4s
	sub v1.4s, v1.4s, v16.4s
	sub v2.4s, v2.4s, v16.4s
	sub v3.4s, v3.4s, v16.4s
	tbl v0.16b, {v0.16b, v1.16b}, v17.16b
	tbl v2.16b, {v2.16b, v3.16b}, v17.16b
	sqrdmulh v0.8h, v0.8h, v18.8h
	sqrdmulh v2.8h, v2.8h, v18.8h
	uzp2 v5.16b, v0.16b, v2.16b
	ldr q0, [x4, #64]
	ldr q1, [x4, #80]
	ldr q2, [x4, #96]
	ldr q3, [x4, #112]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v2.8h, v2.8h, v3.8h
	uzp1 v0.16b, v0.16b, v2.16b
	eor v5.16b, v5.16b, v0.16b
	add v5.16b, v5.16b, v19.16b
	ushr v5.16b, v5.16b, #1
	tbl v5.16b, {v20.16b, v21.16b, v22.16b}, v5.16b
	ushr v0.8h, v5.8h, #8
	sli v5.8h, v0.8h, #6
	ushr v0.4s, v5.4s, #16
	sli v5.4s, v0.4s, #12
	tbl v0.16b, {v4.16b, v5.16b}, v23.16b
	tbl v1.16b, {v5.16b}, v24.16b
	str q0, [x1, #0]
	umov x9, v1.d[0]
	str x9, [x1, #16]
	add x4, x4, #128
	add x0, x0, #128
	add x1, x1, #24
	sub x11, x11, #1
	cbnz x11, 22b
	b 21f
20:
	movz x9, #257, lsl #0
	dup v16.4s, w9
	movz x9, #513, lsl #0
	movk x9, #1541, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #3597, lsl #48
	dup v17.2d, x9
	movz x9, #4625, lsl #0
	movk x9, #5653, lsl #16
	movk x9, #6681, lsl #32
	movk x9, #7709, lsl #48
	mov v17.d[1], x9
	movz x9, #8200, lsl #0
	movk x9, #8200, lsl #16
	dup v18.4s, w9
	movz x9, #257, lsl #0
	movk x9, #257, lsl #16
	dup v19.4s, w9
	movz x11, #8, lsl #0
23:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	sub v0.4s, v0.4s, v16.4s
	sub v1.4s, v1.4s, v16.4s
	sub v2.4s, v2.4s, v16.4s
	sub v3.4s, v3.4s, v16.4s
	tbl v0.16b, {v0.16b, v1.16b}, v17.16b
	tbl v2.16b, {v2.16b, v3.16b}, v17.16b
	sqrdmulh v0.8h, v0.8h, v18.8h
	sqrdmulh v2.8h, v2.8h, v18.8h
	uzp2 v4.16b, v0.16b, v2.16b
	ldr q0, [x4, #0]
	ldr q1, [x4, #16]
	ldr q2, [x4, #32]
	ldr q3, [x4, #48]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v2.8h, v2.8h, v3.8h
	uzp1 v0.16b, v0.16b, v2.16b
	eor v4.16b, v4.16b, v0.16b
	add v4.16b, v4.16b, v19.16b
	ushr v4.16b, v4.16b, #1
	ldr q0, [x0, #64]
	ldr q1, [x0, #80]
	ldr q2, [x0, #96]
	ldr q3, [x0, #112]
	sub v0.4s, v0.4s, v16.4s
	sub v1.4s, v1.4s, v16.4s
	sub v2.4s, v2.4s, v16.4s
	sub v3.4s, v3.4s, v16.4s
	tbl v0.16b, {v0.16b, v1.16b}, v17.16b
	tbl v2.16b, {v2.16b, v3.16b}, v17.16b
	sqrdmulh v0.8h, v0.8h, v18.8h
	sqrdmulh v2.8h, v2.8h, v18.8h
	uzp2 v5.16b, v0.16b, v2.16b
	ldr q0, [x4, #64]
	ldr q1, [x4, #80]
	ldr q2, [x4, #96]
	ldr q3, [x4, #112]
	uzp1 v0.8h, v0.8h, v1.8h
	uzp1 v2.8h, v2.8h, v3.8h
	uzp1 v0.16b, v0.16b, v2.16b
	eor v5.16b, v5.16b, v0.16b
	add v5.16b, v5.16b, v19.16b
	ushr v5.16b, v5.16b, #1
	uzp1 v0.16b, v4.16b, v5.16b
	uzp2 v1.16b, v4.16b, v5.16b
	sli v0.16b, v1.16b, #4
	str q0, [x1, #0]
	add x4, x4, #128
	add x0, x0, #128
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 23b
21:
	ret
	.p2align 6

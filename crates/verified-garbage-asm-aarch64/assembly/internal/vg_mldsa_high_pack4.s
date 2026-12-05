// The functions of `src/internal/vg_mldsa_high_pack4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_high_pack4:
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
20:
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
	add v5.16b, v5.16b, v19.16b
	ushr v5.16b, v5.16b, #1
	uzp1 v0.16b, v4.16b, v5.16b
	uzp2 v1.16b, v4.16b, v5.16b
	sli v0.16b, v1.16b, #4
	str q0, [x1, #0]
	add x0, x0, #128
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

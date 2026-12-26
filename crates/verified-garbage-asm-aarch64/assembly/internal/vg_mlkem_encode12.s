// The functions of `src/internal/vg_mlkem_encode12.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_encode12:
	movz x9, #256, lsl #0
	movk x9, #1026, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #2312, lsl #48
	dup v20.2d, x9
	movz x9, #3082, lsl #0
	movk x9, #3597, lsl #16
	movk x9, #4368, lsl #32
	movk x9, #5138, lsl #48
	mov v20.d[1], x9
	movz x9, #3082, lsl #0
	movk x9, #3597, lsl #16
	movk x9, #4368, lsl #32
	movk x9, #5138, lsl #48
	dup v21.2d, x9
	movz x9, #5653, lsl #0
	movk x9, #6424, lsl #16
	movk x9, #7194, lsl #32
	movk x9, #7709, lsl #48
	mov v21.d[1], x9
	movz x9, #20159, lsl #0
	movk x9, #20159, lsl #16
	movk x9, #20159, lsl #32
	movk x9, #20159, lsl #48
	dup v16.2d, x9
	movz x9, #3329, lsl #0
	movk x9, #3329, lsl #16
	movk x9, #3329, lsl #32
	movk x9, #3329, lsl #48
	dup v17.2d, x9
	movz x11, #8, lsl #0
20:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	ldr q2, [x0, #32]
	ldr q3, [x0, #48]
	sqrdmulh v4.8h, v0.8h, v16.8h
	sshr v4.8h, v4.8h, #11
	mls v0.8h, v4.8h, v17.8h
	sqrdmulh v5.8h, v1.8h, v16.8h
	sshr v5.8h, v5.8h, #11
	mls v1.8h, v5.8h, v17.8h
	sqrdmulh v6.8h, v2.8h, v16.8h
	sshr v6.8h, v6.8h, #11
	mls v2.8h, v6.8h, v17.8h
	sqrdmulh v7.8h, v3.8h, v16.8h
	sshr v7.8h, v7.8h, #11
	mls v3.8h, v7.8h, v17.8h
	ushr v4.4s, v0.4s, #16
	ushr v5.4s, v1.4s, #16
	ushr v6.4s, v2.4s, #16
	ushr v7.4s, v3.4s, #16
	sli v0.4s, v4.4s, #12
	sli v1.4s, v5.4s, #12
	sli v2.4s, v6.4s, #12
	sli v3.4s, v7.4s, #12
	tbl v4.16b, {v0.16b, v1.16b}, v20.16b
	tbl v5.16b, {v0.16b, v1.16b}, v21.16b
	tbl v6.16b, {v2.16b, v3.16b}, v20.16b
	tbl v7.16b, {v2.16b, v3.16b}, v21.16b
	str q4, [x1, #0]
	add x9, x1, #8
	str q5, [x9, #0]
	add x9, x1, #24
	str q6, [x9, #0]
	str q7, [x1, #32]
	add x0, x0, #64
	add x1, x1, #48
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

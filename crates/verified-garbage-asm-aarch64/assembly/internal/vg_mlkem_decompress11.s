// The functions of `src/internal/vg_mlkem_decompress11.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_decompress11:
	movz x9, #32752, lsl #0
	movk x9, #32752, lsl #16
	movk x9, #32752, lsl #32
	movk x9, #32752, lsl #48
	dup v17.2d, x9
	movz x9, #3329, lsl #0
	movk x9, #3329, lsl #16
	movk x9, #3329, lsl #32
	movk x9, #3329, lsl #48
	dup v18.2d, x9
	movz x9, #0, lsl #0
	movk x9, #32, lsl #16
	movk x9, #4, lsl #48
	dup v16.2d, x9
	movz x9, #32768, lsl #0
	movk x9, #16, lsl #48
	mov v16.d[1], x9
	movz x9, #0, lsl #0
	movk x9, #2, lsl #16
	movk x9, #16384, lsl #32
	dup v19.2d, x9
	movz x9, #0, lsl #0
	movk x9, #8, lsl #16
	movk x9, #1, lsl #48
	mov v19.d[1], x9
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #513, lsl #32
	movk x9, #65283, lsl #48
	dup v20.2d, x9
	movz x9, #770, lsl #0
	movk x9, #65284, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #65286, lsl #48
	mov v20.d[1], x9
	movz x9, #1541, lsl #0
	movk x9, #65287, lsl #16
	movk x9, #1798, lsl #32
	movk x9, #65288, lsl #48
	dup v21.2d, x9
	movz x9, #2312, lsl #0
	movk x9, #65290, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #65291, lsl #48
	mov v21.d[1], x9
	movz x9, #1541, lsl #0
	movk x9, #65287, lsl #16
	movk x9, #1798, lsl #32
	movk x9, #65288, lsl #48
	dup v22.2d, x9
	movz x9, #2055, lsl #0
	movk x9, #65289, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #65291, lsl #48
	mov v22.d[1], x9
	movz x9, #2826, lsl #0
	movk x9, #65292, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #65293, lsl #48
	dup v23.2d, x9
	movz x9, #3597, lsl #0
	movk x9, #65295, lsl #16
	movk x9, #3854, lsl #32
	movk x9, #65296, lsl #48
	mov v23.d[1], x9
	movz x11, #16, lsl #0
20:
	ldr q4, [x0, #0]
	add x9, x0, #6
	ldr q5, [x9, #0]
	tbl v0.16b, {v4.16b}, v20.16b
	tbl v2.16b, {v4.16b}, v21.16b
	mul v0.4s, v0.4s, v16.4s
	mul v2.4s, v2.4s, v19.4s
	uzp2 v0.8h, v0.8h, v2.8h
	ushr v0.8h, v0.8h, #1
	and v0.16b, v0.16b, v17.16b
	tbl v1.16b, {v5.16b}, v22.16b
	tbl v2.16b, {v5.16b}, v23.16b
	mul v1.4s, v1.4s, v16.4s
	mul v2.4s, v2.4s, v19.4s
	uzp2 v1.8h, v1.8h, v2.8h
	ushr v1.8h, v1.8h, #1
	and v1.16b, v1.16b, v17.16b
	sqrdmulh v0.8h, v0.8h, v18.8h
	sqrdmulh v1.8h, v1.8h, v18.8h
	str q0, [x1, #0]
	str q1, [x1, #16]
	add x0, x0, #22
	add x1, x1, #32
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

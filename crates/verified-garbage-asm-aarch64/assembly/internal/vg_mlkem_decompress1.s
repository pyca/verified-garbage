// The functions of `src/internal/vg_mlkem_decompress1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_decompress1:
	movz x9, #16384, lsl #0
	movk x9, #16384, lsl #16
	movk x9, #16384, lsl #32
	movk x9, #16384, lsl #48
	dup v17.2d, x9
	movz x9, #3329, lsl #0
	movk x9, #3329, lsl #16
	movk x9, #3329, lsl #32
	movk x9, #3329, lsl #48
	dup v18.2d, x9
	movz x9, #32768, lsl #0
	movk x9, #16384, lsl #16
	movk x9, #8192, lsl #32
	movk x9, #4096, lsl #48
	dup v16.2d, x9
	movz x9, #2048, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #512, lsl #32
	movk x9, #256, lsl #48
	mov v16.d[1], x9
	movz x9, #256, lsl #0
	movk x9, #256, lsl #16
	movk x9, #256, lsl #32
	movk x9, #256, lsl #48
	dup v20.2d, x9
	movz x9, #513, lsl #0
	movk x9, #513, lsl #16
	movk x9, #513, lsl #32
	movk x9, #513, lsl #48
	dup v21.2d, x9
	movz x9, #770, lsl #0
	movk x9, #770, lsl #16
	movk x9, #770, lsl #32
	movk x9, #770, lsl #48
	dup v22.2d, x9
	movz x9, #1027, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #1027, lsl #48
	dup v23.2d, x9
	movz x11, #8, lsl #0
20:
	ldr w9, [x0, #0]
	dup v4.4s, w9
	tbl v0.16b, {v4.16b}, v20.16b
	mul v0.8h, v0.8h, v16.8h
	ushr v0.8h, v0.8h, #1
	and v0.16b, v0.16b, v17.16b
	tbl v1.16b, {v4.16b}, v21.16b
	mul v1.8h, v1.8h, v16.8h
	ushr v1.8h, v1.8h, #1
	and v1.16b, v1.16b, v17.16b
	tbl v2.16b, {v4.16b}, v22.16b
	mul v2.8h, v2.8h, v16.8h
	ushr v2.8h, v2.8h, #1
	and v2.16b, v2.16b, v17.16b
	tbl v3.16b, {v4.16b}, v23.16b
	mul v3.8h, v3.8h, v16.8h
	ushr v3.8h, v3.8h, #1
	and v3.16b, v3.16b, v17.16b
	sqrdmulh v0.8h, v0.8h, v18.8h
	sqrdmulh v1.8h, v1.8h, v18.8h
	sqrdmulh v2.8h, v2.8h, v18.8h
	sqrdmulh v3.8h, v3.8h, v18.8h
	str q0, [x1, #0]
	str q1, [x1, #16]
	str q2, [x1, #32]
	str q3, [x1, #48]
	add x0, x0, #4
	add x1, x1, #64
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

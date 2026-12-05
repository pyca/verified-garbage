// The functions of `src/internal/vg_mldsa_unpack_t1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_unpack_t1:
	movz x9, #256, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #513, lsl #32
	movk x9, #65535, lsl #48
	dup v5.2d, x9
	movz x9, #770, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #65535, lsl #48
	mov v5.d[1], x9
	movz x9, #1541, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #1798, lsl #32
	movk x9, #65535, lsl #48
	dup v6.2d, x9
	movz x9, #2055, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #2312, lsl #32
	movk x9, #65535, lsl #48
	mov v6.d[1], x9
	movz x9, #2826, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #65535, lsl #48
	dup v7.2d, x9
	movz x9, #3340, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #3597, lsl #32
	movk x9, #65535, lsl #48
	mov v7.d[1], x9
	movz x9, #3083, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #3340, lsl #32
	movk x9, #65535, lsl #48
	dup v16.2d, x9
	movz x9, #3597, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #3854, lsl #32
	movk x9, #65535, lsl #48
	mov v16.d[1], x9
	movz x9, #8192, lsl #0
	dup v18.4s, w9
	movz x9, #2048, lsl #0
	mov v18.s[1], w9
	movz x9, #512, lsl #0
	mov v18.s[2], w9
	movz x9, #128, lsl #0
	mov v18.s[3], w9
	movz x9, #57344, lsl #0
	movk x9, #127, lsl #16
	dup v17.4s, w9
	movz x11, #16, lsl #0
20:
	ldr q0, [x0, #0]
	add x9, x0, #4
	ldr q1, [x9, #0]
	tbl v4.16b, {v0.16b}, v5.16b
	mul v4.4s, v4.4s, v18.4s
	and v4.16b, v4.16b, v17.16b
	str q4, [x1, #0]
	tbl v4.16b, {v0.16b}, v6.16b
	mul v4.4s, v4.4s, v18.4s
	and v4.16b, v4.16b, v17.16b
	str q4, [x1, #16]
	tbl v4.16b, {v0.16b}, v7.16b
	mul v4.4s, v4.4s, v18.4s
	and v4.16b, v4.16b, v17.16b
	str q4, [x1, #32]
	tbl v4.16b, {v1.16b}, v16.16b
	mul v4.4s, v4.4s, v18.4s
	and v4.16b, v4.16b, v17.16b
	str q4, [x1, #48]
	add x0, x0, #20
	add x1, x1, #64
	sub x11, x11, #1
	cbnz x11, 20b
	ret
	.p2align 6

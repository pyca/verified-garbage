// The functions of `src/internal/vg_mldsa_rej_ntt_parse.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_parse:
	movz x6, #256, lsl #0
	movk x6, #65282, lsl #16
	movk x6, #1027, lsl #32
	movk x6, #65285, lsl #48
	movz x7, #1798, lsl #0
	movk x7, #65288, lsl #16
	movk x7, #2569, lsl #32
	movk x7, #65291, lsl #48
	dup v3.2d, x6
	mov v3.d[1], x7
	movz x10, #65535, lsl #0
	movk x10, #127, lsl #16
	dup v4.4s, w10
	dup v5.4s, w9
	movz x12, #1, lsl #0
	movk x12, #1, lsl #32
	movz x17, #4, lsl #0
	movz x0, #0, lsl #0
	movz x17, #16, lsl #0
	subs x16, x4, x17
	csel x16, x5, x0, hs
	subs x16, x16, x17
	csel x16, x17, x0, hs
	cbz x16, 20f
21:
	dup v20.2d, x12
	add x6, x2, #0
	ldr q0, [x6, #0]
	tbl v16.16b, {v0.16b}, v3.16b
	and v16.16b, v16.16b, v4.16b
	sub v2.4s, v16.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	add x6, x2, #12
	ldr q0, [x6, #0]
	tbl v17.16b, {v0.16b}, v3.16b
	and v17.16b, v17.16b, v4.16b
	sub v2.4s, v17.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	add x6, x2, #24
	ldr q0, [x6, #0]
	tbl v18.16b, {v0.16b}, v3.16b
	and v18.16b, v18.16b, v4.16b
	sub v2.4s, v18.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	add x6, x2, #36
	ldr q0, [x6, #0]
	tbl v19.16b, {v0.16b}, v3.16b
	and v19.16b, v19.16b, v4.16b
	sub v2.4s, v19.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	and v20.16b, v20.16b, v2.16b
	umov x6, v20.d[0]
	umov x7, v20.d[1]
	and x6, x6, x7
	eor x6, x6, x12
	cbz x6, 22f
	umov w11, v16.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v16.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v16.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v16.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v17.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v18.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v19.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	b 23f
22:
	str q16, [x3, #0]
	str q17, [x3, #16]
	str q18, [x3, #32]
	str q19, [x3, #48]
	add x3, x3, #64
	sub x4, x4, #16
23:
	add x2, x2, #48
	sub x5, x5, #16
	subs x16, x4, x17
	csel x16, x5, x0, hs
	subs x16, x16, x17
	csel x16, x17, x0, hs
	cbnz x16, 21b
20:
	movz x6, #256, lsl #0
	movk x6, #65282, lsl #16
	movk x6, #1027, lsl #32
	movk x6, #65285, lsl #48
	movz x7, #1798, lsl #0
	movk x7, #65288, lsl #16
	movk x7, #2569, lsl #32
	movk x7, #65291, lsl #48
	dup v3.2d, x6
	mov v3.d[1], x7
	movz x10, #65535, lsl #0
	movk x10, #127, lsl #16
	dup v4.4s, w10
	dup v5.4s, w9
	movz x12, #1, lsl #0
	movk x12, #1, lsl #32
	movz x17, #4, lsl #0
	movz x0, #0, lsl #0
	subs x16, x4, x17
	csel x16, x5, x0, hs
	cbz x16, 24f
25:
	ldr q0, [x2, #0]
	tbl v1.16b, {v0.16b}, v3.16b
	and v1.16b, v1.16b, v4.16b
	sub v2.4s, v1.4s, v5.4s
	ushr v2.4s, v2.4s, #31
	umov x6, v2.d[0]
	umov x7, v2.d[1]
	and x6, x6, x7
	eor x6, x6, x12
	cbz x6, 26f
	umov w11, v1.s[0]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v1.s[1]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v1.s[2]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	umov w11, v1.s[3]
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	b 27f
26:
	str q1, [x3, #0]
	add x3, x3, #16
	sub x4, x4, #4
27:
	add x2, x2, #12
	sub x5, x5, #4
	subs x16, x4, x17
	csel x16, x5, x0, hs
	cbnz x16, 25b
24:
	mul x16, x4, x5
	cbz x16, 28f
29:
	ldr w11, [x2, #0]
	and x11, x11, x10
	add x2, x2, #3
	sub x5, x5, #1
	sub x13, x11, x9
	lsr x14, x13, #63
	str w11, [x3, #0]
	lsl x15, x14, #2
	add x3, x3, x15
	sub x4, x4, x14
	mul x16, x4, x5
	cbnz x16, 29b
28:
	ret
	.p2align 6

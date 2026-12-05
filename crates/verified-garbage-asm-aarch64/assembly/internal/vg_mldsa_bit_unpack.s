// The functions of `src/internal/vg_mldsa_bit_unpack.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_unpack:
	movz x13, #57345, lsl #0
	movk x13, #127, lsl #16
	sub x9, x1, #96
	cbz x9, 20f
	sub x9, x1, #128
	cbz x9, 22f
	sub x9, x1, #416
	cbz x9, 24f
	sub x9, x1, #576
	cbz x9, 26f
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #770, lsl #32
	movk x9, #65284, lsl #48
	dup v16.2d, x9
	movz x9, #1541, lsl #0
	movk x9, #65287, lsl #16
	movk x9, #2055, lsl #32
	movk x9, #65289, lsl #48
	mov v16.d[1], x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2312, lsl #32
	movk x9, #65290, lsl #48
	dup v17.2d, x9
	movz x9, #3083, lsl #0
	movk x9, #65293, lsl #16
	movk x9, #3597, lsl #32
	movk x9, #65295, lsl #48
	mov v17.d[1], x9
	movz x9, #4096, lsl #0
	dup v22.4s, w9
	movz x9, #256, lsl #0
	mov v22.s[1], w9
	movz x9, #4096, lsl #0
	mov v22.s[2], w9
	movz x9, #256, lsl #0
	mov v22.s[3], w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v20.4s, w9
	movz x9, #0, lsl #0
	movk x9, #8, lsl #16
	dup v21.4s, w9
	movz x11, #16, lsl #0
28:
	add x9, x0, #0
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #12
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #0]
	add x9, x0, #10
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #12
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #16]
	add x9, x0, #20
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #12
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #32]
	add x9, x0, #24
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v17.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #12
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #48]
	add x0, x0, #40
	add x4, x4, #64
	sub x11, x11, #1
	cbnz x11, 28b
	b 27f
26:
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #770, lsl #32
	movk x9, #65284, lsl #48
	dup v16.2d, x9
	movz x9, #1284, lsl #0
	movk x9, #65286, lsl #16
	movk x9, #1798, lsl #32
	movk x9, #65288, lsl #48
	mov v16.d[1], x9
	movz x9, #2055, lsl #0
	movk x9, #65289, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #65291, lsl #48
	dup v17.2d, x9
	movz x9, #3083, lsl #0
	movk x9, #65293, lsl #16
	movk x9, #3597, lsl #32
	movk x9, #65295, lsl #48
	mov v17.d[1], x9
	movz x9, #16384, lsl #0
	dup v22.4s, w9
	movz x9, #4096, lsl #0
	mov v22.s[1], w9
	movz x9, #1024, lsl #0
	mov v22.s[2], w9
	movz x9, #256, lsl #0
	mov v22.s[3], w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v20.4s, w9
	movz x9, #0, lsl #0
	movk x9, #2, lsl #16
	dup v21.4s, w9
	movz x11, #16, lsl #0
29:
	add x9, x0, #0
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #14
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #0]
	add x9, x0, #9
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #14
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #16]
	add x9, x0, #18
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #14
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #32]
	add x9, x0, #20
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v17.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #14
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #48]
	add x0, x0, #36
	add x4, x4, #64
	sub x11, x11, #1
	cbnz x11, 29b
27:
	b 25f
24:
	movz x9, #256, lsl #0
	movk x9, #65282, lsl #16
	movk x9, #513, lsl #32
	movk x9, #65283, lsl #48
	dup v16.2d, x9
	movz x9, #1027, lsl #0
	movk x9, #65285, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #65286, lsl #48
	mov v16.d[1], x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2312, lsl #32
	movk x9, #65290, lsl #48
	dup v17.2d, x9
	movz x9, #2569, lsl #0
	movk x9, #65291, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #65293, lsl #48
	mov v17.d[1], x9
	movz x9, #1027, lsl #0
	movk x9, #65285, lsl #16
	movk x9, #1284, lsl #32
	movk x9, #65286, lsl #48
	dup v18.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #65288, lsl #16
	movk x9, #2055, lsl #32
	movk x9, #65289, lsl #48
	mov v18.d[1], x9
	movz x9, #2569, lsl #0
	movk x9, #65291, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #65293, lsl #48
	dup v19.2d, x9
	movz x9, #3340, lsl #0
	movk x9, #65294, lsl #16
	movk x9, #3854, lsl #32
	movk x9, #65535, lsl #48
	mov v19.d[1], x9
	movz x9, #0, lsl #0
	movk x9, #8, lsl #16
	dup v22.4s, w9
	movz x9, #16384, lsl #0
	mov v22.s[1], w9
	movz x9, #0, lsl #0
	movk x9, #2, lsl #16
	mov v22.s[2], w9
	movz x9, #4096, lsl #0
	mov v22.s[3], w9
	movz x9, #32768, lsl #0
	dup v23.4s, w9
	movz x9, #0, lsl #0
	movk x9, #4, lsl #16
	mov v23.s[1], w9
	movz x9, #8192, lsl #0
	mov v23.s[2], w9
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	mov v23.s[3], w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v20.4s, w9
	movz x9, #4096, lsl #0
	dup v21.4s, w9
	movz x11, #16, lsl #0
210:
	add x9, x0, #0
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v16.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #19
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #0]
	add x9, x0, #0
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v17.16b
	mul v4.4s, v4.4s, v23.4s
	ushr v4.4s, v4.4s, #19
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #16]
	add x9, x0, #10
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v18.16b
	mul v4.4s, v4.4s, v22.4s
	ushr v4.4s, v4.4s, #19
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #32]
	add x9, x0, #10
	ldr q0, [x9, #0]
	tbl v4.16b, {v0.16b}, v19.16b
	mul v4.4s, v4.4s, v23.4s
	ushr v4.4s, v4.4s, #19
	sub v4.4s, v21.4s, v4.4s
	add v5.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v5.4s
	str q4, [x4, #48]
	add x0, x0, #26
	add x4, x4, #64
	sub x11, x11, #1
	cbnz x11, 210b
25:
	b 23f
22:
	movz x12, #4, lsl #0
	movz x15, #15, lsl #0
	movz x11, #128, lsl #0
211:
	movz x9, #0, lsl #0
	ldrb w10, [x0, #0]
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #4
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #0]
	and x10, x9, x15
	lsr x9, x9, #4
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #4]
	add x0, x0, #1
	add x4, x4, #8
	sub x11, x11, #1
	cbnz x11, 211b
23:
	b 21f
20:
	movz x12, #2, lsl #0
	movz x15, #7, lsl #0
	movz x11, #32, lsl #0
212:
	movz x9, #0, lsl #0
	ldrb w10, [x0, #0]
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #0]
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #4]
	ldrb w10, [x0, #1]
	lsl x10, x10, #2
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #8]
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #12]
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #16]
	ldrb w10, [x0, #2]
	lsl x10, x10, #1
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #20]
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #24]
	and x10, x9, x15
	lsr x9, x9, #3
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #28]
	add x0, x0, #3
	add x4, x4, #32
	sub x11, x11, #1
	cbnz x11, 212b
21:
	ret
	.p2align 6

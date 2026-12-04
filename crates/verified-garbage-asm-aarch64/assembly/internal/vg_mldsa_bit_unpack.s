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
	movz x9, #2826, lsl #0
	movk x9, #65292, lsl #16
	movk x9, #3340, lsl #32
	movk x9, #65294, lsl #48
	dup v17.2d, x9
	movz x9, #4111, lsl #0
	movk x9, #65297, lsl #16
	movk x9, #4625, lsl #32
	movk x9, #65299, lsl #48
	mov v17.d[1], x9
	movz x9, #5396, lsl #0
	movk x9, #65302, lsl #16
	movk x9, #5910, lsl #32
	movk x9, #65304, lsl #48
	dup v18.2d, x9
	movz x9, #6681, lsl #0
	movk x9, #65307, lsl #16
	movk x9, #7195, lsl #32
	movk x9, #65309, lsl #48
	mov v18.d[1], x9
	movz x9, #7966, lsl #0
	movk x9, #65320, lsl #16
	movk x9, #10536, lsl #32
	movk x9, #65322, lsl #48
	dup v19.2d, x9
	movz x9, #11307, lsl #0
	movk x9, #65325, lsl #16
	movk x9, #11821, lsl #32
	movk x9, #65327, lsl #48
	mov v19.d[1], x9
	movz x9, #16, lsl #0
	dup v23.4s, w9
	movz x9, #1, lsl #0
	mov v23.s[1], w9
	movz x9, #16, lsl #0
	mov v23.s[2], w9
	movz x9, #1, lsl #0
	mov v23.s[3], w9
	movz x9, #65535, lsl #0
	movk x9, #15, lsl #16
	dup v22.4s, w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v20.4s, w9
	movz x9, #0, lsl #0
	movk x9, #8, lsl #16
	dup v21.4s, w9
	movz x11, #16, lsl #0
28:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	add x9, x0, #24
	ldr q2, [x9, #0]
	tbl v4.16b, {v0.16b, v1.16b, v2.16b}, v16.16b
	mul v4.4s, v4.4s, v23.4s
	ushr v4.4s, v4.4s, #4
	and v4.16b, v4.16b, v22.16b
	sub v4.4s, v21.4s, v4.4s
	add v24.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v24.4s
	str q4, [x4, #0]
	tbl v5.16b, {v0.16b, v1.16b, v2.16b}, v17.16b
	mul v5.4s, v5.4s, v23.4s
	ushr v5.4s, v5.4s, #4
	and v5.16b, v5.16b, v22.16b
	sub v5.4s, v21.4s, v5.4s
	add v24.4s, v5.4s, v20.4s
	umin v5.4s, v5.4s, v24.4s
	str q5, [x4, #16]
	tbl v6.16b, {v0.16b, v1.16b, v2.16b}, v18.16b
	mul v6.4s, v6.4s, v23.4s
	ushr v6.4s, v6.4s, #4
	and v6.16b, v6.16b, v22.16b
	sub v6.4s, v21.4s, v6.4s
	add v24.4s, v6.4s, v20.4s
	umin v6.4s, v6.4s, v24.4s
	str q6, [x4, #32]
	tbl v7.16b, {v0.16b, v1.16b, v2.16b}, v19.16b
	mul v7.4s, v7.4s, v23.4s
	ushr v7.4s, v7.4s, #4
	and v7.16b, v7.16b, v22.16b
	sub v7.4s, v21.4s, v7.4s
	add v24.4s, v7.4s, v20.4s
	umin v7.4s, v7.4s, v24.4s
	str q7, [x4, #48]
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
	movz x9, #2569, lsl #0
	movk x9, #65291, lsl #16
	movk x9, #3083, lsl #32
	movk x9, #65293, lsl #48
	dup v17.2d, x9
	movz x9, #3597, lsl #0
	movk x9, #65295, lsl #16
	movk x9, #4111, lsl #32
	movk x9, #65297, lsl #48
	mov v17.d[1], x9
	movz x9, #4882, lsl #0
	movk x9, #65300, lsl #16
	movk x9, #5396, lsl #32
	movk x9, #65302, lsl #48
	dup v18.2d, x9
	movz x9, #5910, lsl #0
	movk x9, #65304, lsl #16
	movk x9, #6424, lsl #32
	movk x9, #65306, lsl #48
	mov v18.d[1], x9
	movz x9, #7195, lsl #0
	movk x9, #65309, lsl #16
	movk x9, #7709, lsl #32
	movk x9, #65311, lsl #48
	dup v19.2d, x9
	movz x9, #11295, lsl #0
	movk x9, #65325, lsl #16
	movk x9, #11821, lsl #32
	movk x9, #65327, lsl #48
	mov v19.d[1], x9
	movz x9, #64, lsl #0
	dup v23.4s, w9
	movz x9, #16, lsl #0
	mov v23.s[1], w9
	movz x9, #4, lsl #0
	mov v23.s[2], w9
	movz x9, #1, lsl #0
	mov v23.s[3], w9
	movz x9, #65535, lsl #0
	movk x9, #3, lsl #16
	dup v22.4s, w9
	movz x9, #57345, lsl #0
	movk x9, #127, lsl #16
	dup v20.4s, w9
	movz x9, #0, lsl #0
	movk x9, #2, lsl #16
	dup v21.4s, w9
	movz x11, #16, lsl #0
29:
	ldr q0, [x0, #0]
	ldr q1, [x0, #16]
	add x9, x0, #20
	ldr q2, [x9, #0]
	tbl v4.16b, {v0.16b, v1.16b, v2.16b}, v16.16b
	mul v4.4s, v4.4s, v23.4s
	ushr v4.4s, v4.4s, #6
	and v4.16b, v4.16b, v22.16b
	sub v4.4s, v21.4s, v4.4s
	add v24.4s, v4.4s, v20.4s
	umin v4.4s, v4.4s, v24.4s
	str q4, [x4, #0]
	tbl v5.16b, {v0.16b, v1.16b, v2.16b}, v17.16b
	mul v5.4s, v5.4s, v23.4s
	ushr v5.4s, v5.4s, #6
	and v5.16b, v5.16b, v22.16b
	sub v5.4s, v21.4s, v5.4s
	add v24.4s, v5.4s, v20.4s
	umin v5.4s, v5.4s, v24.4s
	str q5, [x4, #16]
	tbl v6.16b, {v0.16b, v1.16b, v2.16b}, v18.16b
	mul v6.4s, v6.4s, v23.4s
	ushr v6.4s, v6.4s, #6
	and v6.16b, v6.16b, v22.16b
	sub v6.4s, v21.4s, v6.4s
	add v24.4s, v6.4s, v20.4s
	umin v6.4s, v6.4s, v24.4s
	str q6, [x4, #32]
	tbl v7.16b, {v0.16b, v1.16b, v2.16b}, v19.16b
	mul v7.4s, v7.4s, v23.4s
	ushr v7.4s, v7.4s, #6
	and v7.16b, v7.16b, v22.16b
	sub v7.4s, v21.4s, v7.4s
	add v24.4s, v7.4s, v20.4s
	umin v7.4s, v7.4s, v24.4s
	str q7, [x4, #48]
	add x0, x0, #36
	add x4, x4, #64
	sub x11, x11, #1
	cbnz x11, 29b
27:
	b 25f
24:
	movz x12, #4096, lsl #0
	movz x15, #8191, lsl #0
	movz x11, #32, lsl #0
210:
	movz x9, #0, lsl #0
	ldrb w10, [x0, #0]
	add x9, x9, x10
	ldrb w10, [x0, #1]
	lsl x10, x10, #8
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #0]
	ldrb w10, [x0, #2]
	lsl x10, x10, #3
	add x9, x9, x10
	ldrb w10, [x0, #3]
	lsl x10, x10, #11
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #4]
	ldrb w10, [x0, #4]
	lsl x10, x10, #6
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #8]
	ldrb w10, [x0, #5]
	lsl x10, x10, #1
	add x9, x9, x10
	ldrb w10, [x0, #6]
	lsl x10, x10, #9
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #12]
	ldrb w10, [x0, #7]
	lsl x10, x10, #4
	add x9, x9, x10
	ldrb w10, [x0, #8]
	lsl x10, x10, #12
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #16]
	ldrb w10, [x0, #9]
	lsl x10, x10, #7
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #20]
	ldrb w10, [x0, #10]
	lsl x10, x10, #2
	add x9, x9, x10
	ldrb w10, [x0, #11]
	lsl x10, x10, #10
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #24]
	ldrb w10, [x0, #12]
	lsl x10, x10, #5
	add x9, x9, x10
	and x10, x9, x15
	lsr x9, x9, #13
	sub x10, x12, x10
	lsr x14, x10, #63
	madd x10, x14, x13, x10
	str w10, [x4, #28]
	add x0, x0, #13
	add x4, x4, #32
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

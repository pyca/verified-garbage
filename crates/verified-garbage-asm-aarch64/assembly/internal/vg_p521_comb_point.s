// The functions of `src/internal/vg_p521_comb_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_point:
	umov x17, v30.d[0]
	lsl x10, x17, #3
	sub x10, x0, x10
	add x10, x10, #2552
	ldp x10, x11, [x10, #0]
	movz x16, #0, lsl #0
	sub x16, x16, x17
	and x16, x16, #0x3
	lsl x12, x16, #7
	lsl x13, x16, #4
	add x12, x12, x13
	add x27, x0, x12
	add x27, x27, #1080
	str q0, [x27, #0]
	str q1, [x27, #16]
	str q2, [x27, #32]
	str q3, [x27, #48]
	str q4, [x27, #64]
	str q5, [x27, #80]
	str q6, [x27, #96]
	str q7, [x27, #112]
	str q16, [x27, #128]
	ldp x1, x2, [x27, #72]
	ldp x3, x4, [x27, #88]
	ldp x5, x6, [x27, #104]
	ldp x7, x8, [x27, #120]
	ldr x9, [x27, #136]
	movn x22, #1, lsl #0
	movk x22, #1023, lsl #48
	movn x23, #0, lsl #0
	movk x23, #1023, lsl #48
	lsr x10, x10, #7
	movz x12, #0, lsl #0
	subs x10, x12, x10
	sub x12, x22, x1
	csel x1, x1, x12, hs
	sub x12, x23, x2
	csel x2, x2, x12, hs
	sub x12, x23, x3
	csel x3, x3, x12, hs
	sub x12, x23, x4
	csel x4, x4, x12, hs
	sub x12, x23, x5
	csel x5, x5, x12, hs
	sub x12, x23, x6
	csel x6, x6, x12, hs
	sub x12, x23, x7
	csel x7, x7, x12, hs
	sub x12, x23, x8
	csel x8, x8, x12, hs
	sub x12, x23, x9
	csel x9, x9, x12, hs
	stp x1, x2, [x27, #72]
	stp x3, x4, [x27, #88]
	stp x5, x6, [x27, #104]
	stp x7, x8, [x27, #120]
	str x9, [x27, #136]
	sub x17, x17, #1
	mov v30.d[0], x17
	movz x16, #0, lsl #0
	sub x16, x16, x17
	and x16, x16, #0x3
	movz x17, #9216, lsl #0
	mul x16, x16, x17
	adrp x17, {VG_P521_COMB}
	add x17, x17, {VG_P521_COMB}
	add x16, x16, x17
	and x11, x11, #0x3f
	movz x17, #1, lsl #0
	dup v24.2d, x11
	dup v20.2d, x17
	movi v19.2d, #0
	cmeq v18.2d, v19.2d, v24.2d
	mov v19.16b, v20.16b
	ldr q0, [x16, #0]
	and v0.16b, v0.16b, v18.16b
	ldr q1, [x16, #16]
	and v1.16b, v1.16b, v18.16b
	ldr q2, [x16, #32]
	and v2.16b, v2.16b, v18.16b
	ldr q3, [x16, #48]
	and v3.16b, v3.16b, v18.16b
	ldr q4, [x16, #64]
	and v4.16b, v4.16b, v18.16b
	ldr q5, [x16, #80]
	and v5.16b, v5.16b, v18.16b
	ldr q6, [x16, #96]
	and v6.16b, v6.16b, v18.16b
	ldr q7, [x16, #112]
	and v7.16b, v7.16b, v18.16b
	ldr q16, [x16, #128]
	and v16.16b, v16.16b, v18.16b
	add x16, x16, #144
	mov v29.d[1], x16
	ret
	.p2align 6

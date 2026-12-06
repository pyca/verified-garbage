// The functions of `src/internal/vg_p521_ecdh_digit58.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_ecdh_digit58:
	umov x14, v30.d[0]
	umov x15, v30.d[1]
	add x27, x0, #1080
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsr x10, x9, #59
	extr x9, x9, x8, #59
	extr x8, x8, x7, #59
	extr x7, x7, x6, #59
	extr x6, x6, x5, #59
	extr x5, x5, x4, #59
	extr x4, x4, x3, #59
	extr x3, x3, x2, #59
	extr x2, x2, x1, #59
	lsl x1, x1, #5
	add x27, x0, #1080
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	lsr x17, x10, #4
	sub x17, x17, #1
	eor x17, x10, x17
	movz x16, #15, lsl #0
	and x17, x17, x16
	dup v24.2d, x17
	lsr x10, x10, #1
	add x16, x0, #1872
	movz x17, #1, lsl #0
	dup v20.2d, x17
	movi v19.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	add x16, x0, #936
	str q0, [x16, #0]
	str q1, [x16, #16]
	str q2, [x16, #32]
	str q3, [x16, #48]
	str q4, [x16, #64]
	str q5, [x16, #80]
	str q6, [x16, #96]
	str q7, [x16, #112]
	str q16, [x16, #128]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	mov v30.d[0], x14
	mov v30.d[1], x15
	ret
	.p2align 6

// The functions of `src/internal/vg_p384_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb:
	mov v27.d[0], x30
	ldr x1, [x0, #1552]
	str x1, [x0, #4576]
	ldr x1, [x0, #1560]
	str x1, [x0, #4584]
	ldr x1, [x0, #1568]
	str x1, [x0, #4592]
	ldr x1, [x0, #1576]
	str x1, [x0, #4600]
	ldr x1, [x0, #1584]
	str x1, [x0, #4608]
	ldr x1, [x0, #1592]
	str x1, [x0, #4616]
	ldr x1, [x0, #112]
	str x1, [x0, #4624]
	ldr x1, [x0, #120]
	str x1, [x0, #4632]
	ldr x1, [x0, #128]
	str x1, [x0, #4640]
	ldr x1, [x0, #136]
	str x1, [x0, #4648]
	ldr x1, [x0, #144]
	str x1, [x0, #4656]
	ldr x1, [x0, #152]
	str x1, [x0, #4664]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	add x26, x0, #480
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #528
	ldp x1, x2, [x26, #0]
	ldp x8, x9, [x26, #16]
	ldp x10, x16, [x26, #32]
	subs x14, x1, x17
	sbcs x15, x2, x22
	sbcs x21, x8, x23
	sbcs x4, x9, x11
	sbcs x5, x10, x12
	sbcs x6, x16, x13
	movz x3, #1, lsl #0
	and x2, x17, x3
	sub x3, x3, x2
	str x3, [x0, #784]
	movz x20, #1, lsl #0
	subs x3, x3, x20
	csel x17, x14, x17, hs
	csel x22, x15, x22, hs
	csel x23, x21, x23, hs
	csel x11, x4, x11, hs
	csel x12, x5, x12, hs
	csel x13, x6, x13, hs
	lsr x24, x13, #63
	extr x16, x13, x12, #63
	extr x10, x12, x11, #63
	extr x9, x11, x23, #63
	extr x8, x23, x22, #63
	extr x2, x22, x17, #63
	lsl x1, x17, #1
	add x26, x0, #672
	stp x1, x2, [x26, #0]
	stp x8, x9, [x26, #16]
	stp x10, x16, [x26, #32]
	str x24, [x0, #720]
	movz x16, #56, lsl #0
	mov v30.d[0], x16
	bl {vg_p384_comb_point}
	add x26, x0, #480
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #0
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #528
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #48
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	movz x1, #1, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #96
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	stp x1, x2, [x26, #48]
	stp x2, x2, [x26, #64]
	stp x2, x2, [x26, #80]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	bl {vg_p384_comb_point}
	ldr x3, [x0, #768]
	lsr x2, x3, #7
	movz x1, #0, lsl #0
	sub x2, x1, x2
	eor x1, x3, x2
	movz x2, #255, lsl #0
	and x1, x1, x2
	add x1, x1, #1
	lsr x1, x1, #1
	sub x1, x1, #1
	lsr x2, x1, #63
	movz x1, #0, lsl #0
	sub x2, x1, x2
	str x2, [x0, #776]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
20:
	add x26, x0, #672
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldr x6, [x0, #720]
	movz x2, #255, lsl #0
	and x3, x17, x2
	str x3, [x0, #768]
	extr x17, x22, x17, #7
	extr x22, x23, x22, #7
	extr x23, x11, x23, #7
	extr x11, x12, x11, #7
	extr x12, x13, x12, #7
	extr x13, x6, x13, #7
	lsr x6, x6, #7
	str x6, [x0, #720]
	add x26, x0, #672
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	lsr x2, x3, #7
	movz x1, #0, lsl #0
	sub x2, x1, x2
	eor x1, x3, x2
	movz x2, #255, lsl #0
	and x1, x1, x2
	add x1, x1, #1
	lsr x1, x1, #1
	sub x1, x1, #1
	umov x16, v30.d[0]
	sub x2, x16, #2
	lsr x2, x2, #63
	add x16, x16, x2
	movz x2, #56, lsl #0
	sub x16, x2, x16
	movz x2, #6144, lsl #0
	mul x16, x16, x2
	adrp x2, {VG_P384_COMB}
	add x2, x2, {VG_P384_COMB}
	add x16, x16, x2
	movz x2, #1, lsl #0
	dup v24.2d, x1
	dup v20.2d, x2
	movi v19.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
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
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #96]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #144]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #160]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #176]
	bit v5.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #192]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #208]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #224]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #240]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #256]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #272]
	bit v5.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #288]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #304]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #320]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #336]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #352]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #368]
	bit v5.16b, v17.16b, v18.16b
	add x16, x16, #384
	mov v29.d[1], x16
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #480
	add x27, x0, #96
	bl {vg_p384_plain_mul_select}
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #144
	bl {vg_p384_plain_mul_select}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sub}
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #624
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #288
	bl {vg_p384_plain_mul_neg_select}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #288
	bl {vg_p384_plain_mul_neg_select}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #288
	bl {vg_p384_plain_mul_select}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #576
	bl {vg_p384_plain_mul_neg_select}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #624
	add x27, x0, #240
	bl {vg_p384_plain_sqr_add}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #576
	bl {vg_p384_plain_add}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #576
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #624
	add x27, x0, #240
	bl {vg_p384_plain_mul_add}
	ldr x2, [x0, #776]
	dup v18.2d, x2
	add x1, x0, #192
	ldr q21, [x0, #0]
	ldr q17, [x1, #0]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #0]
	ldr q21, [x0, #16]
	ldr q17, [x1, #16]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #16]
	ldr q21, [x0, #32]
	ldr q17, [x1, #32]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #32]
	ldr q21, [x0, #48]
	ldr q17, [x1, #48]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #48]
	ldr q21, [x0, #64]
	ldr q17, [x1, #64]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #64]
	ldr q21, [x0, #80]
	ldr q17, [x1, #80]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #80]
	ldr q21, [x0, #96]
	ldr q17, [x1, #96]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #96]
	ldr q21, [x0, #112]
	ldr q17, [x1, #112]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #112]
	ldr q21, [x0, #128]
	ldr q17, [x1, #128]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #128]
	ldr q21, [x0, #144]
	ldr q17, [x1, #144]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #144]
	ldr q21, [x0, #160]
	ldr q17, [x1, #160]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #160]
	ldr q21, [x0, #176]
	ldr q17, [x1, #176]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x0, #176]
	ldr x3, [x0, #768]
	lsr x2, x3, #7
	movz x1, #0, lsl #0
	sub x2, x1, x2
	eor x1, x3, x2
	movz x2, #255, lsl #0
	and x1, x1, x2
	add x1, x1, #1
	lsr x1, x1, #1
	sub x1, x1, #1
	lsr x2, x1, #63
	movz x1, #0, lsl #0
	sub x2, x1, x2
	str x2, [x0, #776]
	add x16, x0, #480
	str q0, [x16, #0]
	str q1, [x16, #16]
	str q2, [x16, #32]
	str q3, [x16, #48]
	str q4, [x16, #64]
	str q5, [x16, #80]
	ldr x3, [x0, #768]
	lsr x3, x3, #7
	add x26, x0, #528
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x3, x3, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #528
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	add x26, x0, #48
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #528
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x3, [x0, #784]
	add x26, x0, #528
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x3, x3, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #528
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #96
	bl {vg_p384_plain_mul}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	ldr x28, [x0, #3976]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x1, [x0, #4096]
	str x1, [x0, #736]
	ldr x1, [x0, #4104]
	str x1, [x0, #744]
	ldr x1, [x0, #4112]
	str x1, [x0, #752]
	ldr x1, [x0, #4120]
	str x1, [x0, #760]
	ldr x1, [x0, #4128]
	str x1, [x0, #768]
	ldr x1, [x0, #4136]
	str x1, [x0, #776]
	ldr x1, [x0, #4144]
	str x1, [x0, #784]
	ldr x1, [x0, #4152]
	str x1, [x0, #792]
	ldr x1, [x0, #4160]
	str x1, [x0, #800]
	ldr x1, [x0, #4168]
	str x1, [x0, #808]
	ldr x1, [x0, #4176]
	str x1, [x0, #816]
	ldr x1, [x0, #4184]
	str x1, [x0, #824]
	ldr x1, [x0, #4192]
	str x1, [x0, #832]
	ldr x1, [x0, #4200]
	str x1, [x0, #840]
	ldr x1, [x0, #4208]
	str x1, [x0, #848]
	ldr x1, [x0, #4216]
	str x1, [x0, #856]
	ldr x1, [x0, #4224]
	str x1, [x0, #864]
	ldr x1, [x0, #4232]
	str x1, [x0, #872]
	umov x30, v27.d[0]
	ret
	.p2align 6

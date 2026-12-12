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
	mov v30.d[1], x20
	ldr x1, [x0, #480]
	ldr x2, [x0, #488]
	ldr x3, [x0, #496]
	ldr x4, [x0, #504]
	ldr x5, [x0, #512]
	ldr x6, [x0, #520]
	movz x7, #0, lsl #0
	movz x8, #27462, lsl #0
	movk x8, #39325, lsl #16
	movk x8, #62282, lsl #32
	movk x8, #35209, lsl #48
	adds x1, x1, x8
	movz x8, #44098, lsl #0
	movk x8, #56231, lsl #16
	movk x8, #63782, lsl #32
	movk x8, #21490, lsl #48
	adcs x2, x2, x8
	movz x8, #26896, lsl #0
	movk x8, #1508, lsl #16
	movk x8, #22847, lsl #32
	movk x8, #7246, lsl #48
	adcs x3, x3, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x4, x4, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x5, x5, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #32768, lsl #48
	adcs x6, x6, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x7, x7, x8
	add x13, x0, #1376
	movz x14, #5, lsl #0
20:
	movz x9, #0, lsl #0
	and x8, x1, #0x1
	orr x9, x9, x8, ror #0
	and x8, x1, #0x20
	orr x9, x9, x8, ror #4
	and x8, x1, #0x400
	orr x9, x9, x8, ror #8
	and x8, x1, #0x8000
	orr x9, x9, x8, ror #12
	and x8, x1, #0x100000
	orr x9, x9, x8, ror #16
	and x8, x1, #0x2000000
	orr x9, x9, x8, ror #20
	and x8, x1, #0x40000000
	orr x9, x9, x8, ror #24
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #1, lsl #0
	orr x9, x9, x10, ror #56
	str x9, [x13, #0]
	movz x9, #0, lsl #0
	and x8, x2, #0x40
	orr x9, x9, x8, ror #6
	and x8, x2, #0x800
	orr x9, x9, x8, ror #10
	and x8, x2, #0x10000
	orr x9, x9, x8, ror #14
	and x8, x2, #0x200000
	orr x9, x9, x8, ror #18
	and x8, x2, #0x4000000
	orr x9, x9, x8, ror #22
	and x8, x2, #0x80000000
	orr x9, x9, x8, ror #26
	and x8, x2, #0x1000000000
	orr x9, x9, x8, ror #30
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #2, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #8]
	movz x9, #0, lsl #0
	and x8, x2, #0x20000000000
	orr x9, x9, x8, ror #41
	and x8, x2, #0x400000000000
	orr x9, x9, x8, ror #45
	and x8, x2, #0x8000000000000
	orr x9, x9, x8, ror #49
	and x8, x2, #0x100000000000000
	orr x9, x9, x8, ror #53
	and x8, x2, #0x2000000000000000
	orr x9, x9, x8, ror #57
	and x8, x3, #0x4
	orr x9, x9, x8, ror #61
	and x8, x3, #0x80
	orr x9, x9, x8, ror #1
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #3, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #16]
	movz x9, #0, lsl #0
	and x8, x3, #0x1000
	orr x9, x9, x8, ror #12
	and x8, x3, #0x20000
	orr x9, x9, x8, ror #16
	and x8, x3, #0x400000
	orr x9, x9, x8, ror #20
	and x8, x3, #0x8000000
	orr x9, x9, x8, ror #24
	and x8, x3, #0x100000000
	orr x9, x9, x8, ror #28
	and x8, x3, #0x2000000000
	orr x9, x9, x8, ror #32
	and x8, x3, #0x40000000000
	orr x9, x9, x8, ror #36
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #4, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #24]
	movz x9, #0, lsl #0
	and x8, x3, #0x800000000000
	orr x9, x9, x8, ror #47
	and x8, x3, #0x10000000000000
	orr x9, x9, x8, ror #51
	and x8, x3, #0x200000000000000
	orr x9, x9, x8, ror #55
	and x8, x3, #0x4000000000000000
	orr x9, x9, x8, ror #59
	and x8, x4, #0x8
	orr x9, x9, x8, ror #63
	and x8, x4, #0x100
	orr x9, x9, x8, ror #3
	and x8, x4, #0x2000
	orr x9, x9, x8, ror #7
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #5, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #32]
	movz x9, #0, lsl #0
	and x8, x4, #0x40000
	orr x9, x9, x8, ror #18
	and x8, x4, #0x800000
	orr x9, x9, x8, ror #22
	and x8, x4, #0x10000000
	orr x9, x9, x8, ror #26
	and x8, x4, #0x200000000
	orr x9, x9, x8, ror #30
	and x8, x4, #0x4000000000
	orr x9, x9, x8, ror #34
	and x8, x4, #0x80000000000
	orr x9, x9, x8, ror #38
	and x8, x4, #0x1000000000000
	orr x9, x9, x8, ror #42
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #6, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #40]
	movz x9, #0, lsl #0
	and x8, x4, #0x20000000000000
	orr x9, x9, x8, ror #53
	and x8, x4, #0x400000000000000
	orr x9, x9, x8, ror #57
	and x8, x4, #0x8000000000000000
	orr x9, x9, x8, ror #61
	and x8, x5, #0x10
	orr x9, x9, x8, ror #1
	and x8, x5, #0x200
	orr x9, x9, x8, ror #5
	and x8, x5, #0x4000
	orr x9, x9, x8, ror #9
	and x8, x5, #0x80000
	orr x9, x9, x8, ror #13
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #7, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #48]
	movz x9, #0, lsl #0
	and x8, x5, #0x1000000
	orr x9, x9, x8, ror #24
	and x8, x5, #0x20000000
	orr x9, x9, x8, ror #28
	and x8, x5, #0x400000000
	orr x9, x9, x8, ror #32
	and x8, x5, #0x8000000000
	orr x9, x9, x8, ror #36
	and x8, x5, #0x100000000000
	orr x9, x9, x8, ror #40
	and x8, x5, #0x2000000000000
	orr x9, x9, x8, ror #44
	and x8, x5, #0x40000000000000
	orr x9, x9, x8, ror #48
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #8, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #56]
	movz x9, #0, lsl #0
	and x8, x5, #0x800000000000000
	orr x9, x9, x8, ror #59
	and x8, x6, #0x1
	orr x9, x9, x8, ror #63
	and x8, x6, #0x20
	orr x9, x9, x8, ror #3
	and x8, x6, #0x400
	orr x9, x9, x8, ror #7
	and x8, x6, #0x8000
	orr x9, x9, x8, ror #11
	and x8, x6, #0x100000
	orr x9, x9, x8, ror #15
	and x8, x6, #0x2000000
	orr x9, x9, x8, ror #19
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #9, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #64]
	movz x9, #0, lsl #0
	and x8, x6, #0x40000000
	orr x9, x9, x8, ror #30
	and x8, x6, #0x800000000
	orr x9, x9, x8, ror #34
	and x8, x6, #0x10000000000
	orr x9, x9, x8, ror #38
	and x8, x6, #0x200000000000
	orr x9, x9, x8, ror #42
	and x8, x6, #0x4000000000000
	orr x9, x9, x8, ror #46
	and x8, x6, #0x80000000000000
	orr x9, x9, x8, ror #50
	and x8, x6, #0x1000000000000000
	orr x9, x9, x8, ror #54
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #10, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #72]
	movz x9, #0, lsl #0
	and x8, x1, #0x800000000
	orr x9, x9, x8, ror #35
	and x8, x1, #0x10000000000
	orr x9, x9, x8, ror #39
	and x8, x1, #0x200000000000
	orr x9, x9, x8, ror #43
	and x8, x1, #0x4000000000000
	orr x9, x9, x8, ror #47
	and x8, x1, #0x80000000000000
	orr x9, x9, x8, ror #51
	and x8, x1, #0x1000000000000000
	orr x9, x9, x8, ror #55
	and x8, x2, #0x2
	orr x9, x9, x8, ror #59
	lsr x10, x9, #6
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x3f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	movz x10, #1, lsl #0
	orr x9, x9, x10, ror #48
	str x9, [x13, #80]
	extr x1, x2, x1, #1
	extr x2, x3, x2, #1
	extr x3, x4, x3, #1
	extr x4, x5, x4, #1
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	lsr x7, x7, #1
	sub x13, x13, #88
	sub x14, x14, #1
	cbnz x14, 20b
	ldr x9, [x0, #1024]
	movz x10, #1, lsl #0
	eor x9, x9, x10, ror #56
	str x9, [x0, #1024]
	movz x9, #0, lsl #0
	str x9, [x0, #1464]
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
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
21:
	umov x2, v30.d[0]
	movz x16, #55, lsl #0
	sub x16, x16, x2
	movz x17, #373, lsl #0
	mul x17, x16, x17
	lsr x17, x17, #12
	movz x2, #11, lsl #0
	mul x2, x17, x2
	sub x16, x16, x2
	cbz x16, 22f
	b 23f
22:
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #624
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #624
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #96
	bl {vg_p384_plain_add}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul_3_2}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #576
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #576
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #192
	bl {vg_p384_plain_sqr_add}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul_add}
23:
	umov x2, v30.d[0]
	lsl x3, x2, #3
	sub x3, x0, x3
	add x3, x3, #1472
	ldr x3, [x3, #0]
	and x1, x3, #0x3f
	and x3, x3, #0xff
	str x3, [x0, #768]
	movz x16, #56, lsl #0
	sub x16, x16, x2
	movz x17, #373, lsl #0
	mul x17, x16, x17
	lsr x17, x17, #12
	movz x2, #11, lsl #0
	mul x2, x17, x2
	sub x16, x16, x2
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
	add x1, x0, #192
	ldr q21, [x1, #0]
	str q21, [x0, #0]
	ldr q21, [x1, #16]
	str q21, [x0, #16]
	ldr q21, [x1, #32]
	str q21, [x0, #32]
	ldr q21, [x1, #48]
	str q21, [x0, #48]
	ldr q21, [x1, #64]
	str q21, [x0, #64]
	ldr q21, [x1, #80]
	str q21, [x0, #80]
	ldr q21, [x1, #96]
	str q21, [x0, #96]
	ldr q21, [x1, #112]
	str q21, [x0, #112]
	ldr q21, [x1, #128]
	str q21, [x0, #128]
	ldr q21, [x1, #144]
	str q21, [x0, #144]
	ldr q21, [x1, #160]
	str q21, [x0, #160]
	ldr q21, [x1, #176]
	str q21, [x0, #176]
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
	cbnz x16, 21b
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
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

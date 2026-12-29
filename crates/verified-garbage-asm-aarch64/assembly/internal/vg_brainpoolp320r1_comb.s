// The functions of `src/internal/vg_brainpoolp320r1_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_comb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v29.d[1], x30
	movz x1, #51592, lsl #0
	movk x1, #41570, lsl #16
	movk x1, #43693, lsl #32
	movk x1, #49992, lsl #48
	str x1, [x0, #984]
	movz x1, #11380, lsl #0
	movk x1, #63299, lsl #16
	movk x1, #5987, lsl #32
	movk x1, #38564, lsl #48
	str x1, [x0, #992]
	movz x1, #35153, lsl #0
	movk x1, #56135, lsl #16
	movk x1, #59346, lsl #32
	movk x1, #64711, lsl #48
	str x1, [x0, #1000]
	movz x1, #61490, lsl #0
	movk x1, #26880, lsl #16
	movk x1, #15407, lsl #32
	movk x1, #61598, lsl #48
	str x1, [x0, #1008]
	movz x1, #10203, lsl #0
	movk x1, #7006, lsl #16
	movk x1, #9104, lsl #32
	movk x1, #27055, lsl #48
	str x1, [x0, #1016]
	movz x1, #8, lsl #0
	str x1, [x0, #1024]
	ldr x8, [x0, #1304]
	ldr x9, [x0, #1312]
	ldr x10, [x0, #1320]
	ldr x11, [x0, #1328]
	ldr x12, [x0, #1336]
	movz x13, #0, lsl #0
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
	adcs x12, x12, x2
	ldr x2, [x0, #1024]
	adcs x13, x13, x2
	str x8, [x0, #984]
	str x9, [x0, #992]
	str x10, [x0, #1000]
	str x11, [x0, #1008]
	str x12, [x0, #1016]
	str x13, [x0, #1024]
	movz x19, #48, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #984]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1864]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1865]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1866]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1867]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1868]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1869]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1870]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1871]
	cbnz x19, 20b
	movz x21, #8, lsl #0
	movz x19, #5, lsl #0
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP320R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP320R1_HCOMB}
	movz x17, #2560, lsl #0
	mul x17, x19, x17
	add x16, x16, x17
	movz x5, #1, lsl #0
	movz x1, #0, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	movz x17, #16, lsl #0
21:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	ldr q24, [x16, #64]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #80]
	ldr q21, [x16, #96]
	ldr q22, [x16, #112]
	ldr q23, [x16, #128]
	ldr q24, [x16, #144]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	add x16, x16, #160
	sub x17, x17, #1
	cbnz x17, 21b
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	subs x4, x2, x5
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #944]
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #952]
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #960]
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #968]
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #976]
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	ldr x1, [x0, #864]
	str x1, [x0, #624]
	ldr x1, [x0, #872]
	str x1, [x0, #632]
	ldr x1, [x0, #880]
	str x1, [x0, #640]
	ldr x1, [x0, #888]
	str x1, [x0, #648]
	ldr x1, [x0, #896]
	str x1, [x0, #656]
	ldr x1, [x0, #904]
	str x1, [x0, #664]
	ldr x1, [x0, #912]
	str x1, [x0, #672]
	ldr x1, [x0, #920]
	str x1, [x0, #680]
	ldr x1, [x0, #928]
	str x1, [x0, #688]
	ldr x1, [x0, #936]
	str x1, [x0, #696]
	ldr x1, [x0, #944]
	str x1, [x0, #704]
	ldr x1, [x0, #952]
	str x1, [x0, #712]
	ldr x1, [x0, #960]
	str x1, [x0, #720]
	ldr x1, [x0, #968]
	str x1, [x0, #728]
	ldr x1, [x0, #976]
	str x1, [x0, #736]
	ldr x1, [x0, #944]
	str x1, [x0, #744]
	ldr x1, [x0, #952]
	str x1, [x0, #752]
	ldr x1, [x0, #960]
	str x1, [x0, #760]
	ldr x1, [x0, #968]
	str x1, [x0, #768]
	ldr x1, [x0, #976]
	str x1, [x0, #776]
	sub x19, x19, #1
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP320R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP320R1_HCOMB}
	movz x17, #2560, lsl #0
	mul x17, x19, x17
	add x16, x16, x17
	movz x5, #1, lsl #0
	movz x1, #0, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	movz x17, #16, lsl #0
22:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	ldr q24, [x16, #64]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #80]
	ldr q21, [x16, #96]
	ldr q22, [x16, #112]
	ldr q23, [x16, #128]
	ldr q24, [x16, #144]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	add x16, x16, #160
	sub x17, x17, #1
	cbnz x17, 22b
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	subs x4, x2, x5
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #944]
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #952]
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #960]
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #968]
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #976]
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
23:
24:
	sub x19, x19, #1
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #984
	add x22, x0, #864
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #320, lsl #0
	add x21, x0, #1024
	add x22, x0, #904
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #984
	add x22, x0, #984
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #664
	bl {vg_sub5_mod}
	movz x1, #640, lsl #0
	add x21, x0, #1064
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #960, lsl #0
	add x21, x0, #1104
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1280, lsl #0
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1600, lsl #0
	add x21, x0, #704
	add x22, x0, #704
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1920, lsl #0
	add x21, x0, #744
	add x22, x0, #744
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #2240, lsl #0
	add x21, x0, #624
	add x22, x0, #1024
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #664
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #1144
	add x23, x0, #1104
	bl {vg_sub5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	cbnz x19, 24b
	sub x21, x21, #1
	movz x19, #5, lsl #0
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #984
	add x22, x0, #864
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #320, lsl #0
	add x21, x0, #1024
	add x22, x0, #904
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #984
	add x22, x0, #984
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #664
	bl {vg_sub5_mod}
	movz x1, #640, lsl #0
	add x21, x0, #1064
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #960, lsl #0
	add x21, x0, #1104
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1280, lsl #0
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1600, lsl #0
	add x21, x0, #704
	add x22, x0, #704
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1920, lsl #0
	add x21, x0, #744
	add x22, x0, #744
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #2240, lsl #0
	add x21, x0, #624
	add x22, x0, #1024
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #664
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #1144
	add x23, x0, #1104
	bl {vg_sub5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	add x19, x19, x21, lsl #12
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #984
	add x22, x0, #664
	add x23, x0, #664
	bl {vg_add5_mod}
	add x21, x0, #1024
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1184
	add x22, x0, #984
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1064
	add x22, x0, #1184
	add x23, x0, #664
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #1184
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #624
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #624
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #984
	add x22, x0, #1144
	add x23, x0, #1144
	bl {vg_add5_mod}
	add x21, x0, #1144
	add x22, x0, #984
	add x23, x0, #1144
	bl {vg_add5_mod}
	add x21, x0, #984
	add x22, x0, #704
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #984
	add x22, x0, #304
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #984
	bl {vg_add5_mod}
	add x21, x0, #704
	add x22, x0, #1024
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #624
	add x22, x0, #1144
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #1104
	add x22, x0, #1104
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1104
	add x22, x0, #1144
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #1104
	add x23, x0, #1064
	bl {vg_sub5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	cbnz x21, 23b
25:
	sub x19, x19, #1
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #984
	add x22, x0, #864
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #320, lsl #0
	add x21, x0, #1024
	add x22, x0, #904
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #984
	add x22, x0, #984
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #664
	bl {vg_sub5_mod}
	movz x1, #640, lsl #0
	add x21, x0, #1064
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #960, lsl #0
	add x21, x0, #1104
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1280, lsl #0
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1600, lsl #0
	add x21, x0, #704
	add x22, x0, #704
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1920, lsl #0
	add x21, x0, #744
	add x22, x0, #744
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #2240, lsl #0
	add x21, x0, #624
	add x22, x0, #1024
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #664
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #1144
	add x23, x0, #1104
	bl {vg_sub5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	cbnz x19, 25b
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #984
	add x22, x0, #864
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #320, lsl #0
	add x21, x0, #1024
	add x22, x0, #904
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #984
	add x22, x0, #984
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #664
	bl {vg_sub5_mod}
	movz x1, #640, lsl #0
	add x21, x0, #1064
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #960, lsl #0
	add x21, x0, #1104
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1280, lsl #0
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1600, lsl #0
	add x21, x0, #704
	add x22, x0, #704
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1920, lsl #0
	add x21, x0, #744
	add x22, x0, #744
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #2240, lsl #0
	add x21, x0, #624
	add x22, x0, #1024
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #664
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #1144
	add x23, x0, #1104
	bl {vg_sub5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #664
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #704
	add x22, x0, #704
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #704]
	ldr x2, [x0, #712]
	orr x1, x1, x2
	ldr x2, [x0, #720]
	orr x1, x1, x2
	ldr x2, [x0, #728]
	orr x1, x1, x2
	ldr x2, [x0, #736]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x3, x7, x7
	ldr x1, [x0, #184]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #664]
	ldr x1, [x0, #192]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #672]
	ldr x1, [x0, #200]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #680]
	ldr x1, [x0, #208]
	ldr x2, [x0, #688]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #688]
	ldr x1, [x0, #216]
	ldr x2, [x0, #696]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #696]
	sub x4, x7, #1
	eor x3, x3, x4
	movz x1, #53721, lsl #0
	movk x1, #3660, lsl #16
	movk x1, #60750, lsl #32
	movk x1, #811, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #664]
	orr x1, x1, x2
	str x1, [x0, #664]
	movz x1, #5079, lsl #0
	movk x1, #34668, lsl #16
	movk x1, #17939, lsl #32
	movk x1, #45165, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #672]
	orr x1, x1, x2
	str x1, [x0, #672]
	movz x1, #61968, lsl #0
	movk x1, #2315, lsl #16
	movk x1, #12377, lsl #32
	movk x1, #1648, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #680]
	orr x1, x1, x2
	str x1, [x0, #680]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #688]
	orr x1, x1, x2
	str x1, [x0, #688]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #696]
	orr x1, x1, x2
	str x1, [x0, #696]
	umov x30, v29.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

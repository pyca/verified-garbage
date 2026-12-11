// The functions of `src/internal/vg_ecdsa_brainpoolp320r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp320r1_sign_k:
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp320r1_setup}
	ldr x30, [x0, #56]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1304]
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
	movz x1, #13943, lsl #0
	movk x1, #23965, lsl #16
	movk x1, #21842, lsl #32
	movk x1, #15543, lsl #48
	str x1, [x0, #984]
	movz x1, #54155, lsl #0
	movk x1, #2236, lsl #16
	movk x1, #59548, lsl #32
	movk x1, #26971, lsl #48
	str x1, [x0, #992]
	movz x1, #30382, lsl #0
	movk x1, #9400, lsl #16
	movk x1, #6189, lsl #32
	movk x1, #824, lsl #48
	str x1, [x0, #1000]
	movz x1, #4045, lsl #0
	movk x1, #38655, lsl #16
	movk x1, #50128, lsl #32
	movk x1, #3937, lsl #48
	str x1, [x0, #1008]
	movz x1, #55332, lsl #0
	movk x1, #58529, lsl #16
	movk x1, #56431, lsl #32
	movk x1, #38480, lsl #48
	str x1, [x0, #1016]
	movz x1, #1, lsl #0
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
21:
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
	cbnz x19, 21b
	movz x19, #22, lsl #0
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1875]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1871]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1869]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1867]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1865]
	add x2, x2, x4
	ldrb w3, [x16, #1877]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP320R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP320R1_HCOMB}
	movz x17, #5120, lsl #0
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
	movz x17, #32, lsl #0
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1877]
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
23:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1875]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1871]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1869]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1867]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1865]
	add x2, x2, x4
	ldrb w3, [x16, #1877]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP320R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP320R1_HCOMB}
	movz x17, #5120, lsl #0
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
	movz x17, #32, lsl #0
24:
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
	cbnz x17, 24b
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1877]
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
	movz x1, #13568, lsl #0
	movk x1, #23663, lsl #16
	movk x1, #58758, lsl #32
	movk x1, #25058, lsl #48
	str x1, [x0, #544]
	movz x1, #39103, lsl #0
	movk x1, #28773, lsl #16
	movk x1, #49089, lsl #32
	movk x1, #40714, lsl #48
	str x1, [x0, #552]
	movz x1, #37132, lsl #0
	movk x1, #54576, lsl #16
	movk x1, #1601, lsl #32
	movk x1, #21989, lsl #48
	str x1, [x0, #560]
	movz x1, #16987, lsl #0
	movk x1, #50131, lsl #16
	movk x1, #58520, lsl #32
	movk x1, #61942, lsl #48
	str x1, [x0, #568]
	movz x1, #23241, lsl #0
	movk x1, #3872, lsl #16
	movk x1, #33054, lsl #32
	movk x1, #4839, lsl #48
	str x1, [x0, #576]
	bl {vg_brainpoolp320r1_verify_add}
	cbnz x19, 23b
	ldr x1, [x0, #624]
	str x1, [x0, #864]
	ldr x1, [x0, #632]
	str x1, [x0, #872]
	ldr x1, [x0, #640]
	str x1, [x0, #880]
	ldr x1, [x0, #648]
	str x1, [x0, #888]
	ldr x1, [x0, #656]
	str x1, [x0, #896]
	ldr x1, [x0, #664]
	str x1, [x0, #904]
	ldr x1, [x0, #672]
	str x1, [x0, #912]
	ldr x1, [x0, #680]
	str x1, [x0, #920]
	ldr x1, [x0, #688]
	str x1, [x0, #928]
	ldr x1, [x0, #696]
	str x1, [x0, #936]
	ldr x1, [x0, #704]
	str x1, [x0, #944]
	ldr x1, [x0, #712]
	str x1, [x0, #952]
	ldr x1, [x0, #720]
	str x1, [x0, #960]
	ldr x1, [x0, #728]
	str x1, [x0, #968]
	ldr x1, [x0, #736]
	str x1, [x0, #976]
	movz x1, #13568, lsl #0
	movk x1, #23663, lsl #16
	movk x1, #58758, lsl #32
	movk x1, #25058, lsl #48
	str x1, [x0, #544]
	movz x1, #39103, lsl #0
	movk x1, #28773, lsl #16
	movk x1, #49089, lsl #32
	movk x1, #40714, lsl #48
	str x1, [x0, #552]
	movz x1, #37132, lsl #0
	movk x1, #54576, lsl #16
	movk x1, #1601, lsl #32
	movk x1, #21989, lsl #48
	str x1, [x0, #560]
	movz x1, #16987, lsl #0
	movk x1, #50131, lsl #16
	movk x1, #58520, lsl #32
	movk x1, #61942, lsl #48
	str x1, [x0, #568]
	movz x1, #23241, lsl #0
	movk x1, #3872, lsl #16
	movk x1, #33054, lsl #32
	movk x1, #4839, lsl #48
	str x1, [x0, #576]
	bl {vg_brainpoolp320r1_verify_add}
	movz x19, #23, lsl #0
25:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1874]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1872]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1870]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1868]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1866]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1876]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP320R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP320R1_HCOMB}
	movz x17, #5120, lsl #0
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
	movz x17, #32, lsl #0
26:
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
	cbnz x17, 26b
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1876]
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
	movz x1, #13568, lsl #0
	movk x1, #23663, lsl #16
	movk x1, #58758, lsl #32
	movk x1, #25058, lsl #48
	str x1, [x0, #544]
	movz x1, #39103, lsl #0
	movk x1, #28773, lsl #16
	movk x1, #49089, lsl #32
	movk x1, #40714, lsl #48
	str x1, [x0, #552]
	movz x1, #37132, lsl #0
	movk x1, #54576, lsl #16
	movk x1, #1601, lsl #32
	movk x1, #21989, lsl #48
	str x1, [x0, #560]
	movz x1, #16987, lsl #0
	movk x1, #50131, lsl #16
	movk x1, #58520, lsl #32
	movk x1, #61942, lsl #48
	str x1, [x0, #568]
	movz x1, #23241, lsl #0
	movk x1, #3872, lsl #16
	movk x1, #33054, lsl #32
	movk x1, #4839, lsl #48
	str x1, [x0, #576]
	bl {vg_brainpoolp320r1_verify_add}
	cbnz x19, 25b
	ldr x1, [x0, #64]
	str x1, [x0, #3192]
	ldr x1, [x0, #72]
	str x1, [x0, #3200]
	ldr x1, [x0, #80]
	str x1, [x0, #3208]
	ldr x1, [x0, #88]
	str x1, [x0, #3216]
	ldr x1, [x0, #96]
	str x1, [x0, #3224]
	ldr x1, [x0, #704]
	str x1, [x0, #3232]
	ldr x1, [x0, #712]
	str x1, [x0, #3240]
	ldr x1, [x0, #720]
	str x1, [x0, #3248]
	ldr x1, [x0, #728]
	str x1, [x0, #3256]
	ldr x1, [x0, #736]
	str x1, [x0, #3264]
	movz x1, #43482, lsl #0
	movk x1, #52636, lsl #16
	movk x1, #33134, lsl #32
	movk x1, #56023, lsl #48
	str x1, [x0, #3272]
	movz x1, #42234, lsl #0
	movk x1, #52789, lsl #16
	movk x1, #31921, lsl #32
	movk x1, #56833, lsl #48
	str x1, [x0, #3280]
	movz x1, #62979, lsl #0
	movk x1, #24798, lsl #16
	movk x1, #62424, lsl #32
	movk x1, #18097, lsl #48
	str x1, [x0, #3288]
	movz x1, #58742, lsl #0
	movk x1, #44381, lsl #16
	movk x1, #56404, lsl #32
	movk x1, #2965, lsl #48
	str x1, [x0, #3296]
	movz x1, #61114, lsl #0
	movk x1, #60453, lsl #16
	movk x1, #60115, lsl #32
	movk x1, #25388, lsl #48
	str x1, [x0, #3304]
	movz x1, #40553, lsl #0
	movk x1, #10890, lsl #16
	movk x1, #39842, lsl #32
	movk x1, #15646, lsl #48
	str x1, [x0, #3312]
	mov v29.d[0], x30
	bl {vg_inv5}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1424
	add x22, x0, #624
	add x23, x0, #1224
	bl {vg_brainpoolp320r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1464
	add x22, x0, #1424
	add x23, x0, #224
	bl {vg_brainpoolp320r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1464]
	ldr x9, [x0, #1472]
	ldr x10, [x0, #1480]
	ldr x11, [x0, #1488]
	ldr x12, [x0, #1496]
	ldr x2, [x0, #184]
	adds x8, x8, x2
	ldr x2, [x0, #192]
	adcs x9, x9, x2
	ldr x2, [x0, #200]
	adcs x10, x10, x2
	ldr x2, [x0, #208]
	adcs x11, x11, x2
	ldr x2, [x0, #216]
	adcs x12, x12, x2
	adc x13, x7, x7
	ldr x2, [x0, #104]
	subs x1, x8, x2
	ldr x2, [x0, #112]
	sbcs x3, x9, x2
	ldr x2, [x0, #120]
	sbcs x4, x10, x2
	ldr x2, [x0, #128]
	sbcs x5, x11, x2
	ldr x2, [x0, #136]
	sbcs x6, x12, x2
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	str x8, [x0, #1504]
	str x9, [x0, #1512]
	str x10, [x0, #1520]
	str x11, [x0, #1528]
	str x12, [x0, #1536]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1544
	add x22, x0, #1304
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1344]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1352]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1360]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1368]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1376]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1344]
	ldr x2, [x0, #1352]
	orr x1, x1, x2
	ldr x2, [x0, #1360]
	orr x1, x1, x2
	ldr x2, [x0, #1368]
	orr x1, x1, x2
	ldr x2, [x0, #1376]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1304]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1312]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1320]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1328]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1336]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1304]
	ldr x2, [x0, #1312]
	orr x1, x1, x2
	ldr x2, [x0, #1320]
	orr x1, x1, x2
	ldr x2, [x0, #1328]
	orr x1, x1, x2
	ldr x2, [x0, #1336]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1504]
	ldr x2, [x0, #1512]
	orr x1, x1, x2
	ldr x2, [x0, #1520]
	orr x1, x1, x2
	ldr x2, [x0, #1528]
	orr x1, x1, x2
	ldr x2, [x0, #1536]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x1, [x0, #104]
	str x1, [x0, #3192]
	ldr x1, [x0, #112]
	str x1, [x0, #3200]
	ldr x1, [x0, #120]
	str x1, [x0, #3208]
	ldr x1, [x0, #128]
	str x1, [x0, #3216]
	ldr x1, [x0, #136]
	str x1, [x0, #3224]
	ldr x1, [x0, #1544]
	str x1, [x0, #3232]
	ldr x1, [x0, #1552]
	str x1, [x0, #3240]
	ldr x1, [x0, #1560]
	str x1, [x0, #3248]
	ldr x1, [x0, #1568]
	str x1, [x0, #3256]
	ldr x1, [x0, #1576]
	str x1, [x0, #3264]
	movz x1, #46319, lsl #0
	movk x1, #18126, lsl #16
	movk x1, #38368, lsl #32
	movk x1, #17808, lsl #48
	str x1, [x0, #3272]
	movz x1, #7050, lsl #0
	movk x1, #4892, lsl #16
	movk x1, #33158, lsl #32
	movk x1, #30945, lsl #48
	str x1, [x0, #3280]
	movz x1, #31573, lsl #0
	movk x1, #17515, lsl #16
	movk x1, #22046, lsl #32
	movk x1, #57734, lsl #48
	str x1, [x0, #3288]
	movz x1, #42042, lsl #0
	movk x1, #20605, lsl #16
	movk x1, #17392, lsl #32
	movk x1, #51332, lsl #48
	str x1, [x0, #3296]
	movz x1, #61463, lsl #0
	movk x1, #45712, lsl #16
	movk x1, #4501, lsl #32
	movk x1, #43032, lsl #48
	str x1, [x0, #3304]
	movz x1, #16911, lsl #0
	movk x1, #64610, lsl #16
	movk x1, #58677, lsl #32
	movk x1, #27970, lsl #48
	str x1, [x0, #3312]
	mov v29.d[0], x30
	bl {vg_inv5}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1584
	add x22, x0, #1504
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1624
	add x22, x0, #1344
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1664
	add x22, x0, #1384
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1704
	add x22, x0, #1584
	add x23, x0, #1624
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1704]
	ldr x9, [x0, #1712]
	ldr x10, [x0, #1720]
	ldr x11, [x0, #1728]
	ldr x12, [x0, #1736]
	ldr x2, [x0, #1664]
	adds x8, x8, x2
	ldr x2, [x0, #1672]
	adcs x9, x9, x2
	ldr x2, [x0, #1680]
	adcs x10, x10, x2
	ldr x2, [x0, #1688]
	adcs x11, x11, x2
	ldr x2, [x0, #1696]
	adcs x12, x12, x2
	adc x13, x7, x7
	ldr x2, [x0, #104]
	subs x1, x8, x2
	ldr x2, [x0, #112]
	sbcs x3, x9, x2
	ldr x2, [x0, #120]
	sbcs x4, x10, x2
	ldr x2, [x0, #128]
	sbcs x5, x11, x2
	ldr x2, [x0, #136]
	sbcs x6, x12, x2
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	str x8, [x0, #1704]
	str x9, [x0, #1712]
	str x10, [x0, #1720]
	str x11, [x0, #1728]
	str x12, [x0, #1736]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1744
	add x22, x0, #1224
	add x23, x0, #1704
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1784
	add x22, x0, #1744
	add x23, x0, #224
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1784]
	ldr x2, [x0, #1792]
	orr x1, x1, x2
	ldr x2, [x0, #1800]
	orr x1, x1, x2
	ldr x2, [x0, #1808]
	orr x1, x1, x2
	ldr x2, [x0, #1816]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x3, [x0, #1824]
	ldr x1, [x0, #1504]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1512]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #1520]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #1528]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #1536]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x1, [x0, #1784]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #72]
	ldr x1, [x0, #1792]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #64]
	ldr x1, [x0, #1800]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #56]
	ldr x1, [x0, #1808]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldr x1, [x0, #1816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ret
	.p2align 6

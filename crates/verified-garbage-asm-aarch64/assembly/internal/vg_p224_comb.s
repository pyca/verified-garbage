// The functions of `src/internal/vg_p224_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_comb:
	mov v29.d[1], x30
	movz x1, #60129, lsl #0
	movk x1, #20945, lsl #16
	movk x1, #27485, lsl #32
	movk x1, #62993, lsl #48
	str x1, [x0, #800]
	movz x1, #34784, lsl #0
	movk x1, #36771, lsl #16
	movk x1, #29870, lsl #32
	str x1, [x0, #808]
	movz x1, #0, lsl #48
	str x1, [x0, #816]
	str x1, [x0, #824]
	str x1, [x0, #832]
	ldr x8, [x0, #1152]
	ldr x9, [x0, #1160]
	ldr x10, [x0, #1168]
	ldr x11, [x0, #1176]
	movz x12, #0, lsl #0
	ldr x2, [x0, #800]
	adds x8, x8, x2
	ldr x2, [x0, #808]
	adcs x9, x9, x2
	ldr x2, [x0, #816]
	adcs x10, x10, x2
	ldr x2, [x0, #824]
	adcs x11, x11, x2
	ldr x2, [x0, #832]
	adcs x12, x12, x2
	str x8, [x0, #800]
	str x9, [x0, #808]
	str x10, [x0, #816]
	str x11, [x0, #824]
	str x12, [x0, #832]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #800]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1504]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1505]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1506]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1507]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1508]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1509]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1510]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1511]
	cbnz x19, 20b
	movz x19, #0, lsl #0
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1725]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1723]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1721]
	add x2, x2, x4
	ldrb w3, [x16, #1727]
	sub x3, x3, #1
	lsr x3, x3, #61
	eor x2, x2, x3
	add x2, x2, #1
	movz x19, #36, lsl #0
	movz x7, #0, lsl #0
	adrp x16, {VG_P224_HCOMB}
	add x16, x16, {VG_P224_HCOMB}
	movz x17, #512, lsl #0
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
	movz x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	mov v2.d[0], x6
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	mov v2.d[1], x6
	movi v3.2d, #0
	movz x17, #4, lsl #0
21:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #64]
	ldr q21, [x16, #80]
	ldr q22, [x16, #96]
	ldr q23, [x16, #112]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	add x16, x16, #128
	sub x17, x17, #1
	cbnz x17, 21b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	subs x4, x2, x5
	movz x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #0, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #0, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #792]
	movz x19, #0, lsl #0
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1727]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	ldr x1, [x0, #704]
	str x1, [x0, #512]
	ldr x1, [x0, #712]
	str x1, [x0, #520]
	ldr x1, [x0, #720]
	str x1, [x0, #528]
	ldr x1, [x0, #728]
	str x1, [x0, #536]
	ldr x1, [x0, #736]
	str x1, [x0, #544]
	ldr x1, [x0, #744]
	str x1, [x0, #552]
	ldr x1, [x0, #752]
	str x1, [x0, #560]
	ldr x1, [x0, #760]
	str x1, [x0, #568]
	ldr x1, [x0, #768]
	str x1, [x0, #576]
	ldr x1, [x0, #776]
	str x1, [x0, #584]
	ldr x1, [x0, #784]
	str x1, [x0, #592]
	ldr x1, [x0, #792]
	str x1, [x0, #600]
	ldr x1, [x0, #768]
	str x1, [x0, #608]
	ldr x1, [x0, #776]
	str x1, [x0, #616]
	ldr x1, [x0, #784]
	str x1, [x0, #624]
	ldr x1, [x0, #792]
	str x1, [x0, #632]
	movz x19, #11, lsl #0
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1629]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1627]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1625]
	add x2, x2, x4
	ldrb w3, [x16, #1631]
	sub x3, x3, #1
	lsr x3, x3, #61
	eor x2, x2, x3
	add x2, x2, #1
	movz x19, #35, lsl #0
	movz x7, #0, lsl #0
	adrp x16, {VG_P224_HCOMB}
	add x16, x16, {VG_P224_HCOMB}
	movz x17, #512, lsl #0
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
	movz x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	mov v2.d[0], x6
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	mov v2.d[1], x6
	movi v3.2d, #0
	movz x17, #4, lsl #0
22:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #64]
	ldr q21, [x16, #80]
	ldr q22, [x16, #96]
	ldr q23, [x16, #112]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	add x16, x16, #128
	sub x17, x17, #1
	cbnz x17, 22b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	subs x4, x2, x5
	movz x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #0, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #0, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #792]
	movz x19, #11, lsl #0
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1631]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
23:
	sub x19, x19, #1
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1629]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1627]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1625]
	add x2, x2, x4
	ldrb w3, [x16, #1631]
	sub x3, x3, #1
	lsr x3, x3, #61
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #512, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x17, #12288, lsl #0
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1631]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	cbnz x19, 23b
	movz x19, #11, lsl #0
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1511]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1509]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1507]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1505]
	add x2, x2, x4
	ldrb w3, [x16, #1513]
	sub x3, x3, #1
	lsr x3, x3, #60
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #1024, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1513]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
24:
	sub x19, x19, #1
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1511]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1509]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1507]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1505]
	add x2, x2, x4
	ldrb w3, [x16, #1513]
	sub x3, x3, #1
	lsr x3, x3, #60
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #1024, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1513]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	cbnz x19, 24b
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x7, #0, lsl #0
	ldr x8, [x0, #544]
	ldr x9, [x0, #552]
	ldr x10, [x0, #560]
	ldr x11, [x0, #568]
	ldr x2, [x0, #544]
	adds x8, x8, x2
	ldr x2, [x0, #552]
	adcs x9, x9, x2
	ldr x2, [x0, #560]
	adcs x10, x10, x2
	ldr x2, [x0, #568]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #800]
	str x9, [x0, #808]
	str x10, [x0, #816]
	str x11, [x0, #824]
	add x14, x0, #800
	add x15, x0, #800
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	add x14, x0, #800
	add x15, x0, #832
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #960]
	str x13, [x0, #968]
	str x8, [x0, #976]
	str x9, [x0, #984]
	add x14, x0, #960
	add x15, x0, #544
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	add x14, x0, #960
	add x15, x0, #608
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #608]
	str x13, [x0, #616]
	str x8, [x0, #624]
	str x9, [x0, #632]
	add x14, x0, #512
	add x15, x0, #832
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	add x14, x0, #512
	add x15, x0, #512
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #928]
	str x13, [x0, #936]
	str x8, [x0, #944]
	str x9, [x0, #952]
	movz x7, #0, lsl #0
	ldr x8, [x0, #928]
	ldr x9, [x0, #936]
	ldr x10, [x0, #944]
	ldr x11, [x0, #952]
	ldr x2, [x0, #928]
	adds x8, x8, x2
	ldr x2, [x0, #936]
	adcs x9, x9, x2
	ldr x2, [x0, #944]
	adcs x10, x10, x2
	ldr x2, [x0, #952]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #800]
	str x9, [x0, #808]
	str x10, [x0, #816]
	str x11, [x0, #824]
	movz x7, #0, lsl #0
	ldr x8, [x0, #800]
	ldr x9, [x0, #808]
	ldr x10, [x0, #816]
	ldr x11, [x0, #824]
	ldr x2, [x0, #928]
	adds x8, x8, x2
	ldr x2, [x0, #936]
	adcs x9, x9, x2
	ldr x2, [x0, #944]
	adcs x10, x10, x2
	ldr x2, [x0, #952]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	add x14, x0, #576
	add x15, x0, #576
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #256
	add x15, x0, #800
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	movz x7, #0, lsl #0
	ldr x8, [x0, #928]
	ldr x9, [x0, #936]
	ldr x10, [x0, #944]
	ldr x11, [x0, #952]
	ldr x2, [x0, #800]
	adds x8, x8, x2
	ldr x2, [x0, #808]
	adcs x9, x9, x2
	ldr x2, [x0, #816]
	adcs x10, x10, x2
	ldr x2, [x0, #824]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #928]
	str x9, [x0, #936]
	str x10, [x0, #944]
	str x11, [x0, #952]
	add x14, x0, #832
	add x15, x0, #576
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #576]
	str x13, [x0, #584]
	str x8, [x0, #592]
	str x9, [x0, #600]
	add x14, x0, #928
	add x15, x0, #928
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #512]
	str x13, [x0, #520]
	str x8, [x0, #528]
	str x9, [x0, #536]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #896]
	subs x8, x8, x2
	ldr x2, [x0, #904]
	sbcs x9, x9, x2
	ldr x2, [x0, #912]
	sbcs x10, x10, x2
	ldr x2, [x0, #920]
	sbcs x11, x11, x2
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
	str x8, [x0, #512]
	str x9, [x0, #520]
	str x10, [x0, #528]
	str x11, [x0, #536]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #896]
	subs x8, x8, x2
	ldr x2, [x0, #904]
	sbcs x9, x9, x2
	ldr x2, [x0, #912]
	sbcs x10, x10, x2
	ldr x2, [x0, #920]
	sbcs x11, x11, x2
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
	str x8, [x0, #512]
	str x9, [x0, #520]
	str x10, [x0, #528]
	str x11, [x0, #536]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #512]
	subs x8, x8, x2
	ldr x2, [x0, #520]
	sbcs x9, x9, x2
	ldr x2, [x0, #528]
	sbcs x10, x10, x2
	ldr x2, [x0, #536]
	sbcs x11, x11, x2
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
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	add x14, x0, #928
	add x15, x0, #896
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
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
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	umov x30, v29.d[0]
	movz x19, #0, lsl #0
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1724]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1722]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1720]
	add x2, x2, x4
	ldrb w3, [x16, #1726]
	sub x3, x3, #1
	lsr x3, x3, #61
	eor x2, x2, x3
	add x2, x2, #1
	movz x19, #36, lsl #0
	movz x7, #0, lsl #0
	adrp x16, {VG_P224_HCOMB}
	add x16, x16, {VG_P224_HCOMB}
	movz x17, #512, lsl #0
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
	movz x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	mov v2.d[0], x6
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	mov v2.d[1], x6
	movi v3.2d, #0
	movz x17, #4, lsl #0
25:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #64]
	ldr q21, [x16, #80]
	ldr q22, [x16, #96]
	ldr q23, [x16, #112]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	add x16, x16, #128
	sub x17, x17, #1
	cbnz x17, 25b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	subs x4, x2, x5
	movz x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #0, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #0, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #792]
	movz x19, #0, lsl #0
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1726]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	movz x19, #11, lsl #0
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1628]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1626]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1624]
	add x2, x2, x4
	ldrb w3, [x16, #1630]
	sub x3, x3, #1
	lsr x3, x3, #61
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #512, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x17, #12288, lsl #0
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1630]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
26:
	sub x19, x19, #1
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1628]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1626]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1624]
	add x2, x2, x4
	ldrb w3, [x16, #1630]
	sub x3, x3, #1
	lsr x3, x3, #61
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #512, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x17, #12288, lsl #0
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #8, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1630]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	cbnz x19, 26b
	movz x19, #11, lsl #0
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1510]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1508]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1506]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1504]
	add x2, x2, x4
	ldrb w3, [x16, #1512]
	sub x3, x3, #1
	lsr x3, x3, #60
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #1024, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1512]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
27:
	sub x19, x19, #1
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1510]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1508]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1506]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1504]
	add x2, x2, x4
	ldrb w3, [x16, #1512]
	sub x3, x3, #1
	lsr x3, x3, #60
	eor x2, x2, x3
	add x2, x2, #1
	adrp x21, {VG_P224_HCOMB}
	add x21, x21, {VG_P224_HCOMB}
	movz x17, #1024, lsl #0
	mul x17, x19, x17
	add x21, x21, x17
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #10, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1512]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	cbnz x19, 27b
	mov v29.d[0], x30
	bl {vg_p224_comb_madd}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	add x14, x0, #512
	add x15, x0, #608
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #512]
	str x13, [x0, #520]
	str x8, [x0, #528]
	str x9, [x0, #536]
	add x14, x0, #544
	add x15, x0, #576
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #544]
	str x13, [x0, #552]
	str x8, [x0, #560]
	str x9, [x0, #568]
	add x14, x0, #576
	add x15, x0, #608
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #576]
	str x13, [x0, #584]
	str x8, [x0, #592]
	str x9, [x0, #600]
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #576]
	ldr x2, [x0, #584]
	orr x1, x1, x2
	ldr x2, [x0, #592]
	orr x1, x1, x2
	ldr x2, [x0, #600]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x3, x7, x7
	ldr x1, [x0, #160]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #544]
	ldr x1, [x0, #168]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #552]
	ldr x1, [x0, #176]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #560]
	ldr x1, [x0, #184]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #568]
	sub x4, x7, #1
	eor x3, x3, x4
	movz x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #544]
	orr x1, x1, x2
	str x1, [x0, #544]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #552]
	orr x1, x1, x2
	str x1, [x0, #552]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #560]
	orr x1, x1, x2
	str x1, [x0, #560]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #568]
	orr x1, x1, x2
	str x1, [x0, #568]
	movz x5, #0, lsl #0
	ldr x2, [x0, #1152]
	movz x4, #211, lsl #0
	eor x2, x2, x4
	orr x5, x5, x2
	ldr x2, [x0, #1160]
	movz x4, #0, lsl #48
	eor x2, x2, x4
	orr x5, x5, x2
	ldr x2, [x0, #1168]
	movz x4, #0, lsl #48
	eor x2, x2, x4
	orr x5, x5, x2
	ldr x2, [x0, #1176]
	movz x4, #0, lsl #48
	eor x2, x2, x4
	orr x5, x5, x2
	movz x7, #0, lsl #0
	subs x16, x7, x5
	sbc x3, x7, x7
	sub x4, x7, #1
	eor x8, x3, x4
	movz x5, #0, lsl #0
	ldr x2, [x0, #1152]
	movz x4, #10602, lsl #0
	movk x4, #23644, lsl #16
	movk x4, #10565, lsl #32
	movk x4, #5085, lsl #48
	eor x2, x2, x4
	orr x5, x5, x2
	ldr x2, [x0, #1160]
	movz x4, #61502, lsl #0
	movk x4, #57528, lsl #16
	movk x4, #5794, lsl #32
	movk x4, #65535, lsl #48
	eor x2, x2, x4
	orr x5, x5, x2
	ldr x2, [x0, #1168]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #65535, lsl #48
	eor x2, x2, x4
	orr x5, x5, x2
	ldr x2, [x0, #1176]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	eor x2, x2, x4
	orr x5, x5, x2
	movz x7, #0, lsl #0
	subs x16, x7, x5
	sbc x3, x7, x7
	sub x4, x7, #1
	eor x9, x3, x4
	movz x1, #6285, lsl #0
	movk x1, #44856, lsl #16
	movk x1, #38016, lsl #32
	movk x1, #6622, lsl #48
	str x1, [x0, #608]
	movz x1, #44913, lsl #0
	movk x1, #47058, lsl #16
	movk x1, #61222, lsl #32
	movk x1, #5677, lsl #48
	str x1, [x0, #616]
	movz x1, #40569, lsl #0
	movk x1, #17831, lsl #16
	movk x1, #19853, lsl #32
	movk x1, #58615, lsl #48
	str x1, [x0, #624]
	movz x1, #23759, lsl #0
	movk x1, #5441, lsl #16
	str x1, [x0, #632]
	movz x1, #32322, lsl #0
	movk x1, #28729, lsl #16
	movk x1, #11143, lsl #32
	movk x1, #54068, lsl #48
	str x1, [x0, #640]
	movz x1, #23263, lsl #0
	movk x1, #28023, lsl #16
	movk x1, #18731, lsl #32
	movk x1, #44294, lsl #48
	str x1, [x0, #648]
	movz x1, #56119, lsl #0
	movk x1, #7243, lsl #16
	movk x1, #24540, lsl #32
	movk x1, #56072, lsl #48
	str x1, [x0, #656]
	movz x1, #35573, lsl #0
	movk x1, #49586, lsl #16
	str x1, [x0, #664]
	movz x1, #33215, lsl #0
	movk x1, #36806, lsl #16
	movk x1, #54392, lsl #32
	movk x1, #11467, lsl #48
	str x1, [x0, #672]
	movz x1, #42272, lsl #0
	movk x1, #37512, lsl #16
	movk x1, #46803, lsl #32
	movk x1, #21241, lsl #48
	str x1, [x0, #680]
	movz x1, #9416, lsl #0
	movk x1, #58292, lsl #16
	movk x1, #40995, lsl #32
	movk x1, #9463, lsl #48
	str x1, [x0, #688]
	movz x1, #29962, lsl #0
	movk x1, #15949, lsl #16
	str x1, [x0, #696]
	movz x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #704]
	movn x1, #0, lsl #48
	str x1, [x0, #712]
	movz x1, #0, lsl #48
	str x1, [x0, #720]
	str x1, [x0, #728]
	add x3, x9, #0
	ldr x1, [x0, #640]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #640]
	ldr x1, [x0, #648]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #648]
	ldr x1, [x0, #656]
	ldr x2, [x0, #688]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #656]
	ldr x1, [x0, #664]
	ldr x2, [x0, #696]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #664]
	orr x3, x8, x9
	ldr x1, [x0, #512]
	ldr x2, [x0, #608]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #512]
	ldr x1, [x0, #520]
	ldr x2, [x0, #616]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #520]
	ldr x1, [x0, #528]
	ldr x2, [x0, #624]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #528]
	ldr x1, [x0, #536]
	ldr x2, [x0, #632]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #536]
	ldr x1, [x0, #544]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #544]
	ldr x1, [x0, #552]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #552]
	ldr x1, [x0, #560]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #560]
	ldr x1, [x0, #568]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #568]
	ldr x1, [x0, #576]
	ldr x2, [x0, #704]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #576]
	ldr x1, [x0, #584]
	ldr x2, [x0, #712]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #584]
	ldr x1, [x0, #592]
	ldr x2, [x0, #720]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #592]
	ldr x1, [x0, #600]
	ldr x2, [x0, #728]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #600]
	umov x30, v29.d[1]
	ret
	.p2align 6

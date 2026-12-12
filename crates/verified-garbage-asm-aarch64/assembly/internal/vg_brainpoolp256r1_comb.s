// The functions of `src/internal/vg_brainpoolp256r1_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_comb:
	mov v29.d[1], x30
	movz x1, #54444, lsl #0
	movk x1, #46171, lsl #16
	movk x1, #63678, lsl #32
	movk x1, #14320, lsl #48
	str x1, [x0, #800]
	movz x1, #11396, lsl #0
	movk x1, #9551, lsl #16
	movk x1, #17070, lsl #32
	movk x1, #14819, lsl #48
	str x1, [x0, #808]
	movz x1, #14663, lsl #0
	movk x1, #45374, lsl #16
	movk x1, #64183, lsl #32
	movk x1, #57548, lsl #48
	str x1, [x0, #816]
	movz x1, #43809, lsl #0
	movk x1, #12040, lsl #16
	movk x1, #21522, lsl #32
	movk x1, #43778, lsl #48
	str x1, [x0, #824]
	movz x1, #511, lsl #0
	str x1, [x0, #832]
	ldr x8, [x0, #1056]
	ldr x9, [x0, #1064]
	ldr x10, [x0, #1072]
	ldr x11, [x0, #1080]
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
	movz x19, #18, lsl #0
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1515]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1513]
	add x2, x2, x4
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
	ldrb w3, [x16, #1517]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP256R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP256R1_HCOMB}
	movz x17, #4096, lsl #0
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
	movz x6, #44169, lsl #0
	movk x6, #57489, lsl #16
	movk x6, #47074, lsl #32
	movk x6, #57324, lsl #48
	mov v2.d[0], x6
	movz x6, #57303, lsl #0
	movk x6, #10969, lsl #16
	movk x6, #2524, lsl #32
	movk x6, #37316, lsl #48
	mov v2.d[1], x6
	movz x6, #29325, lsl #0
	movk x6, #25212, lsl #16
	movk x6, #62831, lsl #32
	movk x6, #49561, lsl #48
	mov v3.d[0], x6
	movz x6, #22083, lsl #0
	movk x6, #24081, lsl #16
	movk x6, #43044, lsl #32
	movk x6, #22020, lsl #48
	mov v3.d[1], x6
	movz x17, #32, lsl #0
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
	movz x6, #44169, lsl #0
	movk x6, #57489, lsl #16
	movk x6, #47074, lsl #32
	movk x6, #57324, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #57303, lsl #0
	movk x6, #10969, lsl #16
	movk x6, #2524, lsl #32
	movk x6, #37316, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #29325, lsl #0
	movk x6, #25212, lsl #16
	movk x6, #62831, lsl #32
	movk x6, #49561, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #22083, lsl #0
	movk x6, #24081, lsl #16
	movk x6, #43044, lsl #32
	movk x6, #22020, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #792]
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1517]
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
22:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1515]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1513]
	add x2, x2, x4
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
	ldrb w3, [x16, #1517]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP256R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP256R1_HCOMB}
	movz x17, #4096, lsl #0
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
	movz x6, #44169, lsl #0
	movk x6, #57489, lsl #16
	movk x6, #47074, lsl #32
	movk x6, #57324, lsl #48
	mov v2.d[0], x6
	movz x6, #57303, lsl #0
	movk x6, #10969, lsl #16
	movk x6, #2524, lsl #32
	movk x6, #37316, lsl #48
	mov v2.d[1], x6
	movz x6, #29325, lsl #0
	movk x6, #25212, lsl #16
	movk x6, #62831, lsl #32
	movk x6, #49561, lsl #48
	mov v3.d[0], x6
	movz x6, #22083, lsl #0
	movk x6, #24081, lsl #16
	movk x6, #43044, lsl #32
	movk x6, #22020, lsl #48
	mov v3.d[1], x6
	movz x17, #32, lsl #0
23:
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
	cbnz x17, 23b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	subs x4, x2, x5
	movz x6, #44169, lsl #0
	movk x6, #57489, lsl #16
	movk x6, #47074, lsl #32
	movk x6, #57324, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #57303, lsl #0
	movk x6, #10969, lsl #16
	movk x6, #2524, lsl #32
	movk x6, #37316, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #29325, lsl #0
	movk x6, #25212, lsl #16
	movk x6, #62831, lsl #32
	movk x6, #49561, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #22083, lsl #0
	movk x6, #24081, lsl #16
	movk x6, #43044, lsl #32
	movk x6, #22020, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #792]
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1517]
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
	movz x1, #55885, lsl #0
	movk x1, #16962, lsl #16
	movk x1, #59480, lsl #32
	movk x1, #4470, lsl #48
	str x1, [x0, #448]
	movz x1, #15883, lsl #0
	movk x1, #25845, lsl #16
	movk x1, #57053, lsl #32
	movk x1, #8265, lsl #48
	str x1, [x0, #456]
	movz x1, #48523, lsl #0
	movk x1, #2008, lsl #16
	movk x1, #51642, lsl #32
	movk x1, #11871, lsl #48
	str x1, [x0, #464]
	movz x1, #23483, lsl #0
	movk x1, #54251, lsl #16
	movk x1, #57442, lsl #32
	movk x1, #17054, lsl #48
	str x1, [x0, #472]
	bl {vg_brainpoolp256r1_verify_add}
	cbnz x19, 22b
	ldr x1, [x0, #512]
	str x1, [x0, #704]
	ldr x1, [x0, #520]
	str x1, [x0, #712]
	ldr x1, [x0, #528]
	str x1, [x0, #720]
	ldr x1, [x0, #536]
	str x1, [x0, #728]
	ldr x1, [x0, #544]
	str x1, [x0, #736]
	ldr x1, [x0, #552]
	str x1, [x0, #744]
	ldr x1, [x0, #560]
	str x1, [x0, #752]
	ldr x1, [x0, #568]
	str x1, [x0, #760]
	ldr x1, [x0, #576]
	str x1, [x0, #768]
	ldr x1, [x0, #584]
	str x1, [x0, #776]
	ldr x1, [x0, #592]
	str x1, [x0, #784]
	ldr x1, [x0, #600]
	str x1, [x0, #792]
	movz x1, #55885, lsl #0
	movk x1, #16962, lsl #16
	movk x1, #59480, lsl #32
	movk x1, #4470, lsl #48
	str x1, [x0, #448]
	movz x1, #15883, lsl #0
	movk x1, #25845, lsl #16
	movk x1, #57053, lsl #32
	movk x1, #8265, lsl #48
	str x1, [x0, #456]
	movz x1, #48523, lsl #0
	movk x1, #2008, lsl #16
	movk x1, #51642, lsl #32
	movk x1, #11871, lsl #48
	str x1, [x0, #464]
	movz x1, #23483, lsl #0
	movk x1, #54251, lsl #16
	movk x1, #57442, lsl #32
	movk x1, #17054, lsl #48
	str x1, [x0, #472]
	bl {vg_brainpoolp256r1_verify_add}
	movz x19, #19, lsl #0
24:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1514]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1512]
	add x2, x2, x4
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
	ldrb w3, [x16, #1516]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP256R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP256R1_HCOMB}
	movz x17, #4096, lsl #0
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
	movz x6, #44169, lsl #0
	movk x6, #57489, lsl #16
	movk x6, #47074, lsl #32
	movk x6, #57324, lsl #48
	mov v2.d[0], x6
	movz x6, #57303, lsl #0
	movk x6, #10969, lsl #16
	movk x6, #2524, lsl #32
	movk x6, #37316, lsl #48
	mov v2.d[1], x6
	movz x6, #29325, lsl #0
	movk x6, #25212, lsl #16
	movk x6, #62831, lsl #32
	movk x6, #49561, lsl #48
	mov v3.d[0], x6
	movz x6, #22083, lsl #0
	movk x6, #24081, lsl #16
	movk x6, #43044, lsl #32
	movk x6, #22020, lsl #48
	mov v3.d[1], x6
	movz x17, #32, lsl #0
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
	movz x6, #44169, lsl #0
	movk x6, #57489, lsl #16
	movk x6, #47074, lsl #32
	movk x6, #57324, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #57303, lsl #0
	movk x6, #10969, lsl #16
	movk x6, #2524, lsl #32
	movk x6, #37316, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #29325, lsl #0
	movk x6, #25212, lsl #16
	movk x6, #62831, lsl #32
	movk x6, #49561, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #22083, lsl #0
	movk x6, #24081, lsl #16
	movk x6, #43044, lsl #32
	movk x6, #22020, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #792]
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #1516]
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
	movz x1, #55885, lsl #0
	movk x1, #16962, lsl #16
	movk x1, #59480, lsl #32
	movk x1, #4470, lsl #48
	str x1, [x0, #448]
	movz x1, #15883, lsl #0
	movk x1, #25845, lsl #16
	movk x1, #57053, lsl #32
	movk x1, #8265, lsl #48
	str x1, [x0, #456]
	movz x1, #48523, lsl #0
	movk x1, #2008, lsl #16
	movk x1, #51642, lsl #32
	movk x1, #11871, lsl #48
	str x1, [x0, #464]
	movz x1, #23483, lsl #0
	movk x1, #54251, lsl #16
	movk x1, #57442, lsl #32
	movk x1, #17054, lsl #48
	str x1, [x0, #472]
	bl {vg_brainpoolp256r1_verify_add}
	cbnz x19, 24b
	umov x30, v29.d[1]
	ret
	.p2align 6

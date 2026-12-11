// The functions of `src/internal/vg_ecdsa_brainpoolp224r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp224r1_sign_k:
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp224r1_setup}
	ldr x30, [x0, #56]
	movz x19, #32, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1056]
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
	movz x1, #13872, lsl #0
	movk x1, #11564, lsl #16
	movk x1, #41390, lsl #32
	movk x1, #18704, lsl #48
	str x1, [x0, #800]
	movz x1, #41434, lsl #0
	movk x1, #38772, lsl #16
	movk x1, #33331, lsl #32
	movk x1, #17687, lsl #48
	str x1, [x0, #808]
	movz x1, #59373, lsl #0
	movk x1, #60147, lsl #16
	movk x1, #19644, lsl #32
	movk x1, #60638, lsl #48
	str x1, [x0, #816]
	movz x1, #26026, lsl #0
	movk x1, #5151, lsl #16
	str x1, [x0, #824]
	movz x1, #0, lsl #48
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
21:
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
	cbnz x19, 21b
	movz x19, #15, lsl #0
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
	adrp x16, {VG_BRAINPOOLP224R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP224R1_HCOMB}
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
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	mov v2.d[0], x6
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	mov v2.d[1], x6
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	mov v3.d[0], x6
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
	mov v3.d[1], x6
	movz x17, #32, lsl #0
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
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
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
23:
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
	adrp x16, {VG_BRAINPOOLP224R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP224R1_HCOMB}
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
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	mov v2.d[0], x6
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	mov v2.d[1], x6
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	mov v3.d[0], x6
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
	mov v3.d[1], x6
	movz x17, #32, lsl #0
24:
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
	cbnz x17, 24b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	subs x4, x2, x5
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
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
	movz x1, #36497, lsl #0
	movk x1, #24583, lsl #16
	movk x1, #24170, lsl #32
	movk x1, #25650, lsl #48
	str x1, [x0, #448]
	movz x1, #35898, lsl #0
	movk x1, #56908, lsl #16
	movk x1, #12252, lsl #32
	movk x1, #29880, lsl #48
	str x1, [x0, #456]
	movz x1, #14260, lsl #0
	movk x1, #16689, lsl #16
	movk x1, #2477, lsl #32
	movk x1, #47090, lsl #48
	str x1, [x0, #464]
	movz x1, #44840, lsl #0
	movk x1, #6637, lsl #16
	str x1, [x0, #472]
	bl {vg_brainpoolp224r1_verify_add}
	cbnz x19, 23b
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
	movz x1, #36497, lsl #0
	movk x1, #24583, lsl #16
	movk x1, #24170, lsl #32
	movk x1, #25650, lsl #48
	str x1, [x0, #448]
	movz x1, #35898, lsl #0
	movk x1, #56908, lsl #16
	movk x1, #12252, lsl #32
	movk x1, #29880, lsl #48
	str x1, [x0, #456]
	movz x1, #14260, lsl #0
	movk x1, #16689, lsl #16
	movk x1, #2477, lsl #32
	movk x1, #47090, lsl #48
	str x1, [x0, #464]
	movz x1, #44840, lsl #0
	movk x1, #6637, lsl #16
	str x1, [x0, #472]
	bl {vg_brainpoolp224r1_verify_add}
	movz x19, #16, lsl #0
25:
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
	adrp x16, {VG_BRAINPOOLP224R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP224R1_HCOMB}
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
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	mov v2.d[0], x6
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	mov v2.d[1], x6
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	mov v3.d[0], x6
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
	mov v3.d[1], x6
	movz x17, #32, lsl #0
26:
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
	cbnz x17, 26b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	subs x4, x2, x5
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #768]
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #776]
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #784]
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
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
	movz x1, #36497, lsl #0
	movk x1, #24583, lsl #16
	movk x1, #24170, lsl #32
	movk x1, #25650, lsl #48
	str x1, [x0, #448]
	movz x1, #35898, lsl #0
	movk x1, #56908, lsl #16
	movk x1, #12252, lsl #32
	movk x1, #29880, lsl #48
	str x1, [x0, #456]
	movz x1, #14260, lsl #0
	movk x1, #16689, lsl #16
	movk x1, #2477, lsl #32
	movk x1, #47090, lsl #48
	str x1, [x0, #464]
	movz x1, #44840, lsl #0
	movk x1, #6637, lsl #16
	str x1, [x0, #472]
	bl {vg_brainpoolp224r1_verify_add}
	cbnz x19, 25b
	ldr x1, [x0, #64]
	str x1, [x0, #2568]
	ldr x1, [x0, #72]
	str x1, [x0, #2576]
	ldr x1, [x0, #80]
	str x1, [x0, #2584]
	ldr x1, [x0, #88]
	str x1, [x0, #2592]
	ldr x1, [x0, #576]
	str x1, [x0, #2600]
	ldr x1, [x0, #584]
	str x1, [x0, #2608]
	ldr x1, [x0, #592]
	str x1, [x0, #2616]
	ldr x1, [x0, #600]
	str x1, [x0, #2624]
	movz x1, #30645, lsl #0
	movk x1, #35076, lsl #16
	movk x1, #17277, lsl #32
	movk x1, #38185, lsl #48
	str x1, [x0, #2632]
	movz x1, #31851, lsl #0
	movk x1, #49936, lsl #16
	movk x1, #34918, lsl #32
	movk x1, #2798, lsl #48
	str x1, [x0, #2640]
	movz x1, #51761, lsl #0
	movk x1, #21898, lsl #16
	movk x1, #32228, lsl #32
	movk x1, #11578, lsl #48
	str x1, [x0, #2648]
	movz x1, #35312, lsl #0
	movk x1, #22677, lsl #16
	str x1, [x0, #2656]
	movz x1, #49409, lsl #0
	movk x1, #57673, lsl #16
	movk x1, #8554, lsl #32
	movk x1, #57933, lsl #48
	str x1, [x0, #2664]
	mov v29.d[0], x30
	bl {vg_inv4}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	ldr x14, [x0, #64]
	ldr x15, [x0, #72]
	ldr x24, [x0, #80]
	ldr x25, [x0, #88]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	add x21, x0, #1152
	add x22, x0, #512
	add x23, x0, #992
	bl {vg_brainpoolp224r1_prod}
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
	ldr x14, [x0, #64]
	ldr x15, [x0, #72]
	ldr x24, [x0, #80]
	ldr x25, [x0, #88]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	add x21, x0, #1184
	add x22, x0, #1152
	add x23, x0, #192
	bl {vg_brainpoolp224r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1184]
	ldr x9, [x0, #1192]
	ldr x10, [x0, #1200]
	ldr x11, [x0, #1208]
	ldr x2, [x0, #160]
	adds x8, x8, x2
	ldr x2, [x0, #168]
	adcs x9, x9, x2
	ldr x2, [x0, #176]
	adcs x10, x10, x2
	ldr x2, [x0, #184]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #96]
	subs x1, x8, x2
	ldr x2, [x0, #104]
	sbcs x3, x9, x2
	ldr x2, [x0, #112]
	sbcs x4, x10, x2
	ldr x2, [x0, #120]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	mov v29.d[0], x30
	add x14, x0, #1056
	add x15, x0, #384
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x8, [x0, #1264]
	str x9, [x0, #1272]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1088]
	ldr x2, [x0, #96]
	subs x16, x1, x2
	ldr x1, [x0, #1096]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #1104]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1112]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1088]
	ldr x2, [x0, #1096]
	orr x1, x1, x2
	ldr x2, [x0, #1104]
	orr x1, x1, x2
	ldr x2, [x0, #1112]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1056]
	ldr x2, [x0, #96]
	subs x16, x1, x2
	ldr x1, [x0, #1064]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #1072]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1080]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1056]
	ldr x2, [x0, #1064]
	orr x1, x1, x2
	ldr x2, [x0, #1072]
	orr x1, x1, x2
	ldr x2, [x0, #1080]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #96]
	str x1, [x0, #2568]
	ldr x1, [x0, #104]
	str x1, [x0, #2576]
	ldr x1, [x0, #112]
	str x1, [x0, #2584]
	ldr x1, [x0, #120]
	str x1, [x0, #2592]
	ldr x1, [x0, #1248]
	str x1, [x0, #2600]
	ldr x1, [x0, #1256]
	str x1, [x0, #2608]
	ldr x1, [x0, #1264]
	str x1, [x0, #2616]
	ldr x1, [x0, #1272]
	str x1, [x0, #2624]
	movz x1, #23871, lsl #0
	movk x1, #2127, lsl #16
	movk x1, #47980, lsl #32
	movk x1, #37972, lsl #48
	str x1, [x0, #2632]
	movz x1, #48247, lsl #0
	movk x1, #7310, lsl #16
	movk x1, #7028, lsl #32
	movk x1, #38577, lsl #48
	str x1, [x0, #2640]
	movz x1, #10789, lsl #0
	movk x1, #16538, lsl #16
	movk x1, #48335, lsl #32
	movk x1, #59839, lsl #48
	str x1, [x0, #2648]
	movz x1, #44324, lsl #0
	movk x1, #35295, lsl #16
	str x1, [x0, #2656]
	movz x1, #14241, lsl #0
	movk x1, #27899, lsl #16
	movk x1, #34935, lsl #32
	movk x1, #24516, lsl #48
	str x1, [x0, #2664]
	mov v29.d[0], x30
	bl {vg_inv4}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	add x14, x0, #1216
	add x15, x0, #384
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1280]
	str x13, [x0, #1288]
	str x8, [x0, #1296]
	str x9, [x0, #1304]
	mov v29.d[0], x30
	add x14, x0, #1088
	add x15, x0, #384
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1312]
	str x13, [x0, #1320]
	str x8, [x0, #1328]
	str x9, [x0, #1336]
	mov v29.d[0], x30
	add x14, x0, #1120
	add x15, x0, #384
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1344]
	str x13, [x0, #1352]
	str x8, [x0, #1360]
	str x9, [x0, #1368]
	mov v29.d[0], x30
	add x14, x0, #1280
	add x15, x0, #1312
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x8, [x0, #1392]
	str x9, [x0, #1400]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1376]
	ldr x9, [x0, #1384]
	ldr x10, [x0, #1392]
	ldr x11, [x0, #1400]
	ldr x2, [x0, #1344]
	adds x8, x8, x2
	ldr x2, [x0, #1352]
	adcs x9, x9, x2
	ldr x2, [x0, #1360]
	adcs x10, x10, x2
	ldr x2, [x0, #1368]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #96]
	subs x1, x8, x2
	ldr x2, [x0, #104]
	sbcs x3, x9, x2
	ldr x2, [x0, #112]
	sbcs x4, x10, x2
	ldr x2, [x0, #120]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #1376]
	str x9, [x0, #1384]
	str x10, [x0, #1392]
	str x11, [x0, #1400]
	mov v29.d[0], x30
	add x14, x0, #992
	add x15, x0, #1376
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1408]
	str x13, [x0, #1416]
	str x8, [x0, #1424]
	str x9, [x0, #1432]
	mov v29.d[0], x30
	add x14, x0, #1408
	add x15, x0, #192
	bl {vg_brainpoolp224r1_mul4_mod_n}
	umov x30, v29.d[0]
	str x12, [x0, #1440]
	str x13, [x0, #1448]
	str x8, [x0, #1456]
	str x9, [x0, #1464]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1440]
	ldr x2, [x0, #1448]
	orr x1, x1, x2
	ldr x2, [x0, #1456]
	orr x1, x1, x2
	ldr x2, [x0, #1464]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x3, [x0, #1472]
	ldr x1, [x0, #1216]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #20
	str x1, [x17, #0]
	ldr x1, [x0, #1224]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #12
	str x1, [x17, #0]
	ldr x1, [x0, #1232]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #4
	str x1, [x17, #0]
	ldr x1, [x0, #1240]
	and x1, x1, x3
	lsr x2, x1, #24
	strb w2, [x20, #0]
	lsr x2, x1, #16
	strb w2, [x20, #1]
	lsr x2, x1, #8
	strb w2, [x20, #2]
	strb w1, [x20, #3]
	ldr x1, [x0, #1440]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldr x1, [x0, #1448]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldr x1, [x0, #1456]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1464]
	and x1, x1, x3
	lsr x2, x1, #24
	strb w2, [x20, #28]
	lsr x2, x1, #16
	strb w2, [x20, #29]
	lsr x2, x1, #8
	strb w2, [x20, #30]
	strb w1, [x20, #31]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ret
	.p2align 6

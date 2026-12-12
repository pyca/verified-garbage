// The functions of `src/internal/vg_ed25519_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb:
	movz w11, #1, lsl #0
	movz w2, #0, lsl #0
20:
	add x4, x0, x2
	ldrb w3, [x4, #768]
	lsl x6, x2, #2
	add x5, x0, x6
	lsr x7, x3, #0
	and x7, x7, x11
	strb w7, [x5, #1024]
	lsr x7, x3, #1
	and x7, x7, x11
	strb w7, [x5, #1025]
	lsr x7, x3, #2
	and x7, x7, x11
	strb w7, [x5, #1026]
	lsr x7, x3, #3
	and x7, x7, x11
	strb w7, [x5, #1027]
	add x2, x2, #1
	sub x8, x2, #64
	cbnz x8, 20b
	movz x4, #10790, lsl #0
	movk x4, #3906, lsl #16
	movk x4, #64995, lsl #32
	movk x4, #27792, lsl #48
	movz x5, #58777, lsl #0
	movk x5, #64735, lsl #16
	movk x5, #9206, lsl #32
	movk x5, #38544, lsl #48
	movz x6, #42603, lsl #0
	movk x6, #27822, lsl #16
	movk x6, #53266, lsl #32
	movk x6, #41502, lsl #48
	movz x7, #63758, lsl #0
	movk x7, #48933, lsl #16
	movk x7, #34234, lsl #32
	movk x7, #25346, lsl #48
	stp x4, x5, [x0, #64]
	stp x6, x7, [x0, #80]
	movz x4, #50432, lsl #0
	movk x4, #25377, lsl #16
	movk x4, #41034, lsl #32
	movk x4, #51259, lsl #48
	movz x5, #8128, lsl #0
	movk x5, #63687, lsl #16
	movk x5, #27471, lsl #32
	movk x5, #40243, lsl #48
	movz x6, #58610, lsl #0
	movk x6, #56981, lsl #16
	movk x6, #12529, lsl #32
	movk x6, #54877, lsl #48
	movz x7, #57671, lsl #0
	movk x7, #36260, lsl #16
	movk x7, #54404, lsl #32
	movk x7, #26558, lsl #48
	stp x4, x5, [x0, #96]
	stp x6, x7, [x0, #112]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	stp x4, x5, [x0, #128]
	stp x6, x7, [x0, #144]
	movz x4, #15297, lsl #0
	movk x4, #4070, lsl #16
	movk x4, #15639, lsl #32
	movk x4, #27017, lsl #48
	movz x5, #39793, lsl #0
	movk x5, #3986, lsl #16
	movk x5, #44046, lsl #32
	movk x5, #1434, lsl #48
	movz x6, #57996, lsl #0
	movk x6, #1876, lsl #16
	movk x6, #39643, lsl #32
	movk x6, #14015, lsl #48
	movz x7, #26073, lsl #0
	movk x7, #12337, lsl #16
	movk x7, #46295, lsl #32
	movk x7, #17286, lsl #48
	stp x4, x5, [x0, #160]
	stp x6, x7, [x0, #176]
	movz x4, #4722, lsl #0
	movk x4, #52810, lsl #16
	movk x4, #26269, lsl #32
	movk x4, #26512, lsl #48
	movz x5, #54097, lsl #0
	movk x5, #3691, lsl #16
	movk x5, #38636, lsl #32
	movk x5, #63397, lsl #48
	movz x6, #5995, lsl #0
	movk x6, #973, lsl #16
	movk x6, #15919, lsl #32
	movk x6, #40453, lsl #48
	movz x7, #60574, lsl #0
	movk x7, #27548, lsl #16
	movk x7, #60882, lsl #32
	movk x7, #11706, lsl #48
	str x4, [x0, #608]
	str x5, [x0, #616]
	str x6, [x0, #624]
	str x7, [x0, #632]
	movz x4, #62161, lsl #0
	movk x4, #26908, lsl #16
	movk x4, #62764, lsl #32
	movk x4, #60033, lsl #48
	movz x5, #1956, lsl #0
	movk x5, #34558, lsl #16
	movk x5, #16252, lsl #32
	movk x5, #1547, lsl #48
	movz x6, #3188, lsl #0
	movk x6, #33927, lsl #16
	movk x6, #31420, lsl #32
	movk x6, #42601, lsl #48
	movz x7, #3145, lsl #0
	movk x7, #36947, lsl #16
	movk x7, #13022, lsl #32
	movk x7, #14914, lsl #48
	str x4, [x0, #640]
	str x5, [x0, #648]
	str x6, [x0, #656]
	str x7, [x0, #664]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #48
	movz x6, #0, lsl #48
	movz x7, #0, lsl #48
	str x4, [x0, #672]
	str x5, [x0, #680]
	str x6, [x0, #688]
	str x7, [x0, #696]
	movz x4, #46578, lsl #0
	movk x4, #57743, lsl #16
	movk x4, #10386, lsl #32
	movk x4, #46453, lsl #48
	movz x5, #47556, lsl #0
	movk x5, #17204, lsl #16
	movk x5, #50293, lsl #32
	movk x5, #31994, lsl #48
	movz x6, #50261, lsl #0
	movk x6, #16575, lsl #16
	movk x6, #59961, lsl #32
	movk x6, #12614, lsl #48
	movz x7, #5139, lsl #0
	movk x7, #31034, lsl #16
	movk x7, #45818, lsl #32
	movk x7, #21492, lsl #48
	str x4, [x0, #704]
	str x5, [x0, #712]
	str x6, [x0, #720]
	str x7, [x0, #728]
	ldrb w2, [x0, #1279]
	tst x2, x2
	ldr x4, [x0, #64]
	ldr x5, [x0, #608]
	csel x4, x5, x4, ne
	str x4, [x0, #64]
	ldr x4, [x0, #72]
	ldr x5, [x0, #616]
	csel x4, x5, x4, ne
	str x4, [x0, #72]
	ldr x4, [x0, #80]
	ldr x5, [x0, #624]
	csel x4, x5, x4, ne
	str x4, [x0, #80]
	ldr x4, [x0, #88]
	ldr x5, [x0, #632]
	csel x4, x5, x4, ne
	str x4, [x0, #88]
	ldr x4, [x0, #96]
	ldr x5, [x0, #640]
	csel x4, x5, x4, ne
	str x4, [x0, #96]
	ldr x4, [x0, #104]
	ldr x5, [x0, #648]
	csel x4, x5, x4, ne
	str x4, [x0, #104]
	ldr x4, [x0, #112]
	ldr x5, [x0, #656]
	csel x4, x5, x4, ne
	str x4, [x0, #112]
	ldr x4, [x0, #120]
	ldr x5, [x0, #664]
	csel x4, x5, x4, ne
	str x4, [x0, #120]
	ldr x4, [x0, #128]
	ldr x5, [x0, #672]
	csel x4, x5, x4, ne
	str x4, [x0, #128]
	ldr x4, [x0, #136]
	ldr x5, [x0, #680]
	csel x4, x5, x4, ne
	str x4, [x0, #136]
	ldr x4, [x0, #144]
	ldr x5, [x0, #688]
	csel x4, x5, x4, ne
	str x4, [x0, #144]
	ldr x4, [x0, #152]
	ldr x5, [x0, #696]
	csel x4, x5, x4, ne
	str x4, [x0, #152]
	ldr x4, [x0, #160]
	ldr x5, [x0, #704]
	csel x4, x5, x4, ne
	str x4, [x0, #160]
	ldr x4, [x0, #168]
	ldr x5, [x0, #712]
	csel x4, x5, x4, ne
	str x4, [x0, #168]
	ldr x4, [x0, #176]
	ldr x5, [x0, #720]
	csel x4, x5, x4, ne
	str x4, [x0, #176]
	ldr x4, [x0, #184]
	ldr x5, [x0, #728]
	csel x4, x5, x4, ne
	str x4, [x0, #184]
	movz w10, #0, lsl #0
	adrp x1, {VG_ED25519_COMB}
	add x1, x1, {VG_ED25519_COMB}
	movz w19, #5, lsl #0
21:
	dup v1.2d, x30
	bl {vg_ed25519_comb_step}
	umov x30, v1.d[0]
	add x19, x19, #10
	sub x8, x19, #255
	cbnz x8, 21b
	movz w19, #5, lsl #0
22:
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #64]
	ldp x14, x15, [x0, #80]
	mul x5, x12, x13
	mul x6, x12, x14
	mul x7, x12, x15
	umulh x2, x12, x13
	umulh x8, x12, x14
	umulh x9, x12, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adc x21, x9, x10
	mul x2, x13, x14
	mul x8, x13, x15
	umulh x9, x13, x14
	umulh x16, x13, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adc x22, x16, x10
	adds x21, x21, x9
	adc x22, x22, x10
	mul x2, x14, x15
	umulh x8, x14, x15
	adds x22, x22, x2
	adc x23, x8, x10
	adds x5, x5, x5
	adcs x6, x6, x6
	adcs x7, x7, x7
	adcs x21, x21, x21
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x24, x10, x10
	mul x4, x12, x12
	umulh x2, x12, x12
	mul x8, x13, x13
	umulh x9, x13, x13
	mul x16, x14, x14
	umulh x17, x14, x14
	mul x3, x15, x15
	umulh x11, x15, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adcs x22, x22, x17
	adcs x23, x23, x3
	adc x24, x24, x11
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #320]
	stp x6, x7, [x0, #336]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #96]
	ldp x14, x15, [x0, #112]
	mul x5, x12, x13
	mul x6, x12, x14
	mul x7, x12, x15
	umulh x2, x12, x13
	umulh x8, x12, x14
	umulh x9, x12, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adc x21, x9, x10
	mul x2, x13, x14
	mul x8, x13, x15
	umulh x9, x13, x14
	umulh x16, x13, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adc x22, x16, x10
	adds x21, x21, x9
	adc x22, x22, x10
	mul x2, x14, x15
	umulh x8, x14, x15
	adds x22, x22, x2
	adc x23, x8, x10
	adds x5, x5, x5
	adcs x6, x6, x6
	adcs x7, x7, x7
	adcs x21, x21, x21
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x24, x10, x10
	mul x4, x12, x12
	umulh x2, x12, x12
	mul x8, x13, x13
	umulh x9, x13, x13
	mul x16, x14, x14
	umulh x17, x14, x14
	mul x3, x15, x15
	umulh x11, x15, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adcs x22, x22, x17
	adcs x23, x23, x3
	adc x24, x24, x11
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #352]
	stp x6, x7, [x0, #368]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #128]
	ldp x14, x15, [x0, #144]
	mul x5, x12, x13
	mul x6, x12, x14
	mul x7, x12, x15
	umulh x2, x12, x13
	umulh x8, x12, x14
	umulh x9, x12, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adc x21, x9, x10
	mul x2, x13, x14
	mul x8, x13, x15
	umulh x9, x13, x14
	umulh x16, x13, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adc x22, x16, x10
	adds x21, x21, x9
	adc x22, x22, x10
	mul x2, x14, x15
	umulh x8, x14, x15
	adds x22, x22, x2
	adc x23, x8, x10
	adds x5, x5, x5
	adcs x6, x6, x6
	adcs x7, x7, x7
	adcs x21, x21, x21
	adcs x22, x22, x22
	adcs x23, x23, x23
	adc x24, x10, x10
	mul x4, x12, x12
	umulh x2, x12, x12
	mul x8, x13, x13
	umulh x9, x13, x13
	mul x16, x14, x14
	umulh x17, x14, x14
	mul x3, x15, x15
	umulh x11, x15, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adcs x22, x22, x17
	adcs x23, x23, x3
	adc x24, x24, x11
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #384]
	stp x6, x7, [x0, #400]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #384]
	ldr x9, [x0, #384]
	adds x4, x4, x9
	ldr x5, [x0, #392]
	ldr x9, [x0, #392]
	adcs x5, x5, x9
	ldr x6, [x0, #400]
	ldr x9, [x0, #400]
	adcs x6, x6, x9
	ldr x7, [x0, #408]
	ldr x9, [x0, #408]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	stp x4, x5, [x0, #384]
	stp x6, x7, [x0, #400]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #96]
	ldp x14, x15, [x0, #112]
	ldr x3, [x0, #64]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #72]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #80]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #88]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #416]
	stp x6, x7, [x0, #432]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #416]
	ldr x9, [x0, #416]
	adds x4, x4, x9
	ldr x5, [x0, #424]
	ldr x9, [x0, #424]
	adcs x5, x5, x9
	ldr x6, [x0, #432]
	ldr x9, [x0, #432]
	adcs x6, x6, x9
	ldr x7, [x0, #440]
	ldr x9, [x0, #440]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	stp x4, x5, [x0, #416]
	stp x6, x7, [x0, #432]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #352]
	ldr x9, [x0, #320]
	subs x4, x4, x9
	ldr x5, [x0, #360]
	ldr x9, [x0, #328]
	sbcs x5, x5, x9
	ldr x6, [x0, #368]
	ldr x9, [x0, #336]
	sbcs x6, x6, x9
	ldr x7, [x0, #376]
	ldr x9, [x0, #344]
	sbcs x7, x7, x9
	sbcs x8, x10, x10
	and x8, x8, x11
	subs x4, x4, x8
	sbcs x5, x5, x10
	sbcs x6, x6, x10
	sbcs x7, x7, x10
	stp x4, x5, [x0, #448]
	stp x6, x7, [x0, #464]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #384]
	ldr x9, [x0, #448]
	subs x4, x4, x9
	ldr x5, [x0, #392]
	ldr x9, [x0, #456]
	sbcs x5, x5, x9
	ldr x6, [x0, #400]
	ldr x9, [x0, #464]
	sbcs x6, x6, x9
	ldr x7, [x0, #408]
	ldr x9, [x0, #472]
	sbcs x7, x7, x9
	sbcs x8, x10, x10
	and x8, x8, x11
	subs x4, x4, x8
	sbcs x5, x5, x10
	sbcs x6, x6, x10
	sbcs x7, x7, x10
	sbcs x8, x10, x10
	and x8, x8, x11
	sub x4, x4, x8
	stp x4, x5, [x0, #480]
	stp x6, x7, [x0, #496]
	movz w10, #0, lsl #0
	movz w11, #38, lsl #0
	ldr x4, [x0, #320]
	ldr x9, [x0, #352]
	adds x4, x4, x9
	ldr x5, [x0, #328]
	ldr x9, [x0, #360]
	adcs x5, x5, x9
	ldr x6, [x0, #336]
	ldr x9, [x0, #368]
	adcs x6, x6, x9
	ldr x7, [x0, #344]
	ldr x9, [x0, #376]
	adcs x7, x7, x9
	csel x8, x11, x10, hs
	adds x4, x4, x8
	adcs x5, x5, x10
	adcs x6, x6, x10
	adcs x7, x7, x10
	str x4, [x0, #512]
	str x5, [x0, #520]
	str x6, [x0, #528]
	str x7, [x0, #536]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #480]
	ldp x14, x15, [x0, #496]
	ldr x3, [x0, #416]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #424]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #432]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #440]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #64]
	stp x6, x7, [x0, #80]
	movz w10, #0, lsl #0
	ldr x12, [x0, #512]
	ldr x13, [x0, #520]
	ldr x14, [x0, #528]
	ldr x15, [x0, #536]
	ldr x3, [x0, #448]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #456]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #464]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #472]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #96]
	stp x6, x7, [x0, #112]
	movz w10, #0, lsl #0
	ldp x12, x13, [x0, #448]
	ldp x14, x15, [x0, #464]
	ldr x3, [x0, #480]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #488]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #496]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #504]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #128]
	stp x6, x7, [x0, #144]
	movz w10, #0, lsl #0
	ldr x12, [x0, #512]
	ldr x13, [x0, #520]
	ldr x14, [x0, #528]
	ldr x15, [x0, #536]
	ldr x3, [x0, #416]
	mul x4, x3, x12
	mul x5, x3, x13
	mul x6, x3, x14
	mul x7, x3, x15
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adc x21, x16, x10
	ldr x3, [x0, #424]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x5, x5, x2
	adcs x6, x6, x8
	adcs x7, x7, x9
	adcs x21, x21, x16
	adc x22, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adc x22, x22, x16
	ldr x3, [x0, #432]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x6, x6, x2
	adcs x7, x7, x8
	adcs x21, x21, x9
	adcs x22, x22, x16
	adc x23, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adc x23, x23, x16
	ldr x3, [x0, #440]
	mul x2, x3, x12
	mul x8, x3, x13
	mul x9, x3, x14
	mul x16, x3, x15
	adds x7, x7, x2
	adcs x21, x21, x8
	adcs x22, x22, x9
	adcs x23, x23, x16
	adc x24, x10, x10
	umulh x2, x3, x12
	umulh x8, x3, x13
	umulh x9, x3, x14
	umulh x16, x3, x15
	adds x21, x21, x2
	adcs x22, x22, x8
	adcs x23, x23, x9
	adc x24, x24, x16
	movz w11, #38, lsl #0
	mul x2, x11, x21
	adds x4, x4, x2
	mul x8, x11, x22
	adcs x5, x5, x8
	mul x9, x11, x23
	adcs x6, x6, x9
	mul x16, x11, x24
	adcs x7, x7, x16
	adc x20, x10, x10
	umulh x2, x11, x21
	umulh x8, x11, x22
	umulh x9, x11, x23
	umulh x16, x11, x24
	adds x7, x7, x9
	adc x20, x20, x16
	adds x16, x7, x7
	adc x9, x20, x20
	lsr x7, x16, #1
	movz w11, #19, lsl #0
	mul x9, x9, x11
	adds x4, x4, x9
	adcs x5, x5, x2
	adcs x6, x6, x8
	adc x7, x7, x10
	stp x4, x5, [x0, #160]
	stp x6, x7, [x0, #176]
	sub x19, x19, #1
	cbnz x19, 22b
	movz w10, #0, lsl #0
	adrp x1, {VG_ED25519_COMB}
	add x1, x1, {VG_ED25519_COMB}
	movz w19, #0, lsl #0
23:
	dup v1.2d, x30
	bl {vg_ed25519_comb_step}
	umov x30, v1.d[0]
	add x19, x19, #10
	sub x8, x19, #260
	cbnz x8, 23b
	ret
	.p2align 6

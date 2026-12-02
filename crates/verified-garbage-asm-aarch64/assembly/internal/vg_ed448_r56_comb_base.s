// The functions of `src/internal/vg_ed448_r56_comb_base.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r56_comb_base:
	add x3, x0, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	mov v8.d[1], x21
	mov v9.d[1], x22
	mov v10.d[1], x23
	mov v11.d[1], x24
	mov v12.d[1], x25
	mov v13.d[1], x26
	mov v14.d[1], x27
	mov v15.d[1], x28
	str q8, [x3, #3792]
	str q9, [x3, #3808]
	str q10, [x3, #3824]
	str q11, [x3, #3840]
	str q12, [x3, #3856]
	str q13, [x3, #3872]
	str q14, [x3, #3888]
	str q15, [x3, #3904]
	str x19, [x3, #3920]
	str x30, [x3, #3928]
	add x19, x1, #0
	sub x9, x19, #56
	cbnz x9, 20f
	movz x4, #38435, lsl #0
	movk x4, #43583, lsl #16
	movk x4, #17643, lsl #32
	movk x4, #163, lsl #48
	str x4, [x3, #448]
	movz x4, #52686, lsl #0
	movk x4, #13618, lsl #16
	movk x4, #60763, lsl #32
	movk x4, #7, lsl #48
	str x4, [x3, #456]
	movz x4, #65193, lsl #0
	movk x4, #50070, lsl #16
	movk x4, #56585, lsl #32
	movk x4, #198, lsl #48
	str x4, [x3, #464]
	movz x4, #49813, lsl #0
	movk x4, #17507, lsl #16
	movk x4, #64221, lsl #32
	movk x4, #109, lsl #48
	str x4, [x3, #472]
	movz x4, #11506, lsl #0
	movk x4, #32801, lsl #16
	movk x4, #41183, lsl #32
	movk x4, #228, lsl #48
	str x4, [x3, #480]
	movz x4, #21749, lsl #0
	movk x4, #56547, lsl #16
	movk x4, #19041, lsl #32
	movk x4, #46, lsl #48
	str x4, [x3, #488]
	movz x4, #20297, lsl #0
	movk x4, #57406, lsl #16
	movk x4, #35698, lsl #32
	movk x4, #106, lsl #48
	str x4, [x3, #496]
	movz x4, #3199, lsl #0
	movk x4, #11452, lsl #16
	movk x4, #6650, lsl #32
	movk x4, #194, lsl #48
	str x4, [x3, #504]
	movz x4, #53698, lsl #0
	movk x4, #37828, lsl #16
	movk x4, #23894, lsl #32
	movk x4, #233, lsl #48
	str x4, [x3, #576]
	movz x4, #51060, lsl #0
	movk x4, #41005, lsl #16
	movk x4, #18359, lsl #32
	movk x4, #115, lsl #48
	str x4, [x3, #584]
	movz x4, #31169, lsl #0
	movk x4, #58081, lsl #16
	movk x4, #14976, lsl #32
	movk x4, #130, lsl #48
	str x4, [x3, #592]
	movz x4, #44464, lsl #0
	movk x4, #17907, lsl #16
	movk x4, #34745, lsl #32
	movk x4, #238, lsl #48
	str x4, [x3, #600]
	movz x4, #2121, lsl #0
	movk x4, #59229, lsl #16
	movk x4, #53833, lsl #32
	movk x4, #237, lsl #48
	str x4, [x3, #608]
	movz x4, #15585, lsl #0
	movk x4, #30890, lsl #16
	movk x4, #48467, lsl #32
	movk x4, #56, lsl #48
	str x4, [x3, #616]
	movz x4, #18333, lsl #0
	movk x4, #15858, lsl #16
	movk x4, #11193, lsl #32
	movk x4, #125, lsl #48
	str x4, [x3, #624]
	movz x4, #19969, lsl #0
	movk x4, #24294, lsl #16
	movk x4, #8, lsl #32
	movk x4, #29, lsl #48
	str x4, [x3, #632]
	b 21f
20:
	movz x4, #40889, lsl #0
	movk x4, #53304, lsl #16
	movk x4, #21892, lsl #32
	movk x4, #21, lsl #48
	str x4, [x3, #448]
	movz x4, #34979, lsl #0
	movk x4, #39535, lsl #16
	movk x4, #53631, lsl #32
	movk x4, #162, lsl #48
	str x4, [x3, #456]
	movz x4, #49673, lsl #0
	movk x4, #49605, lsl #16
	movk x4, #57642, lsl #32
	movk x4, #68, lsl #48
	str x4, [x3, #464]
	movz x4, #39728, lsl #0
	movk x4, #61073, lsl #16
	movk x4, #50023, lsl #32
	movk x4, #103, lsl #48
	str x4, [x3, #472]
	movz x4, #19014, lsl #0
	movk x4, #32862, lsl #16
	movk x4, #14095, lsl #32
	movk x4, #87, lsl #48
	str x4, [x3, #480]
	movz x4, #18506, lsl #0
	movk x4, #17153, lsl #16
	movk x4, #57982, lsl #32
	movk x4, #63, lsl #48
	str x4, [x3, #488]
	movz x4, #5009, lsl #0
	movk x4, #55911, lsl #16
	movk x4, #6791, lsl #32
	movk x4, #22, lsl #48
	str x4, [x3, #496]
	movz x4, #30368, lsl #0
	movk x4, #13178, lsl #16
	movk x4, #46257, lsl #32
	movk x4, #203, lsl #48
	str x4, [x3, #504]
	movz x4, #26372, lsl #0
	movk x4, #51336, lsl #16
	movk x4, #49764, lsl #32
	movk x4, #193, lsl #48
	str x4, [x3, #576]
	movz x4, #34801, lsl #0
	movk x4, #25567, lsl #16
	movk x4, #25285, lsl #32
	movk x4, #121, lsl #48
	str x4, [x3, #584]
	movz x4, #16783, lsl #0
	movk x4, #37354, lsl #16
	movk x4, #47778, lsl #32
	movk x4, #233, lsl #48
	str x4, [x3, #592]
	movz x4, #7526, lsl #0
	movk x4, #8406, lsl #16
	movk x4, #51910, lsl #32
	movk x4, #145, lsl #48
	str x4, [x3, #600]
	movz x4, #47567, lsl #0
	movk x4, #65316, lsl #16
	movk x4, #42641, lsl #32
	movk x4, #202, lsl #48
	str x4, [x3, #608]
	movz x4, #52518, lsl #0
	movk x4, #48233, lsl #16
	movk x4, #33224, lsl #32
	movk x4, #245, lsl #48
	str x4, [x3, #616]
	movz x4, #50638, lsl #0
	movk x4, #30629, lsl #16
	movk x4, #1919, lsl #32
	movk x4, #149, lsl #48
	str x4, [x3, #624]
	movz x4, #24839, lsl #0
	movk x4, #20452, lsl #16
	movk x4, #36350, lsl #32
	movk x4, #204, lsl #48
	str x4, [x3, #632]
21:
	movz x4, #1, lsl #0
	str x4, [x3, #704]
	movz x4, #0, lsl #48
	str x4, [x3, #712]
	movz x4, #0, lsl #48
	str x4, [x3, #720]
	movz x4, #0, lsl #48
	str x4, [x3, #728]
	movz x4, #0, lsl #48
	str x4, [x3, #736]
	movz x4, #0, lsl #48
	str x4, [x3, #744]
	movz x4, #0, lsl #48
	str x4, [x3, #752]
	movz x4, #0, lsl #48
	str x4, [x3, #760]
	ldr x4, [x3, #448]
	str x4, [x3, #512]
	ldr x4, [x3, #456]
	str x4, [x3, #520]
	ldr x4, [x3, #464]
	str x4, [x3, #528]
	ldr x4, [x3, #472]
	str x4, [x3, #536]
	ldr x4, [x3, #480]
	str x4, [x3, #544]
	ldr x4, [x3, #488]
	str x4, [x3, #552]
	ldr x4, [x3, #496]
	str x4, [x3, #560]
	ldr x4, [x3, #504]
	str x4, [x3, #568]
	ldr x4, [x3, #576]
	str x4, [x3, #640]
	ldr x4, [x3, #584]
	str x4, [x3, #648]
	ldr x4, [x3, #592]
	str x4, [x3, #656]
	ldr x4, [x3, #600]
	str x4, [x3, #664]
	ldr x4, [x3, #608]
	str x4, [x3, #672]
	ldr x4, [x3, #616]
	str x4, [x3, #680]
	ldr x4, [x3, #624]
	str x4, [x3, #688]
	ldr x4, [x3, #632]
	str x4, [x3, #696]
	ldr x4, [x3, #704]
	str x4, [x3, #768]
	ldr x4, [x3, #712]
	str x4, [x3, #776]
	ldr x4, [x3, #720]
	str x4, [x3, #784]
	ldr x4, [x3, #728]
	str x4, [x3, #792]
	ldr x4, [x3, #736]
	str x4, [x3, #800]
	ldr x4, [x3, #744]
	str x4, [x3, #808]
	ldr x4, [x3, #752]
	str x4, [x3, #816]
	ldr x4, [x3, #760]
	str x4, [x3, #824]
22:
	sub x19, x19, #1
	lsl x8, x19, #3
	add x8, x3, x8
	ldrb w2, [x8, #3079]
	add x2, x2, x2
	ldrb w9, [x8, #3078]
	add x2, x2, x9
	add x2, x2, x2
	ldrb w9, [x8, #3077]
	add x2, x2, x9
	add x2, x2, x2
	ldrb w9, [x8, #3076]
	add x2, x2, x9
	sub x9, x2, #8
	lsr x1, x9, #63
	movz w2, #0, lsl #0
	sub x1, x2, x1
	eor x2, x9, x1
	sub x2, x2, x1
	sub x5, x2, #1
	lsr x5, x5, #63
	sub x10, x2, #1
	lsr x10, x10, #63
	sub x11, x2, #2
	lsr x11, x11, #63
	sub x13, x2, #3
	lsr x13, x13, #63
	sub x14, x2, #4
	lsr x14, x14, #63
	sub x15, x2, #5
	lsr x15, x15, #63
	sub x16, x2, #6
	lsr x16, x16, #63
	sub x17, x2, #7
	lsr x17, x17, #63
	sub x4, x2, #8
	lsr x4, x4, #63
	sub x10, x10, x11
	sub x11, x11, x13
	sub x13, x13, x14
	sub x14, x14, x15
	sub x15, x15, x16
	sub x16, x16, x17
	sub x17, x17, x4
	sub x4, x4, #1
	ldrb w2, [x8, #3075]
	add x2, x2, x2
	ldrb w9, [x8, #3074]
	add x2, x2, x9
	add x2, x2, x2
	ldrb w9, [x8, #3073]
	add x2, x2, x9
	add x2, x2, x2
	ldrb w9, [x8, #3072]
	add x2, x2, x9
	sub x9, x2, #8
	lsr x1, x9, #63
	movz w2, #0, lsl #0
	sub x1, x2, x1
	eor x2, x9, x1
	sub x2, x2, x1
	sub x0, x2, #1
	lsr x0, x0, #63
	sub x21, x2, #1
	lsr x21, x21, #63
	sub x22, x2, #2
	lsr x22, x22, #63
	sub x23, x2, #3
	lsr x23, x23, #63
	sub x24, x2, #4
	lsr x24, x24, #63
	sub x25, x2, #5
	lsr x25, x25, #63
	sub x26, x2, #6
	lsr x26, x26, #63
	sub x27, x2, #7
	lsr x27, x27, #63
	sub x28, x2, #8
	lsr x28, x28, #63
	sub x21, x21, x22
	sub x22, x22, x23
	sub x23, x23, x24
	sub x24, x24, x25
	sub x25, x25, x26
	sub x26, x26, x27
	sub x27, x27, x28
	sub x28, x28, #1
	adrp x9, {VG_X448_COMB}
	add x9, x9, {VG_X448_COMB}
	lsl x8, x19, #10
	add x9, x9, x8
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #0]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #64]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #128]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #192]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #256]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #320]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #384]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #448]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #832]
	str x2, [x3, #896]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #8]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #72]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #136]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #200]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #264]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #328]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #392]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #456]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #840]
	str x2, [x3, #904]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #16]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #80]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #144]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #208]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #272]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #336]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #400]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #464]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #848]
	str x2, [x3, #912]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #24]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #88]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #152]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #216]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #280]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #344]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #408]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #472]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #856]
	str x2, [x3, #920]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #32]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #96]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #160]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #224]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #288]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #352]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #416]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #480]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #864]
	str x2, [x3, #928]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #40]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #104]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #168]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #232]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #296]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #360]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #424]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #488]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #872]
	str x2, [x3, #936]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #48]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #112]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #176]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #240]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #304]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #368]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #432]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #496]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #880]
	str x2, [x3, #944]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #56]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #120]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #184]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #248]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #312]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #376]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #440]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #504]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #888]
	str x2, [x3, #952]
	add x1, x5, #0
	add x2, x0, #0
	ldr x6, [x9, #512]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #576]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #640]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #704]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #768]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #832]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #896]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #960]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #960]
	str x2, [x3, #1024]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #520]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #584]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #648]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #712]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #776]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #840]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #904]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #968]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #968]
	str x2, [x3, #1032]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #528]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #592]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #656]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #720]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #784]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #848]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #912]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #976]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #976]
	str x2, [x3, #1040]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #536]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #600]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #664]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #728]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #792]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #856]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #920]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #984]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #984]
	str x2, [x3, #1048]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #544]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #608]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #672]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #736]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #800]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #864]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #928]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #992]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #992]
	str x2, [x3, #1056]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #552]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #616]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #680]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #744]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #808]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #872]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #936]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #1000]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #1000]
	str x2, [x3, #1064]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #560]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #624]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #688]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #752]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #816]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #880]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #944]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #1008]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #1008]
	str x2, [x3, #1072]
	movz w1, #0, lsl #0
	movz w2, #0, lsl #0
	ldr x6, [x9, #568]
	and x7, x6, x10
	orr x1, x1, x7
	and x7, x6, x21
	orr x2, x2, x7
	ldr x6, [x9, #632]
	and x7, x6, x11
	orr x1, x1, x7
	and x7, x6, x22
	orr x2, x2, x7
	ldr x6, [x9, #696]
	and x7, x6, x13
	orr x1, x1, x7
	and x7, x6, x23
	orr x2, x2, x7
	ldr x6, [x9, #760]
	and x7, x6, x14
	orr x1, x1, x7
	and x7, x6, x24
	orr x2, x2, x7
	ldr x6, [x9, #824]
	and x7, x6, x15
	orr x1, x1, x7
	and x7, x6, x25
	orr x2, x2, x7
	ldr x6, [x9, #888]
	and x7, x6, x16
	orr x1, x1, x7
	and x7, x6, x26
	orr x2, x2, x7
	ldr x6, [x9, #952]
	and x7, x6, x17
	orr x1, x1, x7
	and x7, x6, x27
	orr x2, x2, x7
	ldr x6, [x9, #1016]
	and x7, x6, x4
	orr x1, x1, x7
	and x7, x6, x28
	orr x2, x2, x7
	str x1, [x3, #1016]
	str x2, [x3, #1080]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #2496]
	ldr x5, [x3, #832]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1344]
	ldr x4, [x3, #2504]
	ldr x5, [x3, #840]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1352]
	ldr x4, [x3, #2512]
	ldr x5, [x3, #848]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1360]
	ldr x4, [x3, #2520]
	ldr x5, [x3, #856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1368]
	ldr x4, [x3, #2528]
	ldr x5, [x3, #864]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #1376]
	ldr x4, [x3, #2536]
	ldr x5, [x3, #872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1384]
	ldr x4, [x3, #2544]
	ldr x5, [x3, #880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1392]
	ldr x4, [x3, #2552]
	ldr x5, [x3, #888]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1400]
	lsl x6, x19, #3
	add x6, x3, x6
	ldrb w6, [x6, #3079]
	sub x6, x6, #1
	ldr x4, [x3, #832]
	ldr x5, [x3, #1344]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #832]
	str x5, [x3, #1344]
	ldr x4, [x3, #840]
	ldr x5, [x3, #1352]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #840]
	str x5, [x3, #1352]
	ldr x4, [x3, #848]
	ldr x5, [x3, #1360]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #848]
	str x5, [x3, #1360]
	ldr x4, [x3, #856]
	ldr x5, [x3, #1368]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #856]
	str x5, [x3, #1368]
	ldr x4, [x3, #864]
	ldr x5, [x3, #1376]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #864]
	str x5, [x3, #1376]
	ldr x4, [x3, #872]
	ldr x5, [x3, #1384]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #872]
	str x5, [x3, #1384]
	ldr x4, [x3, #880]
	ldr x5, [x3, #1392]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #880]
	str x5, [x3, #1392]
	ldr x4, [x3, #888]
	ldr x5, [x3, #1400]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #888]
	str x5, [x3, #1400]
	bl {vg_ed448_r56_add_affine}
	add x3, x3, #64
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #2496]
	ldr x5, [x3, #832]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1344]
	ldr x4, [x3, #2504]
	ldr x5, [x3, #840]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1352]
	ldr x4, [x3, #2512]
	ldr x5, [x3, #848]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1360]
	ldr x4, [x3, #2520]
	ldr x5, [x3, #856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1368]
	ldr x4, [x3, #2528]
	ldr x5, [x3, #864]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #1376]
	ldr x4, [x3, #2536]
	ldr x5, [x3, #872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1384]
	ldr x4, [x3, #2544]
	ldr x5, [x3, #880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1392]
	ldr x4, [x3, #2552]
	ldr x5, [x3, #888]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1400]
	lsl x6, x19, #3
	add x6, x3, x6
	ldrb w6, [x6, #3011]
	sub x6, x6, #1
	ldr x4, [x3, #832]
	ldr x5, [x3, #1344]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #832]
	str x5, [x3, #1344]
	ldr x4, [x3, #840]
	ldr x5, [x3, #1352]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #840]
	str x5, [x3, #1352]
	ldr x4, [x3, #848]
	ldr x5, [x3, #1360]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #848]
	str x5, [x3, #1360]
	ldr x4, [x3, #856]
	ldr x5, [x3, #1368]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #856]
	str x5, [x3, #1368]
	ldr x4, [x3, #864]
	ldr x5, [x3, #1376]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #864]
	str x5, [x3, #1376]
	ldr x4, [x3, #872]
	ldr x5, [x3, #1384]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #872]
	str x5, [x3, #1384]
	ldr x4, [x3, #880]
	ldr x5, [x3, #1392]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #880]
	str x5, [x3, #1392]
	ldr x4, [x3, #888]
	ldr x5, [x3, #1400]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #888]
	str x5, [x3, #1400]
	bl {vg_ed448_r56_add_affine}
	sub x3, x3, #64
	cbnz x19, 22b
	ldr x4, [x3, #512]
	str x4, [x3, #64]
	ldr x4, [x3, #520]
	str x4, [x3, #72]
	ldr x4, [x3, #528]
	str x4, [x3, #80]
	ldr x4, [x3, #536]
	str x4, [x3, #88]
	ldr x4, [x3, #544]
	str x4, [x3, #96]
	ldr x4, [x3, #552]
	str x4, [x3, #104]
	ldr x4, [x3, #560]
	str x4, [x3, #112]
	ldr x4, [x3, #568]
	str x4, [x3, #120]
	ldr x4, [x3, #640]
	str x4, [x3, #192]
	ldr x4, [x3, #648]
	str x4, [x3, #200]
	ldr x4, [x3, #656]
	str x4, [x3, #208]
	ldr x4, [x3, #664]
	str x4, [x3, #216]
	ldr x4, [x3, #672]
	str x4, [x3, #224]
	ldr x4, [x3, #680]
	str x4, [x3, #232]
	ldr x4, [x3, #688]
	str x4, [x3, #240]
	ldr x4, [x3, #696]
	str x4, [x3, #248]
	ldr x4, [x3, #768]
	str x4, [x3, #320]
	ldr x4, [x3, #776]
	str x4, [x3, #328]
	ldr x4, [x3, #784]
	str x4, [x3, #336]
	ldr x4, [x3, #792]
	str x4, [x3, #344]
	ldr x4, [x3, #800]
	str x4, [x3, #352]
	ldr x4, [x3, #808]
	str x4, [x3, #360]
	ldr x4, [x3, #816]
	str x4, [x3, #368]
	ldr x4, [x3, #824]
	str x4, [x3, #376]
	ldr q8, [x3, #3792]
	ldr q9, [x3, #3808]
	ldr q10, [x3, #3824]
	ldr q11, [x3, #3840]
	ldr q12, [x3, #3856]
	ldr q13, [x3, #3872]
	ldr q14, [x3, #3888]
	ldr q15, [x3, #3904]
	umov x21, v8.d[1]
	umov x22, v9.d[1]
	umov x23, v10.d[1]
	umov x24, v11.d[1]
	umov x25, v12.d[1]
	umov x26, v13.d[1]
	umov x27, v14.d[1]
	umov x28, v15.d[1]
	ldr x19, [x3, #3920]
	ldr x30, [x3, #3928]
	ret
	.p2align 6

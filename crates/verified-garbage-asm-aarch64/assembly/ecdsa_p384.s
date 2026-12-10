// The functions of `src/ecdsa_p384.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p384_verify:
	sub sp, sp, #80
	add x5, sp, #0
	lsr x10, x2, #7
	movz x11, #127, lsl #0
	and x12, x2, x11
	add x12, x12, #80
	lsr x12, x12, #7
	orr x11, x10, x12
	cbnz x11, 20f
	b 21f
20:
	movz x2, #48, lsl #0
21:
	movz x12, #0, lsl #0
	str x12, [x5, #0]
	str x12, [x5, #8]
	str x12, [x5, #16]
	str x12, [x5, #24]
	str x12, [x5, #32]
	str x12, [x5, #40]
	str x12, [x5, #48]
	str x12, [x5, #56]
	str x12, [x5, #64]
	add x13, x5, #48
	sub x13, x13, x2
	cbz x2, 22f
23:
	ldrb w9, [x1, #0]
	strb w9, [x13, #0]
	add x1, x1, #1
	add x13, x13, #1
	sub x2, x2, #1
	cbnz x2, 23b
22:
	add x1, x5, #0
	add x2, x3, #0
	add x3, x4, #0
	add x4, x3, #0
	add x6, x0, #0
	add x3, x2, #0
	add x8, x2, #48
	add x2, x0, #1
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	ldr x5, [x3, #40]
	rev x5, x5
	str x5, [x0, #1552]
	ldr x5, [x3, #32]
	rev x5, x5
	str x5, [x0, #1560]
	ldr x5, [x3, #24]
	rev x5, x5
	str x5, [x0, #1568]
	ldr x5, [x3, #16]
	rev x5, x5
	str x5, [x0, #1576]
	ldr x5, [x3, #8]
	rev x5, x5
	str x5, [x0, #1584]
	ldr x5, [x3, #0]
	rev x5, x5
	str x5, [x0, #1592]
	ldr x5, [x1, #40]
	rev x5, x5
	str x5, [x0, #1600]
	ldr x5, [x1, #32]
	rev x5, x5
	str x5, [x0, #1608]
	ldr x5, [x1, #24]
	rev x5, x5
	str x5, [x0, #1616]
	ldr x5, [x1, #16]
	rev x5, x5
	str x5, [x0, #1624]
	ldr x5, [x1, #8]
	rev x5, x5
	str x5, [x0, #1632]
	ldr x5, [x1, #0]
	rev x5, x5
	str x5, [x0, #1640]
	ldr x5, [x2, #40]
	rev x5, x5
	str x5, [x0, #1648]
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #1656]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1664]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1672]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1680]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1688]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	str x1, [x0, #64]
	movz x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #72]
	movn x1, #1, lsl #0
	str x1, [x0, #80]
	movn x1, #0, lsl #48
	str x1, [x0, #88]
	str x1, [x0, #96]
	str x1, [x0, #104]
	movz x1, #10611, lsl #0
	movk x1, #52421, lsl #16
	movk x1, #6506, lsl #32
	movk x1, #60652, lsl #48
	str x1, [x0, #112]
	movz x1, #42874, lsl #0
	movk x1, #18608, lsl #16
	movk x1, #3506, lsl #32
	movk x1, #22554, lsl #48
	str x1, [x0, #120]
	movz x1, #11743, lsl #0
	movk x1, #62519, lsl #16
	movk x1, #19841, lsl #32
	movk x1, #51043, lsl #48
	str x1, [x0, #128]
	movn x1, #0, lsl #48
	str x1, [x0, #136]
	str x1, [x0, #144]
	str x1, [x0, #152]
	movz x1, #0, lsl #48
	str x1, [x0, #208]
	str x1, [x0, #216]
	str x1, [x0, #224]
	str x1, [x0, #232]
	str x1, [x0, #240]
	str x1, [x0, #248]
	movz x1, #1, lsl #0
	str x1, [x0, #256]
	movz x1, #0, lsl #48
	str x1, [x0, #264]
	str x1, [x0, #272]
	str x1, [x0, #280]
	str x1, [x0, #288]
	str x1, [x0, #296]
	movn x1, #65534, lsl #0
	movk x1, #0, lsl #16
	str x1, [x0, #304]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	str x1, [x0, #312]
	movz x1, #1, lsl #0
	str x1, [x0, #320]
	movz x1, #0, lsl #48
	str x1, [x0, #328]
	str x1, [x0, #336]
	str x1, [x0, #344]
	movz x1, #65532, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #3, lsl #32
	str x1, [x0, #352]
	movz x1, #65532, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #360]
	movn x1, #4, lsl #0
	str x1, [x0, #368]
	movn x1, #0, lsl #48
	str x1, [x0, #376]
	str x1, [x0, #384]
	str x1, [x0, #392]
	movz x1, #11724, lsl #0
	movk x1, #40257, lsl #16
	movk x1, #34929, lsl #32
	movk x1, #2065, lsl #48
	str x1, [x0, #400]
	movz x1, #13036, lsl #0
	movk x1, #31308, lsl #16
	movk x1, #44504, lsl #32
	movk x1, #63273, lsl #48
	str x1, [x0, #408]
	movz x1, #558, lsl #0
	movk x1, #6432, lsl #16
	movk x1, #8347, lsl #32
	movk x1, #30706, lsl #48
	str x1, [x0, #416]
	movz x1, #35554, lsl #0
	movk x1, #38035, lsl #16
	movk x1, #19438, lsl #32
	movk x1, #58167, lsl #48
	str x1, [x0, #424]
	movz x1, #8340, lsl #0
	movk x1, #7938, lsl #16
	movk x1, #8692, lsl #32
	movk x1, #46635, lsl #48
	str x1, [x0, #432]
	movz x1, #49145, lsl #0
	movk x1, #24655, lsl #16
	movk x1, #4427, lsl #32
	movk x1, #52488, lsl #48
	str x1, [x0, #440]
	movz x1, #46376, lsl #0
	movk x1, #18880, lsl #16
	movk x1, #30054, lsl #32
	movk x1, #15824, lsl #48
	str x1, [x0, #448]
	movz x1, #52792, lsl #0
	movk x1, #41174, lsl #16
	movk x1, #30946, lsl #32
	movk x1, #8419, lsl #48
	str x1, [x0, #456]
	movz x1, #19822, lsl #0
	movk x1, #21531, lsl #16
	movk x1, #15100, lsl #32
	movk x1, #34716, lsl #48
	str x1, [x0, #464]
	movz x1, #3839, lsl #0
	movk x1, #22947, lsl #16
	movk x1, #34436, lsl #32
	movk x1, #25684, lsl #48
	str x1, [x0, #472]
	movz x1, #56875, lsl #0
	movk x1, #24910, lsl #16
	movk x1, #63267, lsl #32
	movk x1, #33071, lsl #48
	str x1, [x0, #480]
	movz x1, #5395, lsl #0
	movk x1, #10654, lsl #16
	movk x1, #44482, lsl #32
	movk x1, #19770, lsl #48
	str x1, [x0, #488]
	movz x1, #42238, lsl #0
	movk x1, #19203, lsl #16
	movk x1, #15789, lsl #32
	movk x1, #8964, lsl #48
	str x1, [x0, #496]
	movz x1, #43436, lsl #0
	movk x1, #31668, lsl #16
	movk x1, #43199, lsl #32
	movk x1, #41407, lsl #48
	str x1, [x0, #504]
	movz x1, #45136, lsl #0
	movk x1, #11907, lsl #16
	movk x1, #59222, lsl #32
	movk x1, #35757, lsl #48
	str x1, [x0, #512]
	movz x1, #65497, lsl #0
	movk x1, #26868, lsl #16
	movk x1, #21017, lsl #32
	movk x1, #50883, lsl #48
	str x1, [x0, #520]
	movz x1, #43072, lsl #0
	movk x1, #14697, lsl #16
	movk x1, #550, lsl #32
	movk x1, #56704, lsl #48
	str x1, [x0, #528]
	movz x1, #50665, lsl #0
	movk x1, #23061, lsl #16
	movk x1, #43970, lsl #32
	movk x1, #11128, lsl #48
	str x1, [x0, #536]
	movz x1, #2473, lsl #0
	movk x1, #6580, lsl #16
	movk x1, #39716, lsl #32
	movk x1, #11569, lsl #48
	str x1, [x0, #544]
	movz x1, #42009, lsl #0
	movk x1, #57114, lsl #16
	movk x1, #33253, lsl #32
	movk x1, #65341, lsl #48
	str x1, [x0, #552]
	movz x1, #10567, lsl #0
	movk x1, #64696, lsl #16
	movk x1, #18490, lsl #32
	movk x1, #48190, lsl #48
	str x1, [x0, #560]
	movz x1, #7365, lsl #0
	movk x1, #19115, lsl #16
	movk x1, #18711, lsl #32
	movk x1, #54285, lsl #48
	str x1, [x0, #568]
	movz x1, #26773, lsl #0
	movk x1, #10278, lsl #16
	movk x1, #23418, lsl #32
	movk x1, #16304, lsl #48
	str x1, [x0, #576]
	movz x1, #48929, lsl #0
	movk x1, #11065, lsl #16
	movk x1, #60929, lsl #32
	movk x1, #3204, lsl #48
	str x1, [x0, #584]
	movz x1, #54925, lsl #0
	movk x1, #13114, lsl #16
	movk x1, #59029, lsl #32
	movk x1, #4883, lsl #48
	str x1, [x0, #592]
	movz x1, #22661, lsl #0
	movk x1, #46927, lsl #16
	movk x1, #62029, lsl #32
	movk x1, #42981, lsl #48
	str x1, [x0, #600]
	movz x1, #53792, lsl #0
	movk x1, #3016, lsl #16
	movk x1, #45694, lsl #32
	movk x1, #14492, lsl #48
	str x1, [x0, #608]
	movz x1, #0, lsl #48
	str x1, [x0, #616]
	str x1, [x0, #624]
	str x1, [x0, #632]
	movz x1, #0, lsl #48
	str x1, [x0, #736]
	str x1, [x0, #744]
	str x1, [x0, #752]
	str x1, [x0, #760]
	str x1, [x0, #768]
	str x1, [x0, #776]
	movn x1, #65534, lsl #0
	movk x1, #0, lsl #16
	str x1, [x0, #784]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	str x1, [x0, #792]
	movz x1, #1, lsl #0
	str x1, [x0, #800]
	movz x1, #0, lsl #48
	str x1, [x0, #808]
	str x1, [x0, #816]
	str x1, [x0, #824]
	movz x1, #0, lsl #48
	str x1, [x0, #832]
	str x1, [x0, #840]
	str x1, [x0, #848]
	str x1, [x0, #856]
	str x1, [x0, #864]
	str x1, [x0, #872]
	movn x1, #0, lsl #48
	str x1, [x0, #2176]
	movz x19, #48, lsl #0
	movz x5, #1, lsl #0
24:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1552]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #2224]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #2225]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #2226]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #2227]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #2228]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #2229]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #2230]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #2231]
	cbnz x19, 24b
	ldr x5, [x8, #40]
	rev x5, x5
	str x5, [x0, #1504]
	ldr x5, [x8, #32]
	rev x5, x5
	str x5, [x0, #1512]
	ldr x5, [x8, #24]
	rev x5, x5
	str x5, [x0, #1520]
	ldr x5, [x8, #16]
	rev x5, x5
	str x5, [x0, #1528]
	ldr x5, [x8, #8]
	rev x5, x5
	str x5, [x0, #1536]
	ldr x5, [x8, #0]
	rev x5, x5
	str x5, [x0, #1544]
	movz x1, #1, lsl #0
	movk x1, #65534, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1936]
	movz x1, #2, lsl #32
	str x1, [x0, #1944]
	movz x1, #65534, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1952]
	movz x1, #2, lsl #32
	str x1, [x0, #1960]
	movz x1, #1, lsl #0
	str x1, [x0, #1968]
	movz x1, #0, lsl #48
	str x1, [x0, #1976]
	movz x1, #11724, lsl #0
	movk x1, #40257, lsl #16
	movk x1, #34929, lsl #32
	movk x1, #2065, lsl #48
	str x1, [x0, #1984]
	movz x1, #13036, lsl #0
	movk x1, #31308, lsl #16
	movk x1, #44504, lsl #32
	movk x1, #63273, lsl #48
	str x1, [x0, #1992]
	movz x1, #558, lsl #0
	movk x1, #6432, lsl #16
	movk x1, #8347, lsl #32
	movk x1, #30706, lsl #48
	str x1, [x0, #2000]
	movz x1, #35554, lsl #0
	movk x1, #38035, lsl #16
	movk x1, #19438, lsl #32
	movk x1, #58167, lsl #48
	str x1, [x0, #2008]
	movz x1, #8340, lsl #0
	movk x1, #7938, lsl #16
	movk x1, #8692, lsl #32
	movk x1, #46635, lsl #48
	str x1, [x0, #2016]
	movz x1, #49145, lsl #0
	movk x1, #24655, lsl #16
	movk x1, #4427, lsl #32
	movk x1, #52488, lsl #48
	str x1, [x0, #2024]
	add x2, x6, #49
	ldr x5, [x2, #40]
	rev x5, x5
	str x5, [x0, #1792]
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #1800]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1808]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1816]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1824]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1832]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	mov v28.d[0], x30
	bl {vg_p384_check_point}
	umov x30, v28.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1560]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1568]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1576]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1584]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1592]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #1560]
	orr x1, x1, x2
	ldr x2, [x0, #1568]
	orr x1, x1, x2
	ldr x2, [x0, #1576]
	orr x1, x1, x2
	ldr x2, [x0, #1584]
	orr x1, x1, x2
	ldr x2, [x0, #1592]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1504]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1512]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1520]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1528]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1536]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1544]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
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
	ldr x2, [x0, #1544]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	mov v29.d[0], x30
	movz x1, #1840, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #544, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #112]
	str x1, [x0, #3816]
	ldr x1, [x0, #120]
	str x1, [x0, #3824]
	ldr x1, [x0, #128]
	str x1, [x0, #3832]
	ldr x1, [x0, #136]
	str x1, [x0, #3840]
	ldr x1, [x0, #144]
	str x1, [x0, #3848]
	ldr x1, [x0, #152]
	str x1, [x0, #3856]
	ldr x1, [x0, #1840]
	str x1, [x0, #3864]
	ldr x1, [x0, #1848]
	str x1, [x0, #3872]
	ldr x1, [x0, #1856]
	str x1, [x0, #3880]
	ldr x1, [x0, #1864]
	str x1, [x0, #3888]
	ldr x1, [x0, #1872]
	str x1, [x0, #3896]
	ldr x1, [x0, #1880]
	str x1, [x0, #3904]
	movz x1, #65113, lsl #0
	movk x1, #19157, lsl #16
	movk x1, #40527, lsl #32
	movk x1, #34970, lsl #48
	str x1, [x0, #3912]
	movz x1, #34653, lsl #0
	movk x1, #12705, lsl #16
	movk x1, #4138, lsl #32
	movk x1, #29337, lsl #48
	str x1, [x0, #3920]
	movz x1, #57580, lsl #0
	movk x1, #64147, lsl #16
	movk x1, #41133, lsl #32
	movk x1, #37663, lsl #48
	str x1, [x0, #3928]
	movz x1, #7780, lsl #0
	movk x1, #1274, lsl #16
	movk x1, #14067, lsl #32
	movk x1, #6192, lsl #48
	str x1, [x0, #3936]
	movz x1, #11768, lsl #0
	movk x1, #22758, lsl #16
	movk x1, #47701, lsl #32
	movk x1, #27208, lsl #48
	str x1, [x0, #3944]
	movz x1, #44704, lsl #0
	movk x1, #13124, lsl #16
	movk x1, #53569, lsl #32
	movk x1, #33499, lsl #48
	str x1, [x0, #3952]
	movz x1, #56389, lsl #0
	movk x1, #59535, lsl #16
	movk x1, #24713, lsl #32
	movk x1, #28372, lsl #48
	str x1, [x0, #3960]
	mov v29.d[0], x30
	bl {vg_inv6}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1984, lsl #0
	movz x2, #1600, lsl #0
	movz x3, #544, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1552, lsl #0
	movz x3, #544, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #1984, lsl #0
	movz x3, #1456, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #1936, lsl #0
	movz x3, #1456, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1696, lsl #0
	movz x2, #2032, lsl #0
	movz x3, #256, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1744, lsl #0
	movz x2, #2080, lsl #0
	movz x3, #256, lsl #0
	bl {vg_p384_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #304]
	str x1, [x0, #4720]
	ldr x1, [x0, #312]
	str x1, [x0, #4728]
	ldr x1, [x0, #320]
	str x1, [x0, #4736]
	ldr x1, [x0, #328]
	str x1, [x0, #4744]
	ldr x1, [x0, #336]
	str x1, [x0, #4752]
	ldr x1, [x0, #344]
	str x1, [x0, #4760]
	ldr x1, [x0, #1888]
	str x1, [x0, #4768]
	ldr x1, [x0, #1896]
	str x1, [x0, #4776]
	ldr x1, [x0, #1904]
	str x1, [x0, #4784]
	ldr x1, [x0, #1912]
	str x1, [x0, #4792]
	ldr x1, [x0, #1920]
	str x1, [x0, #4800]
	ldr x1, [x0, #1928]
	str x1, [x0, #4808]
	ldr x1, [x0, #2128]
	str x1, [x0, #4816]
	ldr x1, [x0, #2136]
	str x1, [x0, #4824]
	ldr x1, [x0, #2144]
	str x1, [x0, #4832]
	ldr x1, [x0, #2152]
	str x1, [x0, #4840]
	ldr x1, [x0, #2160]
	str x1, [x0, #4848]
	ldr x1, [x0, #2168]
	str x1, [x0, #4856]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	add x26, x0, #624
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	add x26, x0, #96
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #672
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #720
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #672
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	bl {vg_p384_plain_double}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #192
	bl {vg_p384_plain_mul}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #192
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #816
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1536
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #816
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1584
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1632
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1632
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1680
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #816
	bl {vg_p384_plain_mul}
	add x26, x0, #864
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1632
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #864
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1632
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1680
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1728
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1728
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1776
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #864
	bl {vg_p384_plain_mul}
	add x26, x0, #912
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1728
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #912
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1728
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1776
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1824
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1824
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1872
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #912
	bl {vg_p384_plain_mul}
	add x26, x0, #960
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1824
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #960
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1824
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1872
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1920
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1920
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #1968
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #960
	bl {vg_p384_plain_mul}
	add x26, x0, #1008
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #1920
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1008
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #1920
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #1968
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2016
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2016
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2064
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1008
	bl {vg_p384_plain_mul}
	add x26, x0, #1056
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2016
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1056
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2016
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #2064
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2112
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2112
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2160
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1056
	bl {vg_p384_plain_mul}
	add x26, x0, #1104
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2112
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1104
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2112
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #2160
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #336
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #192
	bl {vg_p384_plain_add}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2208
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2208
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2256
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1104
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #624
	bl {vg_p384_plain_mul}
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	ldr x28, [x0, #3976]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x1, [x0, #4672]
	str x1, [x0, #832]
	ldr x1, [x0, #4680]
	str x1, [x0, #840]
	ldr x1, [x0, #4688]
	str x1, [x0, #848]
	ldr x1, [x0, #4696]
	str x1, [x0, #856]
	ldr x1, [x0, #4704]
	str x1, [x0, #864]
	ldr x1, [x0, #4712]
	str x1, [x0, #872]
	ldr x1, [x0, #64]
	str x1, [x0, #3816]
	ldr x1, [x0, #72]
	str x1, [x0, #3824]
	ldr x1, [x0, #80]
	str x1, [x0, #3832]
	ldr x1, [x0, #88]
	str x1, [x0, #3840]
	ldr x1, [x0, #96]
	str x1, [x0, #3848]
	ldr x1, [x0, #104]
	str x1, [x0, #3856]
	ldr x1, [x0, #832]
	str x1, [x0, #3864]
	ldr x1, [x0, #840]
	str x1, [x0, #3872]
	ldr x1, [x0, #848]
	str x1, [x0, #3880]
	ldr x1, [x0, #856]
	str x1, [x0, #3888]
	ldr x1, [x0, #864]
	str x1, [x0, #3896]
	ldr x1, [x0, #872]
	str x1, [x0, #3904]
	movz x1, #0, lsl #48
	str x1, [x0, #3912]
	movz x1, #2048, lsl #0
	movk x1, #61440, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #3920]
	movz x1, #2047, lsl #0
	movk x1, #4096, lsl #32
	str x1, [x0, #3928]
	movz x1, #61440, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #3936]
	movz x1, #2047, lsl #0
	movk x1, #4096, lsl #32
	str x1, [x0, #3944]
	movz x1, #2048, lsl #0
	str x1, [x0, #3952]
	movz x1, #1, lsl #0
	movk x1, #1, lsl #32
	str x1, [x0, #3960]
	mov v29.d[0], x30
	bl {vg_inv6}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #4672]
	ldr x1, [x0, #1464]
	str x1, [x0, #4680]
	ldr x1, [x0, #1472]
	str x1, [x0, #4688]
	ldr x1, [x0, #1480]
	str x1, [x0, #4696]
	ldr x1, [x0, #1488]
	str x1, [x0, #4704]
	ldr x1, [x0, #1496]
	str x1, [x0, #4712]
	ldr x5, [x0, #1696]
	ldr x6, [x0, #1704]
	ldr x7, [x0, #1712]
	ldr x8, [x0, #1720]
	ldr x9, [x0, #1728]
	ldr x10, [x0, #1736]
	movz x11, #0, lsl #0
	movz x12, #511, lsl #0
	movz x13, #256, lsl #0
	movz x14, #0, lsl #0
	movz x15, #1, lsl #0
	movz x19, #385, lsl #0
	add x20, x0, #3152
25:
	and x1, x5, x15
	cbnz x1, 26f
	movz x2, #0, lsl #0
	b 27f
26:
	and x2, x5, x12
	and x3, x2, x13
	lsl x3, x3, #1
	sub x2, x2, x3
27:
	strb w2, [x20, #0]
	lsr x3, x2, #8
	strb w3, [x20, #1]
	add x20, x20, #2
	lsr x3, x2, #63
	sub x3, x14, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	lsr x11, x11, #1
	sub x19, x19, #1
	cbnz x19, 25b
	ldr x5, [x0, #1744]
	ldr x6, [x0, #1752]
	ldr x7, [x0, #1760]
	ldr x8, [x0, #1768]
	ldr x9, [x0, #1776]
	ldr x10, [x0, #1784]
	movz x11, #0, lsl #0
	movz x12, #31, lsl #0
	movz x13, #16, lsl #0
	movz x14, #0, lsl #0
	movz x15, #1, lsl #0
	movz x19, #385, lsl #0
	add x20, x0, #2704
28:
	and x1, x5, x15
	cbnz x1, 29f
	movz x2, #0, lsl #0
	b 210f
29:
	and x2, x5, x12
	and x3, x2, x13
	lsl x3, x3, #1
	sub x2, x2, x3
210:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x14, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	lsr x11, x11, #1
	sub x19, x19, #1
	cbnz x19, 28b
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2208
	mov v22.d[0], x26
	add x26, x0, #2208
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2256
	mov v22.d[0], x26
	add x26, x0, #2256
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1104
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2112
	mov v22.d[0], x26
	add x26, x0, #2112
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2160
	mov v22.d[0], x26
	add x26, x0, #2160
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1056
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2016
	mov v22.d[0], x26
	add x26, x0, #2016
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2064
	mov v22.d[0], x26
	add x26, x0, #2064
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1008
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1920
	mov v22.d[0], x26
	add x26, x0, #1920
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1968
	mov v22.d[0], x26
	add x26, x0, #1968
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #960
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1824
	mov v22.d[0], x26
	add x26, x0, #1824
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1872
	mov v22.d[0], x26
	add x26, x0, #1872
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #912
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1728
	mov v22.d[0], x26
	add x26, x0, #1728
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1776
	mov v22.d[0], x26
	add x26, x0, #1776
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #864
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1632
	mov v22.d[0], x26
	add x26, x0, #1632
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1680
	mov v22.d[0], x26
	add x26, x0, #1680
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #816
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #1536
	mov v22.d[0], x26
	add x26, x0, #1536
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #1584
	mov v22.d[0], x26
	add x26, x0, #1584
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #0
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #48
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #96
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #0, lsl #0
	str x1, [x0, #576]
	movz x16, #385, lsl #0
	mov v30.d[0], x16
211:
	bl {vg_p384_plain_double}
	umov x16, v30.d[0]
	movz x3, #1393, lsl #0
	sub x3, x0, x3
	add x3, x3, x16
	ldrb w1, [x3, #0]
	ldrb w2, [x3, #0]
	cbnz x1, 212f
	b 213f
212:
	lsr x3, x2, #7
	movz x2, #0, lsl #0
	sub x2, x2, x3
	lsr x1, x1, #1
	eor x1, x1, x2
	movz x2, #127, lsl #0
	and x1, x1, x2
	movz x2, #96, lsl #0
	mul x1, x1, x2
	add x26, x0, x1
	add x26, x26, #1536
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x14, x15, [x26, #48]
	ldp x21, x4, [x26, #64]
	ldp x5, x6, [x26, #80]
	add x26, x0, #480
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #528
	stp x14, x15, [x26, #0]
	stp x21, x4, [x26, #16]
	stp x5, x6, [x26, #32]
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
	ldr x1, [x0, #576]
	cbnz x1, 214f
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
	movz x1, #1, lsl #0
	str x1, [x0, #576]
	b 215f
214:
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #480
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #192
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #0
	bl {vg_p384_plain_sub}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #240
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #240
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_sqr_add}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #144
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_mul_add}
	add x26, x0, #96
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movz x1, #0, lsl #0
	orr x1, x1, x17
	orr x1, x1, x22
	orr x1, x1, x23
	orr x1, x1, x11
	orr x1, x1, x12
	orr x1, x1, x13
	cbnz x1, 216f
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #240
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movz x1, #0, lsl #0
	orr x1, x1, x17
	orr x1, x1, x22
	orr x1, x1, x23
	orr x1, x1, x11
	orr x1, x1, x12
	orr x1, x1, x13
	cbnz x1, 217f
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
	movz x1, #1, lsl #0
	str x1, [x0, #576]
	bl {vg_p384_plain_double}
	b 218f
217:
	movz x1, #0, lsl #0
	str x1, [x0, #576]
218:
216:
215:
213:
	umov x16, v30.d[0]
	movz x3, #946, lsl #0
	sub x3, x0, x3
	add x3, x3, x16
	add x3, x3, x16
	ldrb w1, [x3, #0]
	ldrb w2, [x3, #1]
	cbnz x1, 219f
	b 220f
219:
	lsr x3, x2, #7
	movz x2, #0, lsl #0
	sub x2, x2, x3
	lsr x1, x1, #1
	eor x1, x1, x2
	movz x2, #127, lsl #0
	and x1, x1, x2
	movz x2, #96, lsl #0
	mul x1, x1, x2
	adrp x2, {VG_P384_GTAB}
	add x2, x2, {VG_P384_GTAB}
	add x26, x2, x1
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	ldp x14, x15, [x26, #48]
	ldp x21, x4, [x26, #64]
	ldp x5, x6, [x26, #80]
	add x26, x0, #480
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	add x26, x0, #528
	stp x14, x15, [x26, #0]
	stp x21, x4, [x26, #16]
	stp x5, x6, [x26, #32]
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
	ldr x1, [x0, #576]
	cbnz x1, 221f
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
	movz x1, #1, lsl #0
	str x1, [x0, #576]
	b 222f
221:
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #480
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #192
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #0
	bl {vg_p384_plain_sub}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #192
	bl {vg_p384_plain_sub}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #240
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #240
	bl {vg_p384_plain_mul_neg}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_sqr_add}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #144
	bl {vg_p384_plain_add}
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #240
	bl {vg_p384_plain_add}
	add x26, x0, #384
	mov v22.d[0], x26
	add x26, x0, #48
	add x27, x0, #144
	bl {vg_p384_plain_mul_wide}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #240
	bl {vg_p384_plain_mul_add}
	add x26, x0, #96
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movz x1, #0, lsl #0
	orr x1, x1, x17
	orr x1, x1, x22
	orr x1, x1, x23
	orr x1, x1, x11
	orr x1, x1, x12
	orr x1, x1, x13
	cbnz x1, 223f
	add x26, x0, #240
	mov v22.d[0], x26
	add x26, x0, #192
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #240
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	movz x1, #0, lsl #0
	orr x1, x1, x17
	orr x1, x1, x22
	orr x1, x1, x23
	orr x1, x1, x11
	orr x1, x1, x12
	orr x1, x1, x13
	cbnz x1, 224f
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
	movz x1, #1, lsl #0
	str x1, [x0, #576]
	bl {vg_p384_plain_double}
	b 225f
224:
	movz x1, #0, lsl #0
	str x1, [x0, #576]
225:
223:
222:
220:
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 211b
	ldr x1, [x0, #576]
	cbnz x1, 226f
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #0
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #1, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #48
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #96
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	b 227f
226:
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #96
	bl {vg_p384_plain_mul}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #144
	bl {vg_p384_plain_mul}
227:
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
	movz x1, #1, lsl #0
	movk x1, #65534, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1696]
	movz x1, #2, lsl #32
	str x1, [x0, #1704]
	movz x1, #65534, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1712]
	movz x1, #2, lsl #32
	str x1, [x0, #1720]
	movz x1, #1, lsl #0
	str x1, [x0, #1728]
	movz x1, #0, lsl #48
	str x1, [x0, #1736]
	movz x1, #10611, lsl #0
	movk x1, #52421, lsl #16
	movk x1, #61430, lsl #32
	movk x1, #8230, lsl #48
	str x1, [x0, #1456]
	movz x1, #36369, lsl #0
	movk x1, #23492, lsl #16
	movk x1, #36779, lsl #32
	movk x1, #56366, lsl #48
	str x1, [x0, #1464]
	movz x1, #25353, lsl #0
	movk x1, #21966, lsl #16
	movk x1, #57478, lsl #32
	movk x1, #2248, lsl #48
	str x1, [x0, #1472]
	movz x1, #26540, lsl #0
	movk x1, #55655, lsl #16
	movk x1, #15251, lsl #32
	movk x1, #19537, lsl #48
	str x1, [x0, #1480]
	movz x1, #31586, lsl #0
	movk x1, #48026, lsl #16
	movk x1, #19841, lsl #32
	movk x1, #51043, lsl #48
	str x1, [x0, #1488]
	movn x1, #0, lsl #48
	str x1, [x0, #1496]
	movz x1, #54924, lsl #0
	movk x1, #13114, lsl #16
	movk x1, #59030, lsl #32
	movk x1, #4883, lsl #48
	str x1, [x0, #112]
	movz x1, #22661, lsl #0
	movk x1, #46927, lsl #16
	movk x1, #62028, lsl #32
	movk x1, #42981, lsl #48
	str x1, [x0, #120]
	movz x1, #53791, lsl #0
	movk x1, #3016, lsl #16
	movk x1, #45694, lsl #32
	movk x1, #14492, lsl #48
	str x1, [x0, #128]
	movz x1, #0, lsl #48
	str x1, [x0, #136]
	str x1, [x0, #144]
	str x1, [x0, #152]
	mov v29.d[0], x30
	movz x1, #1696, lsl #0
	movz x2, #1552, lsl #0
	movz x3, #1696, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1744, lsl #0
	movz x2, #1696, lsl #0
	movz x3, #832, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #736]
	ldr x9, [x0, #744]
	ldr x10, [x0, #752]
	ldr x11, [x0, #760]
	ldr x12, [x0, #768]
	ldr x13, [x0, #776]
	ldr x2, [x0, #1744]
	subs x8, x8, x2
	ldr x2, [x0, #1752]
	sbcs x9, x9, x2
	ldr x2, [x0, #1760]
	sbcs x10, x10, x2
	ldr x2, [x0, #1768]
	sbcs x11, x11, x2
	ldr x2, [x0, #1776]
	sbcs x12, x12, x2
	ldr x2, [x0, #1784]
	sbcs x13, x13, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #1984]
	str x9, [x0, #1992]
	str x10, [x0, #2000]
	str x11, [x0, #2008]
	str x12, [x0, #2016]
	str x13, [x0, #2024]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1696]
	ldr x9, [x0, #1704]
	ldr x10, [x0, #1712]
	ldr x11, [x0, #1720]
	ldr x12, [x0, #1728]
	ldr x13, [x0, #1736]
	ldr x2, [x0, #1456]
	adds x8, x8, x2
	ldr x2, [x0, #1464]
	adcs x9, x9, x2
	ldr x2, [x0, #1472]
	adcs x10, x10, x2
	ldr x2, [x0, #1480]
	adcs x11, x11, x2
	ldr x2, [x0, #1488]
	adcs x12, x12, x2
	ldr x2, [x0, #1496]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	ldr x2, [x0, #96]
	sbcs x6, x12, x2
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #1696]
	str x9, [x0, #1704]
	str x10, [x0, #1712]
	str x11, [x0, #1720]
	str x12, [x0, #1728]
	str x13, [x0, #1736]
	mov v29.d[0], x30
	movz x1, #1744, lsl #0
	movz x2, #1696, lsl #0
	movz x3, #832, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #736]
	ldr x9, [x0, #744]
	ldr x10, [x0, #752]
	ldr x11, [x0, #760]
	ldr x12, [x0, #768]
	ldr x13, [x0, #776]
	ldr x2, [x0, #1744]
	subs x8, x8, x2
	ldr x2, [x0, #1752]
	sbcs x9, x9, x2
	ldr x2, [x0, #1760]
	sbcs x10, x10, x2
	ldr x2, [x0, #1768]
	sbcs x11, x11, x2
	ldr x2, [x0, #1776]
	sbcs x12, x12, x2
	ldr x2, [x0, #1784]
	sbcs x13, x13, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #1888]
	str x9, [x0, #1896]
	str x10, [x0, #1904]
	str x11, [x0, #1912]
	str x12, [x0, #1920]
	str x13, [x0, #1928]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1984]
	ldr x2, [x0, #1992]
	orr x1, x1, x2
	ldr x2, [x0, #2000]
	orr x1, x1, x2
	ldr x2, [x0, #2008]
	orr x1, x1, x2
	ldr x2, [x0, #2016]
	orr x1, x1, x2
	ldr x2, [x0, #2024]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1560]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1568]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1576]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1584]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1592]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x6, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1888]
	ldr x2, [x0, #1896]
	orr x1, x1, x2
	ldr x2, [x0, #1904]
	orr x1, x1, x2
	ldr x2, [x0, #1912]
	orr x1, x1, x2
	ldr x2, [x0, #1920]
	orr x1, x1, x2
	ldr x2, [x0, #1928]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	and x2, x2, x6
	orr x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #832]
	ldr x2, [x0, #840]
	orr x1, x1, x2
	ldr x2, [x0, #848]
	orr x1, x1, x2
	ldr x2, [x0, #856]
	orr x1, x1, x2
	ldr x2, [x0, #864]
	orr x1, x1, x2
	ldr x2, [x0, #872]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x3, [x0, #2176]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	add sp, sp, #80
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v22.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	sub sp, sp, #80
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	str q31, [x9, #64]
	add sp, sp, #80
	ret
	.p2align 6

vg_ecdsa_p384_sign:
	ldr x6, [x5, #32]
	ldr x7, [x5, #40]
	str x30, [sp, #-16]!
	sub sp, sp, #608
	add x15, sp, #0
	str x0, [x15, #208]
	str x1, [x15, #200]
	str x2, [x15, #192]
	str x4, [x15, #184]
	str x6, [x15, #216]
	str x7, [x15, #224]
	str x5, [x15, #600]
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #320]
	str x14, [x15, #328]
	str x14, [x15, #336]
	str x14, [x15, #344]
	str x14, [x15, #352]
	str x14, [x15, #360]
	str x14, [x15, #368]
	str x14, [x15, #376]
	str x14, [x15, #384]
	ldr x13, [sp, #216]
	movz x9, #48, lsl #0
	subs x10, x13, x9
	csel x13, x9, x13, hs
	add x12, sp, #368
	sub x12, x12, x13
	ldr x11, [sp, #192]
20:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 20b
	add x1, sp, #320
	movz x7, #0, lsl #0
	add x15, sp, #0
	ldr x8, [x1, #40]
	rev x8, x8
	str x8, [x15, #64]
	movz x12, #10611, lsl #0
	movk x12, #52421, lsl #16
	movk x12, #6506, lsl #32
	movk x12, #60652, lsl #48
	subs x2, x8, x12
	str x2, [x15, #0]
	ldr x8, [x1, #32]
	rev x8, x8
	str x8, [x15, #72]
	movz x12, #42874, lsl #0
	movk x12, #18608, lsl #16
	movk x12, #3506, lsl #32
	movk x12, #22554, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #8]
	ldr x8, [x1, #24]
	rev x8, x8
	str x8, [x15, #80]
	movz x12, #11743, lsl #0
	movk x12, #62519, lsl #16
	movk x12, #19841, lsl #32
	movk x12, #51043, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #16]
	ldr x8, [x1, #16]
	rev x8, x8
	str x8, [x15, #88]
	movz x12, #65535, lsl #0
	movk x12, #65535, lsl #16
	movk x12, #65535, lsl #32
	movk x12, #65535, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #24]
	ldr x8, [x1, #8]
	rev x8, x8
	str x8, [x15, #96]
	movz x12, #65535, lsl #0
	movk x12, #65535, lsl #16
	movk x12, #65535, lsl #32
	movk x12, #65535, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #32]
	ldr x8, [x1, #0]
	rev x8, x8
	str x8, [x15, #104]
	movz x12, #65535, lsl #0
	movk x12, #65535, lsl #16
	movk x12, #65535, lsl #32
	movk x12, #65535, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #40]
	sbc x6, x7, x7
	ldr x8, [x15, #64]
	ldr x2, [x15, #0]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #288]
	ldr x8, [x15, #72]
	ldr x2, [x15, #8]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #280]
	ldr x8, [x15, #80]
	ldr x2, [x15, #16]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #272]
	ldr x8, [x15, #88]
	ldr x2, [x15, #24]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #264]
	ldr x8, [x15, #96]
	ldr x2, [x15, #32]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #256]
	ldr x8, [x15, #104]
	ldr x2, [x15, #40]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #248]
	movz x9, #257, lsl #0
	movk x9, #257, lsl #16
	movk x9, #257, lsl #32
	movk x9, #257, lsl #48
	movz x10, #0, lsl #0
	add x15, sp, #0
	str x9, [x15, #64]
	str x10, [x15, #0]
	str x9, [x15, #72]
	str x10, [x15, #8]
	str x9, [x15, #80]
	str x10, [x15, #16]
	str x9, [x15, #88]
	str x10, [x15, #24]
	str x9, [x15, #96]
	str x10, [x15, #32]
	str x9, [x15, #104]
	str x10, [x15, #40]
	str x9, [x15, #112]
	str x10, [x15, #48]
	str x9, [x15, #120]
	str x10, [x15, #56]
	ldr x9, [sp, #184]
	ldr x10, [sp, #200]
	add x15, sp, #0
	movz x11, #0, lsl #0
	strb w11, [x9, #16]
	add x12, x9, #17
	ldr x11, [x10, #0]
	str x11, [x12, #0]
	ldr x11, [x10, #8]
	str x11, [x12, #8]
	ldr x11, [x10, #16]
	str x11, [x12, #16]
	ldr x11, [x10, #24]
	str x11, [x12, #24]
	ldr x11, [x10, #32]
	str x11, [x12, #32]
	ldr x11, [x10, #40]
	str x11, [x12, #40]
	add x13, x15, #248
	add x14, x12, #48
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x11, [x13, #8]
	str x11, [x14, #8]
	ldr x11, [x13, #16]
	str x11, [x14, #16]
	ldr x11, [x13, #24]
	str x11, [x14, #24]
	ldr x11, [x13, #32]
	str x11, [x14, #32]
	ldr x11, [x13, #40]
	str x11, [x14, #40]
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	ldr x9, [sp, #216]
	add x1, x1, x9
	ldr x2, [sp, #184]
	add x2, x2, #16
	movz x3, #97, lsl #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #97
	add x3, sp, #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x9, [sp, #184]
	add x11, x9, #1216
	add x12, x9, #832
	movz x13, #384, lsl #0
21:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 21b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x9, [sp, #184]
	ldr x10, [sp, #200]
	add x15, sp, #0
	movz x11, #1, lsl #0
	strb w11, [x9, #16]
	add x12, x9, #17
	ldr x11, [x10, #0]
	str x11, [x12, #0]
	ldr x11, [x10, #8]
	str x11, [x12, #8]
	ldr x11, [x10, #16]
	str x11, [x12, #16]
	ldr x11, [x10, #24]
	str x11, [x12, #24]
	ldr x11, [x10, #32]
	str x11, [x12, #32]
	ldr x11, [x10, #40]
	str x11, [x12, #40]
	add x13, x15, #248
	add x14, x12, #48
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x11, [x13, #8]
	str x11, [x14, #8]
	ldr x11, [x13, #16]
	str x11, [x14, #16]
	ldr x11, [x13, #24]
	str x11, [x14, #24]
	ldr x11, [x13, #32]
	str x11, [x14, #32]
	ldr x11, [x13, #40]
	str x11, [x14, #40]
	ldr x9, [sp, #184]
	add x11, x9, #832
	add x12, x9, #1216
	movz x13, #384, lsl #0
22:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 22b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	ldr x9, [sp, #216]
	add x1, x1, x9
	ldr x2, [sp, #184]
	add x2, x2, #16
	movz x3, #97, lsl #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #97
	add x3, sp, #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x9, [sp, #184]
	add x11, x9, #1216
	add x12, x9, #832
	movz x13, #384, lsl #0
23:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 23b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	movz x9, #8, lsl #0
	add x15, sp, #0
	str x9, [x15, #176]
24:
	movz x9, #0, lsl #0
	add x15, sp, #0
	str x9, [x15, #128]
25:
	ldr x9, [sp, #184]
	add x11, x9, #832
	add x12, x9, #1216
	movz x13, #384, lsl #0
26:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 26b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	add x11, sp, #64
	add x12, sp, #464
	ldr x9, [sp, #128]
	add x12, x12, x9
	ldr x13, [sp, #216]
27:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 27b
	ldr x9, [sp, #128]
	ldr x10, [sp, #216]
	add x9, x9, x10
	add x15, sp, #0
	str x9, [x15, #128]
	movz x10, #48, lsl #0
	subs x12, x9, x10
	sbc x12, x12, x12
	cbnz x12, 25b
	ldr x0, [sp, #208]
	ldr x1, [sp, #200]
	add x2, sp, #320
	add x3, sp, #464
	ldr x4, [sp, #184]
	bl {vg_ecdsa_p384_sign_k}
	ldr x9, [sp, #176]
	sub x9, x9, #1
	add x15, sp, #0
	str x9, [x15, #176]
	movz x7, #0, lsl #0
	movz x10, #1, lsl #0
	subs w16, w0, w10
	sbc x11, x7, x7
	and x12, x11, x9
	cbnz x12, 28f
	movz x12, #0, lsl #0
	b 29f
28:
	ldr x9, [sp, #184]
	ldr x10, [sp, #200]
	add x15, sp, #0
	movz x11, #0, lsl #0
	strb w11, [x9, #16]
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	ldr x9, [sp, #216]
	add x1, x1, x9
	ldr x2, [sp, #184]
	add x2, x2, #16
	movz x3, #1, lsl #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #1
	add x3, sp, #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x9, [sp, #184]
	add x11, x9, #1216
	add x12, x9, #832
	movz x13, #384, lsl #0
210:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 210b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	movz x12, #1, lsl #0
29:
	cbnz x12, 24b
	add sp, sp, #608
	ldr x30, [sp], #16
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #640
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #10, lsl #0
211:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 211b
	add sp, sp, #640
	ret
	.p2align 6

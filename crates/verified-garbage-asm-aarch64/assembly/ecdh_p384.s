// The functions of `src/ecdh_p384.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p384:
	add x4, x3, #0
	add x6, x2, #0
	add x3, x1, #0
	add x2, x2, #1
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
20:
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
	cbnz x19, 20b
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
	add x26, x0, #1152
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2208
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1152
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2208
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
	add x27, x0, #2256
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
	add x26, x0, #2304
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2304
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2352
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1152
	bl {vg_p384_plain_mul}
	add x26, x0, #1200
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2304
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1200
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2304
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
	add x27, x0, #2352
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
	add x26, x0, #2400
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2400
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2448
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1200
	bl {vg_p384_plain_mul}
	add x26, x0, #1248
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2400
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1248
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2400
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
	add x27, x0, #2448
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
	add x26, x0, #2496
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2496
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2544
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1248
	bl {vg_p384_plain_mul}
	add x26, x0, #1296
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2496
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1296
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2496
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
	add x27, x0, #2544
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
	add x26, x0, #2592
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2592
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2640
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1296
	bl {vg_p384_plain_mul}
	add x26, x0, #1344
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2592
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1344
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2592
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
	add x27, x0, #2640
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
	add x26, x0, #2688
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2688
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2736
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1344
	bl {vg_p384_plain_mul}
	add x26, x0, #1392
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2688
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1392
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2688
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
	add x27, x0, #2736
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
	add x26, x0, #2784
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2784
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2832
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1392
	bl {vg_p384_plain_mul}
	add x26, x0, #1440
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2784
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1440
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2784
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
	add x27, x0, #2832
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
	add x26, x0, #2880
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2880
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #2928
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1440
	bl {vg_p384_plain_mul}
	add x26, x0, #1488
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2880
	bl {vg_p384_plain_sub}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #1488
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #192
	mov v22.d[0], x26
	add x26, x0, #2880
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
	add x27, x0, #2928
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
	add x26, x0, #2976
	mov v22.d[0], x26
	add x26, x0, #144
	add x27, x0, #336
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #0
	add x27, x0, #2976
	bl {vg_p384_plain_sub}
	add x26, x0, #288
	mov v22.d[0], x26
	add x26, x0, #240
	add x27, x0, #288
	bl {vg_p384_plain_mul}
	add x26, x0, #3024
	mov v22.d[0], x26
	add x26, x0, #288
	add x27, x0, #48
	bl {vg_p384_plain_sub}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #1488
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
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2976
	mov v22.d[0], x26
	add x26, x0, #2976
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #3024
	mov v22.d[0], x26
	add x26, x0, #3024
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1488
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2880
	mov v22.d[0], x26
	add x26, x0, #2880
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2928
	mov v22.d[0], x26
	add x26, x0, #2928
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1440
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2784
	mov v22.d[0], x26
	add x26, x0, #2784
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2832
	mov v22.d[0], x26
	add x26, x0, #2832
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1392
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2688
	mov v22.d[0], x26
	add x26, x0, #2688
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2736
	mov v22.d[0], x26
	add x26, x0, #2736
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1344
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2592
	mov v22.d[0], x26
	add x26, x0, #2592
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2640
	mov v22.d[0], x26
	add x26, x0, #2640
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1296
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2496
	mov v22.d[0], x26
	add x26, x0, #2496
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2544
	mov v22.d[0], x26
	add x26, x0, #2544
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1248
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2400
	mov v22.d[0], x26
	add x26, x0, #2400
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2448
	mov v22.d[0], x26
	add x26, x0, #2448
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1200
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #2304
	mov v22.d[0], x26
	add x26, x0, #2304
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #144
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #2352
	mov v22.d[0], x26
	add x26, x0, #2352
	add x27, x0, #144
	bl {vg_p384_plain_mul}
	add x26, x0, #576
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #1152
	bl {vg_p384_plain_mul}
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
	movz x7, #0, lsl #0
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
	and x3, x17, x3
	movz x20, #1, lsl #0
	subs x3, x3, x20
	csel x17, x14, x17, hs
	csel x22, x15, x22, hs
	csel x23, x21, x23, hs
	csel x11, x4, x11, hs
	csel x12, x5, x12, hs
	csel x13, x6, x13, hs
	adds x17, x17, x1
	adcs x22, x22, x2
	adcs x23, x23, x8
	adcs x11, x11, x9
	adcs x12, x12, x10
	adcs x13, x13, x16
	adc x6, x7, x7
	extr x24, x6, x13, #2
	extr x16, x13, x12, #2
	extr x10, x12, x11, #2
	extr x9, x11, x23, #2
	extr x8, x23, x22, #2
	extr x2, x22, x17, #2
	lsl x1, x17, #62
	add x26, x0, #576
	stp x2, x8, [x26, #0]
	stp x9, x10, [x26, #16]
	stp x16, x24, [x26, #32]
	str x1, [x0, #768]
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
	movz x16, #77, lsl #0
	mov v30.d[0], x16
21:
	umov x4, v30.d[0]
	umov x5, v30.d[1]
	ldr x6, [x0, #768]
	add x26, x0, #576
	ldp x17, x22, [x26, #0]
	ldp x23, x11, [x26, #16]
	ldp x12, x13, [x26, #32]
	lsr x24, x13, #59
	extr x16, x13, x12, #59
	extr x10, x12, x11, #59
	extr x9, x11, x23, #59
	extr x8, x23, x22, #59
	extr x2, x22, x17, #59
	extr x1, x17, x6, #59
	lsl x14, x6, #5
	str x14, [x0, #768]
	add x26, x0, #576
	stp x1, x2, [x26, #0]
	stp x8, x9, [x26, #16]
	stp x10, x16, [x26, #32]
	lsr x3, x24, #4
	sub x3, x3, #1
	eor x1, x24, x3
	movz x2, #15, lsl #0
	and x1, x1, x2
	lsr x3, x3, #63
	dup v24.2d, x1
	add x16, x0, #1536
	movz x17, #1, lsl #0
	dup v20.2d, x17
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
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
	add x16, x16, #96
	add x16, x0, #480
	str q0, [x16, #0]
	str q1, [x16, #16]
	str q2, [x16, #32]
	str q3, [x16, #48]
	str q4, [x16, #64]
	str q5, [x16, #80]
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
	mov v30.d[0], x4
	mov v30.d[1], x5
	bl {vg_p384_plain_double}
	bl {vg_p384_plain_double}
	bl {vg_p384_plain_double}
	bl {vg_p384_plain_double}
	bl {vg_p384_plain_double}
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
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 21b
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #96
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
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
	str x1, [x0, #832]
	ldr x1, [x0, #4152]
	str x1, [x0, #840]
	ldr x1, [x0, #4160]
	str x1, [x0, #848]
	ldr x1, [x0, #4168]
	str x1, [x0, #856]
	ldr x1, [x0, #4176]
	str x1, [x0, #864]
	ldr x1, [x0, #4184]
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
	mov v29.d[0], x30
	movz x1, #1696, lsl #0
	movz x2, #736, lsl #0
	movz x3, #1456, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1744, lsl #0
	movz x2, #1696, lsl #0
	movz x3, #256, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1600]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1608]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1616]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1624]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1632]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1640]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1600]
	ldr x2, [x0, #1608]
	orr x1, x1, x2
	ldr x2, [x0, #1616]
	orr x1, x1, x2
	ldr x2, [x0, #1624]
	orr x1, x1, x2
	ldr x2, [x0, #1632]
	orr x1, x1, x2
	ldr x2, [x0, #1640]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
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
	ldr x1, [x0, #1744]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldr x1, [x0, #1752]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1760]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #1768]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #1776]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #1784]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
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
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v22.2d, #0
	movi v24.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

// The functions of `src/ec_brainpoolp224r1_compressed.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp224r1_compress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	add x17, x3, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1056]
	add x17, x3, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1064]
	add x17, x3, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1072]
	ldr x5, [x3, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1080]
	add x17, x1, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1088]
	add x17, x1, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1096]
	add x17, x1, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1104]
	ldr x5, [x1, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1112]
	add x17, x2, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1120]
	add x17, x2, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1128]
	add x17, x2, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1136]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1144]
	movz x1, #49407, lsl #0
	movk x1, #32456, lsl #16
	movk x1, #35317, lsl #32
	movk x1, #38874, lsl #48
	str x1, [x0, #64]
	movz x1, #1879, lsl #0
	movk x1, #45215, lsl #16
	movk x1, #55175, lsl #32
	movk x1, #30161, lsl #48
	str x1, [x0, #72]
	movz x1, #12325, lsl #0
	movk x1, #10776, lsl #16
	movk x1, #26246, lsl #32
	movk x1, #9795, lsl #48
	str x1, [x0, #80]
	movz x1, #13482, lsl #0
	movk x1, #55233, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #88]
	movz x1, #37791, lsl #0
	movk x1, #42407, lsl #16
	movk x1, #48291, lsl #32
	movk x1, #28126, lsl #48
	str x1, [x0, #96]
	movz x1, #48203, lsl #0
	movk x1, #53526, lsl #16
	movk x1, #64408, lsl #32
	movk x1, #30160, lsl #48
	str x1, [x0, #104]
	movz x1, #12325, lsl #0
	movk x1, #10776, lsl #16
	movk x1, #26246, lsl #32
	movk x1, #9795, lsl #48
	str x1, [x0, #112]
	movz x1, #13482, lsl #0
	movk x1, #55233, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #120]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #160]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #168]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #176]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #184]
	movz x1, #1, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #192]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #200]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #208]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #216]
	movz x1, #25335, lsl #0
	movk x1, #8373, lsl #16
	movk x1, #30814, lsl #32
	movk x1, #54914, lsl #48
	str x1, [x0, #224]
	movz x1, #905, lsl #0
	movk x1, #23743, lsl #16
	movk x1, #17039, lsl #32
	movk x1, #43240, lsl #48
	str x1, [x0, #232]
	movz x1, #27893, lsl #0
	movk x1, #31575, lsl #16
	movk x1, #45636, lsl #32
	movk x1, #7231, lsl #48
	str x1, [x0, #240]
	movz x1, #1553, lsl #0
	movk x1, #31030, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #248]
	movz x1, #10878, lsl #0
	movk x1, #21200, lsl #16
	movk x1, #14419, lsl #32
	movk x1, #9285, lsl #48
	str x1, [x0, #256]
	movz x1, #27509, lsl #0
	movk x1, #30851, lsl #16
	movk x1, #4337, lsl #32
	movk x1, #4994, lsl #48
	str x1, [x0, #264]
	movz x1, #54119, lsl #0
	movk x1, #50231, lsl #16
	movk x1, #30775, lsl #32
	movk x1, #17611, lsl #48
	str x1, [x0, #272]
	movz x1, #41246, lsl #0
	movk x1, #19147, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #280]
	movz x1, #50480, lsl #0
	movk x1, #40858, lsl #16
	movk x1, #41674, lsl #32
	movk x1, #43353, lsl #48
	str x1, [x0, #288]
	movz x1, #12592, lsl #0
	movk x1, #34041, lsl #16
	movk x1, #44321, lsl #32
	movk x1, #63704, lsl #48
	str x1, [x0, #296]
	movz x1, #8861, lsl #0
	movk x1, #9155, lsl #16
	movk x1, #53265, lsl #32
	movk x1, #18961, lsl #48
	str x1, [x0, #304]
	movz x1, #41286, lsl #0
	movk x1, #20623, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #312]
	movz x1, #40219, lsl #0
	movk x1, #27346, lsl #16
	movk x1, #60017, lsl #32
	movk x1, #31123, lsl #48
	str x1, [x0, #320]
	movz x1, #29761, lsl #0
	movk x1, #53146, lsl #16
	movk x1, #8457, lsl #32
	movk x1, #19776, lsl #48
	str x1, [x0, #328]
	movz x1, #25423, lsl #0
	movk x1, #48829, lsl #16
	movk x1, #25426, lsl #32
	movk x1, #24028, lsl #48
	str x1, [x0, #336]
	movz x1, #51928, lsl #0
	movk x1, #529, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #344]
	movz x1, #28241, lsl #0
	movk x1, #36501, lsl #16
	movk x1, #27776, lsl #32
	movk x1, #50407, lsl #48
	str x1, [x0, #352]
	movz x1, #45921, lsl #0
	movk x1, #63811, lsl #16
	movk x1, #11221, lsl #32
	movk x1, #36670, lsl #48
	str x1, [x0, #360]
	movz x1, #6650, lsl #0
	movk x1, #63881, lsl #16
	movk x1, #64492, lsl #32
	movk x1, #51911, lsl #48
	str x1, [x0, #368]
	movz x1, #28259, lsl #0
	movk x1, #10331, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #376]
	movz x1, #27465, lsl #0
	movk x1, #57560, lsl #16
	movk x1, #30213, lsl #32
	movk x1, #62422, lsl #48
	str x1, [x0, #384]
	movz x1, #27425, lsl #0
	movk x1, #47801, lsl #16
	movk x1, #2567, lsl #32
	movk x1, #61684, lsl #48
	str x1, [x0, #392]
	movz x1, #29153, lsl #0
	movk x1, #41811, lsl #16
	movk x1, #4903, lsl #32
	movk x1, #46168, lsl #48
	str x1, [x0, #400]
	movz x1, #65047, lsl #0
	movk x1, #21044, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #408]
	movz x1, #35479, lsl #0
	movk x1, #7126, lsl #16
	movk x1, #39602, lsl #32
	movk x1, #45964, lsl #48
	str x1, [x0, #416]
	movz x1, #13883, lsl #0
	movk x1, #11498, lsl #16
	movk x1, #12461, lsl #32
	movk x1, #56040, lsl #48
	str x1, [x0, #424]
	movz x1, #29162, lsl #0
	movk x1, #31576, lsl #16
	movk x1, #45636, lsl #32
	movk x1, #7231, lsl #48
	str x1, [x0, #432]
	movz x1, #1553, lsl #0
	movk x1, #31030, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #440]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #512]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #520]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #528]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #536]
	movz x1, #25335, lsl #0
	movk x1, #8373, lsl #16
	movk x1, #30814, lsl #32
	movk x1, #54914, lsl #48
	str x1, [x0, #544]
	movz x1, #905, lsl #0
	movk x1, #23743, lsl #16
	movk x1, #17039, lsl #32
	movk x1, #43240, lsl #48
	str x1, [x0, #552]
	movz x1, #27893, lsl #0
	movk x1, #31575, lsl #16
	movk x1, #45636, lsl #32
	movk x1, #7231, lsl #48
	str x1, [x0, #560]
	movz x1, #1553, lsl #0
	movk x1, #31030, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #568]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #576]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #584]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #592]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #600]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1472]
	movz x1, #22783, lsl #0
	movk x1, #27453, lsl #16
	movk x1, #51647, lsl #32
	movk x1, #15355, lsl #48
	str x1, [x0, #1312]
	movz x1, #53509, lsl #0
	movk x1, #63121, lsl #16
	movk x1, #60998, lsl #32
	movk x1, #30457, lsl #48
	str x1, [x0, #1320]
	movz x1, #55268, lsl #0
	movk x1, #30691, lsl #16
	movk x1, #22396, lsl #32
	movk x1, #32421, lsl #48
	str x1, [x0, #1328]
	movz x1, #16605, lsl #0
	movk x1, #11069, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #1336]
	movz x1, #50480, lsl #0
	movk x1, #40858, lsl #16
	movk x1, #41674, lsl #32
	movk x1, #43353, lsl #48
	str x1, [x0, #1344]
	movz x1, #12592, lsl #0
	movk x1, #34041, lsl #16
	movk x1, #44321, lsl #32
	movk x1, #63704, lsl #48
	str x1, [x0, #1352]
	movz x1, #8861, lsl #0
	movk x1, #9155, lsl #16
	movk x1, #53265, lsl #32
	movk x1, #18961, lsl #48
	str x1, [x0, #1360]
	movz x1, #41286, lsl #0
	movk x1, #20623, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #1368]
	add x2, x6, #29
	add x17, x2, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1216]
	add x17, x2, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1224]
	add x17, x2, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1232]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1240]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	mov v28.d[0], x30
	bl {vg_brainpoolp224r1_check_point}
	umov x30, v28.d[0]
	ldr x3, [x0, #1472]
	ldr x1, [x0, #1216]
	movz x2, #1, lsl #0
	and x1, x1, x2
	add x1, x1, #2
	and x1, x1, x3
	strb w1, [x20, #0]
	ldr x1, [x0, #1120]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #21
	str x1, [x17, #0]
	ldr x1, [x0, #1128]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #13
	str x1, [x17, #0]
	ldr x1, [x0, #1136]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #5
	str x1, [x17, #0]
	ldr x1, [x0, #1144]
	and x1, x1, x3
	lsr x2, x1, #24
	strb w2, [x20, #1]
	lsr x2, x1, #16
	strb w2, [x20, #2]
	lsr x2, x1, #8
	strb w2, [x20, #3]
	strb w1, [x20, #4]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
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
	movi v28.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ec_brainpoolp224r1_decompress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	add x17, x3, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1056]
	add x17, x3, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1064]
	add x17, x3, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1072]
	ldr x5, [x3, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1080]
	add x17, x1, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1088]
	add x17, x1, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1096]
	add x17, x1, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1104]
	ldr x5, [x1, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1112]
	add x17, x2, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1120]
	add x17, x2, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1128]
	add x17, x2, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1136]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1144]
	movz x1, #49407, lsl #0
	movk x1, #32456, lsl #16
	movk x1, #35317, lsl #32
	movk x1, #38874, lsl #48
	str x1, [x0, #64]
	movz x1, #1879, lsl #0
	movk x1, #45215, lsl #16
	movk x1, #55175, lsl #32
	movk x1, #30161, lsl #48
	str x1, [x0, #72]
	movz x1, #12325, lsl #0
	movk x1, #10776, lsl #16
	movk x1, #26246, lsl #32
	movk x1, #9795, lsl #48
	str x1, [x0, #80]
	movz x1, #13482, lsl #0
	movk x1, #55233, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #88]
	movz x1, #37791, lsl #0
	movk x1, #42407, lsl #16
	movk x1, #48291, lsl #32
	movk x1, #28126, lsl #48
	str x1, [x0, #96]
	movz x1, #48203, lsl #0
	movk x1, #53526, lsl #16
	movk x1, #64408, lsl #32
	movk x1, #30160, lsl #48
	str x1, [x0, #104]
	movz x1, #12325, lsl #0
	movk x1, #10776, lsl #16
	movk x1, #26246, lsl #32
	movk x1, #9795, lsl #48
	str x1, [x0, #112]
	movz x1, #13482, lsl #0
	movk x1, #55233, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #120]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #160]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #168]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #176]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #184]
	movz x1, #1, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #192]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #200]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #208]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #216]
	movz x1, #25335, lsl #0
	movk x1, #8373, lsl #16
	movk x1, #30814, lsl #32
	movk x1, #54914, lsl #48
	str x1, [x0, #224]
	movz x1, #905, lsl #0
	movk x1, #23743, lsl #16
	movk x1, #17039, lsl #32
	movk x1, #43240, lsl #48
	str x1, [x0, #232]
	movz x1, #27893, lsl #0
	movk x1, #31575, lsl #16
	movk x1, #45636, lsl #32
	movk x1, #7231, lsl #48
	str x1, [x0, #240]
	movz x1, #1553, lsl #0
	movk x1, #31030, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #248]
	movz x1, #10878, lsl #0
	movk x1, #21200, lsl #16
	movk x1, #14419, lsl #32
	movk x1, #9285, lsl #48
	str x1, [x0, #256]
	movz x1, #27509, lsl #0
	movk x1, #30851, lsl #16
	movk x1, #4337, lsl #32
	movk x1, #4994, lsl #48
	str x1, [x0, #264]
	movz x1, #54119, lsl #0
	movk x1, #50231, lsl #16
	movk x1, #30775, lsl #32
	movk x1, #17611, lsl #48
	str x1, [x0, #272]
	movz x1, #41246, lsl #0
	movk x1, #19147, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #280]
	movz x1, #50480, lsl #0
	movk x1, #40858, lsl #16
	movk x1, #41674, lsl #32
	movk x1, #43353, lsl #48
	str x1, [x0, #288]
	movz x1, #12592, lsl #0
	movk x1, #34041, lsl #16
	movk x1, #44321, lsl #32
	movk x1, #63704, lsl #48
	str x1, [x0, #296]
	movz x1, #8861, lsl #0
	movk x1, #9155, lsl #16
	movk x1, #53265, lsl #32
	movk x1, #18961, lsl #48
	str x1, [x0, #304]
	movz x1, #41286, lsl #0
	movk x1, #20623, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #312]
	movz x1, #40219, lsl #0
	movk x1, #27346, lsl #16
	movk x1, #60017, lsl #32
	movk x1, #31123, lsl #48
	str x1, [x0, #320]
	movz x1, #29761, lsl #0
	movk x1, #53146, lsl #16
	movk x1, #8457, lsl #32
	movk x1, #19776, lsl #48
	str x1, [x0, #328]
	movz x1, #25423, lsl #0
	movk x1, #48829, lsl #16
	movk x1, #25426, lsl #32
	movk x1, #24028, lsl #48
	str x1, [x0, #336]
	movz x1, #51928, lsl #0
	movk x1, #529, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #344]
	movz x1, #28241, lsl #0
	movk x1, #36501, lsl #16
	movk x1, #27776, lsl #32
	movk x1, #50407, lsl #48
	str x1, [x0, #352]
	movz x1, #45921, lsl #0
	movk x1, #63811, lsl #16
	movk x1, #11221, lsl #32
	movk x1, #36670, lsl #48
	str x1, [x0, #360]
	movz x1, #6650, lsl #0
	movk x1, #63881, lsl #16
	movk x1, #64492, lsl #32
	movk x1, #51911, lsl #48
	str x1, [x0, #368]
	movz x1, #28259, lsl #0
	movk x1, #10331, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #376]
	movz x1, #27465, lsl #0
	movk x1, #57560, lsl #16
	movk x1, #30213, lsl #32
	movk x1, #62422, lsl #48
	str x1, [x0, #384]
	movz x1, #27425, lsl #0
	movk x1, #47801, lsl #16
	movk x1, #2567, lsl #32
	movk x1, #61684, lsl #48
	str x1, [x0, #392]
	movz x1, #29153, lsl #0
	movk x1, #41811, lsl #16
	movk x1, #4903, lsl #32
	movk x1, #46168, lsl #48
	str x1, [x0, #400]
	movz x1, #65047, lsl #0
	movk x1, #21044, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #408]
	movz x1, #35479, lsl #0
	movk x1, #7126, lsl #16
	movk x1, #39602, lsl #32
	movk x1, #45964, lsl #48
	str x1, [x0, #416]
	movz x1, #13883, lsl #0
	movk x1, #11498, lsl #16
	movk x1, #12461, lsl #32
	movk x1, #56040, lsl #48
	str x1, [x0, #424]
	movz x1, #29162, lsl #0
	movk x1, #31576, lsl #16
	movk x1, #45636, lsl #32
	movk x1, #7231, lsl #48
	str x1, [x0, #432]
	movz x1, #1553, lsl #0
	movk x1, #31030, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #440]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #512]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #520]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #528]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #536]
	movz x1, #25335, lsl #0
	movk x1, #8373, lsl #16
	movk x1, #30814, lsl #32
	movk x1, #54914, lsl #48
	str x1, [x0, #544]
	movz x1, #905, lsl #0
	movk x1, #23743, lsl #16
	movk x1, #17039, lsl #32
	movk x1, #43240, lsl #48
	str x1, [x0, #552]
	movz x1, #27893, lsl #0
	movk x1, #31575, lsl #16
	movk x1, #45636, lsl #32
	movk x1, #7231, lsl #48
	str x1, [x0, #560]
	movz x1, #1553, lsl #0
	movk x1, #31030, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #568]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #576]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #584]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #592]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #600]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1472]
	movz x1, #22783, lsl #0
	movk x1, #27453, lsl #16
	movk x1, #51647, lsl #32
	movk x1, #15355, lsl #48
	str x1, [x0, #1312]
	movz x1, #53509, lsl #0
	movk x1, #63121, lsl #16
	movk x1, #60998, lsl #32
	movk x1, #30457, lsl #48
	str x1, [x0, #1320]
	movz x1, #55268, lsl #0
	movk x1, #30691, lsl #16
	movk x1, #22396, lsl #32
	movk x1, #32421, lsl #48
	str x1, [x0, #1328]
	movz x1, #16605, lsl #0
	movk x1, #11069, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #1336]
	movz x1, #50480, lsl #0
	movk x1, #40858, lsl #16
	movk x1, #41674, lsl #32
	movk x1, #43353, lsl #48
	str x1, [x0, #1344]
	movz x1, #12592, lsl #0
	movk x1, #34041, lsl #16
	movk x1, #44321, lsl #32
	movk x1, #63704, lsl #48
	str x1, [x0, #1352]
	movz x1, #8861, lsl #0
	movk x1, #9155, lsl #16
	movk x1, #53265, lsl #32
	movk x1, #18961, lsl #48
	str x1, [x0, #1360]
	movz x1, #41286, lsl #0
	movk x1, #20623, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #1368]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	str x1, [x0, #1088]
	movz x5, #1, lsl #0
	orr x1, x1, x5
	movz x5, #3, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1120]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1128]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1136]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1144]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1312]
	ldr x5, [x0, #1320]
	ldr x16, [x0, #1328]
	ldr x17, [x0, #1336]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1120]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1128]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1136]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1144]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1152]
	str x13, [x0, #1160]
	str x8, [x0, #1168]
	str x9, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1152]
	ldr x5, [x0, #1160]
	ldr x16, [x0, #1168]
	ldr x17, [x0, #1176]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1152]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1160]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1168]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1176]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x8, [x0, #1392]
	str x9, [x0, #1400]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1152]
	ldr x5, [x0, #1160]
	ldr x16, [x0, #1168]
	ldr x17, [x0, #1176]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1376]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1384]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1392]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1400]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1408]
	str x13, [x0, #1416]
	str x8, [x0, #1424]
	str x9, [x0, #1432]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1152]
	ldr x5, [x0, #1160]
	ldr x16, [x0, #1168]
	ldr x17, [x0, #1176]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #256]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #264]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #272]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #280]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x8, [x0, #1392]
	str x9, [x0, #1400]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1408]
	ldr x9, [x0, #1416]
	ldr x10, [x0, #1424]
	ldr x11, [x0, #1432]
	ldr x2, [x0, #1376]
	adds x8, x8, x2
	ldr x2, [x0, #1384]
	adcs x9, x9, x2
	ldr x2, [x0, #1392]
	adcs x10, x10, x2
	ldr x2, [x0, #1400]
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
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1280]
	ldr x9, [x0, #1288]
	ldr x10, [x0, #1296]
	ldr x11, [x0, #1304]
	ldr x2, [x0, #1344]
	adds x8, x8, x2
	ldr x2, [x0, #1352]
	adcs x9, x9, x2
	ldr x2, [x0, #1360]
	adcs x10, x10, x2
	ldr x2, [x0, #1368]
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
	str x8, [x0, #1408]
	str x9, [x0, #1416]
	str x10, [x0, #1424]
	str x11, [x0, #1432]
	ldr x1, [x0, #1408]
	str x1, [x0, #512]
	ldr x1, [x0, #1416]
	str x1, [x0, #520]
	ldr x1, [x0, #1424]
	str x1, [x0, #528]
	ldr x1, [x0, #1432]
	str x1, [x0, #536]
	mov v29.d[0], x30
	movz x1, #768, lsl #0
	movz x2, #1408, lsl #0
	movz x3, #1408, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #544, lsl #0
	movz x2, #512, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #576, lsl #0
	movz x2, #544, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #608, lsl #0
	movz x2, #576, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #640, lsl #0
	movz x2, #608, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #672, lsl #0
	movz x2, #640, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #704, lsl #0
	movz x2, #672, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #736, lsl #0
	movz x2, #704, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #704]
	str x1, [x0, #992]
	ldr x1, [x0, #712]
	str x1, [x0, #1000]
	ldr x1, [x0, #720]
	str x1, [x0, #1008]
	ldr x1, [x0, #728]
	str x1, [x0, #1016]
	movz x19, #5, lsl #0
20:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 20b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #1, lsl #0
21:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 21b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #9, lsl #0
22:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 22b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
23:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 23b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
24:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 24b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
25:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 25b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #7, lsl #0
26:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 26b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
27:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 27b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
28:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 28b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
29:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 29b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
210:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 210b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
211:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 211b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
212:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 212b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
213:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 213b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
214:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 214b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #7, lsl #0
215:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 215b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #10, lsl #0
216:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 216b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
217:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 217b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
218:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 218b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
219:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 219b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
220:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 220b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
221:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 221b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
222:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 222b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
223:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 223b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
224:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 224b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
225:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 225b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
226:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 226b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
227:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 227b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
228:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 228b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
229:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 229b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
230:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 230b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
231:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 231b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
232:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 232b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
233:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 233b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
234:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 234b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #7, lsl #0
235:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 235b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
236:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 236b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
237:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 237b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
238:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 238b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
239:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 239b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
240:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 240b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
241:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 241b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
242:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 242b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
243:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp224r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 243b
	movz x7, #0, lsl #0
	ldr x4, [x0, #192]
	ldr x5, [x0, #200]
	ldr x16, [x0, #208]
	ldr x17, [x0, #216]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #992]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1000]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1008]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1016]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1216]
	str x13, [x0, #1224]
	str x8, [x0, #1232]
	str x9, [x0, #1240]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #1216]
	subs x8, x8, x2
	ldr x2, [x0, #1224]
	sbcs x9, x9, x2
	ldr x2, [x0, #1232]
	sbcs x10, x10, x2
	ldr x2, [x0, #1240]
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
	str x8, [x0, #1248]
	str x9, [x0, #1256]
	str x10, [x0, #1264]
	str x11, [x0, #1272]
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1088]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1216]
	ldr x1, [x0, #1224]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #1232]
	ldr x2, [x0, #1264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #1240]
	ldr x2, [x0, #1272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1312]
	ldr x5, [x0, #1320]
	ldr x16, [x0, #1328]
	ldr x17, [x0, #1336]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1216]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1224]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1232]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1240]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x8, [x0, #1200]
	str x9, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1184]
	ldr x5, [x0, #1192]
	ldr x16, [x0, #1200]
	ldr x17, [x0, #1208]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1184]
	mul x8, x1, x4
	mul x9, x1, x5
	mul x10, x1, x16
	mul x11, x1, x17
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	mul x1, x8, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1192]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x9, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1200]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1208]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #64]
	subs x1, x12, x2
	ldr x2, [x0, #72]
	sbcs x3, x13, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x8, [x0, #1392]
	str x9, [x0, #1400]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1376]
	ldr x9, [x0, #1384]
	ldr x10, [x0, #1392]
	ldr x11, [x0, #1400]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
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
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1280]
	ldr x2, [x0, #1288]
	orr x1, x1, x2
	ldr x2, [x0, #1296]
	orr x1, x1, x2
	ldr x2, [x0, #1304]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1088]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	movz x7, #0, lsl #0
	add x2, x3, #1
	sub x2, x7, x2
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x3, [x0, #1472]
	movz x1, #4, lsl #0
	and x1, x1, x3
	strb w1, [x20, #0]
	add x6, x20, #1
	ldr x1, [x0, #1120]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #20
	str x1, [x17, #0]
	ldr x1, [x0, #1128]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #12
	str x1, [x17, #0]
	ldr x1, [x0, #1136]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #4
	str x1, [x17, #0]
	ldr x1, [x0, #1144]
	and x1, x1, x3
	lsr x2, x1, #24
	strb w2, [x6, #0]
	lsr x2, x1, #16
	strb w2, [x6, #1]
	lsr x2, x1, #8
	strb w2, [x6, #2]
	strb w1, [x6, #3]
	ldr x1, [x0, #1216]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #48]
	ldr x1, [x0, #1224]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #40]
	ldr x1, [x0, #1232]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #32]
	ldr x1, [x0, #1240]
	and x1, x1, x3
	lsr x2, x1, #24
	strb w2, [x6, #28]
	lsr x2, x1, #16
	strb w2, [x6, #29]
	lsr x2, x1, #8
	strb w2, [x6, #30]
	strb w1, [x6, #31]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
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
	movi v16.2d, #0
	movi v17.2d, #0
	movi v29.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

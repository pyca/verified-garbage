// The functions of `src/internal/vg_brainpoolp224r1_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_setup:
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
	ret
	.p2align 6

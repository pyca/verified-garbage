// The functions of `src/internal/vg_brainpoolp256r1_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_setup:
	ldr x5, [x3, #24]
	rev x5, x5
	str x5, [x0, #1056]
	ldr x5, [x3, #16]
	rev x5, x5
	str x5, [x0, #1064]
	ldr x5, [x3, #8]
	rev x5, x5
	str x5, [x0, #1072]
	ldr x5, [x3, #0]
	rev x5, x5
	str x5, [x0, #1080]
	ldr x5, [x1, #24]
	rev x5, x5
	str x5, [x0, #1088]
	ldr x5, [x1, #16]
	rev x5, x5
	str x5, [x0, #1096]
	ldr x5, [x1, #8]
	rev x5, x5
	str x5, [x0, #1104]
	ldr x5, [x1, #0]
	rev x5, x5
	str x5, [x0, #1112]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1120]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1128]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1136]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1144]
	movz x1, #21367, lsl #0
	movk x1, #8046, lsl #16
	movk x1, #18461, lsl #32
	movk x1, #8211, lsl #48
	str x1, [x0, #64]
	movz x1, #8232, lsl #0
	movk x1, #54566, lsl #16
	movk x1, #63011, lsl #32
	movk x1, #28219, lsl #48
	str x1, [x0, #72]
	movz x1, #36210, lsl #0
	movk x1, #40323, lsl #16
	movk x1, #2704, lsl #32
	movk x1, #15974, lsl #48
	str x1, [x0, #80]
	movz x1, #43452, lsl #0
	movk x1, #41454, lsl #16
	movk x1, #22491, lsl #32
	movk x1, #43515, lsl #48
	str x1, [x0, #88]
	movz x1, #22183, lsl #0
	movk x1, #38728, lsl #16
	movk x1, #3714, lsl #32
	movk x1, #36894, lsl #48
	str x1, [x0, #96]
	movz x1, #42743, lsl #0
	movk x1, #46433, lsl #16
	movk x1, #31395, lsl #32
	movk x1, #35897, lsl #48
	str x1, [x0, #104]
	movz x1, #36209, lsl #0
	movk x1, #40323, lsl #16
	movk x1, #2704, lsl #32
	movk x1, #15974, lsl #48
	str x1, [x0, #112]
	movz x1, #43452, lsl #0
	movk x1, #41454, lsl #16
	movk x1, #22491, lsl #32
	movk x1, #43515, lsl #48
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
	movz x1, #44169, lsl #0
	movk x1, #57489, lsl #16
	movk x1, #47074, lsl #32
	movk x1, #57324, lsl #48
	str x1, [x0, #224]
	movz x1, #57303, lsl #0
	movk x1, #10969, lsl #16
	movk x1, #2524, lsl #32
	movk x1, #37316, lsl #48
	str x1, [x0, #232]
	movz x1, #29325, lsl #0
	movk x1, #25212, lsl #16
	movk x1, #62831, lsl #32
	movk x1, #49561, lsl #48
	str x1, [x0, #240]
	movz x1, #22083, lsl #0
	movk x1, #24081, lsl #16
	movk x1, #43044, lsl #32
	movk x1, #22020, lsl #48
	str x1, [x0, #248]
	movz x1, #25185, lsl #0
	movk x1, #26985, lsl #16
	movk x1, #36575, lsl #32
	movk x1, #54737, lsl #48
	str x1, [x0, #256]
	movz x1, #3172, lsl #0
	movk x1, #49618, lsl #16
	movk x1, #9201, lsl #32
	movk x1, #42625, lsl #48
	str x1, [x0, #264]
	movz x1, #21870, lsl #0
	movk x1, #25496, lsl #16
	movk x1, #7774, lsl #32
	movk x1, #38380, lsl #48
	str x1, [x0, #272]
	movz x1, #48151, lsl #0
	movk x1, #54886, lsl #16
	movk x1, #30379, lsl #32
	movk x1, #7750, lsl #48
	str x1, [x0, #280]
	movz x1, #62319, lsl #0
	movk x1, #49344, lsl #16
	movk x1, #19826, lsl #32
	movk x1, #1490, lsl #48
	str x1, [x0, #288]
	movz x1, #48985, lsl #0
	movk x1, #52305, lsl #16
	movk x1, #19017, lsl #32
	movk x1, #2755, lsl #48
	str x1, [x0, #296]
	movz x1, #59865, lsl #0
	movk x1, #22514, lsl #16
	movk x1, #39059, lsl #32
	movk x1, #25802, lsl #48
	str x1, [x0, #304]
	movz x1, #51518, lsl #0
	movk x1, #18083, lsl #16
	movk x1, #62838, lsl #32
	movk x1, #5684, lsl #48
	str x1, [x0, #312]
	movz x1, #53516, lsl #0
	movk x1, #13599, lsl #16
	movk x1, #55597, lsl #32
	movk x1, #10176, lsl #48
	str x1, [x0, #320]
	movz x1, #62218, lsl #0
	movk x1, #47484, lsl #16
	movk x1, #19866, lsl #32
	movk x1, #32990, lsl #48
	str x1, [x0, #328]
	movz x1, #10963, lsl #0
	movk x1, #27529, lsl #16
	movk x1, #12573, lsl #32
	movk x1, #28748, lsl #48
	str x1, [x0, #336]
	movz x1, #39903, lsl #0
	movk x1, #40465, lsl #16
	movk x1, #30330, lsl #32
	movk x1, #36383, lsl #48
	str x1, [x0, #344]
	movz x1, #31255, lsl #0
	movk x1, #41105, lsl #16
	movk x1, #59720, lsl #32
	movk x1, #39503, lsl #48
	str x1, [x0, #352]
	movz x1, #354, lsl #0
	movk x1, #52629, lsl #16
	movk x1, #62041, lsl #32
	movk x1, #42520, lsl #48
	str x1, [x0, #360]
	movz x1, #35587, lsl #0
	movk x1, #57277, lsl #16
	movk x1, #63208, lsl #32
	movk x1, #5885, lsl #48
	str x1, [x0, #368]
	movz x1, #45218, lsl #0
	movk x1, #622, lsl #16
	movk x1, #30918, lsl #32
	movk x1, #5355, lsl #48
	str x1, [x0, #376]
	movz x1, #64678, lsl #0
	movk x1, #13074, lsl #16
	movk x1, #55518, lsl #32
	movk x1, #57816, lsl #48
	str x1, [x0, #384]
	movz x1, #58528, lsl #0
	movk x1, #4404, lsl #16
	movk x1, #5994, lsl #32
	movk x1, #62301, lsl #48
	str x1, [x0, #392]
	movz x1, #23728, lsl #0
	movk x1, #27777, lsl #16
	movk x1, #9703, lsl #32
	movk x1, #39807, lsl #48
	str x1, [x0, #400]
	movz x1, #26466, lsl #0
	movk x1, #49955, lsl #16
	movk x1, #61881, lsl #32
	movk x1, #2853, lsl #48
	str x1, [x0, #408]
	movz x1, #43353, lsl #0
	movk x1, #26807, lsl #16
	movk x1, #61821, lsl #32
	movk x1, #28641, lsl #48
	str x1, [x0, #416]
	movz x1, #22792, lsl #0
	movk x1, #19102, lsl #16
	movk x1, #34140, lsl #32
	movk x1, #29638, lsl #48
	str x1, [x0, #424]
	movz x1, #29326, lsl #0
	movk x1, #25212, lsl #16
	movk x1, #62831, lsl #32
	movk x1, #49561, lsl #48
	str x1, [x0, #432]
	movz x1, #22083, lsl #0
	movk x1, #24081, lsl #16
	movk x1, #43044, lsl #32
	movk x1, #22020, lsl #48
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
	movz x1, #44169, lsl #0
	movk x1, #57489, lsl #16
	movk x1, #47074, lsl #32
	movk x1, #57324, lsl #48
	str x1, [x0, #544]
	movz x1, #57303, lsl #0
	movk x1, #10969, lsl #16
	movk x1, #2524, lsl #32
	movk x1, #37316, lsl #48
	str x1, [x0, #552]
	movz x1, #29325, lsl #0
	movk x1, #25212, lsl #16
	movk x1, #62831, lsl #32
	movk x1, #49561, lsl #48
	str x1, [x0, #560]
	movz x1, #22083, lsl #0
	movk x1, #24081, lsl #16
	movk x1, #43044, lsl #32
	movk x1, #22020, lsl #48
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

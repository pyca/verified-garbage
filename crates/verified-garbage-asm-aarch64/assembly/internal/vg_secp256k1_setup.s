// The functions of `src/internal/vg_secp256k1_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_setup:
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
	movn x1, #976, lsl #0
	movk x1, #65534, lsl #32
	str x1, [x0, #64]
	movn x1, #0, lsl #48
	str x1, [x0, #72]
	str x1, [x0, #80]
	str x1, [x0, #88]
	str x1, [x0, #120]
	movz x1, #16705, lsl #0
	movk x1, #53302, lsl #16
	movk x1, #24204, lsl #32
	movk x1, #49106, lsl #48
	str x1, [x0, #96]
	movz x1, #41019, lsl #0
	movk x1, #44872, lsl #16
	movk x1, #56550, lsl #32
	movk x1, #47790, lsl #48
	str x1, [x0, #104]
	movn x1, #1, lsl #0
	str x1, [x0, #112]
	movz x1, #0, lsl #48
	str x1, [x0, #160]
	str x1, [x0, #168]
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #200]
	str x1, [x0, #208]
	str x1, [x0, #216]
	str x1, [x0, #232]
	str x1, [x0, #240]
	str x1, [x0, #248]
	str x1, [x0, #256]
	str x1, [x0, #264]
	str x1, [x0, #272]
	str x1, [x0, #280]
	str x1, [x0, #296]
	str x1, [x0, #304]
	str x1, [x0, #312]
	str x1, [x0, #440]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #552]
	str x1, [x0, #560]
	str x1, [x0, #568]
	str x1, [x0, #576]
	str x1, [x0, #584]
	str x1, [x0, #592]
	str x1, [x0, #600]
	movz x1, #1, lsl #0
	str x1, [x0, #192]
	str x1, [x0, #432]
	movz x1, #977, lsl #0
	movk x1, #1, lsl #32
	str x1, [x0, #224]
	str x1, [x0, #544]
	movz x1, #6839, lsl #0
	movk x1, #7, lsl #32
	str x1, [x0, #288]
	movz x1, #8343, lsl #0
	movk x1, #18558, lsl #16
	movk x1, #11866, lsl #32
	movk x1, #55094, lsl #48
	str x1, [x0, #320]
	movz x1, #26331, lsl #0
	movk x1, #10684, lsl #16
	movk x1, #10579, lsl #32
	movk x1, #8990, lsl #48
	str x1, [x0, #328]
	movz x1, #4764, lsl #0
	movk x1, #13309, lsl #16
	movk x1, #18624, lsl #32
	movk x1, #38815, lsl #48
	str x1, [x0, #336]
	movz x1, #40776, lsl #0
	movk x1, #59656, lsl #16
	movk x1, #58947, lsl #32
	movk x1, #39297, lsl #48
	str x1, [x0, #344]
	movz x1, #44002, lsl #0
	movk x1, #54235, lsl #16
	movk x1, #42706, lsl #32
	movk x1, #45406, lsl #48
	str x1, [x0, #352]
	movz x1, #50765, lsl #0
	movk x1, #7965, lsl #16
	movk x1, #23901, lsl #32
	movk x1, #36348, lsl #48
	str x1, [x0, #360]
	movz x1, #49462, lsl #0
	movk x1, #44057, lsl #16
	movk x1, #46490, lsl #32
	movk x1, #28854, lsl #48
	str x1, [x0, #368]
	movz x1, #33494, lsl #0
	movk x1, #54437, lsl #16
	movk x1, #34079, lsl #32
	movk x1, #53055, lsl #48
	str x1, [x0, #376]
	movz x1, #53568, lsl #0
	movk x1, #26583, lsl #16
	movk x1, #61972, lsl #32
	movk x1, #35180, lsl #48
	str x1, [x0, #384]
	movz x1, #63608, lsl #0
	movk x1, #3708, lsl #16
	movk x1, #38594, lsl #32
	movk x1, #29716, lsl #48
	str x1, [x0, #392]
	movz x1, #1990, lsl #0
	movk x1, #23501, lsl #16
	movk x1, #62948, lsl #32
	movk x1, #59031, lsl #48
	str x1, [x0, #400]
	movz x1, #39877, lsl #0
	movk x1, #33222, lsl #16
	movk x1, #7381, lsl #32
	movk x1, #40295, lsl #48
	str x1, [x0, #408]
	movz x1, #48831, lsl #0
	movk x1, #12233, lsl #16
	movk x1, #41331, lsl #32
	movk x1, #16429, lsl #48
	str x1, [x0, #416]
	movz x1, #24516, lsl #0
	movk x1, #20663, lsl #16
	movk x1, #8985, lsl #32
	movk x1, #17745, lsl #48
	str x1, [x0, #424]
	movn x1, #0, lsl #48
	str x1, [x0, #1472]
	ret
	.p2align 6

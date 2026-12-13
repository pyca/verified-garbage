// The functions of `src/internal/vg_p192_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_setup:
	ldr x5, [x3, #16]
	rev x5, x5
	str x5, [x0, #1056]
	ldr x5, [x3, #8]
	rev x5, x5
	str x5, [x0, #1064]
	ldr x5, [x3, #0]
	rev x5, x5
	str x5, [x0, #1072]
	movz x5, #0, lsl #48
	str x5, [x0, #1080]
	ldr x5, [x1, #16]
	rev x5, x5
	str x5, [x0, #1088]
	ldr x5, [x1, #8]
	rev x5, x5
	str x5, [x0, #1096]
	ldr x5, [x1, #0]
	rev x5, x5
	str x5, [x0, #1104]
	movz x5, #0, lsl #48
	str x5, [x0, #1112]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1120]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1128]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1136]
	movz x5, #0, lsl #48
	str x5, [x0, #1144]
	movn x1, #0, lsl #48
	str x1, [x0, #64]
	str x1, [x0, #80]
	str x1, [x0, #112]
	str x1, [x0, #256]
	movn x1, #1, lsl #0
	str x1, [x0, #72]
	movz x1, #0, lsl #48
	str x1, [x0, #88]
	str x1, [x0, #120]
	str x1, [x0, #160]
	str x1, [x0, #168]
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #200]
	str x1, [x0, #208]
	str x1, [x0, #216]
	str x1, [x0, #224]
	str x1, [x0, #248]
	str x1, [x0, #280]
	str x1, [x0, #312]
	str x1, [x0, #344]
	str x1, [x0, #376]
	str x1, [x0, #408]
	str x1, [x0, #416]
	str x1, [x0, #440]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #544]
	str x1, [x0, #568]
	str x1, [x0, #576]
	str x1, [x0, #584]
	str x1, [x0, #592]
	str x1, [x0, #600]
	movz x1, #10289, lsl #0
	movk x1, #46290, lsl #16
	movk x1, #51633, lsl #32
	movk x1, #5227, lsl #48
	str x1, [x0, #96]
	movn x1, #1993, lsl #0
	movk x1, #39390, lsl #16
	str x1, [x0, #104]
	movz x1, #1, lsl #0
	str x1, [x0, #192]
	str x1, [x0, #232]
	str x1, [x0, #240]
	str x1, [x0, #552]
	str x1, [x0, #560]
	movn x1, #4, lsl #0
	str x1, [x0, #264]
	movn x1, #3, lsl #0
	str x1, [x0, #272]
	movz x1, #45361, lsl #0
	movk x1, #22464, lsl #16
	movk x1, #61125, lsl #32
	movk x1, #29640, lsl #48
	str x1, [x0, #288]
	movz x1, #60361, lsl #0
	movk x1, #65187, lsl #16
	movk x1, #53963, lsl #32
	movk x1, #54946, lsl #48
	str x1, [x0, #296]
	movz x1, #27362, lsl #0
	movk x1, #6407, lsl #16
	movk x1, #52658, lsl #32
	movk x1, #29313, lsl #48
	str x1, [x0, #304]
	movz x1, #6391, lsl #0
	movk x1, #62418, lsl #16
	movk x1, #51449, lsl #32
	movk x1, #38220, lsl #48
	str x1, [x0, #320]
	movz x1, #47615, lsl #0
	movk x1, #9985, lsl #16
	movk x1, #31750, lsl #32
	movk x1, #41689, lsl #48
	str x1, [x0, #328]
	movz x1, #10505, lsl #0
	movk x1, #30417, lsl #16
	movk x1, #54263, lsl #32
	movk x1, #35403, lsl #48
	str x1, [x0, #336]
	movz x1, #43085, lsl #0
	movk x1, #27373, lsl #16
	movk x1, #15747, lsl #32
	movk x1, #27177, lsl #48
	str x1, [x0, #352]
	movz x1, #51926, lsl #0
	movk x1, #35119, lsl #16
	movk x1, #57530, lsl #32
	movk x1, #58683, lsl #48
	str x1, [x0, #360]
	movz x1, #61534, lsl #0
	movk x1, #35174, lsl #16
	movk x1, #46372, lsl #32
	movk x1, #56866, lsl #48
	str x1, [x0, #368]
	movz x1, #19495, lsl #0
	movk x1, #33555, lsl #16
	movk x1, #30474, lsl #32
	movk x1, #465, lsl #48
	str x1, [x0, #384]
	movz x1, #26751, lsl #0
	movk x1, #51887, lsl #16
	movk x1, #26977, lsl #32
	movk x1, #54940, lsl #48
	str x1, [x0, #392]
	movz x1, #55493, lsl #0
	movk x1, #52981, lsl #16
	movk x1, #37572, lsl #32
	movk x1, #4711, lsl #48
	str x1, [x0, #400]
	movz x1, #55247, lsl #0
	movk x1, #19245, lsl #16
	movk x1, #13902, lsl #32
	movk x1, #60308, lsl #48
	str x1, [x0, #424]
	movz x1, #1993, lsl #0
	movk x1, #26145, lsl #16
	str x1, [x0, #432]
	movn x1, #0, lsl #48
	str x1, [x0, #1472]
	ret
	.p2align 6

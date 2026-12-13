// The functions of `src/internal/vg_p224_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_setup:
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
	movz x1, #1, lsl #0
	str x1, [x0, #64]
	str x1, [x0, #192]
	movz x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #72]
	str x1, [x0, #224]
	str x1, [x0, #264]
	str x1, [x0, #544]
	movn x1, #0, lsl #48
	str x1, [x0, #80]
	str x1, [x0, #112]
	str x1, [x0, #232]
	str x1, [x0, #552]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	str x1, [x0, #88]
	str x1, [x0, #120]
	str x1, [x0, #280]
	movz x1, #10813, lsl #0
	movk x1, #23644, lsl #16
	movk x1, #10565, lsl #32
	movk x1, #5085, lsl #48
	str x1, [x0, #96]
	movn x1, #4033, lsl #0
	movk x1, #57528, lsl #16
	movk x1, #5794, lsl #32
	str x1, [x0, #104]
	movz x1, #0, lsl #48
	str x1, [x0, #160]
	str x1, [x0, #168]
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #200]
	str x1, [x0, #208]
	str x1, [x0, #216]
	str x1, [x0, #240]
	str x1, [x0, #248]
	str x1, [x0, #440]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #560]
	str x1, [x0, #568]
	str x1, [x0, #576]
	str x1, [x0, #584]
	str x1, [x0, #592]
	str x1, [x0, #600]
	movz x1, #1, lsl #0
	movk x1, #3, lsl #32
	str x1, [x0, #256]
	movn x1, #3, lsl #0
	str x1, [x0, #272]
	movz x1, #22989, lsl #0
	movk x1, #25536, lsl #16
	movk x1, #52726, lsl #32
	movk x1, #59240, lsl #48
	str x1, [x0, #288]
	movz x1, #4880, lsl #0
	movk x1, #52464, lsl #16
	movk x1, #49907, lsl #32
	movk x1, #4218, lsl #48
	str x1, [x0, #296]
	movz x1, #33105, lsl #0
	movk x1, #51282, lsl #16
	movk x1, #47768, lsl #32
	movk x1, #15822, lsl #48
	str x1, [x0, #304]
	movz x1, #12179, lsl #0
	movk x1, #32704, lsl #16
	str x1, [x0, #312]
	movz x1, #19178, lsl #0
	movk x1, #27914, lsl #16
	movk x1, #21030, lsl #32
	movk x1, #48272, lsl #48
	str x1, [x0, #320]
	movz x1, #49066, lsl #0
	movk x1, #24600, lsl #16
	movk x1, #38710, lsl #32
	movk x1, #34085, lsl #48
	str x1, [x0, #328]
	movz x1, #60421, lsl #0
	movk x1, #63851, lsl #16
	movk x1, #44955, lsl #32
	movk x1, #28115, lsl #48
	str x1, [x0, #336]
	movz x1, #24160, lsl #0
	movk x1, #41499, lsl #16
	str x1, [x0, #344]
	movz x1, #60904, lsl #0
	movk x1, #61427, lsl #16
	movk x1, #41445, lsl #32
	movk x1, #11996, lsl #48
	str x1, [x0, #352]
	movz x1, #23147, lsl #0
	movk x1, #1331, lsl #16
	movk x1, #26411, lsl #32
	movk x1, #63693, lsl #48
	str x1, [x0, #360]
	movz x1, #59512, lsl #0
	movk x1, #991, lsl #16
	movk x1, #50606, lsl #32
	movk x1, #44713, lsl #48
	str x1, [x0, #368]
	movz x1, #34545, lsl #0
	movk x1, #24903, lsl #16
	str x1, [x0, #376]
	movz x1, #32021, lsl #0
	movk x1, #24401, lsl #16
	movk x1, #31337, lsl #32
	movk x1, #10644, lsl #48
	str x1, [x0, #384]
	movz x1, #16203, lsl #0
	movk x1, #12758, lsl #16
	movk x1, #65369, lsl #32
	movk x1, #43976, lsl #48
	str x1, [x0, #392]
	movz x1, #18518, lsl #0
	movk x1, #55665, lsl #16
	movk x1, #24444, lsl #32
	movk x1, #27345, lsl #48
	str x1, [x0, #400]
	movz x1, #31073, lsl #0
	movk x1, #45545, lsl #16
	str x1, [x0, #408]
	movz x1, #54723, lsl #32
	movk x1, #41891, lsl #48
	str x1, [x0, #416]
	movz x1, #54970, lsl #0
	movk x1, #60450, lsl #16
	movk x1, #4033, lsl #32
	movk x1, #8007, lsl #48
	str x1, [x0, #424]
	movz x1, #59741, lsl #0
	str x1, [x0, #432]
	movn x1, #0, lsl #48
	str x1, [x0, #1472]
	ret
	.p2align 6

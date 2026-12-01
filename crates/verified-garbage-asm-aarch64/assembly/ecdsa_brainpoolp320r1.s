// The functions of `src/ecdsa_brainpoolp320r1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp320r1_verify:
	sub sp, sp, #80
	add x5, sp, #0
	lsr x10, x2, #7
	movz x11, #127, lsl #0
	and x12, x2, x11
	add x12, x12, #88
	lsr x12, x12, #7
	orr x11, x10, x12
	cbnz x11, 20f
	movz x12, #0, lsl #0
	strb w12, [x5, #0]
	strb w12, [x5, #1]
	strb w12, [x5, #2]
	strb w12, [x5, #3]
	strb w12, [x5, #4]
	strb w12, [x5, #5]
	strb w12, [x5, #6]
	strb w12, [x5, #7]
	strb w12, [x5, #8]
	strb w12, [x5, #9]
	strb w12, [x5, #10]
	strb w12, [x5, #11]
	strb w12, [x5, #12]
	strb w12, [x5, #13]
	strb w12, [x5, #14]
	strb w12, [x5, #15]
	strb w12, [x5, #16]
	strb w12, [x5, #17]
	strb w12, [x5, #18]
	strb w12, [x5, #19]
	strb w12, [x5, #20]
	strb w12, [x5, #21]
	strb w12, [x5, #22]
	strb w12, [x5, #23]
	strb w12, [x5, #24]
	strb w12, [x5, #25]
	strb w12, [x5, #26]
	strb w12, [x5, #27]
	strb w12, [x5, #28]
	strb w12, [x5, #29]
	strb w12, [x5, #30]
	strb w12, [x5, #31]
	strb w12, [x5, #32]
	strb w12, [x5, #33]
	strb w12, [x5, #34]
	strb w12, [x5, #35]
	strb w12, [x5, #36]
	strb w12, [x5, #37]
	strb w12, [x5, #38]
	strb w12, [x5, #39]
	strb w12, [x5, #40]
	strb w12, [x5, #41]
	strb w12, [x5, #42]
	strb w12, [x5, #43]
	strb w12, [x5, #44]
	strb w12, [x5, #45]
	strb w12, [x5, #46]
	strb w12, [x5, #47]
	strb w12, [x5, #48]
	strb w12, [x5, #49]
	strb w12, [x5, #50]
	strb w12, [x5, #51]
	strb w12, [x5, #52]
	strb w12, [x5, #53]
	strb w12, [x5, #54]
	strb w12, [x5, #55]
	strb w12, [x5, #56]
	strb w12, [x5, #57]
	strb w12, [x5, #58]
	strb w12, [x5, #59]
	strb w12, [x5, #60]
	strb w12, [x5, #61]
	strb w12, [x5, #62]
	strb w12, [x5, #63]
	strb w12, [x5, #64]
	strb w12, [x5, #65]
	strb w12, [x5, #66]
	strb w12, [x5, #67]
	strb w12, [x5, #68]
	strb w12, [x5, #69]
	strb w12, [x5, #70]
	strb w12, [x5, #71]
	add x13, x5, #40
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
	b 21f
20:
	ldrb w9, [x1, #0]
	strb w9, [x5, #0]
	ldrb w9, [x1, #1]
	strb w9, [x5, #1]
	ldrb w9, [x1, #2]
	strb w9, [x5, #2]
	ldrb w9, [x1, #3]
	strb w9, [x5, #3]
	ldrb w9, [x1, #4]
	strb w9, [x5, #4]
	ldrb w9, [x1, #5]
	strb w9, [x5, #5]
	ldrb w9, [x1, #6]
	strb w9, [x5, #6]
	ldrb w9, [x1, #7]
	strb w9, [x5, #7]
	ldrb w9, [x1, #8]
	strb w9, [x5, #8]
	ldrb w9, [x1, #9]
	strb w9, [x5, #9]
	ldrb w9, [x1, #10]
	strb w9, [x5, #10]
	ldrb w9, [x1, #11]
	strb w9, [x5, #11]
	ldrb w9, [x1, #12]
	strb w9, [x5, #12]
	ldrb w9, [x1, #13]
	strb w9, [x5, #13]
	ldrb w9, [x1, #14]
	strb w9, [x5, #14]
	ldrb w9, [x1, #15]
	strb w9, [x5, #15]
	ldrb w9, [x1, #16]
	strb w9, [x5, #16]
	ldrb w9, [x1, #17]
	strb w9, [x5, #17]
	ldrb w9, [x1, #18]
	strb w9, [x5, #18]
	ldrb w9, [x1, #19]
	strb w9, [x5, #19]
	ldrb w9, [x1, #20]
	strb w9, [x5, #20]
	ldrb w9, [x1, #21]
	strb w9, [x5, #21]
	ldrb w9, [x1, #22]
	strb w9, [x5, #22]
	ldrb w9, [x1, #23]
	strb w9, [x5, #23]
	ldrb w9, [x1, #24]
	strb w9, [x5, #24]
	ldrb w9, [x1, #25]
	strb w9, [x5, #25]
	ldrb w9, [x1, #26]
	strb w9, [x5, #26]
	ldrb w9, [x1, #27]
	strb w9, [x5, #27]
	ldrb w9, [x1, #28]
	strb w9, [x5, #28]
	ldrb w9, [x1, #29]
	strb w9, [x5, #29]
	ldrb w9, [x1, #30]
	strb w9, [x5, #30]
	ldrb w9, [x1, #31]
	strb w9, [x5, #31]
	ldrb w9, [x1, #32]
	strb w9, [x5, #32]
	ldrb w9, [x1, #33]
	strb w9, [x5, #33]
	ldrb w9, [x1, #34]
	strb w9, [x5, #34]
	ldrb w9, [x1, #35]
	strb w9, [x5, #35]
	ldrb w9, [x1, #36]
	strb w9, [x5, #36]
	ldrb w9, [x1, #37]
	strb w9, [x5, #37]
	ldrb w9, [x1, #38]
	strb w9, [x5, #38]
	ldrb w9, [x1, #39]
	strb w9, [x5, #39]
21:
	add x1, x5, #0
	add x2, x3, #0
	add x3, x4, #0
	add x4, x3, #0
	add x6, x0, #0
	add x3, x2, #0
	add x8, x2, #40
	add x2, x0, #1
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
	ldr x5, [x3, #32]
	rev x5, x5
	str x5, [x0, #1304]
	ldr x5, [x3, #24]
	rev x5, x5
	str x5, [x0, #1312]
	ldr x5, [x3, #16]
	rev x5, x5
	str x5, [x0, #1320]
	ldr x5, [x3, #8]
	rev x5, x5
	str x5, [x0, #1328]
	ldr x5, [x3, #0]
	rev x5, x5
	str x5, [x0, #1336]
	ldr x5, [x1, #32]
	rev x5, x5
	str x5, [x0, #1344]
	ldr x5, [x1, #24]
	rev x5, x5
	str x5, [x0, #1352]
	ldr x5, [x1, #16]
	rev x5, x5
	str x5, [x0, #1360]
	ldr x5, [x1, #8]
	rev x5, x5
	str x5, [x0, #1368]
	ldr x5, [x1, #0]
	rev x5, x5
	str x5, [x0, #1376]
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #1384]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1392]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1400]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1408]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1416]
	movz x1, #11815, lsl #0
	movk x1, #61875, lsl #16
	movk x1, #4785, lsl #32
	movk x1, #64724, lsl #48
	str x1, [x0, #64]
	movz x1, #60456, lsl #0
	movk x1, #30867, lsl #16
	movk x1, #47596, lsl #32
	movk x1, #20370, lsl #48
	str x1, [x0, #72]
	movz x1, #3567, lsl #0
	movk x1, #63220, lsl #16
	movk x1, #53158, lsl #32
	movk x1, #63887, lsl #48
	str x1, [x0, #80]
	movz x1, #57445, lsl #0
	movk x1, #53761, lsl #16
	movk x1, #30814, lsl #32
	movk x1, #57660, lsl #48
	str x1, [x0, #88]
	movz x1, #20407, lsl #0
	movk x1, #14012, lsl #16
	movk x1, #18208, lsl #32
	movk x1, #54110, lsl #48
	str x1, [x0, #96]
	movz x1, #37649, lsl #0
	movk x1, #17605, lsl #16
	movk x1, #21851, lsl #32
	movk x1, #34449, lsl #48
	str x1, [x0, #104]
	movz x1, #22761, lsl #0
	movk x1, #61062, lsl #16
	movk x1, #11975, lsl #32
	movk x1, #11592, lsl #48
	str x1, [x0, #112]
	movz x1, #4771, lsl #0
	movk x1, #46735, lsl #16
	movk x1, #53157, lsl #32
	movk x1, #63887, lsl #48
	str x1, [x0, #120]
	movz x1, #57445, lsl #0
	movk x1, #53761, lsl #16
	movk x1, #30814, lsl #32
	movk x1, #57660, lsl #48
	str x1, [x0, #128]
	movz x1, #20407, lsl #0
	movk x1, #14012, lsl #16
	movk x1, #18208, lsl #32
	movk x1, #54110, lsl #48
	str x1, [x0, #136]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #184]
	movz x1, #0, lsl #0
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
	movz x1, #1, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #224]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #232]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #240]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #248]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #256]
	movz x1, #53721, lsl #0
	movk x1, #3660, lsl #16
	movk x1, #60750, lsl #32
	movk x1, #811, lsl #48
	str x1, [x0, #264]
	movz x1, #5079, lsl #0
	movk x1, #34668, lsl #16
	movk x1, #17939, lsl #32
	movk x1, #45165, lsl #48
	str x1, [x0, #272]
	movz x1, #61968, lsl #0
	movk x1, #2315, lsl #16
	movk x1, #12377, lsl #32
	movk x1, #1648, lsl #48
	str x1, [x0, #280]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	str x1, [x0, #288]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	str x1, [x0, #296]
	movz x1, #13730, lsl #0
	movk x1, #3953, lsl #16
	movk x1, #62075, lsl #32
	movk x1, #8371, lsl #48
	str x1, [x0, #304]
	movz x1, #57222, lsl #0
	movk x1, #41922, lsl #16
	movk x1, #27245, lsl #32
	movk x1, #1012, lsl #48
	str x1, [x0, #312]
	movz x1, #45075, lsl #0
	movk x1, #48024, lsl #16
	movk x1, #41953, lsl #32
	movk x1, #41273, lsl #48
	str x1, [x0, #320]
	movz x1, #14047, lsl #0
	movk x1, #52715, lsl #16
	movk x1, #39144, lsl #32
	movk x1, #14901, lsl #48
	str x1, [x0, #328]
	movz x1, #40294, lsl #0
	movk x1, #52930, lsl #16
	movk x1, #47289, lsl #32
	movk x1, #18043, lsl #48
	str x1, [x0, #336]
	movz x1, #56090, lsl #0
	movk x1, #49137, lsl #16
	movk x1, #22776, lsl #32
	movk x1, #51502, lsl #48
	str x1, [x0, #344]
	movz x1, #31493, lsl #0
	movk x1, #8324, lsl #16
	movk x1, #48094, lsl #32
	movk x1, #5306, lsl #48
	str x1, [x0, #352]
	movz x1, #36601, lsl #0
	movk x1, #38493, lsl #16
	movk x1, #57818, lsl #32
	movk x1, #6230, lsl #48
	str x1, [x0, #360]
	movz x1, #269, lsl #0
	movk x1, #8861, lsl #16
	movk x1, #40050, lsl #32
	movk x1, #37242, lsl #48
	str x1, [x0, #368]
	movz x1, #21352, lsl #0
	movk x1, #10632, lsl #16
	movk x1, #45002, lsl #32
	movk x1, #37686, lsl #48
	str x1, [x0, #376]
	movz x1, #2745, lsl #0
	movk x1, #23932, lsl #16
	movk x1, #24176, lsl #32
	movk x1, #48530, lsl #48
	str x1, [x0, #384]
	movz x1, #61691, lsl #0
	movk x1, #57036, lsl #16
	movk x1, #65188, lsl #32
	movk x1, #61040, lsl #48
	str x1, [x0, #392]
	movz x1, #37790, lsl #0
	movk x1, #7421, lsl #16
	movk x1, #64560, lsl #32
	movk x1, #28714, lsl #48
	str x1, [x0, #400]
	movz x1, #8691, lsl #0
	movk x1, #48978, lsl #16
	movk x1, #60931, lsl #32
	movk x1, #22095, lsl #48
	str x1, [x0, #408]
	movz x1, #62692, lsl #0
	movk x1, #16819, lsl #16
	movk x1, #63667, lsl #32
	movk x1, #17518, lsl #48
	str x1, [x0, #416]
	movz x1, #24908, lsl #0
	movk x1, #18380, lsl #16
	movk x1, #14215, lsl #32
	movk x1, #21505, lsl #48
	str x1, [x0, #424]
	movz x1, #57977, lsl #0
	movk x1, #32798, lsl #16
	movk x1, #34311, lsl #32
	movk x1, #50815, lsl #48
	str x1, [x0, #432]
	movz x1, #3063, lsl #0
	movk x1, #44863, lsl #16
	movk x1, #17238, lsl #32
	movk x1, #21523, lsl #48
	str x1, [x0, #440]
	movz x1, #48761, lsl #0
	movk x1, #33253, lsl #16
	movk x1, #6689, lsl #32
	movk x1, #64362, lsl #48
	str x1, [x0, #448]
	movz x1, #43914, lsl #0
	movk x1, #48500, lsl #16
	movk x1, #37762, lsl #32
	movk x1, #30362, lsl #48
	str x1, [x0, #456]
	movz x1, #58573, lsl #0
	movk x1, #9491, lsl #16
	movk x1, #10719, lsl #32
	movk x1, #26525, lsl #48
	str x1, [x0, #464]
	movz x1, #26629, lsl #0
	movk x1, #57569, lsl #16
	movk x1, #27, lsl #32
	movk x1, #37315, lsl #48
	str x1, [x0, #472]
	movz x1, #50185, lsl #0
	movk x1, #44934, lsl #16
	movk x1, #12476, lsl #32
	movk x1, #34483, lsl #48
	str x1, [x0, #480]
	movz x1, #37118, lsl #0
	movk x1, #20067, lsl #16
	movk x1, #13604, lsl #32
	movk x1, #58125, lsl #48
	str x1, [x0, #488]
	movz x1, #45391, lsl #0
	movk x1, #12800, lsl #16
	movk x1, #34759, lsl #32
	movk x1, #12780, lsl #48
	str x1, [x0, #496]
	movz x1, #27887, lsl #0
	movk x1, #47930, lsl #16
	movk x1, #43684, lsl #32
	movk x1, #31086, lsl #48
	str x1, [x0, #504]
	movz x1, #42774, lsl #0
	movk x1, #4473, lsl #16
	movk x1, #53560, lsl #32
	movk x1, #53943, lsl #48
	str x1, [x0, #512]
	movz x1, #60764, lsl #0
	movk x1, #18800, lsl #16
	movk x1, #12378, lsl #32
	movk x1, #1648, lsl #48
	str x1, [x0, #520]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	str x1, [x0, #528]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	str x1, [x0, #536]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #624]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #632]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #640]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #648]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #656]
	movz x1, #53721, lsl #0
	movk x1, #3660, lsl #16
	movk x1, #60750, lsl #32
	movk x1, #811, lsl #48
	str x1, [x0, #664]
	movz x1, #5079, lsl #0
	movk x1, #34668, lsl #16
	movk x1, #17939, lsl #32
	movk x1, #45165, lsl #48
	str x1, [x0, #672]
	movz x1, #61968, lsl #0
	movk x1, #2315, lsl #16
	movk x1, #12377, lsl #32
	movk x1, #1648, lsl #48
	str x1, [x0, #680]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	str x1, [x0, #688]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	str x1, [x0, #696]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #704]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #712]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #720]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #728]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #736]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #1824]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
24:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1304]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1864]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1865]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1866]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1867]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1868]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1869]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1870]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1871]
	cbnz x19, 24b
	ldr x5, [x8, #32]
	rev x5, x5
	str x5, [x0, #1264]
	ldr x5, [x8, #24]
	rev x5, x5
	str x5, [x0, #1272]
	ldr x5, [x8, #16]
	rev x5, x5
	str x5, [x0, #1280]
	ldr x5, [x8, #8]
	rev x5, x5
	str x5, [x0, #1288]
	ldr x5, [x8, #0]
	rev x5, x5
	str x5, [x0, #1296]
	movz x1, #21241, lsl #0
	movk x1, #29755, lsl #16
	movk x1, #59530, lsl #32
	movk x1, #39246, lsl #48
	str x1, [x0, #1624]
	movz x1, #30959, lsl #0
	movk x1, #36969, lsl #16
	movk x1, #35469, lsl #32
	movk x1, #49735, lsl #48
	str x1, [x0, #1632]
	movz x1, #46710, lsl #0
	movk x1, #12485, lsl #16
	movk x1, #34847, lsl #32
	movk x1, #8012, lsl #48
	str x1, [x0, #1640]
	movz x1, #54994, lsl #0
	movk x1, #58900, lsl #16
	movk x1, #43364, lsl #32
	movk x1, #21589, lsl #48
	str x1, [x0, #1648]
	movz x1, #37458, lsl #0
	movk x1, #27693, lsl #16
	movk x1, #47690, lsl #32
	movk x1, #41561, lsl #48
	str x1, [x0, #1656]
	movz x1, #56090, lsl #0
	movk x1, #49137, lsl #16
	movk x1, #22776, lsl #32
	movk x1, #51502, lsl #48
	str x1, [x0, #1664]
	movz x1, #31493, lsl #0
	movk x1, #8324, lsl #16
	movk x1, #48094, lsl #32
	movk x1, #5306, lsl #48
	str x1, [x0, #1672]
	movz x1, #36601, lsl #0
	movk x1, #38493, lsl #16
	movk x1, #57818, lsl #32
	movk x1, #6230, lsl #48
	str x1, [x0, #1680]
	movz x1, #269, lsl #0
	movk x1, #8861, lsl #16
	movk x1, #40050, lsl #32
	movk x1, #37242, lsl #48
	str x1, [x0, #1688]
	movz x1, #21352, lsl #0
	movk x1, #10632, lsl #16
	movk x1, #45002, lsl #32
	movk x1, #37686, lsl #48
	str x1, [x0, #1696]
	add x2, x6, #41
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #1504]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1512]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1520]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1528]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1536]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	mov v28.d[0], x30
	bl {vg_brainpoolp320r1_check_point}
	umov x30, v28.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1304]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1312]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1320]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1328]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1336]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1304]
	ldr x2, [x0, #1312]
	orr x1, x1, x2
	ldr x2, [x0, #1320]
	orr x1, x1, x2
	ldr x2, [x0, #1328]
	orr x1, x1, x2
	ldr x2, [x0, #1336]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1264]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1272]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1280]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1288]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1296]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1264]
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	ldr x2, [x0, #1288]
	orr x1, x1, x2
	ldr x2, [x0, #1296]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x4, [x0, #464]
	ldr x5, [x0, #472]
	ldr x16, [x0, #480]
	ldr x17, [x0, #488]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1264]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1272]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1280]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1288]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1296]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1544]
	str x14, [x0, #1552]
	str x8, [x0, #1560]
	str x9, [x0, #1568]
	str x10, [x0, #1576]
	ldr x1, [x0, #104]
	str x1, [x0, #144]
	ldr x1, [x0, #112]
	str x1, [x0, #152]
	ldr x1, [x0, #120]
	str x1, [x0, #160]
	ldr x1, [x0, #128]
	str x1, [x0, #168]
	ldr x1, [x0, #136]
	str x1, [x0, #176]
	ldr x1, [x0, #1544]
	str x1, [x0, #2896]
	ldr x1, [x0, #1552]
	str x1, [x0, #2904]
	ldr x1, [x0, #1560]
	str x1, [x0, #2912]
	ldr x1, [x0, #1568]
	str x1, [x0, #2920]
	ldr x1, [x0, #1576]
	str x1, [x0, #2928]
	movz x1, #7154, lsl #0
	movk x1, #36506, lsl #16
	movk x1, #6374, lsl #32
	movk x1, #24634, lsl #48
	str x1, [x0, #2992]
	movz x1, #29324, lsl #0
	movk x1, #319, lsl #16
	movk x1, #22676, lsl #32
	movk x1, #35457, lsl #48
	str x1, [x0, #3000]
	movz x1, #4873, lsl #0
	movk x1, #13056, lsl #16
	movk x1, #14375, lsl #32
	movk x1, #37394, lsl #48
	str x1, [x0, #3008]
	movz x1, #26438, lsl #0
	movk x1, #13465, lsl #16
	movk x1, #962, lsl #32
	movk x1, #58057, lsl #48
	str x1, [x0, #3016]
	movz x1, #58483, lsl #0
	movk x1, #14586, lsl #16
	movk x1, #11868, lsl #32
	movk x1, #19072, lsl #48
	str x1, [x0, #3024]
	movz x1, #16911, lsl #0
	movk x1, #64610, lsl #16
	movk x1, #58677, lsl #32
	movk x1, #27970, lsl #48
	str x1, [x0, #1224]
	mov v29.d[0], x30
	bl {vg_inv5}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x4, [x0, #464]
	ldr x5, [x0, #472]
	ldr x16, [x0, #480]
	ldr x17, [x0, #488]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1344]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1352]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1360]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1368]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1376]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1664]
	str x14, [x0, #1672]
	str x8, [x0, #1680]
	str x9, [x0, #1688]
	str x10, [x0, #1696]
	movz x7, #0, lsl #0
	ldr x4, [x0, #464]
	ldr x5, [x0, #472]
	ldr x16, [x0, #480]
	ldr x17, [x0, #488]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1304]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1312]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1320]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1328]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1336]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #496]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #496]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1624]
	str x14, [x0, #1632]
	str x8, [x0, #1640]
	str x9, [x0, #1648]
	str x10, [x0, #1656]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1224]
	ldr x5, [x0, #1232]
	ldr x16, [x0, #1240]
	ldr x17, [x0, #1248]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1664]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1672]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1680]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1688]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1696]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1704]
	str x14, [x0, #1712]
	str x8, [x0, #1720]
	str x9, [x0, #1728]
	str x10, [x0, #1736]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1224]
	ldr x5, [x0, #1232]
	ldr x16, [x0, #1240]
	ldr x17, [x0, #1248]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1624]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1632]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1640]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1648]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1656]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #1256]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #1256]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1744]
	str x14, [x0, #1752]
	str x8, [x0, #1760]
	str x9, [x0, #1768]
	str x10, [x0, #1776]
	movz x7, #0, lsl #0
	ldr x4, [x0, #224]
	ldr x5, [x0, #232]
	ldr x16, [x0, #240]
	ldr x17, [x0, #248]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1704]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1712]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1720]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1728]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1736]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1424]
	str x14, [x0, #1432]
	str x8, [x0, #1440]
	str x9, [x0, #1448]
	str x10, [x0, #1456]
	movz x7, #0, lsl #0
	ldr x4, [x0, #224]
	ldr x5, [x0, #232]
	ldr x16, [x0, #240]
	ldr x17, [x0, #248]
	movz x6, #16911, lsl #0
	movk x6, #64610, lsl #16
	movk x6, #58677, lsl #32
	movk x6, #27970, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1744]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
	mul x1, x8, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1752]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
	mul x1, x9, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1760]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	adcs x8, x8, x7
	mul x1, x10, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1768]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	adcs x9, x9, x7
	mul x1, x11, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1776]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #256]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #256]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #128]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #136]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #136]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #128]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #104]
	subs x1, x13, x2
	ldr x2, [x0, #112]
	sbcs x3, x14, x2
	ldr x2, [x0, #120]
	sbcs x4, x8, x2
	ldr x2, [x0, #128]
	sbcs x5, x9, x2
	ldr x2, [x0, #136]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1464]
	str x14, [x0, #1472]
	str x8, [x0, #1480]
	str x9, [x0, #1488]
	str x10, [x0, #1496]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
25:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1424]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #2944]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #2945]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #2946]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #2947]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #2948]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #2949]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #2950]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #2951]
	cbnz x19, 25b
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
26:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1464]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #3264]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #3265]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #3266]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #3267]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #3268]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #3269]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #3270]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #3271]
	cbnz x19, 26b
	movz x1, #13568, lsl #0
	movk x1, #23663, lsl #16
	movk x1, #58758, lsl #32
	movk x1, #25058, lsl #48
	str x1, [x0, #544]
	movz x1, #39103, lsl #0
	movk x1, #28773, lsl #16
	movk x1, #49089, lsl #32
	movk x1, #40714, lsl #48
	str x1, [x0, #552]
	movz x1, #37132, lsl #0
	movk x1, #54576, lsl #16
	movk x1, #1601, lsl #32
	movk x1, #21989, lsl #48
	str x1, [x0, #560]
	movz x1, #16987, lsl #0
	movk x1, #50131, lsl #16
	movk x1, #58520, lsl #32
	movk x1, #61942, lsl #48
	str x1, [x0, #568]
	movz x1, #23241, lsl #0
	movk x1, #3872, lsl #16
	movk x1, #33054, lsl #32
	movk x1, #4839, lsl #48
	str x1, [x0, #576]
	movz x19, #1, lsl #0
27:
	sub x2, x19, #15
	cbz x2, 28f
	sub x2, x19, #14
	cbz x2, 210f
	sub x2, x19, #13
	cbz x2, 212f
	sub x2, x19, #12
	cbz x2, 214f
	sub x2, x19, #11
	cbz x2, 216f
	sub x2, x19, #10
	cbz x2, 218f
	sub x2, x19, #9
	cbz x2, 220f
	sub x2, x19, #8
	cbz x2, 222f
	sub x2, x19, #7
	cbz x2, 224f
	sub x2, x19, #6
	cbz x2, 226f
	sub x2, x19, #5
	cbz x2, 228f
	sub x2, x19, #4
	cbz x2, 230f
	sub x2, x19, #3
	cbz x2, 232f
	sub x2, x19, #2
	cbz x2, 234f
	sub x2, x19, #1
	cbz x2, 236f
	b 237f
236:
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #624]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #632]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #640]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #648]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #656]
	movz x1, #53721, lsl #0
	movk x1, #3660, lsl #16
	movk x1, #60750, lsl #32
	movk x1, #811, lsl #48
	str x1, [x0, #664]
	movz x1, #5079, lsl #0
	movk x1, #34668, lsl #16
	movk x1, #17939, lsl #32
	movk x1, #45165, lsl #48
	str x1, [x0, #672]
	movz x1, #61968, lsl #0
	movk x1, #2315, lsl #16
	movk x1, #12377, lsl #32
	movk x1, #1648, lsl #48
	str x1, [x0, #680]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	str x1, [x0, #688]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	str x1, [x0, #696]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #704]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #712]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #720]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #728]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
237:
	b 235f
234:
	ldr x1, [x0, #5280]
	str x1, [x0, #624]
	ldr x1, [x0, #5288]
	str x1, [x0, #632]
	ldr x1, [x0, #5296]
	str x1, [x0, #640]
	ldr x1, [x0, #5304]
	str x1, [x0, #648]
	ldr x1, [x0, #5312]
	str x1, [x0, #656]
	ldr x1, [x0, #5320]
	str x1, [x0, #664]
	ldr x1, [x0, #5328]
	str x1, [x0, #672]
	ldr x1, [x0, #5336]
	str x1, [x0, #680]
	ldr x1, [x0, #5344]
	str x1, [x0, #688]
	ldr x1, [x0, #5352]
	str x1, [x0, #696]
	ldr x1, [x0, #5360]
	str x1, [x0, #704]
	ldr x1, [x0, #5368]
	str x1, [x0, #712]
	ldr x1, [x0, #5376]
	str x1, [x0, #720]
	ldr x1, [x0, #5384]
	str x1, [x0, #728]
	ldr x1, [x0, #5392]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
235:
	b 233f
232:
	ldr x1, [x0, #5400]
	str x1, [x0, #624]
	ldr x1, [x0, #5408]
	str x1, [x0, #632]
	ldr x1, [x0, #5416]
	str x1, [x0, #640]
	ldr x1, [x0, #5424]
	str x1, [x0, #648]
	ldr x1, [x0, #5432]
	str x1, [x0, #656]
	ldr x1, [x0, #5440]
	str x1, [x0, #664]
	ldr x1, [x0, #5448]
	str x1, [x0, #672]
	ldr x1, [x0, #5456]
	str x1, [x0, #680]
	ldr x1, [x0, #5464]
	str x1, [x0, #688]
	ldr x1, [x0, #5472]
	str x1, [x0, #696]
	ldr x1, [x0, #5480]
	str x1, [x0, #704]
	ldr x1, [x0, #5488]
	str x1, [x0, #712]
	ldr x1, [x0, #5496]
	str x1, [x0, #720]
	ldr x1, [x0, #5504]
	str x1, [x0, #728]
	ldr x1, [x0, #5512]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
233:
	b 231f
230:
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #624]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #632]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #640]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #648]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #656]
	movz x1, #53721, lsl #0
	movk x1, #3660, lsl #16
	movk x1, #60750, lsl #32
	movk x1, #811, lsl #48
	str x1, [x0, #664]
	movz x1, #5079, lsl #0
	movk x1, #34668, lsl #16
	movk x1, #17939, lsl #32
	movk x1, #45165, lsl #48
	str x1, [x0, #672]
	movz x1, #61968, lsl #0
	movk x1, #2315, lsl #16
	movk x1, #12377, lsl #32
	movk x1, #1648, lsl #48
	str x1, [x0, #680]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	str x1, [x0, #688]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	str x1, [x0, #696]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #704]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #712]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #720]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #728]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #736]
	ldr x1, [x0, #1584]
	str x1, [x0, #1704]
	ldr x1, [x0, #1592]
	str x1, [x0, #1712]
	ldr x1, [x0, #1600]
	str x1, [x0, #1720]
	ldr x1, [x0, #1608]
	str x1, [x0, #1728]
	ldr x1, [x0, #1616]
	str x1, [x0, #1736]
	ldr x1, [x0, #1784]
	str x1, [x0, #1744]
	ldr x1, [x0, #1792]
	str x1, [x0, #1752]
	ldr x1, [x0, #1800]
	str x1, [x0, #1760]
	ldr x1, [x0, #1808]
	str x1, [x0, #1768]
	ldr x1, [x0, #1816]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
231:
	b 229f
228:
	ldr x1, [x0, #5640]
	str x1, [x0, #624]
	ldr x1, [x0, #5648]
	str x1, [x0, #632]
	ldr x1, [x0, #5656]
	str x1, [x0, #640]
	ldr x1, [x0, #5664]
	str x1, [x0, #648]
	ldr x1, [x0, #5672]
	str x1, [x0, #656]
	ldr x1, [x0, #5680]
	str x1, [x0, #664]
	ldr x1, [x0, #5688]
	str x1, [x0, #672]
	ldr x1, [x0, #5696]
	str x1, [x0, #680]
	ldr x1, [x0, #5704]
	str x1, [x0, #688]
	ldr x1, [x0, #5712]
	str x1, [x0, #696]
	ldr x1, [x0, #5720]
	str x1, [x0, #704]
	ldr x1, [x0, #5728]
	str x1, [x0, #712]
	ldr x1, [x0, #5736]
	str x1, [x0, #720]
	ldr x1, [x0, #5744]
	str x1, [x0, #728]
	ldr x1, [x0, #5752]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
229:
	b 227f
226:
	ldr x1, [x0, #5760]
	str x1, [x0, #624]
	ldr x1, [x0, #5768]
	str x1, [x0, #632]
	ldr x1, [x0, #5776]
	str x1, [x0, #640]
	ldr x1, [x0, #5784]
	str x1, [x0, #648]
	ldr x1, [x0, #5792]
	str x1, [x0, #656]
	ldr x1, [x0, #5800]
	str x1, [x0, #664]
	ldr x1, [x0, #5808]
	str x1, [x0, #672]
	ldr x1, [x0, #5816]
	str x1, [x0, #680]
	ldr x1, [x0, #5824]
	str x1, [x0, #688]
	ldr x1, [x0, #5832]
	str x1, [x0, #696]
	ldr x1, [x0, #5840]
	str x1, [x0, #704]
	ldr x1, [x0, #5848]
	str x1, [x0, #712]
	ldr x1, [x0, #5856]
	str x1, [x0, #720]
	ldr x1, [x0, #5864]
	str x1, [x0, #728]
	ldr x1, [x0, #5872]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
227:
	b 225f
224:
	ldr x1, [x0, #5880]
	str x1, [x0, #624]
	ldr x1, [x0, #5888]
	str x1, [x0, #632]
	ldr x1, [x0, #5896]
	str x1, [x0, #640]
	ldr x1, [x0, #5904]
	str x1, [x0, #648]
	ldr x1, [x0, #5912]
	str x1, [x0, #656]
	ldr x1, [x0, #5920]
	str x1, [x0, #664]
	ldr x1, [x0, #5928]
	str x1, [x0, #672]
	ldr x1, [x0, #5936]
	str x1, [x0, #680]
	ldr x1, [x0, #5944]
	str x1, [x0, #688]
	ldr x1, [x0, #5952]
	str x1, [x0, #696]
	ldr x1, [x0, #5960]
	str x1, [x0, #704]
	ldr x1, [x0, #5968]
	str x1, [x0, #712]
	ldr x1, [x0, #5976]
	str x1, [x0, #720]
	ldr x1, [x0, #5984]
	str x1, [x0, #728]
	ldr x1, [x0, #5992]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
225:
	b 223f
222:
	ldr x1, [x0, #5640]
	str x1, [x0, #624]
	ldr x1, [x0, #5648]
	str x1, [x0, #632]
	ldr x1, [x0, #5656]
	str x1, [x0, #640]
	ldr x1, [x0, #5664]
	str x1, [x0, #648]
	ldr x1, [x0, #5672]
	str x1, [x0, #656]
	ldr x1, [x0, #5680]
	str x1, [x0, #664]
	ldr x1, [x0, #5688]
	str x1, [x0, #672]
	ldr x1, [x0, #5696]
	str x1, [x0, #680]
	ldr x1, [x0, #5704]
	str x1, [x0, #688]
	ldr x1, [x0, #5712]
	str x1, [x0, #696]
	ldr x1, [x0, #5720]
	str x1, [x0, #704]
	ldr x1, [x0, #5728]
	str x1, [x0, #712]
	ldr x1, [x0, #5736]
	str x1, [x0, #720]
	ldr x1, [x0, #5744]
	str x1, [x0, #728]
	ldr x1, [x0, #5752]
	str x1, [x0, #736]
	ldr x1, [x0, #1584]
	str x1, [x0, #1704]
	ldr x1, [x0, #1592]
	str x1, [x0, #1712]
	ldr x1, [x0, #1600]
	str x1, [x0, #1720]
	ldr x1, [x0, #1608]
	str x1, [x0, #1728]
	ldr x1, [x0, #1616]
	str x1, [x0, #1736]
	ldr x1, [x0, #1784]
	str x1, [x0, #1744]
	ldr x1, [x0, #1792]
	str x1, [x0, #1752]
	ldr x1, [x0, #1800]
	str x1, [x0, #1760]
	ldr x1, [x0, #1808]
	str x1, [x0, #1768]
	ldr x1, [x0, #1816]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
223:
	b 221f
220:
	ldr x1, [x0, #6120]
	str x1, [x0, #624]
	ldr x1, [x0, #6128]
	str x1, [x0, #632]
	ldr x1, [x0, #6136]
	str x1, [x0, #640]
	ldr x1, [x0, #6144]
	str x1, [x0, #648]
	ldr x1, [x0, #6152]
	str x1, [x0, #656]
	ldr x1, [x0, #6160]
	str x1, [x0, #664]
	ldr x1, [x0, #6168]
	str x1, [x0, #672]
	ldr x1, [x0, #6176]
	str x1, [x0, #680]
	ldr x1, [x0, #6184]
	str x1, [x0, #688]
	ldr x1, [x0, #6192]
	str x1, [x0, #696]
	ldr x1, [x0, #6200]
	str x1, [x0, #704]
	ldr x1, [x0, #6208]
	str x1, [x0, #712]
	ldr x1, [x0, #6216]
	str x1, [x0, #720]
	ldr x1, [x0, #6224]
	str x1, [x0, #728]
	ldr x1, [x0, #6232]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
221:
	b 219f
218:
	ldr x1, [x0, #6240]
	str x1, [x0, #624]
	ldr x1, [x0, #6248]
	str x1, [x0, #632]
	ldr x1, [x0, #6256]
	str x1, [x0, #640]
	ldr x1, [x0, #6264]
	str x1, [x0, #648]
	ldr x1, [x0, #6272]
	str x1, [x0, #656]
	ldr x1, [x0, #6280]
	str x1, [x0, #664]
	ldr x1, [x0, #6288]
	str x1, [x0, #672]
	ldr x1, [x0, #6296]
	str x1, [x0, #680]
	ldr x1, [x0, #6304]
	str x1, [x0, #688]
	ldr x1, [x0, #6312]
	str x1, [x0, #696]
	ldr x1, [x0, #6320]
	str x1, [x0, #704]
	ldr x1, [x0, #6328]
	str x1, [x0, #712]
	ldr x1, [x0, #6336]
	str x1, [x0, #720]
	ldr x1, [x0, #6344]
	str x1, [x0, #728]
	ldr x1, [x0, #6352]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
219:
	b 217f
216:
	ldr x1, [x0, #6360]
	str x1, [x0, #624]
	ldr x1, [x0, #6368]
	str x1, [x0, #632]
	ldr x1, [x0, #6376]
	str x1, [x0, #640]
	ldr x1, [x0, #6384]
	str x1, [x0, #648]
	ldr x1, [x0, #6392]
	str x1, [x0, #656]
	ldr x1, [x0, #6400]
	str x1, [x0, #664]
	ldr x1, [x0, #6408]
	str x1, [x0, #672]
	ldr x1, [x0, #6416]
	str x1, [x0, #680]
	ldr x1, [x0, #6424]
	str x1, [x0, #688]
	ldr x1, [x0, #6432]
	str x1, [x0, #696]
	ldr x1, [x0, #6440]
	str x1, [x0, #704]
	ldr x1, [x0, #6448]
	str x1, [x0, #712]
	ldr x1, [x0, #6456]
	str x1, [x0, #720]
	ldr x1, [x0, #6464]
	str x1, [x0, #728]
	ldr x1, [x0, #6472]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
217:
	b 215f
214:
	ldr x1, [x0, #6120]
	str x1, [x0, #624]
	ldr x1, [x0, #6128]
	str x1, [x0, #632]
	ldr x1, [x0, #6136]
	str x1, [x0, #640]
	ldr x1, [x0, #6144]
	str x1, [x0, #648]
	ldr x1, [x0, #6152]
	str x1, [x0, #656]
	ldr x1, [x0, #6160]
	str x1, [x0, #664]
	ldr x1, [x0, #6168]
	str x1, [x0, #672]
	ldr x1, [x0, #6176]
	str x1, [x0, #680]
	ldr x1, [x0, #6184]
	str x1, [x0, #688]
	ldr x1, [x0, #6192]
	str x1, [x0, #696]
	ldr x1, [x0, #6200]
	str x1, [x0, #704]
	ldr x1, [x0, #6208]
	str x1, [x0, #712]
	ldr x1, [x0, #6216]
	str x1, [x0, #720]
	ldr x1, [x0, #6224]
	str x1, [x0, #728]
	ldr x1, [x0, #6232]
	str x1, [x0, #736]
	ldr x1, [x0, #1584]
	str x1, [x0, #1704]
	ldr x1, [x0, #1592]
	str x1, [x0, #1712]
	ldr x1, [x0, #1600]
	str x1, [x0, #1720]
	ldr x1, [x0, #1608]
	str x1, [x0, #1728]
	ldr x1, [x0, #1616]
	str x1, [x0, #1736]
	ldr x1, [x0, #1784]
	str x1, [x0, #1744]
	ldr x1, [x0, #1792]
	str x1, [x0, #1752]
	ldr x1, [x0, #1800]
	str x1, [x0, #1760]
	ldr x1, [x0, #1808]
	str x1, [x0, #1768]
	ldr x1, [x0, #1816]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
215:
	b 213f
212:
	ldr x1, [x0, #6600]
	str x1, [x0, #624]
	ldr x1, [x0, #6608]
	str x1, [x0, #632]
	ldr x1, [x0, #6616]
	str x1, [x0, #640]
	ldr x1, [x0, #6624]
	str x1, [x0, #648]
	ldr x1, [x0, #6632]
	str x1, [x0, #656]
	ldr x1, [x0, #6640]
	str x1, [x0, #664]
	ldr x1, [x0, #6648]
	str x1, [x0, #672]
	ldr x1, [x0, #6656]
	str x1, [x0, #680]
	ldr x1, [x0, #6664]
	str x1, [x0, #688]
	ldr x1, [x0, #6672]
	str x1, [x0, #696]
	ldr x1, [x0, #6680]
	str x1, [x0, #704]
	ldr x1, [x0, #6688]
	str x1, [x0, #712]
	ldr x1, [x0, #6696]
	str x1, [x0, #720]
	ldr x1, [x0, #6704]
	str x1, [x0, #728]
	ldr x1, [x0, #6712]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
213:
	b 211f
210:
	ldr x1, [x0, #6720]
	str x1, [x0, #624]
	ldr x1, [x0, #6728]
	str x1, [x0, #632]
	ldr x1, [x0, #6736]
	str x1, [x0, #640]
	ldr x1, [x0, #6744]
	str x1, [x0, #648]
	ldr x1, [x0, #6752]
	str x1, [x0, #656]
	ldr x1, [x0, #6760]
	str x1, [x0, #664]
	ldr x1, [x0, #6768]
	str x1, [x0, #672]
	ldr x1, [x0, #6776]
	str x1, [x0, #680]
	ldr x1, [x0, #6784]
	str x1, [x0, #688]
	ldr x1, [x0, #6792]
	str x1, [x0, #696]
	ldr x1, [x0, #6800]
	str x1, [x0, #704]
	ldr x1, [x0, #6808]
	str x1, [x0, #712]
	ldr x1, [x0, #6816]
	str x1, [x0, #720]
	ldr x1, [x0, #6824]
	str x1, [x0, #728]
	ldr x1, [x0, #6832]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
211:
	b 29f
28:
	ldr x1, [x0, #6840]
	str x1, [x0, #624]
	ldr x1, [x0, #6848]
	str x1, [x0, #632]
	ldr x1, [x0, #6856]
	str x1, [x0, #640]
	ldr x1, [x0, #6864]
	str x1, [x0, #648]
	ldr x1, [x0, #6872]
	str x1, [x0, #656]
	ldr x1, [x0, #6880]
	str x1, [x0, #664]
	ldr x1, [x0, #6888]
	str x1, [x0, #672]
	ldr x1, [x0, #6896]
	str x1, [x0, #680]
	ldr x1, [x0, #6904]
	str x1, [x0, #688]
	ldr x1, [x0, #6912]
	str x1, [x0, #696]
	ldr x1, [x0, #6920]
	str x1, [x0, #704]
	ldr x1, [x0, #6928]
	str x1, [x0, #712]
	ldr x1, [x0, #6936]
	str x1, [x0, #720]
	ldr x1, [x0, #6944]
	str x1, [x0, #728]
	ldr x1, [x0, #6952]
	str x1, [x0, #736]
	ldr x1, [x0, #384]
	str x1, [x0, #1704]
	ldr x1, [x0, #392]
	str x1, [x0, #1712]
	ldr x1, [x0, #400]
	str x1, [x0, #1720]
	ldr x1, [x0, #408]
	str x1, [x0, #1728]
	ldr x1, [x0, #416]
	str x1, [x0, #1736]
	ldr x1, [x0, #424]
	str x1, [x0, #1744]
	ldr x1, [x0, #432]
	str x1, [x0, #1752]
	ldr x1, [x0, #440]
	str x1, [x0, #1760]
	ldr x1, [x0, #448]
	str x1, [x0, #1768]
	ldr x1, [x0, #456]
	str x1, [x0, #1776]
	ldr x1, [x0, #264]
	str x1, [x0, #1544]
	ldr x1, [x0, #272]
	str x1, [x0, #1552]
	ldr x1, [x0, #280]
	str x1, [x0, #1560]
	ldr x1, [x0, #288]
	str x1, [x0, #1568]
	ldr x1, [x0, #296]
	str x1, [x0, #1576]
29:
	bl {vg_brainpoolp320r1_verify_add}
	sub x2, x19, #15
	cbz x2, 238f
	sub x2, x19, #14
	cbz x2, 240f
	sub x2, x19, #13
	cbz x2, 242f
	sub x2, x19, #12
	cbz x2, 244f
	sub x2, x19, #11
	cbz x2, 246f
	sub x2, x19, #10
	cbz x2, 248f
	sub x2, x19, #9
	cbz x2, 250f
	sub x2, x19, #8
	cbz x2, 252f
	sub x2, x19, #7
	cbz x2, 254f
	sub x2, x19, #6
	cbz x2, 256f
	sub x2, x19, #5
	cbz x2, 258f
	sub x2, x19, #4
	cbz x2, 260f
	sub x2, x19, #3
	cbz x2, 262f
	sub x2, x19, #2
	cbz x2, 264f
	sub x2, x19, #1
	cbz x2, 266f
	b 267f
266:
	ldr x1, [x0, #624]
	str x1, [x0, #5280]
	ldr x1, [x0, #632]
	str x1, [x0, #5288]
	ldr x1, [x0, #640]
	str x1, [x0, #5296]
	ldr x1, [x0, #648]
	str x1, [x0, #5304]
	ldr x1, [x0, #656]
	str x1, [x0, #5312]
	ldr x1, [x0, #664]
	str x1, [x0, #5320]
	ldr x1, [x0, #672]
	str x1, [x0, #5328]
	ldr x1, [x0, #680]
	str x1, [x0, #5336]
	ldr x1, [x0, #688]
	str x1, [x0, #5344]
	ldr x1, [x0, #696]
	str x1, [x0, #5352]
	ldr x1, [x0, #704]
	str x1, [x0, #5360]
	ldr x1, [x0, #712]
	str x1, [x0, #5368]
	ldr x1, [x0, #720]
	str x1, [x0, #5376]
	ldr x1, [x0, #728]
	str x1, [x0, #5384]
	ldr x1, [x0, #736]
	str x1, [x0, #5392]
267:
	b 265f
264:
	ldr x1, [x0, #624]
	str x1, [x0, #5400]
	ldr x1, [x0, #632]
	str x1, [x0, #5408]
	ldr x1, [x0, #640]
	str x1, [x0, #5416]
	ldr x1, [x0, #648]
	str x1, [x0, #5424]
	ldr x1, [x0, #656]
	str x1, [x0, #5432]
	ldr x1, [x0, #664]
	str x1, [x0, #5440]
	ldr x1, [x0, #672]
	str x1, [x0, #5448]
	ldr x1, [x0, #680]
	str x1, [x0, #5456]
	ldr x1, [x0, #688]
	str x1, [x0, #5464]
	ldr x1, [x0, #696]
	str x1, [x0, #5472]
	ldr x1, [x0, #704]
	str x1, [x0, #5480]
	ldr x1, [x0, #712]
	str x1, [x0, #5488]
	ldr x1, [x0, #720]
	str x1, [x0, #5496]
	ldr x1, [x0, #728]
	str x1, [x0, #5504]
	ldr x1, [x0, #736]
	str x1, [x0, #5512]
265:
	b 263f
262:
	ldr x1, [x0, #624]
	str x1, [x0, #5520]
	ldr x1, [x0, #632]
	str x1, [x0, #5528]
	ldr x1, [x0, #640]
	str x1, [x0, #5536]
	ldr x1, [x0, #648]
	str x1, [x0, #5544]
	ldr x1, [x0, #656]
	str x1, [x0, #5552]
	ldr x1, [x0, #664]
	str x1, [x0, #5560]
	ldr x1, [x0, #672]
	str x1, [x0, #5568]
	ldr x1, [x0, #680]
	str x1, [x0, #5576]
	ldr x1, [x0, #688]
	str x1, [x0, #5584]
	ldr x1, [x0, #696]
	str x1, [x0, #5592]
	ldr x1, [x0, #704]
	str x1, [x0, #5600]
	ldr x1, [x0, #712]
	str x1, [x0, #5608]
	ldr x1, [x0, #720]
	str x1, [x0, #5616]
	ldr x1, [x0, #728]
	str x1, [x0, #5624]
	ldr x1, [x0, #736]
	str x1, [x0, #5632]
263:
	b 261f
260:
	ldr x1, [x0, #624]
	str x1, [x0, #5640]
	ldr x1, [x0, #632]
	str x1, [x0, #5648]
	ldr x1, [x0, #640]
	str x1, [x0, #5656]
	ldr x1, [x0, #648]
	str x1, [x0, #5664]
	ldr x1, [x0, #656]
	str x1, [x0, #5672]
	ldr x1, [x0, #664]
	str x1, [x0, #5680]
	ldr x1, [x0, #672]
	str x1, [x0, #5688]
	ldr x1, [x0, #680]
	str x1, [x0, #5696]
	ldr x1, [x0, #688]
	str x1, [x0, #5704]
	ldr x1, [x0, #696]
	str x1, [x0, #5712]
	ldr x1, [x0, #704]
	str x1, [x0, #5720]
	ldr x1, [x0, #712]
	str x1, [x0, #5728]
	ldr x1, [x0, #720]
	str x1, [x0, #5736]
	ldr x1, [x0, #728]
	str x1, [x0, #5744]
	ldr x1, [x0, #736]
	str x1, [x0, #5752]
261:
	b 259f
258:
	ldr x1, [x0, #624]
	str x1, [x0, #5760]
	ldr x1, [x0, #632]
	str x1, [x0, #5768]
	ldr x1, [x0, #640]
	str x1, [x0, #5776]
	ldr x1, [x0, #648]
	str x1, [x0, #5784]
	ldr x1, [x0, #656]
	str x1, [x0, #5792]
	ldr x1, [x0, #664]
	str x1, [x0, #5800]
	ldr x1, [x0, #672]
	str x1, [x0, #5808]
	ldr x1, [x0, #680]
	str x1, [x0, #5816]
	ldr x1, [x0, #688]
	str x1, [x0, #5824]
	ldr x1, [x0, #696]
	str x1, [x0, #5832]
	ldr x1, [x0, #704]
	str x1, [x0, #5840]
	ldr x1, [x0, #712]
	str x1, [x0, #5848]
	ldr x1, [x0, #720]
	str x1, [x0, #5856]
	ldr x1, [x0, #728]
	str x1, [x0, #5864]
	ldr x1, [x0, #736]
	str x1, [x0, #5872]
259:
	b 257f
256:
	ldr x1, [x0, #624]
	str x1, [x0, #5880]
	ldr x1, [x0, #632]
	str x1, [x0, #5888]
	ldr x1, [x0, #640]
	str x1, [x0, #5896]
	ldr x1, [x0, #648]
	str x1, [x0, #5904]
	ldr x1, [x0, #656]
	str x1, [x0, #5912]
	ldr x1, [x0, #664]
	str x1, [x0, #5920]
	ldr x1, [x0, #672]
	str x1, [x0, #5928]
	ldr x1, [x0, #680]
	str x1, [x0, #5936]
	ldr x1, [x0, #688]
	str x1, [x0, #5944]
	ldr x1, [x0, #696]
	str x1, [x0, #5952]
	ldr x1, [x0, #704]
	str x1, [x0, #5960]
	ldr x1, [x0, #712]
	str x1, [x0, #5968]
	ldr x1, [x0, #720]
	str x1, [x0, #5976]
	ldr x1, [x0, #728]
	str x1, [x0, #5984]
	ldr x1, [x0, #736]
	str x1, [x0, #5992]
257:
	b 255f
254:
	ldr x1, [x0, #624]
	str x1, [x0, #6000]
	ldr x1, [x0, #632]
	str x1, [x0, #6008]
	ldr x1, [x0, #640]
	str x1, [x0, #6016]
	ldr x1, [x0, #648]
	str x1, [x0, #6024]
	ldr x1, [x0, #656]
	str x1, [x0, #6032]
	ldr x1, [x0, #664]
	str x1, [x0, #6040]
	ldr x1, [x0, #672]
	str x1, [x0, #6048]
	ldr x1, [x0, #680]
	str x1, [x0, #6056]
	ldr x1, [x0, #688]
	str x1, [x0, #6064]
	ldr x1, [x0, #696]
	str x1, [x0, #6072]
	ldr x1, [x0, #704]
	str x1, [x0, #6080]
	ldr x1, [x0, #712]
	str x1, [x0, #6088]
	ldr x1, [x0, #720]
	str x1, [x0, #6096]
	ldr x1, [x0, #728]
	str x1, [x0, #6104]
	ldr x1, [x0, #736]
	str x1, [x0, #6112]
255:
	b 253f
252:
	ldr x1, [x0, #624]
	str x1, [x0, #6120]
	ldr x1, [x0, #632]
	str x1, [x0, #6128]
	ldr x1, [x0, #640]
	str x1, [x0, #6136]
	ldr x1, [x0, #648]
	str x1, [x0, #6144]
	ldr x1, [x0, #656]
	str x1, [x0, #6152]
	ldr x1, [x0, #664]
	str x1, [x0, #6160]
	ldr x1, [x0, #672]
	str x1, [x0, #6168]
	ldr x1, [x0, #680]
	str x1, [x0, #6176]
	ldr x1, [x0, #688]
	str x1, [x0, #6184]
	ldr x1, [x0, #696]
	str x1, [x0, #6192]
	ldr x1, [x0, #704]
	str x1, [x0, #6200]
	ldr x1, [x0, #712]
	str x1, [x0, #6208]
	ldr x1, [x0, #720]
	str x1, [x0, #6216]
	ldr x1, [x0, #728]
	str x1, [x0, #6224]
	ldr x1, [x0, #736]
	str x1, [x0, #6232]
253:
	b 251f
250:
	ldr x1, [x0, #624]
	str x1, [x0, #6240]
	ldr x1, [x0, #632]
	str x1, [x0, #6248]
	ldr x1, [x0, #640]
	str x1, [x0, #6256]
	ldr x1, [x0, #648]
	str x1, [x0, #6264]
	ldr x1, [x0, #656]
	str x1, [x0, #6272]
	ldr x1, [x0, #664]
	str x1, [x0, #6280]
	ldr x1, [x0, #672]
	str x1, [x0, #6288]
	ldr x1, [x0, #680]
	str x1, [x0, #6296]
	ldr x1, [x0, #688]
	str x1, [x0, #6304]
	ldr x1, [x0, #696]
	str x1, [x0, #6312]
	ldr x1, [x0, #704]
	str x1, [x0, #6320]
	ldr x1, [x0, #712]
	str x1, [x0, #6328]
	ldr x1, [x0, #720]
	str x1, [x0, #6336]
	ldr x1, [x0, #728]
	str x1, [x0, #6344]
	ldr x1, [x0, #736]
	str x1, [x0, #6352]
251:
	b 249f
248:
	ldr x1, [x0, #624]
	str x1, [x0, #6360]
	ldr x1, [x0, #632]
	str x1, [x0, #6368]
	ldr x1, [x0, #640]
	str x1, [x0, #6376]
	ldr x1, [x0, #648]
	str x1, [x0, #6384]
	ldr x1, [x0, #656]
	str x1, [x0, #6392]
	ldr x1, [x0, #664]
	str x1, [x0, #6400]
	ldr x1, [x0, #672]
	str x1, [x0, #6408]
	ldr x1, [x0, #680]
	str x1, [x0, #6416]
	ldr x1, [x0, #688]
	str x1, [x0, #6424]
	ldr x1, [x0, #696]
	str x1, [x0, #6432]
	ldr x1, [x0, #704]
	str x1, [x0, #6440]
	ldr x1, [x0, #712]
	str x1, [x0, #6448]
	ldr x1, [x0, #720]
	str x1, [x0, #6456]
	ldr x1, [x0, #728]
	str x1, [x0, #6464]
	ldr x1, [x0, #736]
	str x1, [x0, #6472]
249:
	b 247f
246:
	ldr x1, [x0, #624]
	str x1, [x0, #6480]
	ldr x1, [x0, #632]
	str x1, [x0, #6488]
	ldr x1, [x0, #640]
	str x1, [x0, #6496]
	ldr x1, [x0, #648]
	str x1, [x0, #6504]
	ldr x1, [x0, #656]
	str x1, [x0, #6512]
	ldr x1, [x0, #664]
	str x1, [x0, #6520]
	ldr x1, [x0, #672]
	str x1, [x0, #6528]
	ldr x1, [x0, #680]
	str x1, [x0, #6536]
	ldr x1, [x0, #688]
	str x1, [x0, #6544]
	ldr x1, [x0, #696]
	str x1, [x0, #6552]
	ldr x1, [x0, #704]
	str x1, [x0, #6560]
	ldr x1, [x0, #712]
	str x1, [x0, #6568]
	ldr x1, [x0, #720]
	str x1, [x0, #6576]
	ldr x1, [x0, #728]
	str x1, [x0, #6584]
	ldr x1, [x0, #736]
	str x1, [x0, #6592]
247:
	b 245f
244:
	ldr x1, [x0, #624]
	str x1, [x0, #6600]
	ldr x1, [x0, #632]
	str x1, [x0, #6608]
	ldr x1, [x0, #640]
	str x1, [x0, #6616]
	ldr x1, [x0, #648]
	str x1, [x0, #6624]
	ldr x1, [x0, #656]
	str x1, [x0, #6632]
	ldr x1, [x0, #664]
	str x1, [x0, #6640]
	ldr x1, [x0, #672]
	str x1, [x0, #6648]
	ldr x1, [x0, #680]
	str x1, [x0, #6656]
	ldr x1, [x0, #688]
	str x1, [x0, #6664]
	ldr x1, [x0, #696]
	str x1, [x0, #6672]
	ldr x1, [x0, #704]
	str x1, [x0, #6680]
	ldr x1, [x0, #712]
	str x1, [x0, #6688]
	ldr x1, [x0, #720]
	str x1, [x0, #6696]
	ldr x1, [x0, #728]
	str x1, [x0, #6704]
	ldr x1, [x0, #736]
	str x1, [x0, #6712]
245:
	b 243f
242:
	ldr x1, [x0, #624]
	str x1, [x0, #6720]
	ldr x1, [x0, #632]
	str x1, [x0, #6728]
	ldr x1, [x0, #640]
	str x1, [x0, #6736]
	ldr x1, [x0, #648]
	str x1, [x0, #6744]
	ldr x1, [x0, #656]
	str x1, [x0, #6752]
	ldr x1, [x0, #664]
	str x1, [x0, #6760]
	ldr x1, [x0, #672]
	str x1, [x0, #6768]
	ldr x1, [x0, #680]
	str x1, [x0, #6776]
	ldr x1, [x0, #688]
	str x1, [x0, #6784]
	ldr x1, [x0, #696]
	str x1, [x0, #6792]
	ldr x1, [x0, #704]
	str x1, [x0, #6800]
	ldr x1, [x0, #712]
	str x1, [x0, #6808]
	ldr x1, [x0, #720]
	str x1, [x0, #6816]
	ldr x1, [x0, #728]
	str x1, [x0, #6824]
	ldr x1, [x0, #736]
	str x1, [x0, #6832]
243:
	b 241f
240:
	ldr x1, [x0, #624]
	str x1, [x0, #6840]
	ldr x1, [x0, #632]
	str x1, [x0, #6848]
	ldr x1, [x0, #640]
	str x1, [x0, #6856]
	ldr x1, [x0, #648]
	str x1, [x0, #6864]
	ldr x1, [x0, #656]
	str x1, [x0, #6872]
	ldr x1, [x0, #664]
	str x1, [x0, #6880]
	ldr x1, [x0, #672]
	str x1, [x0, #6888]
	ldr x1, [x0, #680]
	str x1, [x0, #6896]
	ldr x1, [x0, #688]
	str x1, [x0, #6904]
	ldr x1, [x0, #696]
	str x1, [x0, #6912]
	ldr x1, [x0, #704]
	str x1, [x0, #6920]
	ldr x1, [x0, #712]
	str x1, [x0, #6928]
	ldr x1, [x0, #720]
	str x1, [x0, #6936]
	ldr x1, [x0, #728]
	str x1, [x0, #6944]
	ldr x1, [x0, #736]
	str x1, [x0, #6952]
241:
	b 239f
238:
	ldr x1, [x0, #624]
	str x1, [x0, #6960]
	ldr x1, [x0, #632]
	str x1, [x0, #6968]
	ldr x1, [x0, #640]
	str x1, [x0, #6976]
	ldr x1, [x0, #648]
	str x1, [x0, #6984]
	ldr x1, [x0, #656]
	str x1, [x0, #6992]
	ldr x1, [x0, #664]
	str x1, [x0, #7000]
	ldr x1, [x0, #672]
	str x1, [x0, #7008]
	ldr x1, [x0, #680]
	str x1, [x0, #7016]
	ldr x1, [x0, #688]
	str x1, [x0, #7024]
	ldr x1, [x0, #696]
	str x1, [x0, #7032]
	ldr x1, [x0, #704]
	str x1, [x0, #7040]
	ldr x1, [x0, #712]
	str x1, [x0, #7048]
	ldr x1, [x0, #720]
	str x1, [x0, #7056]
	ldr x1, [x0, #728]
	str x1, [x0, #7064]
	ldr x1, [x0, #736]
	str x1, [x0, #7072]
239:
	add x19, x19, #1
	sub x6, x19, #16
	cbnz x6, 27b
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #624]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #632]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #640]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #648]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #656]
	movz x1, #53721, lsl #0
	movk x1, #3660, lsl #16
	movk x1, #60750, lsl #32
	movk x1, #811, lsl #48
	str x1, [x0, #664]
	movz x1, #5079, lsl #0
	movk x1, #34668, lsl #16
	movk x1, #17939, lsl #32
	movk x1, #45165, lsl #48
	str x1, [x0, #672]
	movz x1, #61968, lsl #0
	movk x1, #2315, lsl #16
	movk x1, #12377, lsl #32
	movk x1, #1648, lsl #48
	str x1, [x0, #680]
	movz x1, #8090, lsl #0
	movk x1, #11774, lsl #16
	movk x1, #34721, lsl #32
	movk x1, #7875, lsl #48
	str x1, [x0, #688]
	movz x1, #45128, lsl #0
	movk x1, #51523, lsl #16
	movk x1, #47327, lsl #32
	movk x1, #11425, lsl #48
	str x1, [x0, #696]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #704]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #712]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #720]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #728]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #736]
	movz x19, #160, lsl #0
268:
	sub x19, x19, #1
	ldr x1, [x0, #624]
	str x1, [x0, #1704]
	ldr x1, [x0, #632]
	str x1, [x0, #1712]
	ldr x1, [x0, #640]
	str x1, [x0, #1720]
	ldr x1, [x0, #648]
	str x1, [x0, #1728]
	ldr x1, [x0, #656]
	str x1, [x0, #1736]
	ldr x1, [x0, #664]
	str x1, [x0, #1744]
	ldr x1, [x0, #672]
	str x1, [x0, #1752]
	ldr x1, [x0, #680]
	str x1, [x0, #1760]
	ldr x1, [x0, #688]
	str x1, [x0, #1768]
	ldr x1, [x0, #696]
	str x1, [x0, #1776]
	ldr x1, [x0, #704]
	str x1, [x0, #1544]
	ldr x1, [x0, #712]
	str x1, [x0, #1552]
	ldr x1, [x0, #720]
	str x1, [x0, #1560]
	ldr x1, [x0, #728]
	str x1, [x0, #1568]
	ldr x1, [x0, #736]
	str x1, [x0, #1576]
	bl {vg_brainpoolp320r1_verify_add}
	ldr x1, [x0, #624]
	str x1, [x0, #1704]
	ldr x1, [x0, #632]
	str x1, [x0, #1712]
	ldr x1, [x0, #640]
	str x1, [x0, #1720]
	ldr x1, [x0, #648]
	str x1, [x0, #1728]
	ldr x1, [x0, #656]
	str x1, [x0, #1736]
	ldr x1, [x0, #664]
	str x1, [x0, #1744]
	ldr x1, [x0, #672]
	str x1, [x0, #1752]
	ldr x1, [x0, #680]
	str x1, [x0, #1760]
	ldr x1, [x0, #688]
	str x1, [x0, #1768]
	ldr x1, [x0, #696]
	str x1, [x0, #1776]
	ldr x1, [x0, #704]
	str x1, [x0, #1544]
	ldr x1, [x0, #712]
	str x1, [x0, #1552]
	ldr x1, [x0, #720]
	str x1, [x0, #1560]
	ldr x1, [x0, #728]
	str x1, [x0, #1568]
	ldr x1, [x0, #736]
	str x1, [x0, #1576]
	bl {vg_brainpoolp320r1_verify_add}
	lsl x16, x19, #1
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2945]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	add x6, x2, #0
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3265]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3264]
	add x2, x2, x4
	lsl x2, x2, #2
	add x2, x2, x6
	cbz x2, 269f
	sub x2, x2, #1
	movz x17, #120, lsl #0
	mul x2, x2, x17
	movz x16, #5280, lsl #0
	add x16, x0, x16
	add x16, x16, x2
	ldr x4, [x16, #0]
	str x4, [x0, #1704]
	ldr x4, [x16, #8]
	str x4, [x0, #1712]
	ldr x4, [x16, #16]
	str x4, [x0, #1720]
	ldr x4, [x16, #24]
	str x4, [x0, #1728]
	ldr x4, [x16, #32]
	str x4, [x0, #1736]
	ldr x4, [x16, #40]
	str x4, [x0, #1744]
	ldr x4, [x16, #48]
	str x4, [x0, #1752]
	ldr x4, [x16, #56]
	str x4, [x0, #1760]
	ldr x4, [x16, #64]
	str x4, [x0, #1768]
	ldr x4, [x16, #72]
	str x4, [x0, #1776]
	ldr x4, [x16, #80]
	str x4, [x0, #1544]
	ldr x4, [x16, #88]
	str x4, [x0, #1552]
	ldr x4, [x16, #96]
	str x4, [x0, #1560]
	ldr x4, [x16, #104]
	str x4, [x0, #1568]
	ldr x4, [x16, #112]
	str x4, [x0, #1576]
	bl {vg_brainpoolp320r1_verify_add}
269:
	cbnz x19, 268b
	movz x1, #21241, lsl #0
	movk x1, #29755, lsl #16
	movk x1, #59530, lsl #32
	movk x1, #39246, lsl #48
	str x1, [x0, #1424]
	movz x1, #30959, lsl #0
	movk x1, #36969, lsl #16
	movk x1, #35469, lsl #32
	movk x1, #49735, lsl #48
	str x1, [x0, #1432]
	movz x1, #46710, lsl #0
	movk x1, #12485, lsl #16
	movk x1, #34847, lsl #32
	movk x1, #8012, lsl #48
	str x1, [x0, #1440]
	movz x1, #54994, lsl #0
	movk x1, #58900, lsl #16
	movk x1, #43364, lsl #32
	movk x1, #21589, lsl #48
	str x1, [x0, #1448]
	movz x1, #37458, lsl #0
	movk x1, #27693, lsl #16
	movk x1, #47690, lsl #32
	movk x1, #41561, lsl #48
	str x1, [x0, #1456]
	movz x1, #21190, lsl #0
	movk x1, #60485, lsl #16
	movk x1, #57812, lsl #32
	movk x1, #39797, lsl #48
	str x1, [x0, #1224]
	movz x1, #54813, lsl #0
	movk x1, #49943, lsl #16
	movk x1, #56161, lsl #32
	movk x1, #40632, lsl #48
	str x1, [x0, #1232]
	movz x1, #29977, lsl #0
	movk x1, #53098, lsl #16
	movk x1, #38559, lsl #32
	movk x1, #62486, lsl #48
	str x1, [x0, #1240]
	movz x1, #33146, lsl #0
	movk x1, #42551, lsl #16
	movk x1, #65223, lsl #32
	movk x1, #33077, lsl #48
	str x1, [x0, #1248]
	movz x1, #12008, lsl #0
	movk x1, #28907, lsl #16
	movk x1, #59106, lsl #32
	movk x1, #45304, lsl #48
	str x1, [x0, #1256]
	movz x1, #39702, lsl #0
	movk x1, #44269, lsl #16
	movk x1, #48470, lsl #32
	movk x1, #30274, lsl #48
	str x1, [x0, #104]
	movz x1, #37695, lsl #0
	movk x1, #35341, lsl #16
	movk x1, #35620, lsl #32
	movk x1, #8778, lsl #48
	str x1, [x0, #112]
	movz x1, #64332, lsl #0
	movk x1, #16484, lsl #16
	movk x1, #1, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #120]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #128]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #136]
	movz x7, #0, lsl #0
	ldr x4, [x0, #1424]
	ldr x5, [x0, #1432]
	ldr x16, [x0, #1440]
	ldr x17, [x0, #1448]
	movz x6, #40553, lsl #0
	movk x6, #10890, lsl #16
	movk x6, #39842, lsl #32
	movk x6, #15646, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1304]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #1456]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #1456]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1312]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #1456]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #1456]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x14, x14, x2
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
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1320]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #1456]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #1456]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #96]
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
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1328]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #1456]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #1456]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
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
	adcs x14, x14, x2
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #96]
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
	adcs x14, x14, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1336]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #1456]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #1456]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #64]
	subs x1, x13, x2
	ldr x2, [x0, #72]
	sbcs x3, x14, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	ldr x2, [x0, #96]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1424]
	str x14, [x0, #1432]
	str x8, [x0, #1440]
	str x9, [x0, #1448]
	str x10, [x0, #1456]
	movz x7, #0, lsl #0
	ldr x4, [x0, #704]
	ldr x5, [x0, #712]
	ldr x16, [x0, #720]
	ldr x17, [x0, #728]
	movz x6, #40553, lsl #0
	movk x6, #10890, lsl #16
	movk x6, #39842, lsl #32
	movk x6, #15646, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1424]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1432]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x14, x14, x2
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
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1440]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #96]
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
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1448]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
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
	adcs x14, x14, x2
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #96]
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
	adcs x14, x14, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1456]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #64]
	subs x1, x13, x2
	ldr x2, [x0, #72]
	sbcs x3, x14, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	ldr x2, [x0, #96]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1464]
	str x14, [x0, #1472]
	str x8, [x0, #1480]
	str x9, [x0, #1488]
	str x10, [x0, #1496]
	movz x7, #0, lsl #0
	ldr x8, [x0, #624]
	ldr x9, [x0, #632]
	ldr x10, [x0, #640]
	ldr x11, [x0, #648]
	ldr x12, [x0, #656]
	ldr x2, [x0, #1464]
	subs x8, x8, x2
	ldr x2, [x0, #1472]
	sbcs x9, x9, x2
	ldr x2, [x0, #1480]
	sbcs x10, x10, x2
	ldr x2, [x0, #1488]
	sbcs x11, x11, x2
	ldr x2, [x0, #1496]
	sbcs x12, x12, x2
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
	str x8, [x0, #1664]
	str x9, [x0, #1672]
	str x10, [x0, #1680]
	str x11, [x0, #1688]
	str x12, [x0, #1696]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1424]
	ldr x9, [x0, #1432]
	ldr x10, [x0, #1440]
	ldr x11, [x0, #1448]
	ldr x12, [x0, #1456]
	ldr x2, [x0, #1224]
	adds x8, x8, x2
	ldr x2, [x0, #1232]
	adcs x9, x9, x2
	ldr x2, [x0, #1240]
	adcs x10, x10, x2
	ldr x2, [x0, #1248]
	adcs x11, x11, x2
	ldr x2, [x0, #1256]
	adcs x12, x12, x2
	adc x13, x7, x7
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
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	str x8, [x0, #1424]
	str x9, [x0, #1432]
	str x10, [x0, #1440]
	str x11, [x0, #1448]
	str x12, [x0, #1456]
	movz x7, #0, lsl #0
	ldr x4, [x0, #704]
	ldr x5, [x0, #712]
	ldr x16, [x0, #720]
	ldr x17, [x0, #728]
	movz x6, #40553, lsl #0
	movk x6, #10890, lsl #16
	movk x6, #39842, lsl #32
	movk x6, #15646, lsl #48
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x1, [x0, #1424]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	adcs x13, x13, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x1, [x0, #1432]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	adcs x14, x14, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x14, x14, x2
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
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1440]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #96]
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
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x14, x14, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1448]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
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
	adcs x14, x14, x2
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #96]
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
	adcs x14, x14, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x1, [x0, #1456]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	ldr x3, [x0, #736]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #736]
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	adcs x10, x10, x7
	mul x1, x12, x6
	ldr x3, [x0, #64]
	mul x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #72]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #80]
	mul x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #88]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adcs x10, x10, x2
	adcs x11, x11, x7
	ldr x3, [x0, #64]
	umulh x2, x1, x3
	adds x13, x13, x2
	ldr x3, [x0, #72]
	umulh x2, x1, x3
	adcs x14, x14, x2
	ldr x3, [x0, #80]
	umulh x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #88]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	adcs x11, x11, x7
	ldr x2, [x0, #64]
	subs x1, x13, x2
	ldr x2, [x0, #72]
	sbcs x3, x14, x2
	ldr x2, [x0, #80]
	sbcs x4, x8, x2
	ldr x2, [x0, #88]
	sbcs x5, x9, x2
	ldr x2, [x0, #96]
	sbcs x6, x10, x2
	sbcs x2, x11, x7
	csel x13, x1, x13, hs
	csel x14, x3, x14, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	str x13, [x0, #1464]
	str x14, [x0, #1472]
	str x8, [x0, #1480]
	str x9, [x0, #1488]
	str x10, [x0, #1496]
	movz x7, #0, lsl #0
	ldr x8, [x0, #624]
	ldr x9, [x0, #632]
	ldr x10, [x0, #640]
	ldr x11, [x0, #648]
	ldr x12, [x0, #656]
	ldr x2, [x0, #1464]
	subs x8, x8, x2
	ldr x2, [x0, #1472]
	sbcs x9, x9, x2
	ldr x2, [x0, #1480]
	sbcs x10, x10, x2
	ldr x2, [x0, #1488]
	sbcs x11, x11, x2
	ldr x2, [x0, #1496]
	sbcs x12, x12, x2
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
	str x8, [x0, #1584]
	str x9, [x0, #1592]
	str x10, [x0, #1600]
	str x11, [x0, #1608]
	str x12, [x0, #1616]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1664]
	ldr x2, [x0, #1672]
	orr x1, x1, x2
	ldr x2, [x0, #1680]
	orr x1, x1, x2
	ldr x2, [x0, #1688]
	orr x1, x1, x2
	ldr x2, [x0, #1696]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1304]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1312]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1320]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1328]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1336]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x6, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1584]
	ldr x2, [x0, #1592]
	orr x1, x1, x2
	ldr x2, [x0, #1600]
	orr x1, x1, x2
	ldr x2, [x0, #1608]
	orr x1, x1, x2
	ldr x2, [x0, #1616]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	and x2, x2, x6
	orr x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #704]
	ldr x2, [x0, #712]
	orr x1, x1, x2
	ldr x2, [x0, #720]
	orr x1, x1, x2
	ldr x2, [x0, #728]
	orr x1, x1, x2
	ldr x2, [x0, #736]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x3, [x0, #1824]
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
	movi v28.2d, #0
	movi v29.2d, #0
	tst x1, x1
	add w0, w0, #0
	sub sp, sp, #80
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	str q31, [x9, #64]
	add sp, sp, #80
	ret
	.p2align 6

vg_ecdsa_brainpoolp320r1_sign:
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
	movz x9, #40, lsl #0
	subs x10, x13, x9
	csel x13, x9, x13, hs
	add x12, sp, #360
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
	ldr x8, [x1, #32]
	rev x8, x8
	str x8, [x15, #64]
	movz x12, #37649, lsl #0
	movk x12, #17605, lsl #16
	movk x12, #21851, lsl #32
	movk x12, #34449, lsl #48
	subs x2, x8, x12
	str x2, [x15, #0]
	ldr x8, [x1, #24]
	rev x8, x8
	str x8, [x15, #72]
	movz x12, #22761, lsl #0
	movk x12, #61062, lsl #16
	movk x12, #11975, lsl #32
	movk x12, #11592, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #8]
	ldr x8, [x1, #16]
	rev x8, x8
	str x8, [x15, #80]
	movz x12, #4771, lsl #0
	movk x12, #46735, lsl #16
	movk x12, #53157, lsl #32
	movk x12, #63887, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #16]
	ldr x8, [x1, #8]
	rev x8, x8
	str x8, [x15, #88]
	movz x12, #57445, lsl #0
	movk x12, #53761, lsl #16
	movk x12, #30814, lsl #32
	movk x12, #57660, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #24]
	ldr x8, [x1, #0]
	rev x8, x8
	str x8, [x15, #96]
	movz x12, #20407, lsl #0
	movk x12, #14012, lsl #16
	movk x12, #18208, lsl #32
	movk x12, #54110, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #32]
	sbc x6, x7, x7
	ldr x8, [x15, #64]
	ldr x2, [x15, #0]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #280]
	ldr x8, [x15, #72]
	ldr x2, [x15, #8]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #272]
	ldr x8, [x15, #80]
	ldr x2, [x15, #16]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #264]
	ldr x8, [x15, #88]
	ldr x2, [x15, #24]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x15, #256]
	ldr x8, [x15, #96]
	ldr x2, [x15, #32]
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
	add x13, x15, #248
	add x14, x12, #40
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
	movz x3, #81, lsl #0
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
	add x2, x2, #81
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
	add x13, x15, #248
	add x14, x12, #40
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
	movz x3, #81, lsl #0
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
	add x2, x2, #81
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
	movz x9, #128, lsl #0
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
	movz x10, #40, lsl #0
	subs x12, x9, x10
	sbc x12, x12, x12
	cbnz x12, 25b
	ldr x0, [sp, #208]
	ldr x1, [sp, #200]
	add x2, sp, #320
	add x3, sp, #464
	ldr x4, [sp, #184]
	bl {vg_ecdsa_brainpoolp320r1_sign_k}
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
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #0]
	str x14, [x15, #8]
	str x14, [x15, #16]
	str x14, [x15, #24]
	str x14, [x15, #32]
	str x14, [x15, #40]
	str x14, [x15, #48]
	str x14, [x15, #56]
	str x14, [x15, #64]
	str x14, [x15, #72]
	str x14, [x15, #80]
	str x14, [x15, #88]
	str x14, [x15, #96]
	str x14, [x15, #104]
	str x14, [x15, #112]
	str x14, [x15, #120]
	str x14, [x15, #232]
	str x14, [x15, #240]
	str x14, [x15, #248]
	str x14, [x15, #256]
	str x14, [x15, #264]
	str x14, [x15, #272]
	str x14, [x15, #280]
	str x14, [x15, #288]
	str x14, [x15, #296]
	str x14, [x15, #304]
	str x14, [x15, #312]
	str x14, [x15, #320]
	str x14, [x15, #328]
	str x14, [x15, #336]
	str x14, [x15, #344]
	str x14, [x15, #352]
	str x14, [x15, #360]
	str x14, [x15, #368]
	str x14, [x15, #376]
	str x14, [x15, #384]
	str x14, [x15, #392]
	str x14, [x15, #400]
	str x14, [x15, #408]
	str x14, [x15, #416]
	str x14, [x15, #424]
	str x14, [x15, #432]
	str x14, [x15, #440]
	str x14, [x15, #448]
	str x14, [x15, #456]
	str x14, [x15, #464]
	str x14, [x15, #472]
	str x14, [x15, #480]
	str x14, [x15, #488]
	str x14, [x15, #496]
	str x14, [x15, #504]
	str x14, [x15, #512]
	str x14, [x15, #520]
	str x14, [x15, #528]
	str x14, [x15, #536]
	str x14, [x15, #544]
	str x14, [x15, #552]
	str x14, [x15, #560]
	str x14, [x15, #568]
	str x14, [x15, #576]
	str x14, [x15, #584]
	str x14, [x15, #592]
	add sp, sp, #608
	ldr x30, [sp], #16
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
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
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

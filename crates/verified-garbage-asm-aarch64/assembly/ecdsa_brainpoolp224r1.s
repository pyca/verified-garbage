// The functions of `src/ecdsa_brainpoolp224r1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp224r1_verify:
	sub sp, sp, #80
	add x5, sp, #0
	lsr x10, x2, #7
	movz x11, #127, lsl #0
	and x12, x2, x11
	add x12, x12, #100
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
	add x13, x5, #28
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
21:
	add x1, x5, #0
	add x2, x3, #0
	add x3, x4, #0
	add x4, x3, #0
	add x6, x0, #0
	add x3, x2, #0
	add x8, x2, #28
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
	movz x19, #32, lsl #0
	movz x5, #1, lsl #0
24:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1056]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1504]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1505]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1506]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1507]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1508]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1509]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1510]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1511]
	cbnz x19, 24b
	add x17, x8, #20
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1024]
	add x17, x8, #12
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1032]
	add x17, x8, #4
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #1040]
	ldr x5, [x8, #0]
	rev x5, x5
	lsr x5, x5, #32
	str x5, [x0, #1048]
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
	movz x7, #0, lsl #0
	ldr x1, [x0, #1056]
	ldr x2, [x0, #96]
	subs x16, x1, x2
	ldr x1, [x0, #1064]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #1072]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1080]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1056]
	ldr x2, [x0, #1064]
	orr x1, x1, x2
	ldr x2, [x0, #1072]
	orr x1, x1, x2
	ldr x2, [x0, #1080]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1024]
	ldr x2, [x0, #96]
	subs x16, x1, x2
	ldr x1, [x0, #1032]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #1040]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1048]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1024]
	ldr x2, [x0, #1032]
	orr x1, x1, x2
	ldr x2, [x0, #1040]
	orr x1, x1, x2
	ldr x2, [x0, #1048]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x4, [x0, #384]
	ldr x5, [x0, #392]
	ldr x16, [x0, #400]
	ldr x17, [x0, #408]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1024]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1032]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1040]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1048]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x8, [x0, #1264]
	str x9, [x0, #1272]
	ldr x1, [x0, #96]
	str x1, [x0, #128]
	ldr x1, [x0, #104]
	str x1, [x0, #136]
	ldr x1, [x0, #112]
	str x1, [x0, #144]
	ldr x1, [x0, #120]
	str x1, [x0, #152]
	ldr x1, [x0, #1248]
	str x1, [x0, #2336]
	ldr x1, [x0, #1256]
	str x1, [x0, #2344]
	ldr x1, [x0, #1264]
	str x1, [x0, #2352]
	ldr x1, [x0, #1272]
	str x1, [x0, #2360]
	movz x1, #23871, lsl #0
	movk x1, #2127, lsl #16
	movk x1, #47980, lsl #32
	movk x1, #37972, lsl #48
	str x1, [x0, #2416]
	movz x1, #48247, lsl #0
	movk x1, #7310, lsl #16
	movk x1, #7028, lsl #32
	movk x1, #38577, lsl #48
	str x1, [x0, #2424]
	movz x1, #10789, lsl #0
	movk x1, #16538, lsl #16
	movk x1, #48335, lsl #32
	movk x1, #59839, lsl #48
	str x1, [x0, #2432]
	movz x1, #44324, lsl #0
	movk x1, #35295, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #2440]
	movz x1, #14241, lsl #0
	movk x1, #27899, lsl #16
	movk x1, #34935, lsl #32
	movk x1, #24516, lsl #48
	str x1, [x0, #992]
	mov v29.d[0], x30
	bl {vg_inv4}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x4, [x0, #384]
	ldr x5, [x0, #392]
	ldr x16, [x0, #400]
	ldr x17, [x0, #408]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1088]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1096]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1104]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1112]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1344]
	str x13, [x0, #1352]
	str x8, [x0, #1360]
	str x9, [x0, #1368]
	movz x7, #0, lsl #0
	ldr x4, [x0, #384]
	ldr x5, [x0, #392]
	ldr x16, [x0, #400]
	ldr x17, [x0, #408]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1056]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1064]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1072]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1080]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
	sbcs x5, x9, x2
	sbcs x2, x10, x7
	csel x12, x1, x12, hs
	csel x13, x3, x13, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	str x12, [x0, #1312]
	str x13, [x0, #1320]
	str x8, [x0, #1328]
	str x9, [x0, #1336]
	movz x7, #0, lsl #0
	ldr x4, [x0, #992]
	ldr x5, [x0, #1000]
	ldr x16, [x0, #1008]
	ldr x17, [x0, #1016]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1344]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1352]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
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
	ldr x4, [x0, #992]
	ldr x5, [x0, #1000]
	ldr x16, [x0, #1008]
	ldr x17, [x0, #1016]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1312]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1320]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1328]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1336]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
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
	ldr x4, [x0, #192]
	ldr x5, [x0, #200]
	ldr x16, [x0, #208]
	ldr x17, [x0, #216]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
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
	ldr x4, [x0, #192]
	ldr x5, [x0, #200]
	ldr x16, [x0, #208]
	ldr x17, [x0, #216]
	movz x6, #14241, lsl #0
	movk x6, #27899, lsl #16
	movk x6, #34935, lsl #32
	movk x6, #24516, lsl #48
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	ldr x1, [x0, #1408]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x8, x8, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x9, x9, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x11, x11, x2
	adcs x12, x12, x7
	adcs x13, x13, x7
	ldr x1, [x0, #1416]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x9, x9, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x10, x10, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x8, x8, x7
	ldr x1, [x0, #1424]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x10, x10, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x11, x11, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x13, x13, x2
	adcs x8, x8, x7
	adcs x9, x9, x7
	ldr x1, [x0, #1432]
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
	ldr x3, [x0, #96]
	mul x2, x1, x3
	adds x11, x11, x2
	ldr x3, [x0, #104]
	mul x2, x1, x3
	adcs x12, x12, x2
	ldr x3, [x0, #112]
	mul x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #120]
	mul x2, x1, x3
	adcs x8, x8, x2
	ldr x3, [x0, #120]
	umulh x2, x1, x3
	adcs x9, x9, x2
	adcs x10, x10, x7
	ldr x3, [x0, #96]
	umulh x2, x1, x3
	adds x12, x12, x2
	ldr x3, [x0, #104]
	umulh x2, x1, x3
	adcs x13, x13, x2
	ldr x3, [x0, #112]
	umulh x2, x1, x3
	adcs x8, x8, x2
	adcs x9, x9, x7
	adcs x10, x10, x7
	ldr x2, [x0, #96]
	subs x1, x12, x2
	ldr x2, [x0, #104]
	sbcs x3, x13, x2
	ldr x2, [x0, #112]
	sbcs x4, x8, x2
	ldr x2, [x0, #120]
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
	movz x19, #32, lsl #0
	movz x5, #1, lsl #0
25:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1152]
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
	movz x19, #32, lsl #0
	movz x5, #1, lsl #0
26:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1184]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #3200]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #3201]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #3202]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #3203]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #3204]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #3205]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #3206]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #3207]
	cbnz x19, 26b
	movz x1, #36497, lsl #0
	movk x1, #24583, lsl #16
	movk x1, #24170, lsl #32
	movk x1, #25650, lsl #48
	str x1, [x0, #448]
	movz x1, #35898, lsl #0
	movk x1, #56908, lsl #16
	movk x1, #12252, lsl #32
	movk x1, #29880, lsl #48
	str x1, [x0, #456]
	movz x1, #14260, lsl #0
	movk x1, #16689, lsl #16
	movk x1, #2477, lsl #32
	movk x1, #47090, lsl #48
	str x1, [x0, #464]
	movz x1, #44840, lsl #0
	movk x1, #6637, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #472]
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
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
237:
	b 235f
234:
	ldr x1, [x0, #5280]
	str x1, [x0, #512]
	ldr x1, [x0, #5288]
	str x1, [x0, #520]
	ldr x1, [x0, #5296]
	str x1, [x0, #528]
	ldr x1, [x0, #5304]
	str x1, [x0, #536]
	ldr x1, [x0, #5312]
	str x1, [x0, #544]
	ldr x1, [x0, #5320]
	str x1, [x0, #552]
	ldr x1, [x0, #5328]
	str x1, [x0, #560]
	ldr x1, [x0, #5336]
	str x1, [x0, #568]
	ldr x1, [x0, #5344]
	str x1, [x0, #576]
	ldr x1, [x0, #5352]
	str x1, [x0, #584]
	ldr x1, [x0, #5360]
	str x1, [x0, #592]
	ldr x1, [x0, #5368]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
235:
	b 233f
232:
	ldr x1, [x0, #5376]
	str x1, [x0, #512]
	ldr x1, [x0, #5384]
	str x1, [x0, #520]
	ldr x1, [x0, #5392]
	str x1, [x0, #528]
	ldr x1, [x0, #5400]
	str x1, [x0, #536]
	ldr x1, [x0, #5408]
	str x1, [x0, #544]
	ldr x1, [x0, #5416]
	str x1, [x0, #552]
	ldr x1, [x0, #5424]
	str x1, [x0, #560]
	ldr x1, [x0, #5432]
	str x1, [x0, #568]
	ldr x1, [x0, #5440]
	str x1, [x0, #576]
	ldr x1, [x0, #5448]
	str x1, [x0, #584]
	ldr x1, [x0, #5456]
	str x1, [x0, #592]
	ldr x1, [x0, #5464]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
233:
	b 231f
230:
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
	ldr x1, [x0, #1280]
	str x1, [x0, #1376]
	ldr x1, [x0, #1288]
	str x1, [x0, #1384]
	ldr x1, [x0, #1296]
	str x1, [x0, #1392]
	ldr x1, [x0, #1304]
	str x1, [x0, #1400]
	ldr x1, [x0, #1440]
	str x1, [x0, #1408]
	ldr x1, [x0, #1448]
	str x1, [x0, #1416]
	ldr x1, [x0, #1456]
	str x1, [x0, #1424]
	ldr x1, [x0, #1464]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
231:
	b 229f
228:
	ldr x1, [x0, #5568]
	str x1, [x0, #512]
	ldr x1, [x0, #5576]
	str x1, [x0, #520]
	ldr x1, [x0, #5584]
	str x1, [x0, #528]
	ldr x1, [x0, #5592]
	str x1, [x0, #536]
	ldr x1, [x0, #5600]
	str x1, [x0, #544]
	ldr x1, [x0, #5608]
	str x1, [x0, #552]
	ldr x1, [x0, #5616]
	str x1, [x0, #560]
	ldr x1, [x0, #5624]
	str x1, [x0, #568]
	ldr x1, [x0, #5632]
	str x1, [x0, #576]
	ldr x1, [x0, #5640]
	str x1, [x0, #584]
	ldr x1, [x0, #5648]
	str x1, [x0, #592]
	ldr x1, [x0, #5656]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
229:
	b 227f
226:
	ldr x1, [x0, #5664]
	str x1, [x0, #512]
	ldr x1, [x0, #5672]
	str x1, [x0, #520]
	ldr x1, [x0, #5680]
	str x1, [x0, #528]
	ldr x1, [x0, #5688]
	str x1, [x0, #536]
	ldr x1, [x0, #5696]
	str x1, [x0, #544]
	ldr x1, [x0, #5704]
	str x1, [x0, #552]
	ldr x1, [x0, #5712]
	str x1, [x0, #560]
	ldr x1, [x0, #5720]
	str x1, [x0, #568]
	ldr x1, [x0, #5728]
	str x1, [x0, #576]
	ldr x1, [x0, #5736]
	str x1, [x0, #584]
	ldr x1, [x0, #5744]
	str x1, [x0, #592]
	ldr x1, [x0, #5752]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
227:
	b 225f
224:
	ldr x1, [x0, #5760]
	str x1, [x0, #512]
	ldr x1, [x0, #5768]
	str x1, [x0, #520]
	ldr x1, [x0, #5776]
	str x1, [x0, #528]
	ldr x1, [x0, #5784]
	str x1, [x0, #536]
	ldr x1, [x0, #5792]
	str x1, [x0, #544]
	ldr x1, [x0, #5800]
	str x1, [x0, #552]
	ldr x1, [x0, #5808]
	str x1, [x0, #560]
	ldr x1, [x0, #5816]
	str x1, [x0, #568]
	ldr x1, [x0, #5824]
	str x1, [x0, #576]
	ldr x1, [x0, #5832]
	str x1, [x0, #584]
	ldr x1, [x0, #5840]
	str x1, [x0, #592]
	ldr x1, [x0, #5848]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
225:
	b 223f
222:
	ldr x1, [x0, #5568]
	str x1, [x0, #512]
	ldr x1, [x0, #5576]
	str x1, [x0, #520]
	ldr x1, [x0, #5584]
	str x1, [x0, #528]
	ldr x1, [x0, #5592]
	str x1, [x0, #536]
	ldr x1, [x0, #5600]
	str x1, [x0, #544]
	ldr x1, [x0, #5608]
	str x1, [x0, #552]
	ldr x1, [x0, #5616]
	str x1, [x0, #560]
	ldr x1, [x0, #5624]
	str x1, [x0, #568]
	ldr x1, [x0, #5632]
	str x1, [x0, #576]
	ldr x1, [x0, #5640]
	str x1, [x0, #584]
	ldr x1, [x0, #5648]
	str x1, [x0, #592]
	ldr x1, [x0, #5656]
	str x1, [x0, #600]
	ldr x1, [x0, #1280]
	str x1, [x0, #1376]
	ldr x1, [x0, #1288]
	str x1, [x0, #1384]
	ldr x1, [x0, #1296]
	str x1, [x0, #1392]
	ldr x1, [x0, #1304]
	str x1, [x0, #1400]
	ldr x1, [x0, #1440]
	str x1, [x0, #1408]
	ldr x1, [x0, #1448]
	str x1, [x0, #1416]
	ldr x1, [x0, #1456]
	str x1, [x0, #1424]
	ldr x1, [x0, #1464]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
223:
	b 221f
220:
	ldr x1, [x0, #5952]
	str x1, [x0, #512]
	ldr x1, [x0, #5960]
	str x1, [x0, #520]
	ldr x1, [x0, #5968]
	str x1, [x0, #528]
	ldr x1, [x0, #5976]
	str x1, [x0, #536]
	ldr x1, [x0, #5984]
	str x1, [x0, #544]
	ldr x1, [x0, #5992]
	str x1, [x0, #552]
	ldr x1, [x0, #6000]
	str x1, [x0, #560]
	ldr x1, [x0, #6008]
	str x1, [x0, #568]
	ldr x1, [x0, #6016]
	str x1, [x0, #576]
	ldr x1, [x0, #6024]
	str x1, [x0, #584]
	ldr x1, [x0, #6032]
	str x1, [x0, #592]
	ldr x1, [x0, #6040]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
221:
	b 219f
218:
	ldr x1, [x0, #6048]
	str x1, [x0, #512]
	ldr x1, [x0, #6056]
	str x1, [x0, #520]
	ldr x1, [x0, #6064]
	str x1, [x0, #528]
	ldr x1, [x0, #6072]
	str x1, [x0, #536]
	ldr x1, [x0, #6080]
	str x1, [x0, #544]
	ldr x1, [x0, #6088]
	str x1, [x0, #552]
	ldr x1, [x0, #6096]
	str x1, [x0, #560]
	ldr x1, [x0, #6104]
	str x1, [x0, #568]
	ldr x1, [x0, #6112]
	str x1, [x0, #576]
	ldr x1, [x0, #6120]
	str x1, [x0, #584]
	ldr x1, [x0, #6128]
	str x1, [x0, #592]
	ldr x1, [x0, #6136]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
219:
	b 217f
216:
	ldr x1, [x0, #6144]
	str x1, [x0, #512]
	ldr x1, [x0, #6152]
	str x1, [x0, #520]
	ldr x1, [x0, #6160]
	str x1, [x0, #528]
	ldr x1, [x0, #6168]
	str x1, [x0, #536]
	ldr x1, [x0, #6176]
	str x1, [x0, #544]
	ldr x1, [x0, #6184]
	str x1, [x0, #552]
	ldr x1, [x0, #6192]
	str x1, [x0, #560]
	ldr x1, [x0, #6200]
	str x1, [x0, #568]
	ldr x1, [x0, #6208]
	str x1, [x0, #576]
	ldr x1, [x0, #6216]
	str x1, [x0, #584]
	ldr x1, [x0, #6224]
	str x1, [x0, #592]
	ldr x1, [x0, #6232]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
217:
	b 215f
214:
	ldr x1, [x0, #5952]
	str x1, [x0, #512]
	ldr x1, [x0, #5960]
	str x1, [x0, #520]
	ldr x1, [x0, #5968]
	str x1, [x0, #528]
	ldr x1, [x0, #5976]
	str x1, [x0, #536]
	ldr x1, [x0, #5984]
	str x1, [x0, #544]
	ldr x1, [x0, #5992]
	str x1, [x0, #552]
	ldr x1, [x0, #6000]
	str x1, [x0, #560]
	ldr x1, [x0, #6008]
	str x1, [x0, #568]
	ldr x1, [x0, #6016]
	str x1, [x0, #576]
	ldr x1, [x0, #6024]
	str x1, [x0, #584]
	ldr x1, [x0, #6032]
	str x1, [x0, #592]
	ldr x1, [x0, #6040]
	str x1, [x0, #600]
	ldr x1, [x0, #1280]
	str x1, [x0, #1376]
	ldr x1, [x0, #1288]
	str x1, [x0, #1384]
	ldr x1, [x0, #1296]
	str x1, [x0, #1392]
	ldr x1, [x0, #1304]
	str x1, [x0, #1400]
	ldr x1, [x0, #1440]
	str x1, [x0, #1408]
	ldr x1, [x0, #1448]
	str x1, [x0, #1416]
	ldr x1, [x0, #1456]
	str x1, [x0, #1424]
	ldr x1, [x0, #1464]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
215:
	b 213f
212:
	ldr x1, [x0, #6336]
	str x1, [x0, #512]
	ldr x1, [x0, #6344]
	str x1, [x0, #520]
	ldr x1, [x0, #6352]
	str x1, [x0, #528]
	ldr x1, [x0, #6360]
	str x1, [x0, #536]
	ldr x1, [x0, #6368]
	str x1, [x0, #544]
	ldr x1, [x0, #6376]
	str x1, [x0, #552]
	ldr x1, [x0, #6384]
	str x1, [x0, #560]
	ldr x1, [x0, #6392]
	str x1, [x0, #568]
	ldr x1, [x0, #6400]
	str x1, [x0, #576]
	ldr x1, [x0, #6408]
	str x1, [x0, #584]
	ldr x1, [x0, #6416]
	str x1, [x0, #592]
	ldr x1, [x0, #6424]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
213:
	b 211f
210:
	ldr x1, [x0, #6432]
	str x1, [x0, #512]
	ldr x1, [x0, #6440]
	str x1, [x0, #520]
	ldr x1, [x0, #6448]
	str x1, [x0, #528]
	ldr x1, [x0, #6456]
	str x1, [x0, #536]
	ldr x1, [x0, #6464]
	str x1, [x0, #544]
	ldr x1, [x0, #6472]
	str x1, [x0, #552]
	ldr x1, [x0, #6480]
	str x1, [x0, #560]
	ldr x1, [x0, #6488]
	str x1, [x0, #568]
	ldr x1, [x0, #6496]
	str x1, [x0, #576]
	ldr x1, [x0, #6504]
	str x1, [x0, #584]
	ldr x1, [x0, #6512]
	str x1, [x0, #592]
	ldr x1, [x0, #6520]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
211:
	b 29f
28:
	ldr x1, [x0, #6528]
	str x1, [x0, #512]
	ldr x1, [x0, #6536]
	str x1, [x0, #520]
	ldr x1, [x0, #6544]
	str x1, [x0, #528]
	ldr x1, [x0, #6552]
	str x1, [x0, #536]
	ldr x1, [x0, #6560]
	str x1, [x0, #544]
	ldr x1, [x0, #6568]
	str x1, [x0, #552]
	ldr x1, [x0, #6576]
	str x1, [x0, #560]
	ldr x1, [x0, #6584]
	str x1, [x0, #568]
	ldr x1, [x0, #6592]
	str x1, [x0, #576]
	ldr x1, [x0, #6600]
	str x1, [x0, #584]
	ldr x1, [x0, #6608]
	str x1, [x0, #592]
	ldr x1, [x0, #6616]
	str x1, [x0, #600]
	ldr x1, [x0, #320]
	str x1, [x0, #1376]
	ldr x1, [x0, #328]
	str x1, [x0, #1384]
	ldr x1, [x0, #336]
	str x1, [x0, #1392]
	ldr x1, [x0, #344]
	str x1, [x0, #1400]
	ldr x1, [x0, #352]
	str x1, [x0, #1408]
	ldr x1, [x0, #360]
	str x1, [x0, #1416]
	ldr x1, [x0, #368]
	str x1, [x0, #1424]
	ldr x1, [x0, #376]
	str x1, [x0, #1432]
	ldr x1, [x0, #224]
	str x1, [x0, #1248]
	ldr x1, [x0, #232]
	str x1, [x0, #1256]
	ldr x1, [x0, #240]
	str x1, [x0, #1264]
	ldr x1, [x0, #248]
	str x1, [x0, #1272]
29:
	bl {vg_brainpoolp224r1_verify_add}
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
	ldr x1, [x0, #512]
	str x1, [x0, #5280]
	ldr x1, [x0, #520]
	str x1, [x0, #5288]
	ldr x1, [x0, #528]
	str x1, [x0, #5296]
	ldr x1, [x0, #536]
	str x1, [x0, #5304]
	ldr x1, [x0, #544]
	str x1, [x0, #5312]
	ldr x1, [x0, #552]
	str x1, [x0, #5320]
	ldr x1, [x0, #560]
	str x1, [x0, #5328]
	ldr x1, [x0, #568]
	str x1, [x0, #5336]
	ldr x1, [x0, #576]
	str x1, [x0, #5344]
	ldr x1, [x0, #584]
	str x1, [x0, #5352]
	ldr x1, [x0, #592]
	str x1, [x0, #5360]
	ldr x1, [x0, #600]
	str x1, [x0, #5368]
267:
	b 265f
264:
	ldr x1, [x0, #512]
	str x1, [x0, #5376]
	ldr x1, [x0, #520]
	str x1, [x0, #5384]
	ldr x1, [x0, #528]
	str x1, [x0, #5392]
	ldr x1, [x0, #536]
	str x1, [x0, #5400]
	ldr x1, [x0, #544]
	str x1, [x0, #5408]
	ldr x1, [x0, #552]
	str x1, [x0, #5416]
	ldr x1, [x0, #560]
	str x1, [x0, #5424]
	ldr x1, [x0, #568]
	str x1, [x0, #5432]
	ldr x1, [x0, #576]
	str x1, [x0, #5440]
	ldr x1, [x0, #584]
	str x1, [x0, #5448]
	ldr x1, [x0, #592]
	str x1, [x0, #5456]
	ldr x1, [x0, #600]
	str x1, [x0, #5464]
265:
	b 263f
262:
	ldr x1, [x0, #512]
	str x1, [x0, #5472]
	ldr x1, [x0, #520]
	str x1, [x0, #5480]
	ldr x1, [x0, #528]
	str x1, [x0, #5488]
	ldr x1, [x0, #536]
	str x1, [x0, #5496]
	ldr x1, [x0, #544]
	str x1, [x0, #5504]
	ldr x1, [x0, #552]
	str x1, [x0, #5512]
	ldr x1, [x0, #560]
	str x1, [x0, #5520]
	ldr x1, [x0, #568]
	str x1, [x0, #5528]
	ldr x1, [x0, #576]
	str x1, [x0, #5536]
	ldr x1, [x0, #584]
	str x1, [x0, #5544]
	ldr x1, [x0, #592]
	str x1, [x0, #5552]
	ldr x1, [x0, #600]
	str x1, [x0, #5560]
263:
	b 261f
260:
	ldr x1, [x0, #512]
	str x1, [x0, #5568]
	ldr x1, [x0, #520]
	str x1, [x0, #5576]
	ldr x1, [x0, #528]
	str x1, [x0, #5584]
	ldr x1, [x0, #536]
	str x1, [x0, #5592]
	ldr x1, [x0, #544]
	str x1, [x0, #5600]
	ldr x1, [x0, #552]
	str x1, [x0, #5608]
	ldr x1, [x0, #560]
	str x1, [x0, #5616]
	ldr x1, [x0, #568]
	str x1, [x0, #5624]
	ldr x1, [x0, #576]
	str x1, [x0, #5632]
	ldr x1, [x0, #584]
	str x1, [x0, #5640]
	ldr x1, [x0, #592]
	str x1, [x0, #5648]
	ldr x1, [x0, #600]
	str x1, [x0, #5656]
261:
	b 259f
258:
	ldr x1, [x0, #512]
	str x1, [x0, #5664]
	ldr x1, [x0, #520]
	str x1, [x0, #5672]
	ldr x1, [x0, #528]
	str x1, [x0, #5680]
	ldr x1, [x0, #536]
	str x1, [x0, #5688]
	ldr x1, [x0, #544]
	str x1, [x0, #5696]
	ldr x1, [x0, #552]
	str x1, [x0, #5704]
	ldr x1, [x0, #560]
	str x1, [x0, #5712]
	ldr x1, [x0, #568]
	str x1, [x0, #5720]
	ldr x1, [x0, #576]
	str x1, [x0, #5728]
	ldr x1, [x0, #584]
	str x1, [x0, #5736]
	ldr x1, [x0, #592]
	str x1, [x0, #5744]
	ldr x1, [x0, #600]
	str x1, [x0, #5752]
259:
	b 257f
256:
	ldr x1, [x0, #512]
	str x1, [x0, #5760]
	ldr x1, [x0, #520]
	str x1, [x0, #5768]
	ldr x1, [x0, #528]
	str x1, [x0, #5776]
	ldr x1, [x0, #536]
	str x1, [x0, #5784]
	ldr x1, [x0, #544]
	str x1, [x0, #5792]
	ldr x1, [x0, #552]
	str x1, [x0, #5800]
	ldr x1, [x0, #560]
	str x1, [x0, #5808]
	ldr x1, [x0, #568]
	str x1, [x0, #5816]
	ldr x1, [x0, #576]
	str x1, [x0, #5824]
	ldr x1, [x0, #584]
	str x1, [x0, #5832]
	ldr x1, [x0, #592]
	str x1, [x0, #5840]
	ldr x1, [x0, #600]
	str x1, [x0, #5848]
257:
	b 255f
254:
	ldr x1, [x0, #512]
	str x1, [x0, #5856]
	ldr x1, [x0, #520]
	str x1, [x0, #5864]
	ldr x1, [x0, #528]
	str x1, [x0, #5872]
	ldr x1, [x0, #536]
	str x1, [x0, #5880]
	ldr x1, [x0, #544]
	str x1, [x0, #5888]
	ldr x1, [x0, #552]
	str x1, [x0, #5896]
	ldr x1, [x0, #560]
	str x1, [x0, #5904]
	ldr x1, [x0, #568]
	str x1, [x0, #5912]
	ldr x1, [x0, #576]
	str x1, [x0, #5920]
	ldr x1, [x0, #584]
	str x1, [x0, #5928]
	ldr x1, [x0, #592]
	str x1, [x0, #5936]
	ldr x1, [x0, #600]
	str x1, [x0, #5944]
255:
	b 253f
252:
	ldr x1, [x0, #512]
	str x1, [x0, #5952]
	ldr x1, [x0, #520]
	str x1, [x0, #5960]
	ldr x1, [x0, #528]
	str x1, [x0, #5968]
	ldr x1, [x0, #536]
	str x1, [x0, #5976]
	ldr x1, [x0, #544]
	str x1, [x0, #5984]
	ldr x1, [x0, #552]
	str x1, [x0, #5992]
	ldr x1, [x0, #560]
	str x1, [x0, #6000]
	ldr x1, [x0, #568]
	str x1, [x0, #6008]
	ldr x1, [x0, #576]
	str x1, [x0, #6016]
	ldr x1, [x0, #584]
	str x1, [x0, #6024]
	ldr x1, [x0, #592]
	str x1, [x0, #6032]
	ldr x1, [x0, #600]
	str x1, [x0, #6040]
253:
	b 251f
250:
	ldr x1, [x0, #512]
	str x1, [x0, #6048]
	ldr x1, [x0, #520]
	str x1, [x0, #6056]
	ldr x1, [x0, #528]
	str x1, [x0, #6064]
	ldr x1, [x0, #536]
	str x1, [x0, #6072]
	ldr x1, [x0, #544]
	str x1, [x0, #6080]
	ldr x1, [x0, #552]
	str x1, [x0, #6088]
	ldr x1, [x0, #560]
	str x1, [x0, #6096]
	ldr x1, [x0, #568]
	str x1, [x0, #6104]
	ldr x1, [x0, #576]
	str x1, [x0, #6112]
	ldr x1, [x0, #584]
	str x1, [x0, #6120]
	ldr x1, [x0, #592]
	str x1, [x0, #6128]
	ldr x1, [x0, #600]
	str x1, [x0, #6136]
251:
	b 249f
248:
	ldr x1, [x0, #512]
	str x1, [x0, #6144]
	ldr x1, [x0, #520]
	str x1, [x0, #6152]
	ldr x1, [x0, #528]
	str x1, [x0, #6160]
	ldr x1, [x0, #536]
	str x1, [x0, #6168]
	ldr x1, [x0, #544]
	str x1, [x0, #6176]
	ldr x1, [x0, #552]
	str x1, [x0, #6184]
	ldr x1, [x0, #560]
	str x1, [x0, #6192]
	ldr x1, [x0, #568]
	str x1, [x0, #6200]
	ldr x1, [x0, #576]
	str x1, [x0, #6208]
	ldr x1, [x0, #584]
	str x1, [x0, #6216]
	ldr x1, [x0, #592]
	str x1, [x0, #6224]
	ldr x1, [x0, #600]
	str x1, [x0, #6232]
249:
	b 247f
246:
	ldr x1, [x0, #512]
	str x1, [x0, #6240]
	ldr x1, [x0, #520]
	str x1, [x0, #6248]
	ldr x1, [x0, #528]
	str x1, [x0, #6256]
	ldr x1, [x0, #536]
	str x1, [x0, #6264]
	ldr x1, [x0, #544]
	str x1, [x0, #6272]
	ldr x1, [x0, #552]
	str x1, [x0, #6280]
	ldr x1, [x0, #560]
	str x1, [x0, #6288]
	ldr x1, [x0, #568]
	str x1, [x0, #6296]
	ldr x1, [x0, #576]
	str x1, [x0, #6304]
	ldr x1, [x0, #584]
	str x1, [x0, #6312]
	ldr x1, [x0, #592]
	str x1, [x0, #6320]
	ldr x1, [x0, #600]
	str x1, [x0, #6328]
247:
	b 245f
244:
	ldr x1, [x0, #512]
	str x1, [x0, #6336]
	ldr x1, [x0, #520]
	str x1, [x0, #6344]
	ldr x1, [x0, #528]
	str x1, [x0, #6352]
	ldr x1, [x0, #536]
	str x1, [x0, #6360]
	ldr x1, [x0, #544]
	str x1, [x0, #6368]
	ldr x1, [x0, #552]
	str x1, [x0, #6376]
	ldr x1, [x0, #560]
	str x1, [x0, #6384]
	ldr x1, [x0, #568]
	str x1, [x0, #6392]
	ldr x1, [x0, #576]
	str x1, [x0, #6400]
	ldr x1, [x0, #584]
	str x1, [x0, #6408]
	ldr x1, [x0, #592]
	str x1, [x0, #6416]
	ldr x1, [x0, #600]
	str x1, [x0, #6424]
245:
	b 243f
242:
	ldr x1, [x0, #512]
	str x1, [x0, #6432]
	ldr x1, [x0, #520]
	str x1, [x0, #6440]
	ldr x1, [x0, #528]
	str x1, [x0, #6448]
	ldr x1, [x0, #536]
	str x1, [x0, #6456]
	ldr x1, [x0, #544]
	str x1, [x0, #6464]
	ldr x1, [x0, #552]
	str x1, [x0, #6472]
	ldr x1, [x0, #560]
	str x1, [x0, #6480]
	ldr x1, [x0, #568]
	str x1, [x0, #6488]
	ldr x1, [x0, #576]
	str x1, [x0, #6496]
	ldr x1, [x0, #584]
	str x1, [x0, #6504]
	ldr x1, [x0, #592]
	str x1, [x0, #6512]
	ldr x1, [x0, #600]
	str x1, [x0, #6520]
243:
	b 241f
240:
	ldr x1, [x0, #512]
	str x1, [x0, #6528]
	ldr x1, [x0, #520]
	str x1, [x0, #6536]
	ldr x1, [x0, #528]
	str x1, [x0, #6544]
	ldr x1, [x0, #536]
	str x1, [x0, #6552]
	ldr x1, [x0, #544]
	str x1, [x0, #6560]
	ldr x1, [x0, #552]
	str x1, [x0, #6568]
	ldr x1, [x0, #560]
	str x1, [x0, #6576]
	ldr x1, [x0, #568]
	str x1, [x0, #6584]
	ldr x1, [x0, #576]
	str x1, [x0, #6592]
	ldr x1, [x0, #584]
	str x1, [x0, #6600]
	ldr x1, [x0, #592]
	str x1, [x0, #6608]
	ldr x1, [x0, #600]
	str x1, [x0, #6616]
241:
	b 239f
238:
	ldr x1, [x0, #512]
	str x1, [x0, #6624]
	ldr x1, [x0, #520]
	str x1, [x0, #6632]
	ldr x1, [x0, #528]
	str x1, [x0, #6640]
	ldr x1, [x0, #536]
	str x1, [x0, #6648]
	ldr x1, [x0, #544]
	str x1, [x0, #6656]
	ldr x1, [x0, #552]
	str x1, [x0, #6664]
	ldr x1, [x0, #560]
	str x1, [x0, #6672]
	ldr x1, [x0, #568]
	str x1, [x0, #6680]
	ldr x1, [x0, #576]
	str x1, [x0, #6688]
	ldr x1, [x0, #584]
	str x1, [x0, #6696]
	ldr x1, [x0, #592]
	str x1, [x0, #6704]
	ldr x1, [x0, #600]
	str x1, [x0, #6712]
239:
	add x19, x19, #1
	sub x6, x19, #16
	cbnz x6, 27b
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
	movz x19, #128, lsl #0
268:
	sub x19, x19, #1
	ldr x1, [x0, #512]
	str x1, [x0, #1376]
	ldr x1, [x0, #520]
	str x1, [x0, #1384]
	ldr x1, [x0, #528]
	str x1, [x0, #1392]
	ldr x1, [x0, #536]
	str x1, [x0, #1400]
	ldr x1, [x0, #544]
	str x1, [x0, #1408]
	ldr x1, [x0, #552]
	str x1, [x0, #1416]
	ldr x1, [x0, #560]
	str x1, [x0, #1424]
	ldr x1, [x0, #568]
	str x1, [x0, #1432]
	ldr x1, [x0, #576]
	str x1, [x0, #1248]
	ldr x1, [x0, #584]
	str x1, [x0, #1256]
	ldr x1, [x0, #592]
	str x1, [x0, #1264]
	ldr x1, [x0, #600]
	str x1, [x0, #1272]
	bl {vg_brainpoolp224r1_verify_add}
	ldr x1, [x0, #512]
	str x1, [x0, #1376]
	ldr x1, [x0, #520]
	str x1, [x0, #1384]
	ldr x1, [x0, #528]
	str x1, [x0, #1392]
	ldr x1, [x0, #536]
	str x1, [x0, #1400]
	ldr x1, [x0, #544]
	str x1, [x0, #1408]
	ldr x1, [x0, #552]
	str x1, [x0, #1416]
	ldr x1, [x0, #560]
	str x1, [x0, #1424]
	ldr x1, [x0, #568]
	str x1, [x0, #1432]
	ldr x1, [x0, #576]
	str x1, [x0, #1248]
	ldr x1, [x0, #584]
	str x1, [x0, #1256]
	ldr x1, [x0, #592]
	str x1, [x0, #1264]
	ldr x1, [x0, #600]
	str x1, [x0, #1272]
	bl {vg_brainpoolp224r1_verify_add}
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
	ldrb w4, [x16, #3201]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3200]
	add x2, x2, x4
	lsl x2, x2, #2
	add x2, x2, x6
	cbz x2, 269f
	sub x2, x2, #1
	movz x17, #96, lsl #0
	mul x2, x2, x17
	movz x16, #5280, lsl #0
	add x16, x0, x16
	add x16, x16, x2
	ldr x4, [x16, #0]
	str x4, [x0, #1376]
	ldr x4, [x16, #8]
	str x4, [x0, #1384]
	ldr x4, [x16, #16]
	str x4, [x0, #1392]
	ldr x4, [x16, #24]
	str x4, [x0, #1400]
	ldr x4, [x16, #32]
	str x4, [x0, #1408]
	ldr x4, [x16, #40]
	str x4, [x0, #1416]
	ldr x4, [x16, #48]
	str x4, [x0, #1424]
	ldr x4, [x16, #56]
	str x4, [x0, #1432]
	ldr x4, [x16, #64]
	str x4, [x0, #1248]
	ldr x4, [x16, #72]
	str x4, [x0, #1256]
	ldr x4, [x16, #80]
	str x4, [x0, #1264]
	ldr x4, [x16, #88]
	str x4, [x0, #1272]
	bl {vg_brainpoolp224r1_verify_add}
269:
	cbnz x19, 268b
	movz x1, #22783, lsl #0
	movk x1, #27453, lsl #16
	movk x1, #51647, lsl #32
	movk x1, #15355, lsl #48
	str x1, [x0, #1152]
	movz x1, #53509, lsl #0
	movk x1, #63121, lsl #16
	movk x1, #60998, lsl #32
	movk x1, #30457, lsl #48
	str x1, [x0, #1160]
	movz x1, #55268, lsl #0
	movk x1, #30691, lsl #16
	movk x1, #22396, lsl #32
	movk x1, #32421, lsl #48
	str x1, [x0, #1168]
	movz x1, #16605, lsl #0
	movk x1, #11069, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #1176]
	movz x1, #43363, lsl #0
	movk x1, #37249, lsl #16
	movk x1, #44523, lsl #32
	movk x1, #37140, lsl #48
	str x1, [x0, #992]
	movz x1, #54520, lsl #0
	movk x1, #61706, lsl #16
	movk x1, #30189, lsl #32
	movk x1, #53580, lsl #48
	str x1, [x0, #1000]
	movz x1, #40734, lsl #0
	movk x1, #27801, lsl #16
	movk x1, #20923, lsl #32
	movk x1, #49186, lsl #48
	str x1, [x0, #1008]
	movz x1, #3344, lsl #0
	movk x1, #37319, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #1016]
	movz x1, #11616, lsl #0
	movk x1, #55585, lsl #16
	movk x1, #52561, lsl #32
	movk x1, #10747, lsl #48
	str x1, [x0, #96]
	movz x1, #19212, lsl #0
	movk x1, #57224, lsl #16
	movk x1, #56302, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #104]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #112]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #120]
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
	ldr x1, [x0, #1056]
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
	ldr x1, [x0, #1064]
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
	ldr x1, [x0, #1072]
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
	ldr x1, [x0, #1080]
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
	ldr x4, [x0, #576]
	ldr x5, [x0, #584]
	ldr x16, [x0, #592]
	ldr x17, [x0, #600]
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
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x8, [x0, #1200]
	str x9, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #1184]
	subs x8, x8, x2
	ldr x2, [x0, #1192]
	sbcs x9, x9, x2
	ldr x2, [x0, #1200]
	sbcs x10, x10, x2
	ldr x2, [x0, #1208]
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
	str x8, [x0, #1344]
	str x9, [x0, #1352]
	str x10, [x0, #1360]
	str x11, [x0, #1368]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1152]
	ldr x9, [x0, #1160]
	ldr x10, [x0, #1168]
	ldr x11, [x0, #1176]
	ldr x2, [x0, #992]
	adds x8, x8, x2
	ldr x2, [x0, #1000]
	adcs x9, x9, x2
	ldr x2, [x0, #1008]
	adcs x10, x10, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #1152]
	str x9, [x0, #1160]
	str x10, [x0, #1168]
	str x11, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x4, [x0, #576]
	ldr x5, [x0, #584]
	ldr x16, [x0, #592]
	ldr x17, [x0, #600]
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
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x8, [x0, #1200]
	str x9, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x8, [x0, #512]
	ldr x9, [x0, #520]
	ldr x10, [x0, #528]
	ldr x11, [x0, #536]
	ldr x2, [x0, #1184]
	subs x8, x8, x2
	ldr x2, [x0, #1192]
	sbcs x9, x9, x2
	ldr x2, [x0, #1200]
	sbcs x10, x10, x2
	ldr x2, [x0, #1208]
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
	ldr x1, [x0, #1344]
	ldr x2, [x0, #1352]
	orr x1, x1, x2
	ldr x2, [x0, #1360]
	orr x1, x1, x2
	ldr x2, [x0, #1368]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1056]
	ldr x2, [x0, #96]
	subs x16, x1, x2
	ldr x1, [x0, #1064]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #1072]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1080]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x6, x2, #0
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
	and x2, x2, x6
	orr x2, x2, x4
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x1, [x0, #576]
	ldr x2, [x0, #584]
	orr x1, x1, x2
	ldr x2, [x0, #592]
	orr x1, x1, x2
	ldr x2, [x0, #600]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x3, [x0, #1472]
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
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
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

vg_ecdsa_brainpoolp224r1_sign:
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
	movz x9, #28, lsl #0
	subs x10, x13, x9
	csel x13, x9, x13, hs
	add x12, sp, #348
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
	add x13, x1, #4
	add x14, x15, #4
	ldr x8, [x13, #16]
	rev x8, x8
	str x8, [x15, #64]
	movz x12, #37791, lsl #0
	movk x12, #42407, lsl #16
	movk x12, #48291, lsl #32
	movk x12, #28126, lsl #48
	subs x2, x8, x12
	str x2, [x15, #0]
	ldr x8, [x13, #8]
	rev x8, x8
	str x8, [x15, #72]
	movz x12, #48203, lsl #0
	movk x12, #53526, lsl #16
	movk x12, #64408, lsl #32
	movk x12, #30160, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #8]
	ldr x8, [x13, #0]
	rev x8, x8
	str x8, [x15, #80]
	movz x12, #12325, lsl #0
	movk x12, #10776, lsl #16
	movk x12, #26246, lsl #32
	movk x12, #9795, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #16]
	ldr w8, [x1, #0]
	rev w8, w8
	str x8, [x15, #88]
	movz x12, #13482, lsl #0
	movk x12, #55233, lsl #16
	movk x12, #0, lsl #32
	movk x12, #0, lsl #48
	sbcs x2, x8, x12
	str x2, [x15, #24]
	sbc x6, x7, x7
	ldr x8, [x15, #64]
	ldr x2, [x15, #0]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x14, #264]
	ldr x8, [x15, #72]
	ldr x2, [x15, #8]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x14, #256]
	ldr x8, [x15, #80]
	ldr x2, [x15, #16]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x14, #248]
	ldr x8, [x15, #88]
	ldr x2, [x15, #24]
	eor x8, x8, x2
	and x8, x8, x6
	eor x8, x8, x2
	rev x8, x8
	str x8, [x14, #240]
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
	add x13, x10, #20
	add x14, x12, #20
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	add x13, x15, #248
	add x14, x12, #28
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x11, [x13, #8]
	str x11, [x14, #8]
	ldr x11, [x13, #16]
	str x11, [x14, #16]
	add x13, x13, #20
	add x14, x14, #20
	ldr x11, [x13, #0]
	str x11, [x14, #0]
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
	movz x3, #57, lsl #0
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
	add x2, x2, #57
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
	add x13, x10, #20
	add x14, x12, #20
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	add x13, x15, #248
	add x14, x12, #28
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x11, [x13, #8]
	str x11, [x14, #8]
	ldr x11, [x13, #16]
	str x11, [x14, #16]
	add x13, x13, #20
	add x14, x14, #20
	ldr x11, [x13, #0]
	str x11, [x14, #0]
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
	movz x3, #57, lsl #0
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
	add x2, x2, #57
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
	movz x10, #28, lsl #0
	subs x12, x9, x10
	sbc x12, x12, x12
	cbnz x12, 25b
	ldr x0, [sp, #208]
	ldr x1, [sp, #200]
	add x2, sp, #320
	add x3, sp, #464
	ldr x4, [sp, #184]
	bl {vg_ecdsa_brainpoolp224r1_sign_k}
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

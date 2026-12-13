// The functions of `src/internal/vg_p521_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_setup:
	add x17, x3, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2296]
	add x17, x3, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2304]
	add x17, x3, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2312]
	add x17, x3, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2320]
	add x17, x3, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2328]
	add x17, x3, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2336]
	add x17, x3, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2344]
	add x17, x3, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2352]
	ldr x5, [x3, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2360]
	add x17, x1, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2368]
	add x17, x1, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2376]
	add x17, x1, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2384]
	add x17, x1, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2392]
	add x17, x1, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2400]
	add x17, x1, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2408]
	add x17, x1, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2416]
	add x17, x1, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2424]
	ldr x5, [x1, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2432]
	add x17, x2, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2440]
	add x17, x2, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2448]
	add x17, x2, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2456]
	add x17, x2, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2464]
	add x17, x2, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2472]
	add x17, x2, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2480]
	add x17, x2, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2488]
	add x17, x2, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2496]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2504]
	movn x1, #0, lsl #48
	str x1, [x0, #64]
	str x1, [x0, #72]
	str x1, [x0, #80]
	str x1, [x0, #88]
	str x1, [x0, #96]
	str x1, [x0, #104]
	str x1, [x0, #112]
	str x1, [x0, #120]
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #192]
	str x1, [x0, #504]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #544]
	str x1, [x0, #552]
	movz x1, #511, lsl #0
	str x1, [x0, #128]
	str x1, [x0, #200]
	str x1, [x0, #560]
	movz x1, #25609, lsl #0
	movk x1, #37176, lsl #16
	movk x1, #46878, lsl #32
	movk x1, #47983, lsl #48
	str x1, [x0, #136]
	movz x1, #18350, lsl #0
	movk x1, #35228, lsl #16
	movk x1, #51640, lsl #32
	movk x1, #15285, lsl #48
	str x1, [x0, #144]
	movz x1, #42448, lsl #0
	movk x1, #63241, lsl #16
	movk x1, #328, lsl #32
	movk x1, #32716, lsl #48
	str x1, [x0, #152]
	movz x1, #38507, lsl #0
	movk x1, #48943, lsl #16
	movk x1, #34691, lsl #32
	movk x1, #20870, lsl #48
	str x1, [x0, #160]
	movn x1, #5, lsl #0
	str x1, [x0, #168]
	movz x1, #0, lsl #48
	str x1, [x0, #280]
	str x1, [x0, #288]
	str x1, [x0, #296]
	str x1, [x0, #304]
	str x1, [x0, #312]
	str x1, [x0, #320]
	str x1, [x0, #328]
	str x1, [x0, #336]
	str x1, [x0, #344]
	str x1, [x0, #360]
	str x1, [x0, #368]
	str x1, [x0, #376]
	str x1, [x0, #384]
	str x1, [x0, #392]
	str x1, [x0, #400]
	str x1, [x0, #408]
	str x1, [x0, #416]
	str x1, [x0, #432]
	str x1, [x0, #440]
	str x1, [x0, #448]
	str x1, [x0, #456]
	str x1, [x0, #464]
	str x1, [x0, #472]
	str x1, [x0, #480]
	str x1, [x0, #488]
	str x1, [x0, #896]
	str x1, [x0, #904]
	str x1, [x0, #912]
	str x1, [x0, #920]
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movz x1, #1, lsl #0
	str x1, [x0, #352]
	movz x1, #128, lsl #48
	str x1, [x0, #424]
	str x1, [x0, #1144]
	movn x1, #384, lsl #48
	str x1, [x0, #496]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #568]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #576]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #584]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #592]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #600]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #608]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #616]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #624]
	movz x1, #77, lsl #0
	str x1, [x0, #632]
	movz x1, #49409, lsl #0
	movk x1, #33197, lsl #16
	movk x1, #41315, lsl #32
	movk x1, #45873, lsl #48
	str x1, [x0, #640]
	movz x1, #29406, lsl #0
	movk x1, #6369, lsl #16
	movk x1, #48959, lsl #32
	movk x1, #19964, lsl #48
	str x1, [x0, #648]
	movz x1, #46369, lsl #0
	movk x1, #57538, lsl #16
	movk x1, #42073, lsl #32
	movk x1, #28441, lsl #48
	str x1, [x0, #656]
	movz x1, #32724, lsl #0
	movk x1, #37841, lsl #16
	movk x1, #3808, lsl #32
	movk x1, #38015, lsl #48
	str x1, [x0, #664]
	movz x1, #62380, lsl #0
	movk x1, #15351, lsl #16
	movk x1, #42415, lsl #32
	movk x1, #56656, lsl #48
	str x1, [x0, #672]
	movz x1, #42654, lsl #0
	movk x1, #45109, lsl #16
	movk x1, #5207, lsl #32
	movk x1, #37116, lsl #48
	str x1, [x0, #680]
	movz x1, #40922, lsl #0
	movk x1, #40066, lsl #16
	movk x1, #12864, lsl #32
	movk x1, #8526, lsl #48
	str x1, [x0, #688]
	movz x1, #51930, lsl #0
	movk x1, #45841, lsl #16
	movk x1, #8037, lsl #32
	movk x1, #59087, lsl #48
	str x1, [x0, #696]
	movz x1, #116, lsl #0
	str x1, [x0, #704]
	movz x1, #9870, lsl #0
	movk x1, #23198, lsl #16
	movk x1, #3658, lsl #32
	movk x1, #10310, lsl #48
	str x1, [x0, #712]
	movz x1, #59571, lsl #0
	movk x1, #15183, lsl #16
	movk x1, #24394, lsl #32
	movk x1, #8260, lsl #48
	str x1, [x0, #720]
	movz x1, #14689, lsl #0
	movk x1, #17233, lsl #16
	movk x1, #40504, lsl #32
	movk x1, #45210, lsl #48
	str x1, [x0, #728]
	movz x1, #54915, lsl #0
	movk x1, #32927, lsl #16
	movk x1, #43100, lsl #32
	movk x1, #8290, lsl #48
	str x1, [x0, #736]
	movz x1, #31251, lsl #0
	movk x1, #19631, lsl #16
	movk x1, #63289, lsl #32
	movk x1, #5707, lsl #48
	str x1, [x0, #744]
	movz x1, #40755, lsl #0
	movk x1, #35731, lsl #16
	movk x1, #55262, lsl #32
	movk x1, #13323, lsl #48
	str x1, [x0, #752]
	movz x1, #52642, lsl #0
	movk x1, #9387, lsl #16
	movk x1, #31394, lsl #32
	movk x1, #60620, lsl #48
	str x1, [x0, #760]
	movz x1, #16013, lsl #0
	movk x1, #55830, lsl #16
	movk x1, #17711, lsl #32
	movk x1, #558, lsl #48
	str x1, [x0, #768]
	movz x1, #480, lsl #0
	str x1, [x0, #776]
	movz x1, #56580, lsl #0
	movk x1, #53013, lsl #16
	movk x1, #53325, lsl #32
	movk x1, #4988, lsl #48
	str x1, [x0, #784]
	movz x1, #32419, lsl #0
	movk x1, #58708, lsl #16
	movk x1, #47836, lsl #32
	movk x1, #63239, lsl #48
	str x1, [x0, #792]
	movz x1, #29695, lsl #0
	movk x1, #31045, lsl #16
	movk x1, #36152, lsl #32
	movk x1, #4775, lsl #48
	str x1, [x0, #800]
	movz x1, #24070, lsl #0
	movk x1, #22519, lsl #16
	movk x1, #7925, lsl #32
	movk x1, #54130, lsl #48
	str x1, [x0, #808]
	movz x1, #51163, lsl #0
	movk x1, #11849, lsl #16
	movk x1, #9176, lsl #32
	movk x1, #56686, lsl #48
	str x1, [x0, #816]
	movz x1, #28222, lsl #0
	movk x1, #46965, lsl #16
	movk x1, #53570, lsl #32
	movk x1, #53235, lsl #48
	str x1, [x0, #824]
	movz x1, #26556, lsl #0
	movk x1, #43237, lsl #16
	movk x1, #28001, lsl #32
	movk x1, #23500, lsl #48
	str x1, [x0, #832]
	movz x1, #3397, lsl #0
	movk x1, #18733, lsl #16
	movk x1, #977, lsl #32
	movk x1, #11662, lsl #48
	str x1, [x0, #840]
	movz x1, #61, lsl #0
	str x1, [x0, #848]
	movz x1, #64384, lsl #48
	str x1, [x0, #856]
	movz x1, #25549, lsl #0
	movk x1, #28855, lsl #16
	movk x1, #18468, lsl #32
	movk x1, #10402, lsl #48
	str x1, [x0, #864]
	movz x1, #12764, lsl #0
	movk x1, #9147, lsl #16
	movk x1, #9499, lsl #32
	movk x1, #6114, lsl #48
	str x1, [x0, #872]
	movz x1, #31533, lsl #0
	movk x1, #23428, lsl #16
	movk x1, #6655, lsl #32
	movk x1, #51776, lsl #48
	str x1, [x0, #880]
	movz x1, #26676, lsl #0
	movk x1, #15904, lsl #16
	movk x1, #15548, lsl #32
	movk x1, #727, lsl #48
	str x1, [x0, #888]
	movn x1, #0, lsl #48
	str x1, [x0, #3232]
	ret
	.p2align 6

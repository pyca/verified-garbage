// The functions of `src/ecdsa_p521.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_verify_neon:
	sub sp, sp, #80
	add x5, sp, #0
	lsr x10, x2, #7
	movz x11, #127, lsl #0
	and x12, x2, x11
	add x12, x12, #62
	lsr x12, x12, #7
	orr x11, x10, x12
	cbnz x11, 20f
	b 21f
20:
	movz x2, #66, lsl #0
21:
	movz x12, #0, lsl #0
	str x12, [x5, #0]
	str x12, [x5, #8]
	str x12, [x5, #16]
	str x12, [x5, #24]
	str x12, [x5, #32]
	str x12, [x5, #40]
	str x12, [x5, #48]
	str x12, [x5, #56]
	str x12, [x5, #64]
	add x13, x5, #66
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
	cbnz x11, 24f
	add x13, x5, #0
	movz x2, #66, lsl #0
25:
	ldrb w9, [x13, #0]
	ldrb w10, [x13, #1]
	lsl x9, x9, #7
	lsr x10, x10, #1
	add x9, x9, x10
	strb w9, [x13, #0]
	add x13, x13, #1
	sub x2, x2, #1
	cbnz x2, 25b
24:
	add x1, x5, #0
	add x2, x3, #0
	add x3, x4, #0
	add x4, x3, #0
	add x6, x0, #0
	add x3, x2, #0
	add x8, x2, #66
	add x2, x0, #1
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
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
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	extr x1, x2, x1, #7
	str x1, [x0, #2368]
	ldr x1, [x0, #2376]
	ldr x2, [x0, #2384]
	extr x1, x2, x1, #7
	str x1, [x0, #2376]
	ldr x1, [x0, #2384]
	ldr x2, [x0, #2392]
	extr x1, x2, x1, #7
	str x1, [x0, #2384]
	ldr x1, [x0, #2392]
	ldr x2, [x0, #2400]
	extr x1, x2, x1, #7
	str x1, [x0, #2392]
	ldr x1, [x0, #2400]
	ldr x2, [x0, #2408]
	extr x1, x2, x1, #7
	str x1, [x0, #2400]
	ldr x1, [x0, #2408]
	ldr x2, [x0, #2416]
	extr x1, x2, x1, #7
	str x1, [x0, #2408]
	ldr x1, [x0, #2416]
	ldr x2, [x0, #2424]
	extr x1, x2, x1, #7
	str x1, [x0, #2416]
	ldr x1, [x0, #2424]
	ldr x2, [x0, #2432]
	extr x1, x2, x1, #7
	str x1, [x0, #2424]
	ldr x1, [x0, #2432]
	lsr x1, x1, #7
	str x1, [x0, #2432]
	movn x1, #0, lsl #48
	str x1, [x0, #64]
	str x1, [x0, #72]
	str x1, [x0, #80]
	str x1, [x0, #88]
	str x1, [x0, #96]
	str x1, [x0, #104]
	str x1, [x0, #112]
	str x1, [x0, #120]
	movz x1, #511, lsl #0
	str x1, [x0, #128]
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
	movn x1, #0, lsl #48
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #192]
	movz x1, #511, lsl #0
	str x1, [x0, #200]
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
	movz x1, #1, lsl #0
	str x1, [x0, #352]
	movz x1, #0, lsl #48
	str x1, [x0, #360]
	str x1, [x0, #368]
	str x1, [x0, #376]
	str x1, [x0, #384]
	str x1, [x0, #392]
	str x1, [x0, #400]
	str x1, [x0, #408]
	str x1, [x0, #416]
	movz x1, #128, lsl #48
	str x1, [x0, #424]
	movz x1, #0, lsl #48
	str x1, [x0, #432]
	str x1, [x0, #440]
	str x1, [x0, #448]
	str x1, [x0, #456]
	str x1, [x0, #464]
	str x1, [x0, #472]
	str x1, [x0, #480]
	str x1, [x0, #488]
	movn x1, #384, lsl #48
	str x1, [x0, #496]
	movn x1, #0, lsl #48
	str x1, [x0, #504]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #544]
	str x1, [x0, #552]
	movz x1, #511, lsl #0
	str x1, [x0, #560]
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
	movz x1, #0, lsl #48
	str x1, [x0, #896]
	str x1, [x0, #904]
	str x1, [x0, #912]
	str x1, [x0, #920]
	movz x1, #0, lsl #48
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	movz x1, #128, lsl #48
	str x1, [x0, #1144]
	movz x1, #0, lsl #48
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	movz x1, #0, lsl #48
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movn x1, #0, lsl #48
	str x1, [x0, #3232]
	movz x19, #72, lsl #0
	movz x5, #1, lsl #0
26:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #2296]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #3304]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #3305]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #3306]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #3307]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #3308]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #3309]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #3310]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #3311]
	cbnz x19, 26b
	add x17, x8, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2224]
	add x17, x8, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2232]
	add x17, x8, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2240]
	add x17, x8, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2248]
	add x17, x8, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2256]
	add x17, x8, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2264]
	add x17, x8, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2272]
	add x17, x8, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2280]
	ldr x5, [x8, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2288]
	movz x1, #0, lsl #48
	str x1, [x0, #2872]
	movz x1, #16384, lsl #32
	str x1, [x0, #2880]
	movz x1, #0, lsl #48
	str x1, [x0, #2888]
	str x1, [x0, #2896]
	str x1, [x0, #2904]
	str x1, [x0, #2912]
	str x1, [x0, #2920]
	str x1, [x0, #2928]
	str x1, [x0, #2936]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #2944]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #2952]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #2960]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #2968]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #2976]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #2984]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #2992]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #3000]
	movz x1, #77, lsl #0
	str x1, [x0, #3008]
	add x2, x6, #67
	add x17, x2, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2656]
	add x17, x2, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2664]
	add x17, x2, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2672]
	add x17, x2, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2680]
	add x17, x2, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2688]
	add x17, x2, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2696]
	add x17, x2, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2704]
	add x17, x2, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2712]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2720]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v28.d[0], x30
	bl {vg_p521_check_point}
	umov x30, v28.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2304]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2312]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2320]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2328]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2336]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2344]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2352]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2360]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #2304]
	orr x1, x1, x2
	ldr x2, [x0, #2312]
	orr x1, x1, x2
	ldr x2, [x0, #2320]
	orr x1, x1, x2
	ldr x2, [x0, #2328]
	orr x1, x1, x2
	ldr x2, [x0, #2336]
	orr x1, x1, x2
	ldr x2, [x0, #2344]
	orr x1, x1, x2
	ldr x2, [x0, #2352]
	orr x1, x1, x2
	ldr x2, [x0, #2360]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2232]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2240]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2248]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2256]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2264]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2272]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2280]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2288]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #2232]
	orr x1, x1, x2
	ldr x2, [x0, #2240]
	orr x1, x1, x2
	ldr x2, [x0, #2248]
	orr x1, x1, x2
	ldr x2, [x0, #2256]
	orr x1, x1, x2
	ldr x2, [x0, #2264]
	orr x1, x1, x2
	ldr x2, [x0, #2272]
	orr x1, x1, x2
	ldr x2, [x0, #2280]
	orr x1, x1, x2
	ldr x2, [x0, #2288]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2224, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #136]
	str x1, [x0, #5728]
	ldr x1, [x0, #144]
	str x1, [x0, #5736]
	ldr x1, [x0, #152]
	str x1, [x0, #5744]
	ldr x1, [x0, #160]
	str x1, [x0, #5752]
	ldr x1, [x0, #168]
	str x1, [x0, #5760]
	ldr x1, [x0, #176]
	str x1, [x0, #5768]
	ldr x1, [x0, #184]
	str x1, [x0, #5776]
	ldr x1, [x0, #192]
	str x1, [x0, #5784]
	ldr x1, [x0, #200]
	str x1, [x0, #5792]
	ldr x1, [x0, #2728]
	str x1, [x0, #5800]
	ldr x1, [x0, #2736]
	str x1, [x0, #5808]
	ldr x1, [x0, #2744]
	str x1, [x0, #5816]
	ldr x1, [x0, #2752]
	str x1, [x0, #5824]
	ldr x1, [x0, #2760]
	str x1, [x0, #5832]
	ldr x1, [x0, #2768]
	str x1, [x0, #5840]
	ldr x1, [x0, #2776]
	str x1, [x0, #5848]
	ldr x1, [x0, #2784]
	str x1, [x0, #5856]
	ldr x1, [x0, #2792]
	str x1, [x0, #5864]
	movz x1, #17303, lsl #0
	movk x1, #3294, lsl #16
	movk x1, #27050, lsl #32
	movk x1, #30684, lsl #48
	str x1, [x0, #5872]
	movz x1, #4984, lsl #0
	movk x1, #45568, lsl #16
	movk x1, #43093, lsl #32
	movk x1, #30410, lsl #48
	str x1, [x0, #5880]
	movz x1, #40140, lsl #0
	movk x1, #25439, lsl #16
	movk x1, #6621, lsl #32
	movk x1, #53496, lsl #48
	str x1, [x0, #5888]
	movz x1, #27766, lsl #0
	movk x1, #54997, lsl #16
	movk x1, #33521, lsl #32
	movk x1, #25016, lsl #48
	str x1, [x0, #5896]
	movz x1, #37505, lsl #0
	movk x1, #47494, lsl #16
	movk x1, #14080, lsl #32
	movk x1, #35339, lsl #48
	str x1, [x0, #5904]
	movz x1, #55178, lsl #0
	movk x1, #31233, lsl #16
	movk x1, #47362, lsl #32
	movk x1, #37775, lsl #48
	str x1, [x0, #5912]
	movz x1, #45148, lsl #0
	movk x1, #56391, lsl #16
	movk x1, #32186, lsl #32
	movk x1, #60124, lsl #48
	str x1, [x0, #5920]
	movz x1, #34158, lsl #0
	movk x1, #59298, lsl #16
	movk x1, #31135, lsl #32
	movk x1, #51919, lsl #48
	str x1, [x0, #5928]
	movz x1, #337, lsl #0
	str x1, [x0, #5936]
	movz x1, #38343, lsl #0
	movk x1, #31145, lsl #16
	movk x1, #23757, lsl #32
	movk x1, #7471, lsl #48
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2944, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #2872, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #3088, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #2800]
	str x1, [x0, #5248]
	ldr x1, [x0, #2808]
	str x1, [x0, #5256]
	ldr x1, [x0, #2816]
	str x1, [x0, #5264]
	ldr x1, [x0, #2824]
	str x1, [x0, #5272]
	ldr x1, [x0, #2832]
	str x1, [x0, #5280]
	ldr x1, [x0, #2840]
	str x1, [x0, #5288]
	ldr x1, [x0, #2848]
	str x1, [x0, #5296]
	ldr x1, [x0, #2856]
	str x1, [x0, #5304]
	ldr x1, [x0, #2864]
	str x1, [x0, #5312]
	ldr x1, [x0, #3160]
	str x1, [x0, #5320]
	ldr x1, [x0, #3168]
	str x1, [x0, #5328]
	ldr x1, [x0, #3176]
	str x1, [x0, #5336]
	ldr x1, [x0, #3184]
	str x1, [x0, #5344]
	ldr x1, [x0, #3192]
	str x1, [x0, #5352]
	ldr x1, [x0, #3200]
	str x1, [x0, #5360]
	ldr x1, [x0, #3208]
	str x1, [x0, #5368]
	ldr x1, [x0, #3216]
	str x1, [x0, #5376]
	ldr x1, [x0, #3224]
	str x1, [x0, #5384]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	movn x28, #0, lsl #0
	lsr x28, x28, #6
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1872
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1944
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	bl {vg_p521_dbl58}
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	movz x16, #7, lsl #0
	mov v30.d[0], x16
27:
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #728]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #736]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #744]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #752]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #760]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #768]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #776]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #784]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl {vg_p521_sqr58_add}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58}
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #792
	bl {vg_p521_mul58_add}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	umov x16, v30.d[0]
	movz x17, #8, lsl #0
	sub x16, x17, x16
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #144]
	stp x3, x4, [x17, #160]
	stp x5, x6, [x17, #176]
	stp x7, x8, [x17, #192]
	str x9, [x17, #208]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 27b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	ldr x28, [x0, #3976]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	ldr x1, [x0, #64]
	str x1, [x0, #5728]
	ldr x1, [x0, #72]
	str x1, [x0, #5736]
	ldr x1, [x0, #80]
	str x1, [x0, #5744]
	ldr x1, [x0, #88]
	str x1, [x0, #5752]
	ldr x1, [x0, #96]
	str x1, [x0, #5760]
	ldr x1, [x0, #104]
	str x1, [x0, #5768]
	ldr x1, [x0, #112]
	str x1, [x0, #5776]
	ldr x1, [x0, #120]
	str x1, [x0, #5784]
	ldr x1, [x0, #128]
	str x1, [x0, #5792]
	ldr x1, [x0, #1216]
	str x1, [x0, #5800]
	ldr x1, [x0, #1224]
	str x1, [x0, #5808]
	ldr x1, [x0, #1232]
	str x1, [x0, #5816]
	ldr x1, [x0, #1240]
	str x1, [x0, #5824]
	ldr x1, [x0, #1248]
	str x1, [x0, #5832]
	ldr x1, [x0, #1256]
	str x1, [x0, #5840]
	ldr x1, [x0, #1264]
	str x1, [x0, #5848]
	ldr x1, [x0, #1272]
	str x1, [x0, #5856]
	ldr x1, [x0, #1280]
	str x1, [x0, #5864]
	movz x1, #0, lsl #48
	str x1, [x0, #5872]
	str x1, [x0, #5880]
	str x1, [x0, #5888]
	movz x1, #128, lsl #16
	str x1, [x0, #5896]
	movz x1, #0, lsl #48
	str x1, [x0, #5904]
	str x1, [x0, #5912]
	str x1, [x0, #5920]
	str x1, [x0, #5928]
	str x1, [x0, #5936]
	movz x1, #1, lsl #0
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	ldr x1, [x0, #2152]
	str x1, [x0, #5248]
	ldr x1, [x0, #2160]
	str x1, [x0, #5256]
	ldr x1, [x0, #2168]
	str x1, [x0, #5264]
	ldr x1, [x0, #2176]
	str x1, [x0, #5272]
	ldr x1, [x0, #2184]
	str x1, [x0, #5280]
	ldr x1, [x0, #2192]
	str x1, [x0, #5288]
	ldr x1, [x0, #2200]
	str x1, [x0, #5296]
	ldr x1, [x0, #2208]
	str x1, [x0, #5304]
	ldr x1, [x0, #2216]
	str x1, [x0, #5312]
	ldr x5, [x0, #2512]
	ldr x6, [x0, #2520]
	ldr x7, [x0, #2528]
	ldr x8, [x0, #2536]
	ldr x9, [x0, #2544]
	ldr x10, [x0, #2552]
	ldr x11, [x0, #2560]
	ldr x12, [x0, #2568]
	ldr x13, [x0, #2576]
	movz x14, #0, lsl #0
	movz x15, #511, lsl #0
	movz x21, #256, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #1072
28:
	and x1, x5, x23
	cbnz x1, 29f
	movz x2, #0, lsl #0
	b 210f
29:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
210:
	strb w2, [x20, #0]
	lsr x3, x2, #8
	strb w3, [x20, #1]
	add x20, x20, #2
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 28b
	ldr x5, [x0, #2584]
	ldr x6, [x0, #2592]
	ldr x7, [x0, #2600]
	ldr x8, [x0, #2608]
	ldr x9, [x0, #2616]
	ldr x10, [x0, #2624]
	ldr x11, [x0, #2632]
	ldr x12, [x0, #2640]
	ldr x13, [x0, #2648]
	movz x14, #0, lsl #0
	movz x15, #31, lsl #0
	movz x21, #16, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #3304
211:
	and x1, x5, x23
	cbnz x1, 212f
	movz x2, #0, lsl #0
	b 213f
212:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
213:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 211b
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	movn x28, #0, lsl #0
	lsr x28, x28, #6
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #432
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #7, lsl #0
	mov v30.d[0], x16
214:
	umov x16, v30.d[0]
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #720
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #792
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #144]
	ldp x3, x4, [x17, #160]
	ldp x5, x6, [x17, #176]
	ldp x7, x8, [x17, #192]
	ldr x9, [x17, #208]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	bl {vg_p521_mul58}
	umov x16, v30.d[0]
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 214b
	movz x16, #0, lsl #0
	str x16, [x0, #1080]
	str x16, [x0, #288]
	str x16, [x0, #296]
	str x16, [x0, #304]
	str x16, [x0, #312]
	str x16, [x0, #320]
	str x16, [x0, #328]
	str x16, [x0, #336]
	str x16, [x0, #344]
	str x16, [x0, #352]
	str x16, [x0, #360]
	str x16, [x0, #368]
	str x16, [x0, #376]
	str x16, [x0, #384]
	str x16, [x0, #392]
	str x16, [x0, #400]
	str x16, [x0, #408]
	str x16, [x0, #416]
	str x16, [x0, #424]
	str x16, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #522, lsl #0
	mov v30.d[0], x16
215:
	bl {vg_p521_dbl58_neon}
	bl {vg_p521_dbl58_neon_tail}
	umov x16, v30.d[0]
	movz x17, #793, lsl #0
	sub x17, x0, x17
	add x17, x17, x16
	ldrb w10, [x17, #0]
	ldr x11, [x0, #1080]
	cbnz x10, 216f
	b 217f
216:
	lsr x16, x10, #7
	lsr x17, x10, #1
	movz x22, #0, lsl #0
	sub x22, x22, x16
	eor x17, x17, x22
	movz x22, #63, lsl #0
	and x17, x17, x22
	movz x22, #1, lsl #0
	sub x16, x22, x16
	lsl x10, x16, #3
	movz x16, #216, lsl #0
	mul x17, x17, x16
	add x17, x17, x0
	add x17, x17, #1872
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	cbnz x11, 218f
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #1, lsl #0
	str x16, [x0, #1080]
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58}
	b 219f
218:
	bl {vg_p521_madd58_neon_head}
	bl {vg_p521_madd58_neon}
	bl {vg_p521_madd58_neon_tail}
219:
217:
	umov x16, v30.d[0]
	movz x17, #3026, lsl #0
	sub x17, x0, x17
	add x17, x17, x16
	add x17, x17, x16
	ldrb w10, [x17, #0]
	ldrb w16, [x17, #1]
	ldr x11, [x0, #1080]
	cbnz x10, 220f
	b 221f
220:
	lsr x16, x16, #7
	lsr x17, x10, #1
	movz x22, #0, lsl #0
	sub x22, x22, x16
	eor x17, x17, x22
	movz x22, #127, lsl #0
	and x17, x17, x22
	movz x22, #1, lsl #0
	sub x16, x22, x16
	lsl x10, x16, #3
	movz x16, #144, lsl #0
	mul x17, x17, x16
	adrp x16, {VG_P521_GTAB}
	add x16, x16, {VG_P521_GTAB}
	add x17, x17, x16
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	cbnz x11, 222f
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #1, lsl #0
	str x16, [x0, #1080]
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58}
	b 223f
222:
	bl {vg_p521_madd58_neon_head}
	bl {vg_p521_madd58_neon}
	bl {vg_p521_madd58_neon_tail}
223:
221:
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 215b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1440
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	ldr x28, [x0, #3976]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1072]
	str x9, [x0, #1080]
	str x10, [x0, #1088]
	str x11, [x0, #1096]
	str x12, [x0, #1104]
	str x13, [x0, #1112]
	str x14, [x0, #1120]
	str x15, [x0, #1128]
	str x21, [x0, #1136]
	ldr x8, [x0, #5392]
	ldr x9, [x0, #5400]
	ldr x10, [x0, #5408]
	ldr x11, [x0, #5416]
	ldr x12, [x0, #5424]
	ldr x13, [x0, #5432]
	ldr x14, [x0, #5440]
	ldr x15, [x0, #5448]
	ldr x21, [x0, #5456]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5464]
	adds x8, x8, x2
	ldr x2, [x0, #5472]
	adcs x9, x9, x2
	ldr x2, [x0, #5480]
	adcs x10, x10, x2
	ldr x2, [x0, #5488]
	adcs x11, x11, x2
	ldr x2, [x0, #5496]
	adcs x12, x12, x2
	ldr x2, [x0, #5504]
	adcs x13, x13, x2
	ldr x2, [x0, #5512]
	adcs x14, x14, x2
	ldr x2, [x0, #5520]
	adcs x15, x15, x2
	ldr x2, [x0, #5528]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	str x13, [x0, #1184]
	str x14, [x0, #1192]
	str x15, [x0, #1200]
	str x21, [x0, #1208]
	ldr x8, [x0, #5536]
	ldr x9, [x0, #5544]
	ldr x10, [x0, #5552]
	ldr x11, [x0, #5560]
	ldr x12, [x0, #5568]
	ldr x13, [x0, #5576]
	ldr x14, [x0, #5584]
	ldr x15, [x0, #5592]
	ldr x21, [x0, #5600]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5608]
	adds x8, x8, x2
	ldr x2, [x0, #5616]
	adcs x9, x9, x2
	ldr x2, [x0, #5624]
	adcs x10, x10, x2
	ldr x2, [x0, #5632]
	adcs x11, x11, x2
	ldr x2, [x0, #5640]
	adcs x12, x12, x2
	ldr x2, [x0, #5648]
	adcs x13, x13, x2
	ldr x2, [x0, #5656]
	adcs x14, x14, x2
	ldr x2, [x0, #5664]
	adcs x15, x15, x2
	ldr x2, [x0, #5672]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 224f
	b 225f
224:
	ldr x5, [x0, #2512]
	ldr x6, [x0, #2520]
	ldr x7, [x0, #2528]
	ldr x8, [x0, #2536]
	ldr x9, [x0, #2544]
	ldr x10, [x0, #2552]
	ldr x11, [x0, #2560]
	ldr x12, [x0, #2568]
	ldr x13, [x0, #2576]
	movz x14, #0, lsl #0
	movz x15, #127, lsl #0
	movz x21, #64, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #3304
226:
	and x1, x5, x23
	cbnz x1, 227f
	movz x2, #0, lsl #0
	b 228f
227:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
228:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 226b
	ldr x5, [x0, #2584]
	ldr x6, [x0, #2592]
	ldr x7, [x0, #2600]
	ldr x8, [x0, #2608]
	ldr x9, [x0, #2616]
	ldr x10, [x0, #2624]
	ldr x11, [x0, #2632]
	ldr x12, [x0, #2640]
	ldr x13, [x0, #2648]
	movz x14, #0, lsl #0
	movz x15, #31, lsl #0
	movz x21, #16, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #4024
229:
	and x1, x5, x23
	cbnz x1, 230f
	movz x2, #0, lsl #0
	b 231f
230:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
231:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 229b
	ldr x1, [x0, #2800]
	str x1, [x0, #1072]
	ldr x1, [x0, #2808]
	str x1, [x0, #1080]
	ldr x1, [x0, #2816]
	str x1, [x0, #1088]
	ldr x1, [x0, #2824]
	str x1, [x0, #1096]
	ldr x1, [x0, #2832]
	str x1, [x0, #1104]
	ldr x1, [x0, #2840]
	str x1, [x0, #1112]
	ldr x1, [x0, #2848]
	str x1, [x0, #1120]
	ldr x1, [x0, #2856]
	str x1, [x0, #1128]
	ldr x1, [x0, #2864]
	str x1, [x0, #1136]
	ldr x1, [x0, #3160]
	str x1, [x0, #1144]
	ldr x1, [x0, #3168]
	str x1, [x0, #1152]
	ldr x1, [x0, #3176]
	str x1, [x0, #1160]
	ldr x1, [x0, #3184]
	str x1, [x0, #1168]
	ldr x1, [x0, #3192]
	str x1, [x0, #1176]
	ldr x1, [x0, #3200]
	str x1, [x0, #1184]
	ldr x1, [x0, #3208]
	str x1, [x0, #1192]
	ldr x1, [x0, #3216]
	str x1, [x0, #1200]
	ldr x1, [x0, #3224]
	str x1, [x0, #1208]
	ldr x1, [x0, #424]
	str x1, [x0, #1216]
	ldr x1, [x0, #432]
	str x1, [x0, #1224]
	ldr x1, [x0, #440]
	str x1, [x0, #1232]
	ldr x1, [x0, #448]
	str x1, [x0, #1240]
	ldr x1, [x0, #456]
	str x1, [x0, #1248]
	ldr x1, [x0, #464]
	str x1, [x0, #1256]
	ldr x1, [x0, #472]
	str x1, [x0, #1264]
	ldr x1, [x0, #480]
	str x1, [x0, #1272]
	ldr x1, [x0, #488]
	str x1, [x0, #1280]
	add x20, x0, #0
	ldr x4, [x0, #1072]
	str x4, [x20, #5176]
	ldr x4, [x0, #1080]
	str x4, [x20, #5184]
	ldr x4, [x0, #1088]
	str x4, [x20, #5192]
	ldr x4, [x0, #1096]
	str x4, [x20, #5200]
	ldr x4, [x0, #1104]
	str x4, [x20, #5208]
	ldr x4, [x0, #1112]
	str x4, [x20, #5216]
	ldr x4, [x0, #1120]
	str x4, [x20, #5224]
	ldr x4, [x0, #1128]
	str x4, [x20, #5232]
	ldr x4, [x0, #1136]
	str x4, [x20, #5240]
	ldr x4, [x0, #1144]
	str x4, [x20, #5248]
	ldr x4, [x0, #1152]
	str x4, [x20, #5256]
	ldr x4, [x0, #1160]
	str x4, [x20, #5264]
	ldr x4, [x0, #1168]
	str x4, [x20, #5272]
	ldr x4, [x0, #1176]
	str x4, [x20, #5280]
	ldr x4, [x0, #1184]
	str x4, [x20, #5288]
	ldr x4, [x0, #1192]
	str x4, [x20, #5296]
	ldr x4, [x0, #1200]
	str x4, [x20, #5304]
	ldr x4, [x0, #1208]
	str x4, [x20, #5312]
	ldr x4, [x0, #1216]
	str x4, [x20, #5320]
	ldr x4, [x0, #1224]
	str x4, [x20, #5328]
	ldr x4, [x0, #1232]
	str x4, [x20, #5336]
	ldr x4, [x0, #1240]
	str x4, [x20, #5344]
	ldr x4, [x0, #1248]
	str x4, [x20, #5352]
	ldr x4, [x0, #1256]
	str x4, [x20, #5360]
	ldr x4, [x0, #1264]
	str x4, [x20, #5368]
	ldr x4, [x0, #1272]
	str x4, [x20, #5376]
	ldr x4, [x0, #1280]
	str x4, [x20, #5384]
	add x20, x20, #216
	movz x19, #7, lsl #0
	mov v30.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #2800, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #3160, lsl #0
	movz x3, #3160, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1072
	bl {vg_p521_add_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1072
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1720
	add x4, x0, #424
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1864
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1936
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1504, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1504
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1504
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1072
	add x4, x0, #1504
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1576, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1576
	add x3, x0, #1576
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1216
	add x3, x0, #3160
	add x4, x0, #3160
	bl {vg_p521_add_mod_p}
	umov x30, v30.d[0]
232:
	mov v30.d[0], x30
	add x5, x0, #1720
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1504, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2008
	add x3, x0, #1576
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #2008, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1864
	add x3, x0, #1504
	add x4, x0, #1936
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1576, lsl #0
	movz x2, #1576, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #2080
	add x4, x0, #1504
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1936
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1144
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1576
	bl {vg_p521_sub_mod_p}
	umov x30, v30.d[0]
	ldr x4, [x0, #1072]
	str x4, [x20, #5176]
	ldr x4, [x0, #1080]
	str x4, [x20, #5184]
	ldr x4, [x0, #1088]
	str x4, [x20, #5192]
	ldr x4, [x0, #1096]
	str x4, [x20, #5200]
	ldr x4, [x0, #1104]
	str x4, [x20, #5208]
	ldr x4, [x0, #1112]
	str x4, [x20, #5216]
	ldr x4, [x0, #1120]
	str x4, [x20, #5224]
	ldr x4, [x0, #1128]
	str x4, [x20, #5232]
	ldr x4, [x0, #1136]
	str x4, [x20, #5240]
	ldr x4, [x0, #1144]
	str x4, [x20, #5248]
	ldr x4, [x0, #1152]
	str x4, [x20, #5256]
	ldr x4, [x0, #1160]
	str x4, [x20, #5264]
	ldr x4, [x0, #1168]
	str x4, [x20, #5272]
	ldr x4, [x0, #1176]
	str x4, [x20, #5280]
	ldr x4, [x0, #1184]
	str x4, [x20, #5288]
	ldr x4, [x0, #1192]
	str x4, [x20, #5296]
	ldr x4, [x0, #1200]
	str x4, [x20, #5304]
	ldr x4, [x0, #1208]
	str x4, [x20, #5312]
	ldr x4, [x0, #1216]
	str x4, [x20, #5320]
	ldr x4, [x0, #1224]
	str x4, [x20, #5328]
	ldr x4, [x0, #1232]
	str x4, [x20, #5336]
	ldr x4, [x0, #1240]
	str x4, [x20, #5344]
	ldr x4, [x0, #1248]
	str x4, [x20, #5352]
	ldr x4, [x0, #1256]
	str x4, [x20, #5360]
	ldr x4, [x0, #1264]
	str x4, [x20, #5368]
	ldr x4, [x0, #1272]
	str x4, [x20, #5376]
	ldr x4, [x0, #1280]
	str x4, [x20, #5384]
	add x20, x20, #216
	sub x19, x19, #1
	cbnz x19, 232b
	add x20, x0, #0
	movz x19, #8, lsl #0
233:
	movz x2, #8, lsl #0
	sub x2, x2, x19
	movz x17, #216, lsl #0
	mul x2, x2, x17
	add x16, x0, x2
	ldr x4, [x16, #5320]
	str x4, [x0, #1864]
	ldr x4, [x16, #5328]
	str x4, [x0, #1872]
	ldr x4, [x16, #5336]
	str x4, [x0, #1880]
	ldr x4, [x16, #5344]
	str x4, [x0, #1888]
	ldr x4, [x16, #5352]
	str x4, [x0, #1896]
	ldr x4, [x16, #5360]
	str x4, [x0, #1904]
	ldr x4, [x16, #5368]
	str x4, [x0, #1912]
	ldr x4, [x16, #5376]
	str x4, [x0, #1920]
	ldr x4, [x16, #5384]
	str x4, [x0, #1928]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x4, [x0, #1720]
	str x4, [x20, #6904]
	ldr x4, [x0, #1728]
	str x4, [x20, #6912]
	ldr x4, [x0, #1736]
	str x4, [x20, #6920]
	ldr x4, [x0, #1744]
	str x4, [x20, #6928]
	ldr x4, [x0, #1752]
	str x4, [x20, #6936]
	ldr x4, [x0, #1760]
	str x4, [x20, #6944]
	ldr x4, [x0, #1768]
	str x4, [x20, #6952]
	ldr x4, [x0, #1776]
	str x4, [x20, #6960]
	ldr x4, [x0, #1784]
	str x4, [x20, #6968]
	ldr x4, [x0, #1792]
	str x4, [x20, #6976]
	ldr x4, [x0, #1800]
	str x4, [x20, #6984]
	ldr x4, [x0, #1808]
	str x4, [x20, #6992]
	ldr x4, [x0, #1816]
	str x4, [x20, #7000]
	ldr x4, [x0, #1824]
	str x4, [x20, #7008]
	ldr x4, [x0, #1832]
	str x4, [x20, #7016]
	ldr x4, [x0, #1840]
	str x4, [x20, #7024]
	ldr x4, [x0, #1848]
	str x4, [x20, #7032]
	ldr x4, [x0, #1856]
	str x4, [x20, #7040]
	add x20, x20, #144
	sub x19, x19, #1
	cbnz x19, 233b
	movz x1, #0, lsl #48
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	movz x1, #128, lsl #48
	str x1, [x0, #1144]
	movz x1, #0, lsl #48
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	movz x1, #0, lsl #48
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movz x19, #521, lsl #0
	mov v30.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v30.d[1]
234:
	sub x19, x19, #1
	mov v31.d[1], x30
	bl {vg_p521_window_double}
	umov x30, v31.d[1]
	mov v30.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v30.d[1]
	cbnz x19, 234b
	ldr x1, [x0, #1072]
	str x1, [x0, #1504]
	ldr x1, [x0, #1080]
	str x1, [x0, #1512]
	ldr x1, [x0, #1088]
	str x1, [x0, #1520]
	ldr x1, [x0, #1096]
	str x1, [x0, #1528]
	ldr x1, [x0, #1104]
	str x1, [x0, #1536]
	ldr x1, [x0, #1112]
	str x1, [x0, #1544]
	ldr x1, [x0, #1120]
	str x1, [x0, #1552]
	ldr x1, [x0, #1128]
	str x1, [x0, #1560]
	ldr x1, [x0, #1136]
	str x1, [x0, #1568]
	ldr x1, [x0, #1144]
	str x1, [x0, #1576]
	ldr x1, [x0, #1152]
	str x1, [x0, #1584]
	ldr x1, [x0, #1160]
	str x1, [x0, #1592]
	ldr x1, [x0, #1168]
	str x1, [x0, #1600]
	ldr x1, [x0, #1176]
	str x1, [x0, #1608]
	ldr x1, [x0, #1184]
	str x1, [x0, #1616]
	ldr x1, [x0, #1192]
	str x1, [x0, #1624]
	ldr x1, [x0, #1200]
	str x1, [x0, #1632]
	ldr x1, [x0, #1208]
	str x1, [x0, #1640]
	ldr x1, [x0, #1216]
	str x1, [x0, #1648]
	ldr x1, [x0, #1224]
	str x1, [x0, #1656]
	ldr x1, [x0, #1232]
	str x1, [x0, #1664]
	ldr x1, [x0, #1240]
	str x1, [x0, #1672]
	ldr x1, [x0, #1248]
	str x1, [x0, #1680]
	ldr x1, [x0, #1256]
	str x1, [x0, #1688]
	ldr x1, [x0, #1264]
	str x1, [x0, #1696]
	ldr x1, [x0, #1272]
	str x1, [x0, #1704]
	ldr x1, [x0, #1280]
	str x1, [x0, #1712]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1576]
	ldr x9, [x0, #1584]
	ldr x10, [x0, #1592]
	ldr x11, [x0, #1600]
	ldr x12, [x0, #1608]
	ldr x13, [x0, #1616]
	ldr x14, [x0, #1624]
	ldr x15, [x0, #1632]
	ldr x21, [x0, #1640]
	movz x7, #0, lsl #0
	ldr x2, [x0, #280]
	adds x8, x8, x2
	ldr x2, [x0, #288]
	adcs x9, x9, x2
	ldr x2, [x0, #296]
	adcs x10, x10, x2
	ldr x2, [x0, #304]
	adcs x11, x11, x2
	ldr x2, [x0, #312]
	adcs x12, x12, x2
	ldr x2, [x0, #320]
	adcs x13, x13, x2
	ldr x2, [x0, #328]
	adcs x14, x14, x2
	ldr x2, [x0, #336]
	adcs x15, x15, x2
	ldr x2, [x0, #344]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	str x13, [x0, #1184]
	str x14, [x0, #1192]
	str x15, [x0, #1200]
	str x21, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1648]
	ldr x2, [x0, #1656]
	orr x1, x1, x2
	ldr x2, [x0, #1664]
	orr x1, x1, x2
	ldr x2, [x0, #1672]
	orr x1, x1, x2
	ldr x2, [x0, #1680]
	orr x1, x1, x2
	ldr x2, [x0, #1688]
	orr x1, x1, x2
	ldr x2, [x0, #1696]
	orr x1, x1, x2
	ldr x2, [x0, #1704]
	orr x1, x1, x2
	ldr x2, [x0, #1712]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x9, [x0, #1144]
	bic x9, x9, x2, ror #0
	movz x4, #128, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1144]
	ldr x9, [x0, #1152]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1152]
	ldr x9, [x0, #1160]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1160]
	ldr x9, [x0, #1168]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1168]
	ldr x9, [x0, #1176]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1176]
	ldr x9, [x0, #1184]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1184]
	ldr x9, [x0, #1192]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1192]
	ldr x9, [x0, #1200]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1200]
	ldr x9, [x0, #1208]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1208]
225:
	movz x1, #0, lsl #48
	str x1, [x0, #2512]
	movz x1, #16384, lsl #32
	str x1, [x0, #2520]
	movz x1, #0, lsl #48
	str x1, [x0, #2528]
	str x1, [x0, #2536]
	str x1, [x0, #2544]
	str x1, [x0, #2552]
	str x1, [x0, #2560]
	str x1, [x0, #2568]
	str x1, [x0, #2576]
	movn x1, #64256, lsl #48
	str x1, [x0, #2152]
	movz x1, #39986, lsl #0
	movk x1, #36680, lsl #16
	movk x1, #47067, lsl #32
	movk x1, #55133, lsl #48
	str x1, [x0, #2160]
	movz x1, #52771, lsl #0
	movk x1, #56388, lsl #16
	movk x1, #56036, lsl #32
	movk x1, #59421, lsl #48
	str x1, [x0, #2168]
	movz x1, #34002, lsl #0
	movk x1, #42107, lsl #16
	movk x1, #58880, lsl #32
	movk x1, #13759, lsl #48
	str x1, [x0, #2176]
	movz x1, #38859, lsl #0
	movk x1, #49631, lsl #16
	movk x1, #49987, lsl #32
	movk x1, #64808, lsl #48
	str x1, [x0, #2184]
	movn x1, #0, lsl #48
	str x1, [x0, #2192]
	str x1, [x0, #2200]
	str x1, [x0, #2208]
	movz x1, #511, lsl #0
	str x1, [x0, #2216]
	movz x1, #39926, lsl #0
	movk x1, #28359, lsl #16
	movk x1, #18657, lsl #32
	movk x1, #17552, lsl #48
	str x1, [x0, #136]
	movz x1, #47185, lsl #0
	movk x1, #30307, lsl #16
	movk x1, #13895, lsl #32
	movk x1, #50250, lsl #48
	str x1, [x0, #144]
	movz x1, #23087, lsl #0
	movk x1, #2294, lsl #16
	movk x1, #65207, lsl #32
	movk x1, #32819, lsl #48
	str x1, [x0, #152]
	movz x1, #27028, lsl #0
	movk x1, #16592, lsl #16
	movk x1, #30844, lsl #32
	movk x1, #44665, lsl #48
	str x1, [x0, #160]
	movz x1, #5, lsl #0
	str x1, [x0, #168]
	movz x1, #0, lsl #48
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #192]
	str x1, [x0, #200]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1072]
	ldr x9, [x0, #1080]
	ldr x10, [x0, #1088]
	ldr x11, [x0, #1096]
	ldr x12, [x0, #1104]
	ldr x13, [x0, #1112]
	ldr x14, [x0, #1120]
	ldr x15, [x0, #1128]
	ldr x21, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2584]
	subs x8, x8, x2
	ldr x2, [x0, #2592]
	sbcs x9, x9, x2
	ldr x2, [x0, #2600]
	sbcs x10, x10, x2
	ldr x2, [x0, #2608]
	sbcs x11, x11, x2
	ldr x2, [x0, #2616]
	sbcs x12, x12, x2
	ldr x2, [x0, #2624]
	sbcs x13, x13, x2
	ldr x2, [x0, #2632]
	sbcs x14, x14, x2
	ldr x2, [x0, #2640]
	sbcs x15, x15, x2
	ldr x2, [x0, #2648]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #2944]
	str x9, [x0, #2952]
	str x10, [x0, #2960]
	str x11, [x0, #2968]
	str x12, [x0, #2976]
	str x13, [x0, #2984]
	str x14, [x0, #2992]
	str x15, [x0, #3000]
	str x21, [x0, #3008]
	ldr x8, [x0, #2512]
	ldr x9, [x0, #2520]
	ldr x10, [x0, #2528]
	ldr x11, [x0, #2536]
	ldr x12, [x0, #2544]
	ldr x13, [x0, #2552]
	ldr x14, [x0, #2560]
	ldr x15, [x0, #2568]
	ldr x21, [x0, #2576]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2152]
	adds x8, x8, x2
	ldr x2, [x0, #2160]
	adcs x9, x9, x2
	ldr x2, [x0, #2168]
	adcs x10, x10, x2
	ldr x2, [x0, #2176]
	adcs x11, x11, x2
	ldr x2, [x0, #2184]
	adcs x12, x12, x2
	ldr x2, [x0, #2192]
	adcs x13, x13, x2
	ldr x2, [x0, #2200]
	adcs x14, x14, x2
	ldr x2, [x0, #2208]
	adcs x15, x15, x2
	ldr x2, [x0, #2216]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #2512]
	str x9, [x0, #2520]
	str x10, [x0, #2528]
	str x11, [x0, #2536]
	str x12, [x0, #2544]
	str x13, [x0, #2552]
	str x14, [x0, #2560]
	str x15, [x0, #2568]
	str x21, [x0, #2576]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1072]
	ldr x9, [x0, #1080]
	ldr x10, [x0, #1088]
	ldr x11, [x0, #1096]
	ldr x12, [x0, #1104]
	ldr x13, [x0, #1112]
	ldr x14, [x0, #1120]
	ldr x15, [x0, #1128]
	ldr x21, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2584]
	subs x8, x8, x2
	ldr x2, [x0, #2592]
	sbcs x9, x9, x2
	ldr x2, [x0, #2600]
	sbcs x10, x10, x2
	ldr x2, [x0, #2608]
	sbcs x11, x11, x2
	ldr x2, [x0, #2616]
	sbcs x12, x12, x2
	ldr x2, [x0, #2624]
	sbcs x13, x13, x2
	ldr x2, [x0, #2632]
	sbcs x14, x14, x2
	ldr x2, [x0, #2640]
	sbcs x15, x15, x2
	ldr x2, [x0, #2648]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #2800]
	str x9, [x0, #2808]
	str x10, [x0, #2816]
	str x11, [x0, #2824]
	str x12, [x0, #2832]
	str x13, [x0, #2840]
	str x14, [x0, #2848]
	str x15, [x0, #2856]
	str x21, [x0, #2864]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2944]
	ldr x2, [x0, #2952]
	orr x1, x1, x2
	ldr x2, [x0, #2960]
	orr x1, x1, x2
	ldr x2, [x0, #2968]
	orr x1, x1, x2
	ldr x2, [x0, #2976]
	orr x1, x1, x2
	ldr x2, [x0, #2984]
	orr x1, x1, x2
	ldr x2, [x0, #2992]
	orr x1, x1, x2
	ldr x2, [x0, #3000]
	orr x1, x1, x2
	ldr x2, [x0, #3008]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2304]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2312]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2320]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2328]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2336]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2344]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2352]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2360]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x6, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2800]
	ldr x2, [x0, #2808]
	orr x1, x1, x2
	ldr x2, [x0, #2816]
	orr x1, x1, x2
	ldr x2, [x0, #2824]
	orr x1, x1, x2
	ldr x2, [x0, #2832]
	orr x1, x1, x2
	ldr x2, [x0, #2840]
	orr x1, x1, x2
	ldr x2, [x0, #2848]
	orr x1, x1, x2
	ldr x2, [x0, #2856]
	orr x1, x1, x2
	ldr x2, [x0, #2864]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	and x2, x2, x6
	orr x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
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
	mov v8.d[1], x1
	mov v9.d[1], x1
	mov v10.d[1], x1
	mov v11.d[1], x1
	mov v12.d[1], x1
	mov v13.d[1], x1
	mov v14.d[1], x1
	mov v15.d[1], x1
	add w0, w0, #0
	sub sp, sp, #80
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	str q31, [x9, #64]
	add sp, sp, #80
	ret
	.p2align 6

vg_ecdsa_p521_verify:
	sub sp, sp, #80
	add x5, sp, #0
	lsr x10, x2, #7
	movz x11, #127, lsl #0
	and x12, x2, x11
	add x12, x12, #62
	lsr x12, x12, #7
	orr x11, x10, x12
	cbnz x11, 20f
	b 21f
20:
	movz x2, #66, lsl #0
21:
	movz x12, #0, lsl #0
	str x12, [x5, #0]
	str x12, [x5, #8]
	str x12, [x5, #16]
	str x12, [x5, #24]
	str x12, [x5, #32]
	str x12, [x5, #40]
	str x12, [x5, #48]
	str x12, [x5, #56]
	str x12, [x5, #64]
	add x13, x5, #66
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
	cbnz x11, 24f
	add x13, x5, #0
	movz x2, #66, lsl #0
25:
	ldrb w9, [x13, #0]
	ldrb w10, [x13, #1]
	lsl x9, x9, #7
	lsr x10, x10, #1
	add x9, x9, x10
	strb w9, [x13, #0]
	add x13, x13, #1
	sub x2, x2, #1
	cbnz x2, 25b
24:
	add x1, x5, #0
	add x2, x3, #0
	add x3, x4, #0
	add x4, x3, #0
	add x6, x0, #0
	add x3, x2, #0
	add x8, x2, #66
	add x2, x0, #1
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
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
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	extr x1, x2, x1, #7
	str x1, [x0, #2368]
	ldr x1, [x0, #2376]
	ldr x2, [x0, #2384]
	extr x1, x2, x1, #7
	str x1, [x0, #2376]
	ldr x1, [x0, #2384]
	ldr x2, [x0, #2392]
	extr x1, x2, x1, #7
	str x1, [x0, #2384]
	ldr x1, [x0, #2392]
	ldr x2, [x0, #2400]
	extr x1, x2, x1, #7
	str x1, [x0, #2392]
	ldr x1, [x0, #2400]
	ldr x2, [x0, #2408]
	extr x1, x2, x1, #7
	str x1, [x0, #2400]
	ldr x1, [x0, #2408]
	ldr x2, [x0, #2416]
	extr x1, x2, x1, #7
	str x1, [x0, #2408]
	ldr x1, [x0, #2416]
	ldr x2, [x0, #2424]
	extr x1, x2, x1, #7
	str x1, [x0, #2416]
	ldr x1, [x0, #2424]
	ldr x2, [x0, #2432]
	extr x1, x2, x1, #7
	str x1, [x0, #2424]
	ldr x1, [x0, #2432]
	lsr x1, x1, #7
	str x1, [x0, #2432]
	movn x1, #0, lsl #48
	str x1, [x0, #64]
	str x1, [x0, #72]
	str x1, [x0, #80]
	str x1, [x0, #88]
	str x1, [x0, #96]
	str x1, [x0, #104]
	str x1, [x0, #112]
	str x1, [x0, #120]
	movz x1, #511, lsl #0
	str x1, [x0, #128]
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
	movn x1, #0, lsl #48
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #192]
	movz x1, #511, lsl #0
	str x1, [x0, #200]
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
	movz x1, #1, lsl #0
	str x1, [x0, #352]
	movz x1, #0, lsl #48
	str x1, [x0, #360]
	str x1, [x0, #368]
	str x1, [x0, #376]
	str x1, [x0, #384]
	str x1, [x0, #392]
	str x1, [x0, #400]
	str x1, [x0, #408]
	str x1, [x0, #416]
	movz x1, #128, lsl #48
	str x1, [x0, #424]
	movz x1, #0, lsl #48
	str x1, [x0, #432]
	str x1, [x0, #440]
	str x1, [x0, #448]
	str x1, [x0, #456]
	str x1, [x0, #464]
	str x1, [x0, #472]
	str x1, [x0, #480]
	str x1, [x0, #488]
	movn x1, #384, lsl #48
	str x1, [x0, #496]
	movn x1, #0, lsl #48
	str x1, [x0, #504]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #544]
	str x1, [x0, #552]
	movz x1, #511, lsl #0
	str x1, [x0, #560]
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
	movz x1, #0, lsl #48
	str x1, [x0, #896]
	str x1, [x0, #904]
	str x1, [x0, #912]
	str x1, [x0, #920]
	movz x1, #0, lsl #48
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	movz x1, #128, lsl #48
	str x1, [x0, #1144]
	movz x1, #0, lsl #48
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	movz x1, #0, lsl #48
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movn x1, #0, lsl #48
	str x1, [x0, #3232]
	movz x19, #72, lsl #0
	movz x5, #1, lsl #0
26:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #2296]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #3304]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #3305]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #3306]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #3307]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #3308]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #3309]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #3310]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #3311]
	cbnz x19, 26b
	add x17, x8, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2224]
	add x17, x8, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2232]
	add x17, x8, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2240]
	add x17, x8, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2248]
	add x17, x8, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2256]
	add x17, x8, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2264]
	add x17, x8, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2272]
	add x17, x8, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2280]
	ldr x5, [x8, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2288]
	movz x1, #0, lsl #48
	str x1, [x0, #2872]
	movz x1, #16384, lsl #32
	str x1, [x0, #2880]
	movz x1, #0, lsl #48
	str x1, [x0, #2888]
	str x1, [x0, #2896]
	str x1, [x0, #2904]
	str x1, [x0, #2912]
	str x1, [x0, #2920]
	str x1, [x0, #2928]
	str x1, [x0, #2936]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #2944]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #2952]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #2960]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #2968]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #2976]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #2984]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #2992]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #3000]
	movz x1, #77, lsl #0
	str x1, [x0, #3008]
	add x2, x6, #67
	add x17, x2, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2656]
	add x17, x2, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2664]
	add x17, x2, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2672]
	add x17, x2, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2680]
	add x17, x2, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2688]
	add x17, x2, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2696]
	add x17, x2, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2704]
	add x17, x2, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2712]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2720]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v28.d[0], x30
	bl {vg_p521_check_point}
	umov x30, v28.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2304]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2312]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2320]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2328]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2336]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2344]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2352]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2360]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #2304]
	orr x1, x1, x2
	ldr x2, [x0, #2312]
	orr x1, x1, x2
	ldr x2, [x0, #2320]
	orr x1, x1, x2
	ldr x2, [x0, #2328]
	orr x1, x1, x2
	ldr x2, [x0, #2336]
	orr x1, x1, x2
	ldr x2, [x0, #2344]
	orr x1, x1, x2
	ldr x2, [x0, #2352]
	orr x1, x1, x2
	ldr x2, [x0, #2360]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2232]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2240]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2248]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2256]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2264]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2272]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2280]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2288]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #2232]
	orr x1, x1, x2
	ldr x2, [x0, #2240]
	orr x1, x1, x2
	ldr x2, [x0, #2248]
	orr x1, x1, x2
	ldr x2, [x0, #2256]
	orr x1, x1, x2
	ldr x2, [x0, #2264]
	orr x1, x1, x2
	ldr x2, [x0, #2272]
	orr x1, x1, x2
	ldr x2, [x0, #2280]
	orr x1, x1, x2
	ldr x2, [x0, #2288]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2224, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #136]
	str x1, [x0, #5728]
	ldr x1, [x0, #144]
	str x1, [x0, #5736]
	ldr x1, [x0, #152]
	str x1, [x0, #5744]
	ldr x1, [x0, #160]
	str x1, [x0, #5752]
	ldr x1, [x0, #168]
	str x1, [x0, #5760]
	ldr x1, [x0, #176]
	str x1, [x0, #5768]
	ldr x1, [x0, #184]
	str x1, [x0, #5776]
	ldr x1, [x0, #192]
	str x1, [x0, #5784]
	ldr x1, [x0, #200]
	str x1, [x0, #5792]
	ldr x1, [x0, #2728]
	str x1, [x0, #5800]
	ldr x1, [x0, #2736]
	str x1, [x0, #5808]
	ldr x1, [x0, #2744]
	str x1, [x0, #5816]
	ldr x1, [x0, #2752]
	str x1, [x0, #5824]
	ldr x1, [x0, #2760]
	str x1, [x0, #5832]
	ldr x1, [x0, #2768]
	str x1, [x0, #5840]
	ldr x1, [x0, #2776]
	str x1, [x0, #5848]
	ldr x1, [x0, #2784]
	str x1, [x0, #5856]
	ldr x1, [x0, #2792]
	str x1, [x0, #5864]
	movz x1, #17303, lsl #0
	movk x1, #3294, lsl #16
	movk x1, #27050, lsl #32
	movk x1, #30684, lsl #48
	str x1, [x0, #5872]
	movz x1, #4984, lsl #0
	movk x1, #45568, lsl #16
	movk x1, #43093, lsl #32
	movk x1, #30410, lsl #48
	str x1, [x0, #5880]
	movz x1, #40140, lsl #0
	movk x1, #25439, lsl #16
	movk x1, #6621, lsl #32
	movk x1, #53496, lsl #48
	str x1, [x0, #5888]
	movz x1, #27766, lsl #0
	movk x1, #54997, lsl #16
	movk x1, #33521, lsl #32
	movk x1, #25016, lsl #48
	str x1, [x0, #5896]
	movz x1, #37505, lsl #0
	movk x1, #47494, lsl #16
	movk x1, #14080, lsl #32
	movk x1, #35339, lsl #48
	str x1, [x0, #5904]
	movz x1, #55178, lsl #0
	movk x1, #31233, lsl #16
	movk x1, #47362, lsl #32
	movk x1, #37775, lsl #48
	str x1, [x0, #5912]
	movz x1, #45148, lsl #0
	movk x1, #56391, lsl #16
	movk x1, #32186, lsl #32
	movk x1, #60124, lsl #48
	str x1, [x0, #5920]
	movz x1, #34158, lsl #0
	movk x1, #59298, lsl #16
	movk x1, #31135, lsl #32
	movk x1, #51919, lsl #48
	str x1, [x0, #5928]
	movz x1, #337, lsl #0
	str x1, [x0, #5936]
	movz x1, #38343, lsl #0
	movk x1, #31145, lsl #16
	movk x1, #23757, lsl #32
	movk x1, #7471, lsl #48
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2944, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #2872, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #3088, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #2800]
	str x1, [x0, #5248]
	ldr x1, [x0, #2808]
	str x1, [x0, #5256]
	ldr x1, [x0, #2816]
	str x1, [x0, #5264]
	ldr x1, [x0, #2824]
	str x1, [x0, #5272]
	ldr x1, [x0, #2832]
	str x1, [x0, #5280]
	ldr x1, [x0, #2840]
	str x1, [x0, #5288]
	ldr x1, [x0, #2848]
	str x1, [x0, #5296]
	ldr x1, [x0, #2856]
	str x1, [x0, #5304]
	ldr x1, [x0, #2864]
	str x1, [x0, #5312]
	ldr x1, [x0, #3160]
	str x1, [x0, #5320]
	ldr x1, [x0, #3168]
	str x1, [x0, #5328]
	ldr x1, [x0, #3176]
	str x1, [x0, #5336]
	ldr x1, [x0, #3184]
	str x1, [x0, #5344]
	ldr x1, [x0, #3192]
	str x1, [x0, #5352]
	ldr x1, [x0, #3200]
	str x1, [x0, #5360]
	ldr x1, [x0, #3208]
	str x1, [x0, #5368]
	ldr x1, [x0, #3216]
	str x1, [x0, #5376]
	ldr x1, [x0, #3224]
	str x1, [x0, #5384]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	movn x28, #0, lsl #0
	lsr x28, x28, #6
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1872
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1944
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	bl {vg_p521_dbl58}
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	movz x16, #7, lsl #0
	mov v30.d[0], x16
27:
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #728]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #736]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #744]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #752]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #760]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #768]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #776]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #784]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl {vg_p521_sqr58_add}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58}
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #792
	bl {vg_p521_mul58_add}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	umov x16, v30.d[0]
	movz x17, #8, lsl #0
	sub x16, x17, x16
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #144]
	stp x3, x4, [x17, #160]
	stp x5, x6, [x17, #176]
	stp x7, x8, [x17, #192]
	str x9, [x17, #208]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 27b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	ldr x28, [x0, #3976]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	ldr x1, [x0, #64]
	str x1, [x0, #5728]
	ldr x1, [x0, #72]
	str x1, [x0, #5736]
	ldr x1, [x0, #80]
	str x1, [x0, #5744]
	ldr x1, [x0, #88]
	str x1, [x0, #5752]
	ldr x1, [x0, #96]
	str x1, [x0, #5760]
	ldr x1, [x0, #104]
	str x1, [x0, #5768]
	ldr x1, [x0, #112]
	str x1, [x0, #5776]
	ldr x1, [x0, #120]
	str x1, [x0, #5784]
	ldr x1, [x0, #128]
	str x1, [x0, #5792]
	ldr x1, [x0, #1216]
	str x1, [x0, #5800]
	ldr x1, [x0, #1224]
	str x1, [x0, #5808]
	ldr x1, [x0, #1232]
	str x1, [x0, #5816]
	ldr x1, [x0, #1240]
	str x1, [x0, #5824]
	ldr x1, [x0, #1248]
	str x1, [x0, #5832]
	ldr x1, [x0, #1256]
	str x1, [x0, #5840]
	ldr x1, [x0, #1264]
	str x1, [x0, #5848]
	ldr x1, [x0, #1272]
	str x1, [x0, #5856]
	ldr x1, [x0, #1280]
	str x1, [x0, #5864]
	movz x1, #0, lsl #48
	str x1, [x0, #5872]
	str x1, [x0, #5880]
	str x1, [x0, #5888]
	movz x1, #128, lsl #16
	str x1, [x0, #5896]
	movz x1, #0, lsl #48
	str x1, [x0, #5904]
	str x1, [x0, #5912]
	str x1, [x0, #5920]
	str x1, [x0, #5928]
	str x1, [x0, #5936]
	movz x1, #1, lsl #0
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	ldr x1, [x0, #2152]
	str x1, [x0, #5248]
	ldr x1, [x0, #2160]
	str x1, [x0, #5256]
	ldr x1, [x0, #2168]
	str x1, [x0, #5264]
	ldr x1, [x0, #2176]
	str x1, [x0, #5272]
	ldr x1, [x0, #2184]
	str x1, [x0, #5280]
	ldr x1, [x0, #2192]
	str x1, [x0, #5288]
	ldr x1, [x0, #2200]
	str x1, [x0, #5296]
	ldr x1, [x0, #2208]
	str x1, [x0, #5304]
	ldr x1, [x0, #2216]
	str x1, [x0, #5312]
	ldr x5, [x0, #2512]
	ldr x6, [x0, #2520]
	ldr x7, [x0, #2528]
	ldr x8, [x0, #2536]
	ldr x9, [x0, #2544]
	ldr x10, [x0, #2552]
	ldr x11, [x0, #2560]
	ldr x12, [x0, #2568]
	ldr x13, [x0, #2576]
	movz x14, #0, lsl #0
	movz x15, #511, lsl #0
	movz x21, #256, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #1072
28:
	and x1, x5, x23
	cbnz x1, 29f
	movz x2, #0, lsl #0
	b 210f
29:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
210:
	strb w2, [x20, #0]
	lsr x3, x2, #8
	strb w3, [x20, #1]
	add x20, x20, #2
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 28b
	ldr x5, [x0, #2584]
	ldr x6, [x0, #2592]
	ldr x7, [x0, #2600]
	ldr x8, [x0, #2608]
	ldr x9, [x0, #2616]
	ldr x10, [x0, #2624]
	ldr x11, [x0, #2632]
	ldr x12, [x0, #2640]
	ldr x13, [x0, #2648]
	movz x14, #0, lsl #0
	movz x15, #31, lsl #0
	movz x21, #16, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #3304
211:
	and x1, x5, x23
	cbnz x1, 212f
	movz x2, #0, lsl #0
	b 213f
212:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
213:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 211b
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	str x28, [x0, #3976]
	mov v30.d[1], x20
	movn x28, #0, lsl #0
	lsr x28, x28, #6
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #432
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #7, lsl #0
	mov v30.d[0], x16
214:
	umov x16, v30.d[0]
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #720
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #792
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #144]
	ldp x3, x4, [x17, #160]
	ldp x5, x6, [x17, #176]
	ldp x7, x8, [x17, #192]
	ldr x9, [x17, #208]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	bl {vg_p521_mul58}
	umov x16, v30.d[0]
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 214b
	movz x16, #0, lsl #0
	str x16, [x0, #1080]
	str x16, [x0, #288]
	str x16, [x0, #296]
	str x16, [x0, #304]
	str x16, [x0, #312]
	str x16, [x0, #320]
	str x16, [x0, #328]
	str x16, [x0, #336]
	str x16, [x0, #344]
	str x16, [x0, #352]
	str x16, [x0, #360]
	str x16, [x0, #368]
	str x16, [x0, #376]
	str x16, [x0, #384]
	str x16, [x0, #392]
	str x16, [x0, #400]
	str x16, [x0, #408]
	str x16, [x0, #416]
	str x16, [x0, #424]
	str x16, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #522, lsl #0
	mov v30.d[0], x16
215:
	bl {vg_p521_dbl58}
	umov x16, v30.d[0]
	movz x17, #793, lsl #0
	sub x17, x0, x17
	add x17, x17, x16
	ldrb w10, [x17, #0]
	ldr x11, [x0, #1080]
	cbnz x10, 216f
	b 217f
216:
	lsr x16, x10, #7
	lsr x17, x10, #1
	movz x22, #0, lsl #0
	sub x22, x22, x16
	eor x17, x17, x22
	movz x22, #63, lsl #0
	and x17, x17, x22
	movz x22, #1, lsl #0
	sub x16, x22, x16
	lsl x10, x16, #3
	movz x16, #216, lsl #0
	mul x17, x17, x16
	add x17, x17, x0
	add x17, x17, #1872
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	cbnz x11, 218f
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #1, lsl #0
	str x16, [x0, #1080]
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58}
	b 219f
218:
	bl {vg_p521_madd58}
219:
217:
	umov x16, v30.d[0]
	movz x17, #3026, lsl #0
	sub x17, x0, x17
	add x17, x17, x16
	add x17, x17, x16
	ldrb w10, [x17, #0]
	ldrb w16, [x17, #1]
	ldr x11, [x0, #1080]
	cbnz x10, 220f
	b 221f
220:
	lsr x16, x16, #7
	lsr x17, x10, #1
	movz x22, #0, lsl #0
	sub x22, x22, x16
	eor x17, x17, x22
	movz x22, #127, lsl #0
	and x17, x17, x22
	movz x22, #1, lsl #0
	sub x16, x22, x16
	lsl x10, x16, #3
	movz x16, #144, lsl #0
	mul x17, x17, x16
	adrp x16, {VG_P521_GTAB}
	add x16, x16, {VG_P521_GTAB}
	add x17, x17, x16
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, x28
	extr x2, x3, x2, #49
	and x2, x2, x28
	extr x3, x4, x3, #43
	and x3, x3, x28
	extr x4, x5, x4, #37
	and x4, x4, x28
	extr x5, x6, x5, #31
	and x5, x5, x28
	extr x6, x7, x6, #25
	and x6, x6, x28
	extr x7, x8, x7, #19
	and x7, x7, x28
	extr x8, x9, x8, #13
	and x8, x8, x28
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	cbnz x11, 222f
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #1, lsl #0
	str x16, [x0, #1080]
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58}
	b 223f
222:
	bl {vg_p521_madd58}
223:
221:
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 215b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1440
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	ldr x28, [x0, #3976]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1072]
	str x9, [x0, #1080]
	str x10, [x0, #1088]
	str x11, [x0, #1096]
	str x12, [x0, #1104]
	str x13, [x0, #1112]
	str x14, [x0, #1120]
	str x15, [x0, #1128]
	str x21, [x0, #1136]
	ldr x8, [x0, #5392]
	ldr x9, [x0, #5400]
	ldr x10, [x0, #5408]
	ldr x11, [x0, #5416]
	ldr x12, [x0, #5424]
	ldr x13, [x0, #5432]
	ldr x14, [x0, #5440]
	ldr x15, [x0, #5448]
	ldr x21, [x0, #5456]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5464]
	adds x8, x8, x2
	ldr x2, [x0, #5472]
	adcs x9, x9, x2
	ldr x2, [x0, #5480]
	adcs x10, x10, x2
	ldr x2, [x0, #5488]
	adcs x11, x11, x2
	ldr x2, [x0, #5496]
	adcs x12, x12, x2
	ldr x2, [x0, #5504]
	adcs x13, x13, x2
	ldr x2, [x0, #5512]
	adcs x14, x14, x2
	ldr x2, [x0, #5520]
	adcs x15, x15, x2
	ldr x2, [x0, #5528]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	str x13, [x0, #1184]
	str x14, [x0, #1192]
	str x15, [x0, #1200]
	str x21, [x0, #1208]
	ldr x8, [x0, #5536]
	ldr x9, [x0, #5544]
	ldr x10, [x0, #5552]
	ldr x11, [x0, #5560]
	ldr x12, [x0, #5568]
	ldr x13, [x0, #5576]
	ldr x14, [x0, #5584]
	ldr x15, [x0, #5592]
	ldr x21, [x0, #5600]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5608]
	adds x8, x8, x2
	ldr x2, [x0, #5616]
	adcs x9, x9, x2
	ldr x2, [x0, #5624]
	adcs x10, x10, x2
	ldr x2, [x0, #5632]
	adcs x11, x11, x2
	ldr x2, [x0, #5640]
	adcs x12, x12, x2
	ldr x2, [x0, #5648]
	adcs x13, x13, x2
	ldr x2, [x0, #5656]
	adcs x14, x14, x2
	ldr x2, [x0, #5664]
	adcs x15, x15, x2
	ldr x2, [x0, #5672]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 224f
	b 225f
224:
	ldr x5, [x0, #2512]
	ldr x6, [x0, #2520]
	ldr x7, [x0, #2528]
	ldr x8, [x0, #2536]
	ldr x9, [x0, #2544]
	ldr x10, [x0, #2552]
	ldr x11, [x0, #2560]
	ldr x12, [x0, #2568]
	ldr x13, [x0, #2576]
	movz x14, #0, lsl #0
	movz x15, #127, lsl #0
	movz x21, #64, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #3304
226:
	and x1, x5, x23
	cbnz x1, 227f
	movz x2, #0, lsl #0
	b 228f
227:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
228:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 226b
	ldr x5, [x0, #2584]
	ldr x6, [x0, #2592]
	ldr x7, [x0, #2600]
	ldr x8, [x0, #2608]
	ldr x9, [x0, #2616]
	ldr x10, [x0, #2624]
	ldr x11, [x0, #2632]
	ldr x12, [x0, #2640]
	ldr x13, [x0, #2648]
	movz x14, #0, lsl #0
	movz x15, #31, lsl #0
	movz x21, #16, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #4024
229:
	and x1, x5, x23
	cbnz x1, 230f
	movz x2, #0, lsl #0
	b 231f
230:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
231:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 229b
	ldr x1, [x0, #2800]
	str x1, [x0, #1072]
	ldr x1, [x0, #2808]
	str x1, [x0, #1080]
	ldr x1, [x0, #2816]
	str x1, [x0, #1088]
	ldr x1, [x0, #2824]
	str x1, [x0, #1096]
	ldr x1, [x0, #2832]
	str x1, [x0, #1104]
	ldr x1, [x0, #2840]
	str x1, [x0, #1112]
	ldr x1, [x0, #2848]
	str x1, [x0, #1120]
	ldr x1, [x0, #2856]
	str x1, [x0, #1128]
	ldr x1, [x0, #2864]
	str x1, [x0, #1136]
	ldr x1, [x0, #3160]
	str x1, [x0, #1144]
	ldr x1, [x0, #3168]
	str x1, [x0, #1152]
	ldr x1, [x0, #3176]
	str x1, [x0, #1160]
	ldr x1, [x0, #3184]
	str x1, [x0, #1168]
	ldr x1, [x0, #3192]
	str x1, [x0, #1176]
	ldr x1, [x0, #3200]
	str x1, [x0, #1184]
	ldr x1, [x0, #3208]
	str x1, [x0, #1192]
	ldr x1, [x0, #3216]
	str x1, [x0, #1200]
	ldr x1, [x0, #3224]
	str x1, [x0, #1208]
	ldr x1, [x0, #424]
	str x1, [x0, #1216]
	ldr x1, [x0, #432]
	str x1, [x0, #1224]
	ldr x1, [x0, #440]
	str x1, [x0, #1232]
	ldr x1, [x0, #448]
	str x1, [x0, #1240]
	ldr x1, [x0, #456]
	str x1, [x0, #1248]
	ldr x1, [x0, #464]
	str x1, [x0, #1256]
	ldr x1, [x0, #472]
	str x1, [x0, #1264]
	ldr x1, [x0, #480]
	str x1, [x0, #1272]
	ldr x1, [x0, #488]
	str x1, [x0, #1280]
	add x20, x0, #0
	ldr x4, [x0, #1072]
	str x4, [x20, #5176]
	ldr x4, [x0, #1080]
	str x4, [x20, #5184]
	ldr x4, [x0, #1088]
	str x4, [x20, #5192]
	ldr x4, [x0, #1096]
	str x4, [x20, #5200]
	ldr x4, [x0, #1104]
	str x4, [x20, #5208]
	ldr x4, [x0, #1112]
	str x4, [x20, #5216]
	ldr x4, [x0, #1120]
	str x4, [x20, #5224]
	ldr x4, [x0, #1128]
	str x4, [x20, #5232]
	ldr x4, [x0, #1136]
	str x4, [x20, #5240]
	ldr x4, [x0, #1144]
	str x4, [x20, #5248]
	ldr x4, [x0, #1152]
	str x4, [x20, #5256]
	ldr x4, [x0, #1160]
	str x4, [x20, #5264]
	ldr x4, [x0, #1168]
	str x4, [x20, #5272]
	ldr x4, [x0, #1176]
	str x4, [x20, #5280]
	ldr x4, [x0, #1184]
	str x4, [x20, #5288]
	ldr x4, [x0, #1192]
	str x4, [x20, #5296]
	ldr x4, [x0, #1200]
	str x4, [x20, #5304]
	ldr x4, [x0, #1208]
	str x4, [x20, #5312]
	ldr x4, [x0, #1216]
	str x4, [x20, #5320]
	ldr x4, [x0, #1224]
	str x4, [x20, #5328]
	ldr x4, [x0, #1232]
	str x4, [x20, #5336]
	ldr x4, [x0, #1240]
	str x4, [x20, #5344]
	ldr x4, [x0, #1248]
	str x4, [x20, #5352]
	ldr x4, [x0, #1256]
	str x4, [x20, #5360]
	ldr x4, [x0, #1264]
	str x4, [x20, #5368]
	ldr x4, [x0, #1272]
	str x4, [x20, #5376]
	ldr x4, [x0, #1280]
	str x4, [x20, #5384]
	add x20, x20, #216
	movz x19, #7, lsl #0
	mov v30.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #2800, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #3160, lsl #0
	movz x3, #3160, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1072
	bl {vg_p521_add_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1072
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1720
	add x4, x0, #424
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1864
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1936
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1504, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1504
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1504
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1072
	add x4, x0, #1504
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1576, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1576
	add x3, x0, #1576
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1216
	add x3, x0, #3160
	add x4, x0, #3160
	bl {vg_p521_add_mod_p}
	umov x30, v30.d[0]
232:
	mov v30.d[0], x30
	add x5, x0, #1720
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1504, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2008
	add x3, x0, #1576
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #2008, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1864
	add x3, x0, #1504
	add x4, x0, #1936
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1576, lsl #0
	movz x2, #1576, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #2080
	add x4, x0, #1504
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1936
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1144
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1576
	bl {vg_p521_sub_mod_p}
	umov x30, v30.d[0]
	ldr x4, [x0, #1072]
	str x4, [x20, #5176]
	ldr x4, [x0, #1080]
	str x4, [x20, #5184]
	ldr x4, [x0, #1088]
	str x4, [x20, #5192]
	ldr x4, [x0, #1096]
	str x4, [x20, #5200]
	ldr x4, [x0, #1104]
	str x4, [x20, #5208]
	ldr x4, [x0, #1112]
	str x4, [x20, #5216]
	ldr x4, [x0, #1120]
	str x4, [x20, #5224]
	ldr x4, [x0, #1128]
	str x4, [x20, #5232]
	ldr x4, [x0, #1136]
	str x4, [x20, #5240]
	ldr x4, [x0, #1144]
	str x4, [x20, #5248]
	ldr x4, [x0, #1152]
	str x4, [x20, #5256]
	ldr x4, [x0, #1160]
	str x4, [x20, #5264]
	ldr x4, [x0, #1168]
	str x4, [x20, #5272]
	ldr x4, [x0, #1176]
	str x4, [x20, #5280]
	ldr x4, [x0, #1184]
	str x4, [x20, #5288]
	ldr x4, [x0, #1192]
	str x4, [x20, #5296]
	ldr x4, [x0, #1200]
	str x4, [x20, #5304]
	ldr x4, [x0, #1208]
	str x4, [x20, #5312]
	ldr x4, [x0, #1216]
	str x4, [x20, #5320]
	ldr x4, [x0, #1224]
	str x4, [x20, #5328]
	ldr x4, [x0, #1232]
	str x4, [x20, #5336]
	ldr x4, [x0, #1240]
	str x4, [x20, #5344]
	ldr x4, [x0, #1248]
	str x4, [x20, #5352]
	ldr x4, [x0, #1256]
	str x4, [x20, #5360]
	ldr x4, [x0, #1264]
	str x4, [x20, #5368]
	ldr x4, [x0, #1272]
	str x4, [x20, #5376]
	ldr x4, [x0, #1280]
	str x4, [x20, #5384]
	add x20, x20, #216
	sub x19, x19, #1
	cbnz x19, 232b
	add x20, x0, #0
	movz x19, #8, lsl #0
233:
	movz x2, #8, lsl #0
	sub x2, x2, x19
	movz x17, #216, lsl #0
	mul x2, x2, x17
	add x16, x0, x2
	ldr x4, [x16, #5320]
	str x4, [x0, #1864]
	ldr x4, [x16, #5328]
	str x4, [x0, #1872]
	ldr x4, [x16, #5336]
	str x4, [x0, #1880]
	ldr x4, [x16, #5344]
	str x4, [x0, #1888]
	ldr x4, [x16, #5352]
	str x4, [x0, #1896]
	ldr x4, [x16, #5360]
	str x4, [x0, #1904]
	ldr x4, [x16, #5368]
	str x4, [x0, #1912]
	ldr x4, [x16, #5376]
	str x4, [x0, #1920]
	ldr x4, [x16, #5384]
	str x4, [x0, #1928]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x4, [x0, #1720]
	str x4, [x20, #6904]
	ldr x4, [x0, #1728]
	str x4, [x20, #6912]
	ldr x4, [x0, #1736]
	str x4, [x20, #6920]
	ldr x4, [x0, #1744]
	str x4, [x20, #6928]
	ldr x4, [x0, #1752]
	str x4, [x20, #6936]
	ldr x4, [x0, #1760]
	str x4, [x20, #6944]
	ldr x4, [x0, #1768]
	str x4, [x20, #6952]
	ldr x4, [x0, #1776]
	str x4, [x20, #6960]
	ldr x4, [x0, #1784]
	str x4, [x20, #6968]
	ldr x4, [x0, #1792]
	str x4, [x20, #6976]
	ldr x4, [x0, #1800]
	str x4, [x20, #6984]
	ldr x4, [x0, #1808]
	str x4, [x20, #6992]
	ldr x4, [x0, #1816]
	str x4, [x20, #7000]
	ldr x4, [x0, #1824]
	str x4, [x20, #7008]
	ldr x4, [x0, #1832]
	str x4, [x20, #7016]
	ldr x4, [x0, #1840]
	str x4, [x20, #7024]
	ldr x4, [x0, #1848]
	str x4, [x20, #7032]
	ldr x4, [x0, #1856]
	str x4, [x20, #7040]
	add x20, x20, #144
	sub x19, x19, #1
	cbnz x19, 233b
	movz x1, #0, lsl #48
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	movz x1, #128, lsl #48
	str x1, [x0, #1144]
	movz x1, #0, lsl #48
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	movz x1, #0, lsl #48
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movz x19, #521, lsl #0
	mov v30.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v30.d[1]
234:
	sub x19, x19, #1
	mov v31.d[1], x30
	bl {vg_p521_window_double}
	umov x30, v31.d[1]
	mov v30.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v30.d[1]
	cbnz x19, 234b
	ldr x1, [x0, #1072]
	str x1, [x0, #1504]
	ldr x1, [x0, #1080]
	str x1, [x0, #1512]
	ldr x1, [x0, #1088]
	str x1, [x0, #1520]
	ldr x1, [x0, #1096]
	str x1, [x0, #1528]
	ldr x1, [x0, #1104]
	str x1, [x0, #1536]
	ldr x1, [x0, #1112]
	str x1, [x0, #1544]
	ldr x1, [x0, #1120]
	str x1, [x0, #1552]
	ldr x1, [x0, #1128]
	str x1, [x0, #1560]
	ldr x1, [x0, #1136]
	str x1, [x0, #1568]
	ldr x1, [x0, #1144]
	str x1, [x0, #1576]
	ldr x1, [x0, #1152]
	str x1, [x0, #1584]
	ldr x1, [x0, #1160]
	str x1, [x0, #1592]
	ldr x1, [x0, #1168]
	str x1, [x0, #1600]
	ldr x1, [x0, #1176]
	str x1, [x0, #1608]
	ldr x1, [x0, #1184]
	str x1, [x0, #1616]
	ldr x1, [x0, #1192]
	str x1, [x0, #1624]
	ldr x1, [x0, #1200]
	str x1, [x0, #1632]
	ldr x1, [x0, #1208]
	str x1, [x0, #1640]
	ldr x1, [x0, #1216]
	str x1, [x0, #1648]
	ldr x1, [x0, #1224]
	str x1, [x0, #1656]
	ldr x1, [x0, #1232]
	str x1, [x0, #1664]
	ldr x1, [x0, #1240]
	str x1, [x0, #1672]
	ldr x1, [x0, #1248]
	str x1, [x0, #1680]
	ldr x1, [x0, #1256]
	str x1, [x0, #1688]
	ldr x1, [x0, #1264]
	str x1, [x0, #1696]
	ldr x1, [x0, #1272]
	str x1, [x0, #1704]
	ldr x1, [x0, #1280]
	str x1, [x0, #1712]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1576]
	ldr x9, [x0, #1584]
	ldr x10, [x0, #1592]
	ldr x11, [x0, #1600]
	ldr x12, [x0, #1608]
	ldr x13, [x0, #1616]
	ldr x14, [x0, #1624]
	ldr x15, [x0, #1632]
	ldr x21, [x0, #1640]
	movz x7, #0, lsl #0
	ldr x2, [x0, #280]
	adds x8, x8, x2
	ldr x2, [x0, #288]
	adcs x9, x9, x2
	ldr x2, [x0, #296]
	adcs x10, x10, x2
	ldr x2, [x0, #304]
	adcs x11, x11, x2
	ldr x2, [x0, #312]
	adcs x12, x12, x2
	ldr x2, [x0, #320]
	adcs x13, x13, x2
	ldr x2, [x0, #328]
	adcs x14, x14, x2
	ldr x2, [x0, #336]
	adcs x15, x15, x2
	ldr x2, [x0, #344]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	str x13, [x0, #1184]
	str x14, [x0, #1192]
	str x15, [x0, #1200]
	str x21, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1648]
	ldr x2, [x0, #1656]
	orr x1, x1, x2
	ldr x2, [x0, #1664]
	orr x1, x1, x2
	ldr x2, [x0, #1672]
	orr x1, x1, x2
	ldr x2, [x0, #1680]
	orr x1, x1, x2
	ldr x2, [x0, #1688]
	orr x1, x1, x2
	ldr x2, [x0, #1696]
	orr x1, x1, x2
	ldr x2, [x0, #1704]
	orr x1, x1, x2
	ldr x2, [x0, #1712]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x9, [x0, #1144]
	bic x9, x9, x2, ror #0
	movz x4, #128, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1144]
	ldr x9, [x0, #1152]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1152]
	ldr x9, [x0, #1160]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1160]
	ldr x9, [x0, #1168]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1168]
	ldr x9, [x0, #1176]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1176]
	ldr x9, [x0, #1184]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1184]
	ldr x9, [x0, #1192]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1192]
	ldr x9, [x0, #1200]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1200]
	ldr x9, [x0, #1208]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1208]
225:
	movz x1, #0, lsl #48
	str x1, [x0, #2512]
	movz x1, #16384, lsl #32
	str x1, [x0, #2520]
	movz x1, #0, lsl #48
	str x1, [x0, #2528]
	str x1, [x0, #2536]
	str x1, [x0, #2544]
	str x1, [x0, #2552]
	str x1, [x0, #2560]
	str x1, [x0, #2568]
	str x1, [x0, #2576]
	movn x1, #64256, lsl #48
	str x1, [x0, #2152]
	movz x1, #39986, lsl #0
	movk x1, #36680, lsl #16
	movk x1, #47067, lsl #32
	movk x1, #55133, lsl #48
	str x1, [x0, #2160]
	movz x1, #52771, lsl #0
	movk x1, #56388, lsl #16
	movk x1, #56036, lsl #32
	movk x1, #59421, lsl #48
	str x1, [x0, #2168]
	movz x1, #34002, lsl #0
	movk x1, #42107, lsl #16
	movk x1, #58880, lsl #32
	movk x1, #13759, lsl #48
	str x1, [x0, #2176]
	movz x1, #38859, lsl #0
	movk x1, #49631, lsl #16
	movk x1, #49987, lsl #32
	movk x1, #64808, lsl #48
	str x1, [x0, #2184]
	movn x1, #0, lsl #48
	str x1, [x0, #2192]
	str x1, [x0, #2200]
	str x1, [x0, #2208]
	movz x1, #511, lsl #0
	str x1, [x0, #2216]
	movz x1, #39926, lsl #0
	movk x1, #28359, lsl #16
	movk x1, #18657, lsl #32
	movk x1, #17552, lsl #48
	str x1, [x0, #136]
	movz x1, #47185, lsl #0
	movk x1, #30307, lsl #16
	movk x1, #13895, lsl #32
	movk x1, #50250, lsl #48
	str x1, [x0, #144]
	movz x1, #23087, lsl #0
	movk x1, #2294, lsl #16
	movk x1, #65207, lsl #32
	movk x1, #32819, lsl #48
	str x1, [x0, #152]
	movz x1, #27028, lsl #0
	movk x1, #16592, lsl #16
	movk x1, #30844, lsl #32
	movk x1, #44665, lsl #48
	str x1, [x0, #160]
	movz x1, #5, lsl #0
	str x1, [x0, #168]
	movz x1, #0, lsl #48
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #192]
	str x1, [x0, #200]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1072]
	ldr x9, [x0, #1080]
	ldr x10, [x0, #1088]
	ldr x11, [x0, #1096]
	ldr x12, [x0, #1104]
	ldr x13, [x0, #1112]
	ldr x14, [x0, #1120]
	ldr x15, [x0, #1128]
	ldr x21, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2584]
	subs x8, x8, x2
	ldr x2, [x0, #2592]
	sbcs x9, x9, x2
	ldr x2, [x0, #2600]
	sbcs x10, x10, x2
	ldr x2, [x0, #2608]
	sbcs x11, x11, x2
	ldr x2, [x0, #2616]
	sbcs x12, x12, x2
	ldr x2, [x0, #2624]
	sbcs x13, x13, x2
	ldr x2, [x0, #2632]
	sbcs x14, x14, x2
	ldr x2, [x0, #2640]
	sbcs x15, x15, x2
	ldr x2, [x0, #2648]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #2944]
	str x9, [x0, #2952]
	str x10, [x0, #2960]
	str x11, [x0, #2968]
	str x12, [x0, #2976]
	str x13, [x0, #2984]
	str x14, [x0, #2992]
	str x15, [x0, #3000]
	str x21, [x0, #3008]
	ldr x8, [x0, #2512]
	ldr x9, [x0, #2520]
	ldr x10, [x0, #2528]
	ldr x11, [x0, #2536]
	ldr x12, [x0, #2544]
	ldr x13, [x0, #2552]
	ldr x14, [x0, #2560]
	ldr x15, [x0, #2568]
	ldr x21, [x0, #2576]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2152]
	adds x8, x8, x2
	ldr x2, [x0, #2160]
	adcs x9, x9, x2
	ldr x2, [x0, #2168]
	adcs x10, x10, x2
	ldr x2, [x0, #2176]
	adcs x11, x11, x2
	ldr x2, [x0, #2184]
	adcs x12, x12, x2
	ldr x2, [x0, #2192]
	adcs x13, x13, x2
	ldr x2, [x0, #2200]
	adcs x14, x14, x2
	ldr x2, [x0, #2208]
	adcs x15, x15, x2
	ldr x2, [x0, #2216]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #2512]
	str x9, [x0, #2520]
	str x10, [x0, #2528]
	str x11, [x0, #2536]
	str x12, [x0, #2544]
	str x13, [x0, #2552]
	str x14, [x0, #2560]
	str x15, [x0, #2568]
	str x21, [x0, #2576]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1072]
	ldr x9, [x0, #1080]
	ldr x10, [x0, #1088]
	ldr x11, [x0, #1096]
	ldr x12, [x0, #1104]
	ldr x13, [x0, #1112]
	ldr x14, [x0, #1120]
	ldr x15, [x0, #1128]
	ldr x21, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2584]
	subs x8, x8, x2
	ldr x2, [x0, #2592]
	sbcs x9, x9, x2
	ldr x2, [x0, #2600]
	sbcs x10, x10, x2
	ldr x2, [x0, #2608]
	sbcs x11, x11, x2
	ldr x2, [x0, #2616]
	sbcs x12, x12, x2
	ldr x2, [x0, #2624]
	sbcs x13, x13, x2
	ldr x2, [x0, #2632]
	sbcs x14, x14, x2
	ldr x2, [x0, #2640]
	sbcs x15, x15, x2
	ldr x2, [x0, #2648]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #2800]
	str x9, [x0, #2808]
	str x10, [x0, #2816]
	str x11, [x0, #2824]
	str x12, [x0, #2832]
	str x13, [x0, #2840]
	str x14, [x0, #2848]
	str x15, [x0, #2856]
	str x21, [x0, #2864]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2944]
	ldr x2, [x0, #2952]
	orr x1, x1, x2
	ldr x2, [x0, #2960]
	orr x1, x1, x2
	ldr x2, [x0, #2968]
	orr x1, x1, x2
	ldr x2, [x0, #2976]
	orr x1, x1, x2
	ldr x2, [x0, #2984]
	orr x1, x1, x2
	ldr x2, [x0, #2992]
	orr x1, x1, x2
	ldr x2, [x0, #3000]
	orr x1, x1, x2
	ldr x2, [x0, #3008]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2304]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2312]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2320]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2328]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2336]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2344]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2352]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2360]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x6, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2800]
	ldr x2, [x0, #2808]
	orr x1, x1, x2
	ldr x2, [x0, #2816]
	orr x1, x1, x2
	ldr x2, [x0, #2824]
	orr x1, x1, x2
	ldr x2, [x0, #2832]
	orr x1, x1, x2
	ldr x2, [x0, #2840]
	orr x1, x1, x2
	ldr x2, [x0, #2848]
	orr x1, x1, x2
	ldr x2, [x0, #2856]
	orr x1, x1, x2
	ldr x2, [x0, #2864]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	and x2, x2, x6
	orr x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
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
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	sub sp, sp, #80
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	str q31, [x9, #64]
	add sp, sp, #80
	ret
	.p2align 6

vg_ecdsa_p521_sign:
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
	movz x9, #66, lsl #0
	subs x10, x13, x9
	csel x13, x9, x13, hs
	add x12, sp, #386
	sub x12, x12, x13
	ldr x11, [sp, #192]
20:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 20b
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #392]
	str x14, [x15, #400]
	str x14, [x15, #408]
	str x14, [x15, #416]
	str x14, [x15, #424]
	str x14, [x15, #432]
	str x14, [x15, #440]
	str x14, [x15, #448]
	str x14, [x15, #456]
	ldr x13, [sp, #216]
	add x12, sp, #457
	sub x12, x12, x13
	ldr x11, [sp, #192]
21:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 21b
	ldr x0, [sp, #184]
	add x6, sp, #392
	add x17, x6, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #320]
	add x17, x6, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #328]
	add x17, x6, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #336]
	add x17, x6, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #344]
	add x17, x6, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #352]
	add x17, x6, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #360]
	add x17, x6, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #368]
	add x17, x6, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #376]
	ldr x5, [x6, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #384]
	ldr x1, [x0, #320]
	ldr x2, [x0, #328]
	extr x1, x2, x1, #1
	str x1, [x0, #320]
	ldr x1, [x0, #328]
	ldr x2, [x0, #336]
	extr x1, x2, x1, #1
	str x1, [x0, #328]
	ldr x1, [x0, #336]
	ldr x2, [x0, #344]
	extr x1, x2, x1, #1
	str x1, [x0, #336]
	ldr x1, [x0, #344]
	ldr x2, [x0, #352]
	extr x1, x2, x1, #1
	str x1, [x0, #344]
	ldr x1, [x0, #352]
	ldr x2, [x0, #360]
	extr x1, x2, x1, #1
	str x1, [x0, #352]
	ldr x1, [x0, #360]
	ldr x2, [x0, #368]
	extr x1, x2, x1, #1
	str x1, [x0, #360]
	ldr x1, [x0, #368]
	ldr x2, [x0, #376]
	extr x1, x2, x1, #1
	str x1, [x0, #368]
	ldr x1, [x0, #376]
	ldr x2, [x0, #384]
	extr x1, x2, x1, #1
	str x1, [x0, #376]
	ldr x1, [x0, #384]
	lsr x1, x1, #1
	str x1, [x0, #384]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	ldr x1, [x0, #320]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #58
	str x1, [x17, #0]
	ldr x1, [x0, #328]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #50
	str x1, [x17, #0]
	ldr x1, [x0, #336]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #42
	str x1, [x17, #0]
	ldr x1, [x0, #344]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #34
	str x1, [x17, #0]
	ldr x1, [x0, #352]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #26
	str x1, [x17, #0]
	ldr x1, [x0, #360]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #18
	str x1, [x17, #0]
	ldr x1, [x0, #368]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #10
	str x1, [x17, #0]
	ldr x1, [x0, #376]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #2
	str x1, [x17, #0]
	ldr x1, [x0, #384]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x6, #0]
	strb w1, [x6, #1]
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
	ldr x11, [x10, #40]
	str x11, [x12, #40]
	ldr x11, [x10, #48]
	str x11, [x12, #48]
	ldr x11, [x10, #56]
	str x11, [x12, #56]
	add x13, x10, #58
	add x14, x12, #58
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	add x13, x15, #320
	add x14, x12, #66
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
	ldr x11, [x13, #40]
	str x11, [x14, #40]
	ldr x11, [x13, #48]
	str x11, [x14, #48]
	ldr x11, [x13, #56]
	str x11, [x14, #56]
	add x13, x13, #58
	add x14, x14, #58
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
	movz x3, #133, lsl #0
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
	add x2, x2, #133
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
	ldr x11, [x10, #40]
	str x11, [x12, #40]
	ldr x11, [x10, #48]
	str x11, [x12, #48]
	ldr x11, [x10, #56]
	str x11, [x12, #56]
	add x13, x10, #58
	add x14, x12, #58
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	add x13, x15, #320
	add x14, x12, #66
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
	ldr x11, [x13, #40]
	str x11, [x14, #40]
	ldr x11, [x13, #48]
	str x11, [x14, #48]
	ldr x11, [x13, #56]
	str x11, [x14, #56]
	add x13, x13, #58
	add x14, x14, #58
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x9, [sp, #184]
	add x11, x9, #832
	add x12, x9, #1216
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
	ldr x1, [sp, #224]
	ldr x9, [sp, #216]
	add x1, x1, x9
	ldr x2, [sp, #184]
	add x2, x2, #16
	movz x3, #133, lsl #0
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
	add x2, x2, #133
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
24:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 24b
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
	movz x9, #8, lsl #0
	add x15, sp, #0
	str x9, [x15, #176]
25:
	movz x9, #0, lsl #0
	add x15, sp, #0
	str x9, [x15, #128]
26:
	ldr x9, [sp, #184]
	add x11, x9, #832
	add x12, x9, #1216
	movz x13, #384, lsl #0
27:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 27b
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
28:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 28b
	ldr x9, [sp, #128]
	ldr x10, [sp, #216]
	add x9, x9, x10
	add x15, sp, #0
	str x9, [x15, #128]
	movz x10, #66, lsl #0
	subs x12, x9, x10
	sbc x12, x12, x12
	cbnz x12, 26b
	ldr x0, [sp, #184]
	add x6, sp, #464
	add x17, x6, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #320]
	add x17, x6, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #328]
	add x17, x6, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #336]
	add x17, x6, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #344]
	add x17, x6, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #352]
	add x17, x6, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #360]
	add x17, x6, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #368]
	add x17, x6, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #376]
	ldr x5, [x6, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #384]
	ldr x1, [x0, #320]
	ldr x2, [x0, #328]
	extr x1, x2, x1, #7
	str x1, [x0, #320]
	ldr x1, [x0, #328]
	ldr x2, [x0, #336]
	extr x1, x2, x1, #7
	str x1, [x0, #328]
	ldr x1, [x0, #336]
	ldr x2, [x0, #344]
	extr x1, x2, x1, #7
	str x1, [x0, #336]
	ldr x1, [x0, #344]
	ldr x2, [x0, #352]
	extr x1, x2, x1, #7
	str x1, [x0, #344]
	ldr x1, [x0, #352]
	ldr x2, [x0, #360]
	extr x1, x2, x1, #7
	str x1, [x0, #352]
	ldr x1, [x0, #360]
	ldr x2, [x0, #368]
	extr x1, x2, x1, #7
	str x1, [x0, #360]
	ldr x1, [x0, #368]
	ldr x2, [x0, #376]
	extr x1, x2, x1, #7
	str x1, [x0, #368]
	ldr x1, [x0, #376]
	ldr x2, [x0, #384]
	extr x1, x2, x1, #7
	str x1, [x0, #376]
	ldr x1, [x0, #384]
	lsr x1, x1, #7
	str x1, [x0, #384]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	ldr x1, [x0, #320]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #58
	str x1, [x17, #0]
	ldr x1, [x0, #328]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #50
	str x1, [x17, #0]
	ldr x1, [x0, #336]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #42
	str x1, [x17, #0]
	ldr x1, [x0, #344]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #34
	str x1, [x17, #0]
	ldr x1, [x0, #352]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #26
	str x1, [x17, #0]
	ldr x1, [x0, #360]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #18
	str x1, [x17, #0]
	ldr x1, [x0, #368]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #10
	str x1, [x17, #0]
	ldr x1, [x0, #376]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #2
	str x1, [x17, #0]
	ldr x1, [x0, #384]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x6, #0]
	strb w1, [x6, #1]
	ldr x0, [sp, #208]
	ldr x1, [sp, #200]
	add x2, sp, #392
	add x3, sp, #464
	ldr x4, [sp, #184]
	bl {vg_ecdsa_p521_sign_k}
	ldr x9, [sp, #176]
	sub x9, x9, #1
	add x15, sp, #0
	str x9, [x15, #176]
	movz x7, #0, lsl #0
	movz x10, #1, lsl #0
	subs w16, w0, w10
	sbc x11, x7, x7
	and x12, x11, x9
	cbnz x12, 29f
	movz x12, #0, lsl #0
	b 210f
29:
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
211:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 211b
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
210:
	cbnz x12, 25b
	add sp, sp, #608
	ldr x30, [sp], #16
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #640
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #10, lsl #0
212:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 212b
	add sp, sp, #640
	ret
	.p2align 6

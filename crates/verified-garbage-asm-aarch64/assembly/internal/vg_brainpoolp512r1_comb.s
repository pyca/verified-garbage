// The functions of `src/internal/vg_brainpoolp512r1_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_comb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v29.d[1], x30
	movz x1, #32715, lsl #0
	movk x1, #45483, lsl #16
	movk x1, #13502, lsl #32
	movk x1, #9532, lsl #48
	str x1, [x0, #1536]
	movz x1, #4753, lsl #0
	movk x1, #31697, lsl #16
	movk x1, #5695, lsl #32
	movk x1, #28967, lsl #48
	str x1, [x0, #1544]
	movz x1, #63452, lsl #0
	movk x1, #16425, lsl #16
	movk x1, #53107, lsl #32
	movk x1, #24380, lsl #48
	str x1, [x0, #1552]
	movz x1, #27891, lsl #0
	movk x1, #22955, lsl #16
	movk x1, #53727, lsl #32
	movk x1, #54624, lsl #48
	str x1, [x0, #1560]
	movz x1, #31687, lsl #0
	movk x1, #51174, lsl #16
	movk x1, #12698, lsl #32
	movk x1, #38094, lsl #48
	str x1, [x0, #1568]
	movz x1, #5880, lsl #0
	movk x1, #9755, lsl #16
	movk x1, #47398, lsl #32
	movk x1, #6759, lsl #48
	str x1, [x0, #1576]
	movz x1, #508, lsl #0
	movk x1, #58907, lsl #16
	movk x1, #36008, lsl #32
	movk x1, #24597, lsl #48
	str x1, [x0, #1584]
	movz x1, #7610, lsl #0
	movk x1, #37387, lsl #16
	movk x1, #12579, lsl #32
	movk x1, #43665, lsl #48
	str x1, [x0, #1592]
	movz x1, #65535, lsl #0
	movk x1, #7, lsl #16
	str x1, [x0, #1600]
	ldr x8, [x0, #2048]
	ldr x9, [x0, #2056]
	ldr x10, [x0, #2064]
	ldr x11, [x0, #2072]
	ldr x12, [x0, #2080]
	ldr x13, [x0, #2088]
	ldr x14, [x0, #2096]
	ldr x15, [x0, #2104]
	movz x21, #0, lsl #0
	ldr x2, [x0, #1536]
	adds x8, x8, x2
	ldr x2, [x0, #1544]
	adcs x9, x9, x2
	ldr x2, [x0, #1552]
	adcs x10, x10, x2
	ldr x2, [x0, #1560]
	adcs x11, x11, x2
	ldr x2, [x0, #1568]
	adcs x12, x12, x2
	ldr x2, [x0, #1576]
	adcs x13, x13, x2
	ldr x2, [x0, #1584]
	adcs x14, x14, x2
	ldr x2, [x0, #1592]
	adcs x15, x15, x2
	ldr x2, [x0, #1600]
	adcs x21, x21, x2
	str x8, [x0, #1536]
	str x9, [x0, #1544]
	str x10, [x0, #1552]
	str x11, [x0, #1560]
	str x12, [x0, #1568]
	str x13, [x0, #1576]
	str x14, [x0, #1584]
	str x15, [x0, #1592]
	str x21, [x0, #1600]
	movz x19, #72, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1536]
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
	cbnz x19, 20b
	movz x21, #18, lsl #0
	movz x19, #3, lsl #0
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP512R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP512R1_HCOMB}
	movz x17, #8192, lsl #0
	mul x17, x19, x17
	add x16, x16, x17
	movz x5, #1, lsl #0
	movz x1, #0, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	movz x17, #32, lsl #0
21:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	ldr q24, [x16, #64]
	ldr q25, [x16, #80]
	ldr q26, [x16, #96]
	ldr q27, [x16, #112]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	bit v6.16b, v26.16b, v16.16b
	bit v7.16b, v27.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #128]
	ldr q21, [x16, #144]
	ldr q22, [x16, #160]
	ldr q23, [x16, #176]
	ldr q24, [x16, #192]
	ldr q25, [x16, #208]
	ldr q26, [x16, #224]
	ldr q27, [x16, #240]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	bit v6.16b, v26.16b, v16.16b
	bit v7.16b, v27.16b, v16.16b
	add x16, x16, #256
	sub x17, x17, #1
	cbnz x17, 21b
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	subs x4, x2, x5
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1472]
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1480]
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1488]
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1496]
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1504]
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1512]
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1520]
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1528]
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	ldr x1, [x0, #1344]
	str x1, [x0, #960]
	ldr x1, [x0, #1352]
	str x1, [x0, #968]
	ldr x1, [x0, #1360]
	str x1, [x0, #976]
	ldr x1, [x0, #1368]
	str x1, [x0, #984]
	ldr x1, [x0, #1376]
	str x1, [x0, #992]
	ldr x1, [x0, #1384]
	str x1, [x0, #1000]
	ldr x1, [x0, #1392]
	str x1, [x0, #1008]
	ldr x1, [x0, #1400]
	str x1, [x0, #1016]
	ldr x1, [x0, #1408]
	str x1, [x0, #1024]
	ldr x1, [x0, #1416]
	str x1, [x0, #1032]
	ldr x1, [x0, #1424]
	str x1, [x0, #1040]
	ldr x1, [x0, #1432]
	str x1, [x0, #1048]
	ldr x1, [x0, #1440]
	str x1, [x0, #1056]
	ldr x1, [x0, #1448]
	str x1, [x0, #1064]
	ldr x1, [x0, #1456]
	str x1, [x0, #1072]
	ldr x1, [x0, #1464]
	str x1, [x0, #1080]
	ldr x1, [x0, #1472]
	str x1, [x0, #1088]
	ldr x1, [x0, #1480]
	str x1, [x0, #1096]
	ldr x1, [x0, #1488]
	str x1, [x0, #1104]
	ldr x1, [x0, #1496]
	str x1, [x0, #1112]
	ldr x1, [x0, #1504]
	str x1, [x0, #1120]
	ldr x1, [x0, #1512]
	str x1, [x0, #1128]
	ldr x1, [x0, #1520]
	str x1, [x0, #1136]
	ldr x1, [x0, #1528]
	str x1, [x0, #1144]
	ldr x1, [x0, #1472]
	str x1, [x0, #1152]
	ldr x1, [x0, #1480]
	str x1, [x0, #1160]
	ldr x1, [x0, #1488]
	str x1, [x0, #1168]
	ldr x1, [x0, #1496]
	str x1, [x0, #1176]
	ldr x1, [x0, #1504]
	str x1, [x0, #1184]
	ldr x1, [x0, #1512]
	str x1, [x0, #1192]
	ldr x1, [x0, #1520]
	str x1, [x0, #1200]
	ldr x1, [x0, #1528]
	str x1, [x0, #1208]
	sub x19, x19, #1
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP512R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP512R1_HCOMB}
	movz x17, #8192, lsl #0
	mul x17, x19, x17
	add x16, x16, x17
	movz x5, #1, lsl #0
	movz x1, #0, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	movz x17, #32, lsl #0
22:
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	ldr q24, [x16, #64]
	ldr q25, [x16, #80]
	ldr q26, [x16, #96]
	ldr q27, [x16, #112]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	bit v6.16b, v26.16b, v16.16b
	bit v7.16b, v27.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #128]
	ldr q21, [x16, #144]
	ldr q22, [x16, #160]
	ldr q23, [x16, #176]
	ldr q24, [x16, #192]
	ldr q25, [x16, #208]
	ldr q26, [x16, #224]
	ldr q27, [x16, #240]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	bit v6.16b, v26.16b, v16.16b
	bit v7.16b, v27.16b, v16.16b
	add x16, x16, #256
	sub x17, x17, #1
	cbnz x17, 22b
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	subs x4, x2, x5
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1472]
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1480]
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1488]
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1496]
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1504]
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1512]
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1520]
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1528]
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
23:
24:
	sub x19, x19, #1
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	movz x1, #0, lsl #0
	add x23, x0, #1536
	add x25, x0, #1344
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #1024, lsl #0
	add x23, x0, #1600
	add x25, x0, #1408
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #1536
	add x25, x0, #1536
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1600
	add x25, x0, #1600
	add x24, x0, #1024
	bl {vg_sub8_mod}
	movz x1, #2048, lsl #0
	add x23, x0, #1664
	add x25, x0, #1536
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #3072, lsl #0
	add x23, x0, #1728
	add x25, x0, #1536
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #4096, lsl #0
	add x23, x0, #1792
	add x25, x0, #960
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #5120, lsl #0
	add x23, x0, #1088
	add x25, x0, #1088
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #6144, lsl #0
	add x23, x0, #1152
	add x25, x0, #1152
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #7168, lsl #0
	add x23, x0, #960
	add x25, x0, #1600
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1728
	add x25, x0, #1024
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1792
	add x24, x0, #1728
	bl {vg_sub8_mod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	cbnz x19, 24b
	sub x21, x21, #1
	movz x19, #3, lsl #0
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	movz x1, #0, lsl #0
	add x23, x0, #1536
	add x25, x0, #1344
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #1024, lsl #0
	add x23, x0, #1600
	add x25, x0, #1408
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #1536
	add x25, x0, #1536
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1600
	add x25, x0, #1600
	add x24, x0, #1024
	bl {vg_sub8_mod}
	movz x1, #2048, lsl #0
	add x23, x0, #1664
	add x25, x0, #1536
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #3072, lsl #0
	add x23, x0, #1728
	add x25, x0, #1536
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #4096, lsl #0
	add x23, x0, #1792
	add x25, x0, #960
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #5120, lsl #0
	add x23, x0, #1088
	add x25, x0, #1088
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #6144, lsl #0
	add x23, x0, #1152
	add x25, x0, #1152
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #7168, lsl #0
	add x23, x0, #960
	add x25, x0, #1600
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1728
	add x25, x0, #1024
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1792
	add x24, x0, #1728
	bl {vg_sub8_mod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	add x19, x19, x21, lsl #12
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #1536
	add x25, x0, #1024
	add x24, x0, #1024
	bl {vg_add8_mod}
	add x23, x0, #1600
	add x25, x0, #1536
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1856
	add x25, x0, #1536
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1664
	add x25, x0, #1856
	add x24, x0, #1024
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1152
	add x25, x0, #1856
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1728
	add x25, x0, #960
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1792
	add x25, x0, #960
	add x24, x0, #960
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1536
	add x25, x0, #1792
	add x24, x0, #1792
	bl {vg_add8_mod}
	add x23, x0, #1792
	add x25, x0, #1536
	add x24, x0, #1792
	bl {vg_add8_mod}
	add x23, x0, #1536
	add x25, x0, #1088
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1536
	add x25, x0, #448
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #1536
	bl {vg_add8_mod}
	add x23, x0, #1088
	add x25, x0, #1600
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #960
	add x25, x0, #1792
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #1728
	add x25, x0, #1728
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1728
	add x25, x0, #1792
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1728
	add x24, x0, #1664
	bl {vg_sub8_mod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	cbnz x21, 23b
25:
	sub x19, x19, #1
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	movz x1, #0, lsl #0
	add x23, x0, #1536
	add x25, x0, #1344
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #1024, lsl #0
	add x23, x0, #1600
	add x25, x0, #1408
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #1536
	add x25, x0, #1536
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1600
	add x25, x0, #1600
	add x24, x0, #1024
	bl {vg_sub8_mod}
	movz x1, #2048, lsl #0
	add x23, x0, #1664
	add x25, x0, #1536
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #3072, lsl #0
	add x23, x0, #1728
	add x25, x0, #1536
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #4096, lsl #0
	add x23, x0, #1792
	add x25, x0, #960
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #5120, lsl #0
	add x23, x0, #1088
	add x25, x0, #1088
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #6144, lsl #0
	add x23, x0, #1152
	add x25, x0, #1152
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #7168, lsl #0
	add x23, x0, #960
	add x25, x0, #1600
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1728
	add x25, x0, #1024
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1792
	add x24, x0, #1728
	bl {vg_sub8_mod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	cbnz x19, 25b
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	movz x1, #0, lsl #0
	add x23, x0, #1536
	add x25, x0, #1344
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #1024, lsl #0
	add x23, x0, #1600
	add x25, x0, #1408
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #1536
	add x25, x0, #1536
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1600
	add x25, x0, #1600
	add x24, x0, #1024
	bl {vg_sub8_mod}
	movz x1, #2048, lsl #0
	add x23, x0, #1664
	add x25, x0, #1536
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #3072, lsl #0
	add x23, x0, #1728
	add x25, x0, #1536
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #4096, lsl #0
	add x23, x0, #1792
	add x25, x0, #960
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #5120, lsl #0
	add x23, x0, #1088
	add x25, x0, #1088
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #6144, lsl #0
	add x23, x0, #1152
	add x25, x0, #1152
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #7168, lsl #0
	add x23, x0, #960
	add x25, x0, #1600
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1728
	add x25, x0, #1024
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1792
	add x24, x0, #1728
	bl {vg_sub8_mod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1024
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1088
	add x25, x0, #1088
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1088]
	ldr x2, [x0, #1096]
	orr x1, x1, x2
	ldr x2, [x0, #1104]
	orr x1, x1, x2
	ldr x2, [x0, #1112]
	orr x1, x1, x2
	ldr x2, [x0, #1120]
	orr x1, x1, x2
	ldr x2, [x0, #1128]
	orr x1, x1, x2
	ldr x2, [x0, #1136]
	orr x1, x1, x2
	ldr x2, [x0, #1144]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x3, x7, x7
	ldr x1, [x0, #256]
	ldr x2, [x0, #1024]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1024]
	ldr x1, [x0, #264]
	ldr x2, [x0, #1032]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1032]
	ldr x1, [x0, #272]
	ldr x2, [x0, #1040]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1040]
	ldr x1, [x0, #280]
	ldr x2, [x0, #1048]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1048]
	ldr x1, [x0, #288]
	ldr x2, [x0, #1056]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1056]
	ldr x1, [x0, #296]
	ldr x2, [x0, #1064]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1064]
	ldr x1, [x0, #304]
	ldr x2, [x0, #1072]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #312]
	ldr x2, [x0, #1080]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	sub x4, x7, #1
	eor x3, x3, x4
	movz x1, #46861, lsl #0
	movk x1, #42949, lsl #16
	movk x1, #40873, lsl #32
	movk x1, #55125, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1024]
	orr x1, x1, x2
	str x1, [x0, #1024]
	movz x1, #14714, lsl #0
	movk x1, #53885, lsl #16
	movk x1, #208, lsl #32
	movk x1, #55166, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1032]
	orr x1, x1, x2
	str x1, [x0, #1032]
	movz x1, #32537, lsl #0
	movk x1, #6492, lsl #16
	movk x1, #24277, lsl #32
	movk x1, #20786, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1040]
	orr x1, x1, x2
	str x1, [x0, #1040]
	movz x1, #38845, lsl #0
	movk x1, #25657, lsl #16
	movk x1, #25855, lsl #32
	movk x1, #33458, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1048]
	orr x1, x1, x2
	str x1, [x0, #1048]
	movz x1, #63374, lsl #0
	movk x1, #36812, lsl #16
	movk x1, #25397, lsl #32
	movk x1, #10652, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1056]
	orr x1, x1, x2
	str x1, [x0, #1056]
	movz x1, #11761, lsl #0
	movk x1, #19510, lsl #16
	movk x1, #29260, lsl #32
	movk x1, #13519, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1064]
	orr x1, x1, x2
	str x1, [x0, #1064]
	movz x1, #1016, lsl #0
	movk x1, #52278, lsl #16
	movk x1, #6481, lsl #32
	movk x1, #49195, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1072]
	orr x1, x1, x2
	str x1, [x0, #1072]
	movz x1, #15220, lsl #0
	movk x1, #9238, lsl #16
	movk x1, #25159, lsl #32
	movk x1, #21794, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1080]
	orr x1, x1, x2
	str x1, [x0, #1080]
	umov x30, v29.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_k:
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp512r1_setup}
	ldr x30, [x0, #56]
	movz x19, #64, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #2048]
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
	movz x1, #31, lsl #0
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
21:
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
	cbnz x19, 21b
	movz x19, #36, lsl #0
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2955]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2953]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2951]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2949]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2947]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2945]
	add x2, x2, x4
	ldrb w3, [x16, #2957]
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #2957]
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
23:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2955]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2953]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2951]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2949]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2947]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2945]
	add x2, x2, x4
	ldrb w3, [x16, #2957]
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
24:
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
	cbnz x17, 24b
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #2957]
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
	movz x1, #13737, lsl #0
	movk x1, #2689, lsl #16
	movk x1, #10860, lsl #32
	movk x1, #51409, lsl #48
	str x1, [x0, #832]
	movz x1, #18455, lsl #0
	movk x1, #33576, lsl #16
	movk x1, #11304, lsl #32
	movk x1, #55632, lsl #48
	str x1, [x0, #840]
	movz x1, #60695, lsl #0
	movk x1, #41457, lsl #16
	movk x1, #19415, lsl #32
	movk x1, #62837, lsl #48
	str x1, [x0, #848]
	movz x1, #53701, lsl #0
	movk x1, #11680, lsl #16
	movk x1, #63417, lsl #32
	movk x1, #55404, lsl #48
	str x1, [x0, #856]
	movz x1, #25641, lsl #0
	movk x1, #35379, lsl #16
	movk x1, #34913, lsl #32
	movk x1, #61756, lsl #48
	str x1, [x0, #864]
	movz x1, #46665, lsl #0
	movk x1, #37757, lsl #16
	movk x1, #31057, lsl #32
	movk x1, #39006, lsl #48
	str x1, [x0, #872]
	movz x1, #992, lsl #0
	movk x1, #61271, lsl #16
	movk x1, #20800, lsl #32
	movk x1, #60564, lsl #48
	str x1, [x0, #880]
	movz x1, #59242, lsl #0
	movk x1, #63857, lsl #16
	movk x1, #25955, lsl #32
	movk x1, #37890, lsl #48
	str x1, [x0, #888]
	bl {vg_brainpoolp512r1_verify_add}
	cbnz x19, 23b
	ldr x1, [x0, #960]
	str x1, [x0, #1344]
	ldr x1, [x0, #968]
	str x1, [x0, #1352]
	ldr x1, [x0, #976]
	str x1, [x0, #1360]
	ldr x1, [x0, #984]
	str x1, [x0, #1368]
	ldr x1, [x0, #992]
	str x1, [x0, #1376]
	ldr x1, [x0, #1000]
	str x1, [x0, #1384]
	ldr x1, [x0, #1008]
	str x1, [x0, #1392]
	ldr x1, [x0, #1016]
	str x1, [x0, #1400]
	ldr x1, [x0, #1024]
	str x1, [x0, #1408]
	ldr x1, [x0, #1032]
	str x1, [x0, #1416]
	ldr x1, [x0, #1040]
	str x1, [x0, #1424]
	ldr x1, [x0, #1048]
	str x1, [x0, #1432]
	ldr x1, [x0, #1056]
	str x1, [x0, #1440]
	ldr x1, [x0, #1064]
	str x1, [x0, #1448]
	ldr x1, [x0, #1072]
	str x1, [x0, #1456]
	ldr x1, [x0, #1080]
	str x1, [x0, #1464]
	ldr x1, [x0, #1088]
	str x1, [x0, #1472]
	ldr x1, [x0, #1096]
	str x1, [x0, #1480]
	ldr x1, [x0, #1104]
	str x1, [x0, #1488]
	ldr x1, [x0, #1112]
	str x1, [x0, #1496]
	ldr x1, [x0, #1120]
	str x1, [x0, #1504]
	ldr x1, [x0, #1128]
	str x1, [x0, #1512]
	ldr x1, [x0, #1136]
	str x1, [x0, #1520]
	ldr x1, [x0, #1144]
	str x1, [x0, #1528]
	movz x1, #13737, lsl #0
	movk x1, #2689, lsl #16
	movk x1, #10860, lsl #32
	movk x1, #51409, lsl #48
	str x1, [x0, #832]
	movz x1, #18455, lsl #0
	movk x1, #33576, lsl #16
	movk x1, #11304, lsl #32
	movk x1, #55632, lsl #48
	str x1, [x0, #840]
	movz x1, #60695, lsl #0
	movk x1, #41457, lsl #16
	movk x1, #19415, lsl #32
	movk x1, #62837, lsl #48
	str x1, [x0, #848]
	movz x1, #53701, lsl #0
	movk x1, #11680, lsl #16
	movk x1, #63417, lsl #32
	movk x1, #55404, lsl #48
	str x1, [x0, #856]
	movz x1, #25641, lsl #0
	movk x1, #35379, lsl #16
	movk x1, #34913, lsl #32
	movk x1, #61756, lsl #48
	str x1, [x0, #864]
	movz x1, #46665, lsl #0
	movk x1, #37757, lsl #16
	movk x1, #31057, lsl #32
	movk x1, #39006, lsl #48
	str x1, [x0, #872]
	movz x1, #992, lsl #0
	movk x1, #61271, lsl #16
	movk x1, #20800, lsl #32
	movk x1, #60564, lsl #48
	str x1, [x0, #880]
	movz x1, #59242, lsl #0
	movk x1, #63857, lsl #16
	movk x1, #25955, lsl #32
	movk x1, #37890, lsl #48
	str x1, [x0, #888]
	bl {vg_brainpoolp512r1_verify_add}
	movz x19, #37, lsl #0
25:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2954]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2952]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2950]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2948]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2946]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #2956]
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
26:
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
	cbnz x17, 26b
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #2956]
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
	movz x1, #13737, lsl #0
	movk x1, #2689, lsl #16
	movk x1, #10860, lsl #32
	movk x1, #51409, lsl #48
	str x1, [x0, #832]
	movz x1, #18455, lsl #0
	movk x1, #33576, lsl #16
	movk x1, #11304, lsl #32
	movk x1, #55632, lsl #48
	str x1, [x0, #840]
	movz x1, #60695, lsl #0
	movk x1, #41457, lsl #16
	movk x1, #19415, lsl #32
	movk x1, #62837, lsl #48
	str x1, [x0, #848]
	movz x1, #53701, lsl #0
	movk x1, #11680, lsl #16
	movk x1, #63417, lsl #32
	movk x1, #55404, lsl #48
	str x1, [x0, #856]
	movz x1, #25641, lsl #0
	movk x1, #35379, lsl #16
	movk x1, #34913, lsl #32
	movk x1, #61756, lsl #48
	str x1, [x0, #864]
	movz x1, #46665, lsl #0
	movk x1, #37757, lsl #16
	movk x1, #31057, lsl #32
	movk x1, #39006, lsl #48
	str x1, [x0, #872]
	movz x1, #992, lsl #0
	movk x1, #61271, lsl #16
	movk x1, #20800, lsl #32
	movk x1, #60564, lsl #48
	str x1, [x0, #880]
	movz x1, #59242, lsl #0
	movk x1, #63857, lsl #16
	movk x1, #25955, lsl #32
	movk x1, #37890, lsl #48
	str x1, [x0, #888]
	bl {vg_brainpoolp512r1_verify_add}
	cbnz x19, 25b
	ldr x1, [x0, #64]
	str x1, [x0, #5104]
	ldr x1, [x0, #72]
	str x1, [x0, #5112]
	ldr x1, [x0, #80]
	str x1, [x0, #5120]
	ldr x1, [x0, #88]
	str x1, [x0, #5128]
	ldr x1, [x0, #96]
	str x1, [x0, #5136]
	ldr x1, [x0, #104]
	str x1, [x0, #5144]
	ldr x1, [x0, #112]
	str x1, [x0, #5152]
	ldr x1, [x0, #120]
	str x1, [x0, #5160]
	ldr x1, [x0, #1088]
	str x1, [x0, #5168]
	ldr x1, [x0, #1096]
	str x1, [x0, #5176]
	ldr x1, [x0, #1104]
	str x1, [x0, #5184]
	ldr x1, [x0, #1112]
	str x1, [x0, #5192]
	ldr x1, [x0, #1120]
	str x1, [x0, #5200]
	ldr x1, [x0, #1128]
	str x1, [x0, #5208]
	ldr x1, [x0, #1136]
	str x1, [x0, #5216]
	ldr x1, [x0, #1144]
	str x1, [x0, #5224]
	movz x1, #17927, lsl #0
	movk x1, #2987, lsl #16
	movk x1, #14011, lsl #32
	movk x1, #60822, lsl #48
	str x1, [x0, #5232]
	movz x1, #12208, lsl #0
	movk x1, #25545, lsl #16
	movk x1, #10016, lsl #32
	movk x1, #50565, lsl #48
	str x1, [x0, #5240]
	movz x1, #46531, lsl #0
	movk x1, #61561, lsl #16
	movk x1, #1883, lsl #32
	movk x1, #55929, lsl #48
	str x1, [x0, #5248]
	movz x1, #52814, lsl #0
	movk x1, #24840, lsl #16
	movk x1, #11861, lsl #32
	movk x1, #20564, lsl #48
	str x1, [x0, #5256]
	movz x1, #36563, lsl #0
	movk x1, #45517, lsl #16
	movk x1, #42416, lsl #32
	movk x1, #25230, lsl #48
	str x1, [x0, #5264]
	movz x1, #34839, lsl #0
	movk x1, #15907, lsl #16
	movk x1, #42313, lsl #32
	movk x1, #51647, lsl #48
	str x1, [x0, #5272]
	movz x1, #40824, lsl #0
	movk x1, #38954, lsl #16
	movk x1, #28918, lsl #32
	movk x1, #27597, lsl #48
	str x1, [x0, #5280]
	movz x1, #61133, lsl #0
	movk x1, #27180, lsl #16
	movk x1, #53277, lsl #32
	movk x1, #22380, lsl #48
	str x1, [x0, #5288]
	movz x1, #61381, lsl #0
	movk x1, #32137, lsl #16
	movk x1, #12832, lsl #32
	movk x1, #33691, lsl #48
	str x1, [x0, #5296]
	mov v29.d[0], x30
	bl {vg_inv8}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2240
	add x25, x0, #960
	add x24, x0, #1920
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2304
	add x25, x0, #2240
	add x24, x0, #320
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2304]
	ldr x9, [x0, #2312]
	ldr x10, [x0, #2320]
	ldr x11, [x0, #2328]
	ldr x12, [x0, #2336]
	ldr x13, [x0, #2344]
	ldr x14, [x0, #2352]
	ldr x15, [x0, #2360]
	ldr x2, [x0, #256]
	adds x8, x8, x2
	ldr x2, [x0, #264]
	adcs x9, x9, x2
	ldr x2, [x0, #272]
	adcs x10, x10, x2
	ldr x2, [x0, #280]
	adcs x11, x11, x2
	ldr x2, [x0, #288]
	adcs x12, x12, x2
	ldr x2, [x0, #296]
	adcs x13, x13, x2
	ldr x2, [x0, #304]
	adcs x14, x14, x2
	ldr x2, [x0, #312]
	adcs x15, x15, x2
	adc x21, x7, x7
	ldr x2, [x0, #128]
	subs x1, x8, x2
	ldr x2, [x0, #136]
	sbcs x3, x9, x2
	ldr x2, [x0, #144]
	sbcs x4, x10, x2
	ldr x2, [x0, #152]
	sbcs x5, x11, x2
	ldr x2, [x0, #160]
	sbcs x6, x12, x2
	ldr x2, [x0, #168]
	sbcs x16, x13, x2
	ldr x2, [x0, #176]
	sbcs x17, x14, x2
	ldr x2, [x0, #184]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #2368]
	str x9, [x0, #2376]
	str x10, [x0, #2384]
	str x11, [x0, #2392]
	str x12, [x0, #2400]
	str x13, [x0, #2408]
	str x14, [x0, #2416]
	str x15, [x0, #2424]
	mov v29.d[0], x30
	movz x1, #2432, lsl #0
	movz x2, #2048, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2112]
	ldr x2, [x0, #128]
	subs x16, x1, x2
	ldr x1, [x0, #2120]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #2128]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2136]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2144]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2152]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2160]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2168]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2112]
	ldr x2, [x0, #2120]
	orr x1, x1, x2
	ldr x2, [x0, #2128]
	orr x1, x1, x2
	ldr x2, [x0, #2136]
	orr x1, x1, x2
	ldr x2, [x0, #2144]
	orr x1, x1, x2
	ldr x2, [x0, #2152]
	orr x1, x1, x2
	ldr x2, [x0, #2160]
	orr x1, x1, x2
	ldr x2, [x0, #2168]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2048]
	ldr x2, [x0, #128]
	subs x16, x1, x2
	ldr x1, [x0, #2056]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #2064]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2072]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2080]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2088]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2096]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2104]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2048]
	ldr x2, [x0, #2056]
	orr x1, x1, x2
	ldr x2, [x0, #2064]
	orr x1, x1, x2
	ldr x2, [x0, #2072]
	orr x1, x1, x2
	ldr x2, [x0, #2080]
	orr x1, x1, x2
	ldr x2, [x0, #2088]
	orr x1, x1, x2
	ldr x2, [x0, #2096]
	orr x1, x1, x2
	ldr x2, [x0, #2104]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	orr x1, x1, x2
	ldr x2, [x0, #2384]
	orr x1, x1, x2
	ldr x2, [x0, #2392]
	orr x1, x1, x2
	ldr x2, [x0, #2400]
	orr x1, x1, x2
	ldr x2, [x0, #2408]
	orr x1, x1, x2
	ldr x2, [x0, #2416]
	orr x1, x1, x2
	ldr x2, [x0, #2424]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x1, [x0, #128]
	str x1, [x0, #5104]
	ldr x1, [x0, #136]
	str x1, [x0, #5112]
	ldr x1, [x0, #144]
	str x1, [x0, #5120]
	ldr x1, [x0, #152]
	str x1, [x0, #5128]
	ldr x1, [x0, #160]
	str x1, [x0, #5136]
	ldr x1, [x0, #168]
	str x1, [x0, #5144]
	ldr x1, [x0, #176]
	str x1, [x0, #5152]
	ldr x1, [x0, #184]
	str x1, [x0, #5160]
	ldr x1, [x0, #2432]
	str x1, [x0, #5168]
	ldr x1, [x0, #2440]
	str x1, [x0, #5176]
	ldr x1, [x0, #2448]
	str x1, [x0, #5184]
	ldr x1, [x0, #2456]
	str x1, [x0, #5192]
	ldr x1, [x0, #2464]
	str x1, [x0, #5200]
	ldr x1, [x0, #2472]
	str x1, [x0, #5208]
	ldr x1, [x0, #2480]
	str x1, [x0, #5216]
	ldr x1, [x0, #2488]
	str x1, [x0, #5224]
	movz x1, #23137, lsl #0
	movk x1, #42909, lsl #16
	movk x1, #12716, lsl #32
	movk x1, #13768, lsl #48
	str x1, [x0, #5232]
	movz x1, #13981, lsl #0
	movk x1, #63503, lsl #16
	movk x1, #24776, lsl #32
	movk x1, #29148, lsl #48
	str x1, [x0, #5240]
	movz x1, #6635, lsl #0
	movk x1, #25198, lsl #16
	movk x1, #41306, lsl #32
	movk x1, #53575, lsl #48
	str x1, [x0, #5248]
	movz x1, #16923, lsl #0
	movk x1, #8861, lsl #16
	movk x1, #20688, lsl #32
	movk x1, #9155, lsl #48
	str x1, [x0, #5256]
	movz x1, #15267, lsl #0
	movk x1, #21189, lsl #16
	movk x1, #45852, lsl #32
	movk x1, #34897, lsl #48
	str x1, [x0, #5264]
	movz x1, #8244, lsl #0
	movk x1, #43056, lsl #16
	movk x1, #9212, lsl #32
	movk x1, #34668, lsl #48
	str x1, [x0, #5272]
	movz x1, #21249, lsl #0
	movk x1, #60408, lsl #16
	movk x1, #60423, lsl #32
	movk x1, #11983, lsl #48
	str x1, [x0, #5280]
	movz x1, #59907, lsl #0
	movk x1, #54559, lsl #16
	movk x1, #21418, lsl #32
	movk x1, #11579, lsl #48
	str x1, [x0, #5288]
	movz x1, #28711, lsl #0
	movk x1, #3867, lsl #16
	movk x1, #21535, lsl #32
	movk x1, #44361, lsl #48
	str x1, [x0, #5296]
	mov v29.d[0], x30
	bl {vg_inv8}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2496, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2560, lsl #0
	movz x2, #2112, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2624, lsl #0
	movz x2, #2176, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2688, lsl #0
	movz x2, #2496, lsl #0
	movz x3, #2560, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2688]
	ldr x9, [x0, #2696]
	ldr x10, [x0, #2704]
	ldr x11, [x0, #2712]
	ldr x12, [x0, #2720]
	ldr x13, [x0, #2728]
	ldr x14, [x0, #2736]
	ldr x15, [x0, #2744]
	ldr x2, [x0, #2624]
	adds x8, x8, x2
	ldr x2, [x0, #2632]
	adcs x9, x9, x2
	ldr x2, [x0, #2640]
	adcs x10, x10, x2
	ldr x2, [x0, #2648]
	adcs x11, x11, x2
	ldr x2, [x0, #2656]
	adcs x12, x12, x2
	ldr x2, [x0, #2664]
	adcs x13, x13, x2
	ldr x2, [x0, #2672]
	adcs x14, x14, x2
	ldr x2, [x0, #2680]
	adcs x15, x15, x2
	adc x21, x7, x7
	ldr x2, [x0, #128]
	subs x1, x8, x2
	ldr x2, [x0, #136]
	sbcs x3, x9, x2
	ldr x2, [x0, #144]
	sbcs x4, x10, x2
	ldr x2, [x0, #152]
	sbcs x5, x11, x2
	ldr x2, [x0, #160]
	sbcs x6, x12, x2
	ldr x2, [x0, #168]
	sbcs x16, x13, x2
	ldr x2, [x0, #176]
	sbcs x17, x14, x2
	ldr x2, [x0, #184]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #2688]
	str x9, [x0, #2696]
	str x10, [x0, #2704]
	str x11, [x0, #2712]
	str x12, [x0, #2720]
	str x13, [x0, #2728]
	str x14, [x0, #2736]
	str x15, [x0, #2744]
	mov v29.d[0], x30
	movz x1, #2752, lsl #0
	movz x2, #1920, lsl #0
	movz x3, #2688, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2816, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #320, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2816]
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
	ldr x2, [x0, #2872]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x3, [x0, #2880]
	ldr x1, [x0, #2368]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #56]
	ldr x1, [x0, #2376]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldr x1, [x0, #2384]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldr x1, [x0, #2392]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #2400]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #2408]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #2416]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #2424]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x1, [x0, #2816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #120]
	ldr x1, [x0, #2824]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #112]
	ldr x1, [x0, #2832]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #104]
	ldr x1, [x0, #2840]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #96]
	ldr x1, [x0, #2848]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #88]
	ldr x1, [x0, #2856]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #80]
	ldr x1, [x0, #2864]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #72]
	ldr x1, [x0, #2872]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #64]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ret
	.p2align 6

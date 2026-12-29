// The functions of `src/internal/vg_brainpoolp384r1_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_comb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v29.d[1], x30
	movz x1, #22204, lsl #0
	movk x1, #34724, lsl #16
	movk x1, #64961, lsl #32
	movk x1, #30432, lsl #48
	str x1, [x0, #1168]
	movz x1, #11191, lsl #0
	movk x1, #27824, lsl #16
	movk x1, #29841, lsl #32
	movk x1, #21696, lsl #48
	str x1, [x0, #1176]
	movz x1, #51223, lsl #0
	movk x1, #44819, lsl #16
	movk x1, #44858, lsl #32
	movk x1, #37715, lsl #48
	str x1, [x0, #1184]
	movz x1, #34183, lsl #0
	movk x1, #9832, lsl #16
	movk x1, #56596, lsl #32
	movk x1, #210, lsl #48
	str x1, [x0, #1192]
	movz x1, #7283, lsl #0
	movk x1, #976, lsl #16
	movk x1, #30288, lsl #32
	movk x1, #64965, lsl #48
	str x1, [x0, #1200]
	movz x1, #23271, lsl #0
	movk x1, #26152, lsl #16
	movk x1, #27887, lsl #32
	movk x1, #36374, lsl #48
	str x1, [x0, #1208]
	movz x1, #164, lsl #0
	str x1, [x0, #1216]
	ldr x8, [x0, #1552]
	ldr x9, [x0, #1560]
	ldr x10, [x0, #1568]
	ldr x11, [x0, #1576]
	ldr x12, [x0, #1584]
	ldr x13, [x0, #1592]
	movz x14, #0, lsl #0
	ldr x2, [x0, #1168]
	adds x8, x8, x2
	ldr x2, [x0, #1176]
	adcs x9, x9, x2
	ldr x2, [x0, #1184]
	adcs x10, x10, x2
	ldr x2, [x0, #1192]
	adcs x11, x11, x2
	ldr x2, [x0, #1200]
	adcs x12, x12, x2
	ldr x2, [x0, #1208]
	adcs x13, x13, x2
	ldr x2, [x0, #1216]
	adcs x14, x14, x2
	str x8, [x0, #1168]
	str x9, [x0, #1176]
	str x10, [x0, #1184]
	str x11, [x0, #1192]
	str x12, [x0, #1200]
	str x13, [x0, #1208]
	str x14, [x0, #1216]
	movz x19, #56, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1168]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #2224]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #2225]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #2226]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #2227]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #2228]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #2229]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #2230]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #2231]
	cbnz x19, 20b
	movz x21, #13, lsl #0
	movz x19, #3, lsl #0
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP384R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP384R1_HCOMB}
	movz x17, #6144, lsl #0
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
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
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
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #96]
	ldr q21, [x16, #112]
	ldr q22, [x16, #128]
	ldr q23, [x16, #144]
	ldr q24, [x16, #160]
	ldr q25, [x16, #176]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	add x16, x16, #192
	sub x17, x17, #1
	cbnz x17, 21b
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	subs x4, x2, x5
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1120]
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1128]
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1136]
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1144]
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1152]
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1160]
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	ldr x1, [x0, #1024]
	str x1, [x0, #736]
	ldr x1, [x0, #1032]
	str x1, [x0, #744]
	ldr x1, [x0, #1040]
	str x1, [x0, #752]
	ldr x1, [x0, #1048]
	str x1, [x0, #760]
	ldr x1, [x0, #1056]
	str x1, [x0, #768]
	ldr x1, [x0, #1064]
	str x1, [x0, #776]
	ldr x1, [x0, #1072]
	str x1, [x0, #784]
	ldr x1, [x0, #1080]
	str x1, [x0, #792]
	ldr x1, [x0, #1088]
	str x1, [x0, #800]
	ldr x1, [x0, #1096]
	str x1, [x0, #808]
	ldr x1, [x0, #1104]
	str x1, [x0, #816]
	ldr x1, [x0, #1112]
	str x1, [x0, #824]
	ldr x1, [x0, #1120]
	str x1, [x0, #832]
	ldr x1, [x0, #1128]
	str x1, [x0, #840]
	ldr x1, [x0, #1136]
	str x1, [x0, #848]
	ldr x1, [x0, #1144]
	str x1, [x0, #856]
	ldr x1, [x0, #1152]
	str x1, [x0, #864]
	ldr x1, [x0, #1160]
	str x1, [x0, #872]
	ldr x1, [x0, #1120]
	str x1, [x0, #880]
	ldr x1, [x0, #1128]
	str x1, [x0, #888]
	ldr x1, [x0, #1136]
	str x1, [x0, #896]
	ldr x1, [x0, #1144]
	str x1, [x0, #904]
	ldr x1, [x0, #1152]
	str x1, [x0, #912]
	ldr x1, [x0, #1160]
	str x1, [x0, #920]
	sub x19, x19, #1
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	lsr x3, x3, #58
	eor x2, x2, x3
	add x2, x2, #1
	movz x7, #0, lsl #0
	adrp x16, {VG_BRAINPOOLP384R1_HCOMB}
	add x16, x16, {VG_BRAINPOOLP384R1_HCOMB}
	movz x17, #6144, lsl #0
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
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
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
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	add v17.2d, v17.2d, v28.2d
	cmeq v16.2d, v17.2d, v19.2d
	ldr q20, [x16, #96]
	ldr q21, [x16, #112]
	ldr q22, [x16, #128]
	ldr q23, [x16, #144]
	ldr q24, [x16, #160]
	ldr q25, [x16, #176]
	bit v0.16b, v20.16b, v16.16b
	bit v1.16b, v21.16b, v16.16b
	bit v2.16b, v22.16b, v16.16b
	bit v3.16b, v23.16b, v16.16b
	bit v4.16b, v24.16b, v16.16b
	bit v5.16b, v25.16b, v16.16b
	add x16, x16, #192
	sub x17, x17, #1
	cbnz x17, 22b
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	subs x4, x2, x5
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1120]
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1128]
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1136]
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1144]
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1152]
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	csel x6, x6, x7, hs
	str x6, [x0, #1160]
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
23:
24:
	sub x19, x19, #1
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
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
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #1168
	add x22, x0, #1024
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #768, lsl #0
	add x21, x0, #1216
	add x22, x0, #1072
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #1168
	add x22, x0, #1168
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1216
	add x22, x0, #1216
	add x23, x0, #784
	bl {vg_sub6_mod}
	movz x1, #1536, lsl #0
	add x21, x0, #1264
	add x22, x0, #1168
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #2304, lsl #0
	add x21, x0, #1312
	add x22, x0, #1168
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3072, lsl #0
	add x21, x0, #1360
	add x22, x0, #736
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3840, lsl #0
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #4608, lsl #0
	add x21, x0, #880
	add x22, x0, #880
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #5376, lsl #0
	add x21, x0, #736
	add x22, x0, #1216
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1360
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1216
	add x23, x0, #1360
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1312
	add x22, x0, #784
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #1360
	add x23, x0, #1312
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	cbnz x19, 24b
	sub x21, x21, #1
	movz x19, #3, lsl #0
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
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
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #1168
	add x22, x0, #1024
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #768, lsl #0
	add x21, x0, #1216
	add x22, x0, #1072
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #1168
	add x22, x0, #1168
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1216
	add x22, x0, #1216
	add x23, x0, #784
	bl {vg_sub6_mod}
	movz x1, #1536, lsl #0
	add x21, x0, #1264
	add x22, x0, #1168
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #2304, lsl #0
	add x21, x0, #1312
	add x22, x0, #1168
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3072, lsl #0
	add x21, x0, #1360
	add x22, x0, #736
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3840, lsl #0
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #4608, lsl #0
	add x21, x0, #880
	add x22, x0, #880
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #5376, lsl #0
	add x21, x0, #736
	add x22, x0, #1216
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1360
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1216
	add x23, x0, #1360
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1312
	add x22, x0, #784
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #1360
	add x23, x0, #1312
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	add x19, x19, x21, lsl #12
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1168
	add x22, x0, #784
	add x23, x0, #784
	bl {vg_add6_mod}
	add x21, x0, #1216
	add x22, x0, #1168
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1408
	add x22, x0, #1168
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1264
	add x22, x0, #1408
	add x23, x0, #784
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #880
	add x22, x0, #1408
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1312
	add x22, x0, #736
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1360
	add x22, x0, #736
	add x23, x0, #736
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1168
	add x22, x0, #1360
	add x23, x0, #1360
	bl {vg_add6_mod}
	add x21, x0, #1360
	add x22, x0, #1168
	add x23, x0, #1360
	bl {vg_add6_mod}
	add x21, x0, #1168
	add x22, x0, #832
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1168
	add x22, x0, #352
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1360
	add x22, x0, #1360
	add x23, x0, #1168
	bl {vg_add6_mod}
	add x21, x0, #832
	add x22, x0, #1216
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #736
	add x22, x0, #1360
	add x23, x0, #1360
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #1312
	add x22, x0, #1312
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1312
	add x22, x0, #1360
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #1312
	add x23, x0, #1264
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	cbnz x21, 23b
25:
	sub x19, x19, #1
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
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
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #1168
	add x22, x0, #1024
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #768, lsl #0
	add x21, x0, #1216
	add x22, x0, #1072
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #1168
	add x22, x0, #1168
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1216
	add x22, x0, #1216
	add x23, x0, #784
	bl {vg_sub6_mod}
	movz x1, #1536, lsl #0
	add x21, x0, #1264
	add x22, x0, #1168
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #2304, lsl #0
	add x21, x0, #1312
	add x22, x0, #1168
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3072, lsl #0
	add x21, x0, #1360
	add x22, x0, #736
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3840, lsl #0
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #4608, lsl #0
	add x21, x0, #880
	add x22, x0, #880
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #5376, lsl #0
	add x21, x0, #736
	add x22, x0, #1216
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1360
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1216
	add x23, x0, #1360
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1312
	add x22, x0, #784
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #1360
	add x23, x0, #1312
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	cbnz x19, 25b
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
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
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #1168
	add x22, x0, #1024
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #768, lsl #0
	add x21, x0, #1216
	add x22, x0, #1072
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #1168
	add x22, x0, #1168
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1216
	add x22, x0, #1216
	add x23, x0, #784
	bl {vg_sub6_mod}
	movz x1, #1536, lsl #0
	add x21, x0, #1264
	add x22, x0, #1168
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #2304, lsl #0
	add x21, x0, #1312
	add x22, x0, #1168
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3072, lsl #0
	add x21, x0, #1360
	add x22, x0, #736
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3840, lsl #0
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #4608, lsl #0
	add x21, x0, #880
	add x22, x0, #880
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #5376, lsl #0
	add x21, x0, #736
	add x22, x0, #1216
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1360
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1216
	add x23, x0, #1360
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1312
	add x22, x0, #784
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #1360
	add x23, x0, #1312
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #784
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #832]
	ldr x2, [x0, #840]
	orr x1, x1, x2
	ldr x2, [x0, #848]
	orr x1, x1, x2
	ldr x2, [x0, #856]
	orr x1, x1, x2
	ldr x2, [x0, #864]
	orr x1, x1, x2
	ldr x2, [x0, #872]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x3, x7, x7
	ldr x1, [x0, #208]
	ldr x2, [x0, #784]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #784]
	ldr x1, [x0, #216]
	ldr x2, [x0, #792]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #792]
	ldr x1, [x0, #224]
	ldr x2, [x0, #800]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #800]
	ldr x1, [x0, #232]
	ldr x2, [x0, #808]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #808]
	ldr x1, [x0, #240]
	ldr x2, [x0, #816]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #816]
	ldr x1, [x0, #248]
	ldr x2, [x0, #824]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #824]
	sub x4, x7, #1
	eor x3, x3, x4
	movz x1, #5037, lsl #0
	movk x1, #52984, lsl #16
	movk x1, #65516, lsl #32
	movk x1, #30904, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #784]
	orr x1, x1, x2
	str x1, [x0, #784]
	movz x1, #58766, lsl #0
	movk x1, #28642, lsl #16
	movk x1, #22742, lsl #32
	movk x1, #21292, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #792]
	orr x1, x1, x2
	str x1, [x0, #792]
	movz x1, #61148, lsl #0
	movk x1, #32840, lsl #16
	movk x1, #9702, lsl #32
	movk x1, #60750, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #800]
	orr x1, x1, x2
	str x1, [x0, #800]
	movz x1, #43339, lsl #0
	movk x1, #4779, lsl #16
	movk x1, #36598, lsl #32
	movk x1, #60112, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #808]
	orr x1, x1, x2
	str x1, [x0, #808]
	movz x1, #48672, lsl #0
	movk x1, #44825, lsl #16
	movk x1, #36993, lsl #32
	movk x1, #61602, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #816]
	orr x1, x1, x2
	str x1, [x0, #816]
	movz x1, #37591, lsl #0
	movk x1, #23751, lsl #16
	movk x1, #57725, lsl #32
	movk x1, #29510, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #824]
	orr x1, x1, x2
	str x1, [x0, #824]
	umov x30, v29.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

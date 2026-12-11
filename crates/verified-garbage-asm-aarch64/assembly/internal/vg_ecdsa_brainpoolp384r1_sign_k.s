// The functions of `src/internal/vg_ecdsa_brainpoolp384r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp384r1_sign_k:
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp384r1_setup}
	ldr x30, [x0, #56]
	movz x19, #48, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1552]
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
	movz x1, #52557, lsl #0
	movk x1, #35709, lsl #16
	movk x1, #59134, lsl #32
	movk x1, #57915, lsl #48
	str x1, [x0, #1168]
	movz x1, #7799, lsl #0
	movk x1, #19008, lsl #16
	movk x1, #42152, lsl #32
	movk x1, #6242, lsl #48
	str x1, [x0, #1176]
	movz x1, #60716, lsl #0
	movk x1, #43517, lsl #16
	movk x1, #51401, lsl #32
	movk x1, #28788, lsl #48
	str x1, [x0, #1184]
	movz x1, #54438, lsl #0
	movk x1, #2389, lsl #16
	movk x1, #18299, lsl #32
	movk x1, #30056, lsl #48
	str x1, [x0, #1192]
	movz x1, #57104, lsl #0
	movk x1, #55180, lsl #16
	movk x1, #18496, lsl #32
	movk x1, #63569, lsl #48
	str x1, [x0, #1200]
	movz x1, #51563, lsl #0
	movk x1, #44643, lsl #16
	movk x1, #28862, lsl #32
	movk x1, #47523, lsl #48
	str x1, [x0, #1208]
	movz x1, #127, lsl #0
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
21:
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
	cbnz x19, 21b
	movz x19, #27, lsl #0
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2235]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2233]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2231]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2229]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2227]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2225]
	add x2, x2, x4
	ldrb w3, [x16, #2237]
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #2237]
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
23:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2235]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2233]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2231]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2229]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2227]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2225]
	add x2, x2, x4
	ldrb w3, [x16, #2237]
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
24:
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
	cbnz x17, 24b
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #2237]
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
	movz x1, #47092, lsl #0
	movk x1, #53586, lsl #16
	movk x1, #63914, lsl #32
	movk x1, #54730, lsl #48
	str x1, [x0, #640]
	movz x1, #5431, lsl #0
	movk x1, #53489, lsl #16
	movk x1, #16430, lsl #32
	movk x1, #62905, lsl #48
	str x1, [x0, #648]
	movz x1, #15210, lsl #0
	movk x1, #26029, lsl #16
	movk x1, #10802, lsl #32
	movk x1, #22123, lsl #48
	str x1, [x0, #656]
	movz x1, #42454, lsl #0
	movk x1, #3603, lsl #16
	movk x1, #14190, lsl #32
	movk x1, #12436, lsl #48
	str x1, [x0, #664]
	movz x1, #11832, lsl #0
	movk x1, #9345, lsl #16
	movk x1, #37895, lsl #32
	movk x1, #29244, lsl #48
	str x1, [x0, #672]
	movz x1, #9942, lsl #0
	movk x1, #5531, lsl #16
	movk x1, #20078, lsl #32
	movk x1, #17152, lsl #48
	str x1, [x0, #680]
	bl {vg_brainpoolp384r1_verify_add}
	cbnz x19, 23b
	ldr x1, [x0, #736]
	str x1, [x0, #1024]
	ldr x1, [x0, #744]
	str x1, [x0, #1032]
	ldr x1, [x0, #752]
	str x1, [x0, #1040]
	ldr x1, [x0, #760]
	str x1, [x0, #1048]
	ldr x1, [x0, #768]
	str x1, [x0, #1056]
	ldr x1, [x0, #776]
	str x1, [x0, #1064]
	ldr x1, [x0, #784]
	str x1, [x0, #1072]
	ldr x1, [x0, #792]
	str x1, [x0, #1080]
	ldr x1, [x0, #800]
	str x1, [x0, #1088]
	ldr x1, [x0, #808]
	str x1, [x0, #1096]
	ldr x1, [x0, #816]
	str x1, [x0, #1104]
	ldr x1, [x0, #824]
	str x1, [x0, #1112]
	ldr x1, [x0, #832]
	str x1, [x0, #1120]
	ldr x1, [x0, #840]
	str x1, [x0, #1128]
	ldr x1, [x0, #848]
	str x1, [x0, #1136]
	ldr x1, [x0, #856]
	str x1, [x0, #1144]
	ldr x1, [x0, #864]
	str x1, [x0, #1152]
	ldr x1, [x0, #872]
	str x1, [x0, #1160]
	movz x1, #47092, lsl #0
	movk x1, #53586, lsl #16
	movk x1, #63914, lsl #32
	movk x1, #54730, lsl #48
	str x1, [x0, #640]
	movz x1, #5431, lsl #0
	movk x1, #53489, lsl #16
	movk x1, #16430, lsl #32
	movk x1, #62905, lsl #48
	str x1, [x0, #648]
	movz x1, #15210, lsl #0
	movk x1, #26029, lsl #16
	movk x1, #10802, lsl #32
	movk x1, #22123, lsl #48
	str x1, [x0, #656]
	movz x1, #42454, lsl #0
	movk x1, #3603, lsl #16
	movk x1, #14190, lsl #32
	movk x1, #12436, lsl #48
	str x1, [x0, #664]
	movz x1, #11832, lsl #0
	movk x1, #9345, lsl #16
	movk x1, #37895, lsl #32
	movk x1, #29244, lsl #48
	str x1, [x0, #672]
	movz x1, #9942, lsl #0
	movk x1, #5531, lsl #16
	movk x1, #20078, lsl #32
	movk x1, #17152, lsl #48
	str x1, [x0, #680]
	bl {vg_brainpoolp384r1_verify_add}
	movz x19, #28, lsl #0
25:
	sub x19, x19, #1
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2234]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2232]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2230]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2228]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2226]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2236]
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
26:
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
	cbnz x17, 26b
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
	movz x16, #14, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	ldrb w3, [x16, #2236]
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
	movz x1, #47092, lsl #0
	movk x1, #53586, lsl #16
	movk x1, #63914, lsl #32
	movk x1, #54730, lsl #48
	str x1, [x0, #640]
	movz x1, #5431, lsl #0
	movk x1, #53489, lsl #16
	movk x1, #16430, lsl #32
	movk x1, #62905, lsl #48
	str x1, [x0, #648]
	movz x1, #15210, lsl #0
	movk x1, #26029, lsl #16
	movk x1, #10802, lsl #32
	movk x1, #22123, lsl #48
	str x1, [x0, #656]
	movz x1, #42454, lsl #0
	movk x1, #3603, lsl #16
	movk x1, #14190, lsl #32
	movk x1, #12436, lsl #48
	str x1, [x0, #664]
	movz x1, #11832, lsl #0
	movk x1, #9345, lsl #16
	movk x1, #37895, lsl #32
	movk x1, #29244, lsl #48
	str x1, [x0, #672]
	movz x1, #9942, lsl #0
	movk x1, #5531, lsl #16
	movk x1, #20078, lsl #32
	movk x1, #17152, lsl #48
	str x1, [x0, #680]
	bl {vg_brainpoolp384r1_verify_add}
	cbnz x19, 25b
	ldr x1, [x0, #64]
	str x1, [x0, #3816]
	ldr x1, [x0, #72]
	str x1, [x0, #3824]
	ldr x1, [x0, #80]
	str x1, [x0, #3832]
	ldr x1, [x0, #88]
	str x1, [x0, #3840]
	ldr x1, [x0, #96]
	str x1, [x0, #3848]
	ldr x1, [x0, #104]
	str x1, [x0, #3856]
	ldr x1, [x0, #832]
	str x1, [x0, #3864]
	ldr x1, [x0, #840]
	str x1, [x0, #3872]
	ldr x1, [x0, #848]
	str x1, [x0, #3880]
	ldr x1, [x0, #856]
	str x1, [x0, #3888]
	ldr x1, [x0, #864]
	str x1, [x0, #3896]
	ldr x1, [x0, #872]
	str x1, [x0, #3904]
	movz x1, #1411, lsl #0
	movk x1, #4350, lsl #16
	movk x1, #24978, lsl #32
	movk x1, #63452, lsl #48
	str x1, [x0, #3912]
	movz x1, #14475, lsl #0
	movk x1, #11817, lsl #16
	movk x1, #60883, lsl #32
	movk x1, #24039, lsl #48
	str x1, [x0, #3920]
	movz x1, #29515, lsl #0
	movk x1, #57326, lsl #16
	movk x1, #55026, lsl #32
	movk x1, #33180, lsl #48
	str x1, [x0, #3928]
	movz x1, #22989, lsl #0
	movk x1, #30919, lsl #16
	movk x1, #58461, lsl #32
	movk x1, #45722, lsl #48
	str x1, [x0, #3936]
	movz x1, #49877, lsl #0
	movk x1, #12429, lsl #16
	movk x1, #33311, lsl #32
	movk x1, #10194, lsl #48
	str x1, [x0, #3944]
	movz x1, #12245, lsl #0
	movk x1, #31483, lsl #16
	movk x1, #23915, lsl #32
	movk x1, #7238, lsl #48
	str x1, [x0, #3952]
	movz x1, #51237, lsl #0
	movk x1, #60062, lsl #16
	movk x1, #43372, lsl #32
	movk x1, #39534, lsl #48
	str x1, [x0, #3960]
	mov v29.d[0], x30
	bl {vg_inv6}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1696
	add x22, x0, #736
	add x23, x0, #1456
	bl {vg_brainpoolp384r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1744
	add x22, x0, #1696
	add x23, x0, #256
	bl {vg_brainpoolp384r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1744]
	ldr x9, [x0, #1752]
	ldr x10, [x0, #1760]
	ldr x11, [x0, #1768]
	ldr x12, [x0, #1776]
	ldr x13, [x0, #1784]
	ldr x2, [x0, #208]
	adds x8, x8, x2
	ldr x2, [x0, #216]
	adcs x9, x9, x2
	ldr x2, [x0, #224]
	adcs x10, x10, x2
	ldr x2, [x0, #232]
	adcs x11, x11, x2
	ldr x2, [x0, #240]
	adcs x12, x12, x2
	ldr x2, [x0, #248]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #112]
	subs x1, x8, x2
	ldr x2, [x0, #120]
	sbcs x3, x9, x2
	ldr x2, [x0, #128]
	sbcs x4, x10, x2
	ldr x2, [x0, #136]
	sbcs x5, x11, x2
	ldr x2, [x0, #144]
	sbcs x6, x12, x2
	ldr x2, [x0, #152]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	mov v29.d[0], x30
	movz x1, #1840, lsl #0
	movz x2, #1552, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1600]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1608]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1616]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1624]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1632]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1640]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1600]
	ldr x2, [x0, #1608]
	orr x1, x1, x2
	ldr x2, [x0, #1616]
	orr x1, x1, x2
	ldr x2, [x0, #1624]
	orr x1, x1, x2
	ldr x2, [x0, #1632]
	orr x1, x1, x2
	ldr x2, [x0, #1640]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1560]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1568]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1576]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1584]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1592]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #1560]
	orr x1, x1, x2
	ldr x2, [x0, #1568]
	orr x1, x1, x2
	ldr x2, [x0, #1576]
	orr x1, x1, x2
	ldr x2, [x0, #1584]
	orr x1, x1, x2
	ldr x2, [x0, #1592]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1792]
	ldr x2, [x0, #1800]
	orr x1, x1, x2
	ldr x2, [x0, #1808]
	orr x1, x1, x2
	ldr x2, [x0, #1816]
	orr x1, x1, x2
	ldr x2, [x0, #1824]
	orr x1, x1, x2
	ldr x2, [x0, #1832]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #112]
	str x1, [x0, #3816]
	ldr x1, [x0, #120]
	str x1, [x0, #3824]
	ldr x1, [x0, #128]
	str x1, [x0, #3832]
	ldr x1, [x0, #136]
	str x1, [x0, #3840]
	ldr x1, [x0, #144]
	str x1, [x0, #3848]
	ldr x1, [x0, #152]
	str x1, [x0, #3856]
	ldr x1, [x0, #1840]
	str x1, [x0, #3864]
	ldr x1, [x0, #1848]
	str x1, [x0, #3872]
	ldr x1, [x0, #1856]
	str x1, [x0, #3880]
	ldr x1, [x0, #1864]
	str x1, [x0, #3888]
	ldr x1, [x0, #1872]
	str x1, [x0, #3896]
	ldr x1, [x0, #1880]
	str x1, [x0, #3904]
	movz x1, #15548, lsl #0
	movk x1, #1812, lsl #16
	movk x1, #52619, lsl #32
	movk x1, #17915, lsl #48
	str x1, [x0, #3912]
	movz x1, #27909, lsl #0
	movk x1, #36993, lsl #16
	movk x1, #34363, lsl #32
	movk x1, #1856, lsl #48
	str x1, [x0, #3920]
	movz x1, #271, lsl #0
	movk x1, #32264, lsl #16
	movk x1, #665, lsl #32
	movk x1, #19908, lsl #48
	str x1, [x0, #3928]
	movz x1, #52452, lsl #0
	movk x1, #39863, lsl #16
	movk x1, #14003, lsl #32
	movk x1, #42884, lsl #48
	str x1, [x0, #3936]
	movz x1, #14629, lsl #0
	movk x1, #37464, lsl #16
	movk x1, #23889, lsl #32
	movk x1, #17818, lsl #48
	str x1, [x0, #3944]
	movz x1, #6957, lsl #0
	movk x1, #65374, lsl #16
	movk x1, #3314, lsl #32
	movk x1, #33775, lsl #48
	str x1, [x0, #3952]
	movz x1, #48019, lsl #0
	movk x1, #23733, lsl #16
	movk x1, #56618, lsl #32
	movk x1, #23806, lsl #48
	str x1, [x0, #3960]
	mov v29.d[0], x30
	bl {vg_inv6}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1888, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1600, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1984, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #1888, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2032]
	ldr x9, [x0, #2040]
	ldr x10, [x0, #2048]
	ldr x11, [x0, #2056]
	ldr x12, [x0, #2064]
	ldr x13, [x0, #2072]
	ldr x2, [x0, #1984]
	adds x8, x8, x2
	ldr x2, [x0, #1992]
	adcs x9, x9, x2
	ldr x2, [x0, #2000]
	adcs x10, x10, x2
	ldr x2, [x0, #2008]
	adcs x11, x11, x2
	ldr x2, [x0, #2016]
	adcs x12, x12, x2
	ldr x2, [x0, #2024]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #112]
	subs x1, x8, x2
	ldr x2, [x0, #120]
	sbcs x3, x9, x2
	ldr x2, [x0, #128]
	sbcs x4, x10, x2
	ldr x2, [x0, #136]
	sbcs x5, x11, x2
	ldr x2, [x0, #144]
	sbcs x6, x12, x2
	ldr x2, [x0, #152]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #2032]
	str x9, [x0, #2040]
	str x10, [x0, #2048]
	str x11, [x0, #2056]
	str x12, [x0, #2064]
	str x13, [x0, #2072]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #1456, lsl #0
	movz x3, #2032, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2128, lsl #0
	movz x2, #2080, lsl #0
	movz x3, #256, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2128]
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
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x3, [x0, #2176]
	ldr x1, [x0, #1792]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldr x1, [x0, #1800]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1808]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #1816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #1824]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #1832]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x1, [x0, #2128]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #88]
	ldr x1, [x0, #2136]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #80]
	ldr x1, [x0, #2144]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #72]
	ldr x1, [x0, #2152]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #64]
	ldr x1, [x0, #2160]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #56]
	ldr x1, [x0, #2168]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ret
	.p2align 6

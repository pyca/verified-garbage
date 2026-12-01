// The functions of `src/internal/vg_brainpoolp320r1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul:
	str x19, [x0, #2184]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
20:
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
	cbnz x19, 20b
	ldr x1, [x0, #624]
	str x1, [x0, #1224]
	ldr x1, [x0, #632]
	str x1, [x0, #1232]
	ldr x1, [x0, #640]
	str x1, [x0, #1240]
	ldr x1, [x0, #648]
	str x1, [x0, #1248]
	ldr x1, [x0, #656]
	str x1, [x0, #1256]
	ldr x1, [x0, #664]
	str x1, [x0, #1264]
	ldr x1, [x0, #672]
	str x1, [x0, #1272]
	ldr x1, [x0, #680]
	str x1, [x0, #1280]
	ldr x1, [x0, #688]
	str x1, [x0, #1288]
	ldr x1, [x0, #696]
	str x1, [x0, #1296]
	ldr x1, [x0, #184]
	str x1, [x0, #624]
	ldr x1, [x0, #192]
	str x1, [x0, #632]
	ldr x1, [x0, #200]
	str x1, [x0, #640]
	ldr x1, [x0, #208]
	str x1, [x0, #648]
	ldr x1, [x0, #216]
	str x1, [x0, #656]
	ldr x1, [x0, #264]
	str x1, [x0, #664]
	ldr x1, [x0, #272]
	str x1, [x0, #672]
	ldr x1, [x0, #280]
	str x1, [x0, #680]
	ldr x1, [x0, #288]
	str x1, [x0, #688]
	ldr x1, [x0, #296]
	str x1, [x0, #696]
	ldr x1, [x0, #184]
	str x1, [x0, #704]
	ldr x1, [x0, #192]
	str x1, [x0, #712]
	ldr x1, [x0, #200]
	str x1, [x0, #720]
	ldr x1, [x0, #208]
	str x1, [x0, #728]
	ldr x1, [x0, #216]
	str x1, [x0, #736]
	movz x19, #320, lsl #0
21:
	sub x19, x19, #1
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #984
	add x22, x0, #624
	add x23, x0, #624
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1024
	add x22, x0, #664
	add x23, x0, #664
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1064
	add x22, x0, #704
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #624]
	ldr x9, [x0, #632]
	ldr x10, [x0, #640]
	ldr x11, [x0, #648]
	ldr x12, [x0, #656]
	ldr x2, [x0, #664]
	adds x8, x8, x2
	ldr x2, [x0, #672]
	adcs x9, x9, x2
	ldr x2, [x0, #680]
	adcs x10, x10, x2
	ldr x2, [x0, #688]
	adcs x11, x11, x2
	ldr x2, [x0, #696]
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
	str x8, [x0, #1104]
	str x9, [x0, #1112]
	str x10, [x0, #1120]
	str x11, [x0, #1128]
	str x12, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x8, [x0, #624]
	ldr x9, [x0, #632]
	ldr x10, [x0, #640]
	ldr x11, [x0, #648]
	ldr x12, [x0, #656]
	ldr x2, [x0, #664]
	adds x8, x8, x2
	ldr x2, [x0, #672]
	adcs x9, x9, x2
	ldr x2, [x0, #680]
	adcs x10, x10, x2
	ldr x2, [x0, #688]
	adcs x11, x11, x2
	ldr x2, [x0, #696]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	add x21, x0, #1104
	add x22, x0, #1104
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #1024]
	adds x8, x8, x2
	ldr x2, [x0, #1032]
	adcs x9, x9, x2
	ldr x2, [x0, #1040]
	adcs x10, x10, x2
	ldr x2, [x0, #1048]
	adcs x11, x11, x2
	ldr x2, [x0, #1056]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1104]
	ldr x9, [x0, #1112]
	ldr x10, [x0, #1120]
	ldr x11, [x0, #1128]
	ldr x12, [x0, #1136]
	ldr x2, [x0, #1144]
	subs x8, x8, x2
	ldr x2, [x0, #1152]
	sbcs x9, x9, x2
	ldr x2, [x0, #1160]
	sbcs x10, x10, x2
	ldr x2, [x0, #1168]
	sbcs x11, x11, x2
	ldr x2, [x0, #1176]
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
	str x8, [x0, #1104]
	str x9, [x0, #1112]
	str x10, [x0, #1120]
	str x11, [x0, #1128]
	str x12, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x8, [x0, #624]
	ldr x9, [x0, #632]
	ldr x10, [x0, #640]
	ldr x11, [x0, #648]
	ldr x12, [x0, #656]
	ldr x2, [x0, #704]
	adds x8, x8, x2
	ldr x2, [x0, #712]
	adcs x9, x9, x2
	ldr x2, [x0, #720]
	adcs x10, x10, x2
	ldr x2, [x0, #728]
	adcs x11, x11, x2
	ldr x2, [x0, #736]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #624]
	ldr x9, [x0, #632]
	ldr x10, [x0, #640]
	ldr x11, [x0, #648]
	ldr x12, [x0, #656]
	ldr x2, [x0, #704]
	adds x8, x8, x2
	ldr x2, [x0, #712]
	adcs x9, x9, x2
	ldr x2, [x0, #720]
	adcs x10, x10, x2
	ldr x2, [x0, #728]
	adcs x11, x11, x2
	ldr x2, [x0, #736]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #1184
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1144]
	ldr x9, [x0, #1152]
	ldr x10, [x0, #1160]
	ldr x11, [x0, #1168]
	ldr x12, [x0, #1176]
	ldr x2, [x0, #1184]
	subs x8, x8, x2
	ldr x2, [x0, #1192]
	sbcs x9, x9, x2
	ldr x2, [x0, #1200]
	sbcs x10, x10, x2
	ldr x2, [x0, #1208]
	sbcs x11, x11, x2
	ldr x2, [x0, #1216]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #664]
	ldr x9, [x0, #672]
	ldr x10, [x0, #680]
	ldr x11, [x0, #688]
	ldr x12, [x0, #696]
	ldr x2, [x0, #704]
	adds x8, x8, x2
	ldr x2, [x0, #712]
	adcs x9, x9, x2
	ldr x2, [x0, #720]
	adcs x10, x10, x2
	ldr x2, [x0, #728]
	adcs x11, x11, x2
	ldr x2, [x0, #736]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	movz x7, #0, lsl #0
	ldr x8, [x0, #664]
	ldr x9, [x0, #672]
	ldr x10, [x0, #680]
	ldr x11, [x0, #688]
	ldr x12, [x0, #696]
	ldr x2, [x0, #704]
	adds x8, x8, x2
	ldr x2, [x0, #712]
	adcs x9, x9, x2
	ldr x2, [x0, #720]
	adcs x10, x10, x2
	ldr x2, [x0, #728]
	adcs x11, x11, x2
	ldr x2, [x0, #736]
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
	str x8, [x0, #744]
	str x9, [x0, #752]
	str x10, [x0, #760]
	str x11, [x0, #768]
	str x12, [x0, #776]
	add x21, x0, #1184
	add x22, x0, #1184
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #744]
	str x9, [x0, #752]
	str x10, [x0, #760]
	str x11, [x0, #768]
	str x12, [x0, #776]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1184]
	ldr x9, [x0, #1192]
	ldr x10, [x0, #1200]
	ldr x11, [x0, #1208]
	ldr x12, [x0, #1216]
	ldr x2, [x0, #744]
	subs x8, x8, x2
	ldr x2, [x0, #752]
	sbcs x9, x9, x2
	ldr x2, [x0, #760]
	sbcs x10, x10, x2
	ldr x2, [x0, #768]
	sbcs x11, x11, x2
	ldr x2, [x0, #776]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	add x21, x0, #824
	add x22, x0, #304
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #344
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #744]
	ldr x9, [x0, #752]
	ldr x10, [x0, #760]
	ldr x11, [x0, #768]
	ldr x12, [x0, #776]
	ldr x2, [x0, #824]
	adds x8, x8, x2
	ldr x2, [x0, #832]
	adcs x9, x9, x2
	ldr x2, [x0, #840]
	adcs x10, x10, x2
	ldr x2, [x0, #848]
	adcs x11, x11, x2
	ldr x2, [x0, #856]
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
	str x8, [x0, #824]
	str x9, [x0, #832]
	str x10, [x0, #840]
	str x11, [x0, #848]
	str x12, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #824]
	subs x8, x8, x2
	ldr x2, [x0, #832]
	sbcs x9, x9, x2
	ldr x2, [x0, #840]
	sbcs x10, x10, x2
	ldr x2, [x0, #848]
	sbcs x11, x11, x2
	ldr x2, [x0, #856]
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
	str x8, [x0, #744]
	str x9, [x0, #752]
	str x10, [x0, #760]
	str x11, [x0, #768]
	str x12, [x0, #776]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #824]
	adds x8, x8, x2
	ldr x2, [x0, #832]
	adcs x9, x9, x2
	ldr x2, [x0, #840]
	adcs x10, x10, x2
	ldr x2, [x0, #848]
	adcs x11, x11, x2
	ldr x2, [x0, #856]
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
	str x8, [x0, #824]
	str x9, [x0, #832]
	str x10, [x0, #840]
	str x11, [x0, #848]
	str x12, [x0, #856]
	add x21, x0, #784
	add x22, x0, #744
	add x23, x0, #824
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	str x12, [x0, #1056]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	str x12, [x0, #1056]
	add x21, x0, #1064
	add x22, x0, #304
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #344
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	str x12, [x0, #1056]
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #1064]
	subs x8, x8, x2
	ldr x2, [x0, #1072]
	sbcs x9, x9, x2
	ldr x2, [x0, #1080]
	sbcs x10, x10, x2
	ldr x2, [x0, #1088]
	sbcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1064]
	str x9, [x0, #1072]
	str x10, [x0, #1080]
	str x11, [x0, #1088]
	str x12, [x0, #1096]
	add x21, x0, #1064
	add x22, x0, #304
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1144]
	ldr x9, [x0, #1152]
	ldr x10, [x0, #1160]
	ldr x11, [x0, #1168]
	ldr x12, [x0, #1176]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	add x21, x0, #984
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #784]
	ldr x9, [x0, #792]
	ldr x10, [x0, #800]
	ldr x11, [x0, #808]
	ldr x12, [x0, #816]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #784]
	str x9, [x0, #792]
	str x10, [x0, #800]
	str x11, [x0, #808]
	str x12, [x0, #816]
	add x21, x0, #984
	add x22, x0, #1184
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #1104
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #744]
	ldr x9, [x0, #752]
	ldr x10, [x0, #760]
	ldr x11, [x0, #768]
	ldr x12, [x0, #776]
	ldr x2, [x0, #984]
	subs x8, x8, x2
	ldr x2, [x0, #992]
	sbcs x9, x9, x2
	ldr x2, [x0, #1000]
	sbcs x10, x10, x2
	ldr x2, [x0, #1008]
	sbcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #744]
	str x9, [x0, #752]
	str x10, [x0, #760]
	str x11, [x0, #768]
	str x12, [x0, #776]
	add x21, x0, #984
	add x22, x0, #1104
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #824
	add x22, x0, #1184
	add x23, x0, #824
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #824]
	ldr x9, [x0, #832]
	ldr x10, [x0, #840]
	ldr x11, [x0, #848]
	ldr x12, [x0, #856]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #824]
	str x9, [x0, #832]
	str x10, [x0, #840]
	str x11, [x0, #848]
	str x12, [x0, #856]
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
	add x21, x0, #984
	add x22, x0, #744
	add x23, x0, #1224
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1024
	add x22, x0, #784
	add x23, x0, #1264
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1064
	add x22, x0, #824
	add x23, x0, #264
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #744]
	ldr x9, [x0, #752]
	ldr x10, [x0, #760]
	ldr x11, [x0, #768]
	ldr x12, [x0, #776]
	ldr x2, [x0, #784]
	adds x8, x8, x2
	ldr x2, [x0, #792]
	adcs x9, x9, x2
	ldr x2, [x0, #800]
	adcs x10, x10, x2
	ldr x2, [x0, #808]
	adcs x11, x11, x2
	ldr x2, [x0, #816]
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
	str x8, [x0, #1104]
	str x9, [x0, #1112]
	str x10, [x0, #1120]
	str x11, [x0, #1128]
	str x12, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1224]
	ldr x9, [x0, #1232]
	ldr x10, [x0, #1240]
	ldr x11, [x0, #1248]
	ldr x12, [x0, #1256]
	ldr x2, [x0, #1264]
	adds x8, x8, x2
	ldr x2, [x0, #1272]
	adcs x9, x9, x2
	ldr x2, [x0, #1280]
	adcs x10, x10, x2
	ldr x2, [x0, #1288]
	adcs x11, x11, x2
	ldr x2, [x0, #1296]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	add x21, x0, #1104
	add x22, x0, #1104
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #1024]
	adds x8, x8, x2
	ldr x2, [x0, #1032]
	adcs x9, x9, x2
	ldr x2, [x0, #1040]
	adcs x10, x10, x2
	ldr x2, [x0, #1048]
	adcs x11, x11, x2
	ldr x2, [x0, #1056]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1104]
	ldr x9, [x0, #1112]
	ldr x10, [x0, #1120]
	ldr x11, [x0, #1128]
	ldr x12, [x0, #1136]
	ldr x2, [x0, #1144]
	subs x8, x8, x2
	ldr x2, [x0, #1152]
	sbcs x9, x9, x2
	ldr x2, [x0, #1160]
	sbcs x10, x10, x2
	ldr x2, [x0, #1168]
	sbcs x11, x11, x2
	ldr x2, [x0, #1176]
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
	str x8, [x0, #1104]
	str x9, [x0, #1112]
	str x10, [x0, #1120]
	str x11, [x0, #1128]
	str x12, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x8, [x0, #744]
	ldr x9, [x0, #752]
	ldr x10, [x0, #760]
	ldr x11, [x0, #768]
	ldr x12, [x0, #776]
	ldr x2, [x0, #824]
	adds x8, x8, x2
	ldr x2, [x0, #832]
	adcs x9, x9, x2
	ldr x2, [x0, #840]
	adcs x10, x10, x2
	ldr x2, [x0, #848]
	adcs x11, x11, x2
	ldr x2, [x0, #856]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1224]
	ldr x9, [x0, #1232]
	ldr x10, [x0, #1240]
	ldr x11, [x0, #1248]
	ldr x12, [x0, #1256]
	ldr x2, [x0, #264]
	adds x8, x8, x2
	ldr x2, [x0, #272]
	adcs x9, x9, x2
	ldr x2, [x0, #280]
	adcs x10, x10, x2
	ldr x2, [x0, #288]
	adcs x11, x11, x2
	ldr x2, [x0, #296]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #1184
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1144]
	ldr x9, [x0, #1152]
	ldr x10, [x0, #1160]
	ldr x11, [x0, #1168]
	ldr x12, [x0, #1176]
	ldr x2, [x0, #1184]
	subs x8, x8, x2
	ldr x2, [x0, #1192]
	sbcs x9, x9, x2
	ldr x2, [x0, #1200]
	sbcs x10, x10, x2
	ldr x2, [x0, #1208]
	sbcs x11, x11, x2
	ldr x2, [x0, #1216]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #784]
	ldr x9, [x0, #792]
	ldr x10, [x0, #800]
	ldr x11, [x0, #808]
	ldr x12, [x0, #816]
	ldr x2, [x0, #824]
	adds x8, x8, x2
	ldr x2, [x0, #832]
	adcs x9, x9, x2
	ldr x2, [x0, #840]
	adcs x10, x10, x2
	ldr x2, [x0, #848]
	adcs x11, x11, x2
	ldr x2, [x0, #856]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1264]
	ldr x9, [x0, #1272]
	ldr x10, [x0, #1280]
	ldr x11, [x0, #1288]
	ldr x12, [x0, #1296]
	ldr x2, [x0, #264]
	adds x8, x8, x2
	ldr x2, [x0, #272]
	adcs x9, x9, x2
	ldr x2, [x0, #280]
	adcs x10, x10, x2
	ldr x2, [x0, #288]
	adcs x11, x11, x2
	ldr x2, [x0, #296]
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
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	str x12, [x0, #896]
	add x21, x0, #1184
	add x22, x0, #1184
	add x23, x0, #864
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	str x12, [x0, #896]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1184]
	ldr x9, [x0, #1192]
	ldr x10, [x0, #1200]
	ldr x11, [x0, #1208]
	ldr x12, [x0, #1216]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
	ldr x2, [x0, #896]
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
	str x8, [x0, #1184]
	str x9, [x0, #1192]
	str x10, [x0, #1200]
	str x11, [x0, #1208]
	str x12, [x0, #1216]
	add x21, x0, #944
	add x22, x0, #304
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #864
	add x22, x0, #344
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x12, [x0, #896]
	ldr x2, [x0, #944]
	adds x8, x8, x2
	ldr x2, [x0, #952]
	adcs x9, x9, x2
	ldr x2, [x0, #960]
	adcs x10, x10, x2
	ldr x2, [x0, #968]
	adcs x11, x11, x2
	ldr x2, [x0, #976]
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
	str x8, [x0, #944]
	str x9, [x0, #952]
	str x10, [x0, #960]
	str x11, [x0, #968]
	str x12, [x0, #976]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #944]
	subs x8, x8, x2
	ldr x2, [x0, #952]
	sbcs x9, x9, x2
	ldr x2, [x0, #960]
	sbcs x10, x10, x2
	ldr x2, [x0, #968]
	sbcs x11, x11, x2
	ldr x2, [x0, #976]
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
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	str x12, [x0, #896]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #944]
	adds x8, x8, x2
	ldr x2, [x0, #952]
	adcs x9, x9, x2
	ldr x2, [x0, #960]
	adcs x10, x10, x2
	ldr x2, [x0, #968]
	adcs x11, x11, x2
	ldr x2, [x0, #976]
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
	str x8, [x0, #944]
	str x9, [x0, #952]
	str x10, [x0, #960]
	str x11, [x0, #968]
	str x12, [x0, #976]
	add x21, x0, #904
	add x22, x0, #864
	add x23, x0, #944
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	str x12, [x0, #1056]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	str x12, [x0, #1056]
	add x21, x0, #1064
	add x22, x0, #304
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #344
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	str x12, [x0, #1056]
	movz x7, #0, lsl #0
	ldr x8, [x0, #984]
	ldr x9, [x0, #992]
	ldr x10, [x0, #1000]
	ldr x11, [x0, #1008]
	ldr x12, [x0, #1016]
	ldr x2, [x0, #1064]
	subs x8, x8, x2
	ldr x2, [x0, #1072]
	sbcs x9, x9, x2
	ldr x2, [x0, #1080]
	sbcs x10, x10, x2
	ldr x2, [x0, #1088]
	sbcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1064]
	str x9, [x0, #1072]
	str x10, [x0, #1080]
	str x11, [x0, #1088]
	str x12, [x0, #1096]
	add x21, x0, #1064
	add x22, x0, #304
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1144]
	ldr x9, [x0, #1152]
	ldr x10, [x0, #1160]
	ldr x11, [x0, #1168]
	ldr x12, [x0, #1176]
	ldr x2, [x0, #1064]
	adds x8, x8, x2
	ldr x2, [x0, #1072]
	adcs x9, x9, x2
	ldr x2, [x0, #1080]
	adcs x10, x10, x2
	ldr x2, [x0, #1088]
	adcs x11, x11, x2
	ldr x2, [x0, #1096]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	add x21, x0, #984
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #904]
	ldr x9, [x0, #912]
	ldr x10, [x0, #920]
	ldr x11, [x0, #928]
	ldr x12, [x0, #936]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #904]
	str x9, [x0, #912]
	str x10, [x0, #920]
	str x11, [x0, #928]
	str x12, [x0, #936]
	add x21, x0, #984
	add x22, x0, #1184
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #864
	add x22, x0, #1104
	add x23, x0, #864
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x12, [x0, #896]
	ldr x2, [x0, #984]
	subs x8, x8, x2
	ldr x2, [x0, #992]
	sbcs x9, x9, x2
	ldr x2, [x0, #1000]
	sbcs x10, x10, x2
	ldr x2, [x0, #1008]
	sbcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	str x12, [x0, #896]
	add x21, x0, #984
	add x22, x0, #1104
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #944
	add x22, x0, #1184
	add x23, x0, #944
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #944]
	ldr x9, [x0, #952]
	ldr x10, [x0, #960]
	ldr x11, [x0, #968]
	ldr x12, [x0, #976]
	ldr x2, [x0, #984]
	adds x8, x8, x2
	ldr x2, [x0, #992]
	adcs x9, x9, x2
	ldr x2, [x0, #1000]
	adcs x10, x10, x2
	ldr x2, [x0, #1008]
	adcs x11, x11, x2
	ldr x2, [x0, #1016]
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
	str x8, [x0, #944]
	str x9, [x0, #952]
	str x10, [x0, #960]
	str x11, [x0, #968]
	str x12, [x0, #976]
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	add x16, x0, x19
	ldrb w1, [x16, #1864]
	sub x3, x7, x1
	ldr x1, [x0, #744]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #624]
	ldr x1, [x0, #752]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #632]
	ldr x1, [x0, #760]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #640]
	ldr x1, [x0, #768]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #648]
	ldr x1, [x0, #776]
	ldr x2, [x0, #896]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #656]
	ldr x1, [x0, #784]
	ldr x2, [x0, #904]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #664]
	ldr x1, [x0, #792]
	ldr x2, [x0, #912]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #672]
	ldr x1, [x0, #800]
	ldr x2, [x0, #920]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #680]
	ldr x1, [x0, #808]
	ldr x2, [x0, #928]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #688]
	ldr x1, [x0, #816]
	ldr x2, [x0, #936]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #696]
	ldr x1, [x0, #824]
	ldr x2, [x0, #944]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #704]
	ldr x1, [x0, #832]
	ldr x2, [x0, #952]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #712]
	ldr x1, [x0, #840]
	ldr x2, [x0, #960]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #720]
	ldr x1, [x0, #848]
	ldr x2, [x0, #968]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #728]
	ldr x1, [x0, #856]
	ldr x2, [x0, #976]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	cbnz x19, 21b
	ldr x19, [x0, #2184]
	ret
	.p2align 6

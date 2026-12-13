// The functions of `src/internal/vg_secp256k1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_secp256k1_mul:
	str x19, [x0, #480]
	ldr x1, [x0, #512]
	str x1, [x0, #992]
	ldr x1, [x0, #520]
	str x1, [x0, #1000]
	ldr x1, [x0, #528]
	str x1, [x0, #1008]
	ldr x1, [x0, #536]
	str x1, [x0, #1016]
	ldr x1, [x0, #544]
	str x1, [x0, #1024]
	ldr x1, [x0, #552]
	str x1, [x0, #1032]
	ldr x1, [x0, #560]
	str x1, [x0, #1040]
	ldr x1, [x0, #568]
	str x1, [x0, #1048]
	movz x1, #20517, lsl #0
	movk x1, #21, lsl #32
	str x1, [x0, #448]
	movz x1, #0, lsl #48
	str x1, [x0, #456]
	str x1, [x0, #464]
	str x1, [x0, #472]
	movz x1, #34952, lsl #0
	movk x1, #34952, lsl #16
	movk x1, #34952, lsl #32
	movk x1, #34952, lsl #48
	str x1, [x0, #1760]
	str x1, [x0, #1768]
	str x1, [x0, #1776]
	str x1, [x0, #1784]
	movz x1, #8, lsl #0
	str x1, [x0, #1792]
	ldr x8, [x0, #1056]
	ldr x9, [x0, #1064]
	ldr x10, [x0, #1072]
	ldr x11, [x0, #1080]
	movz x12, #0, lsl #0
	ldr x2, [x0, #1760]
	adds x8, x8, x2
	ldr x2, [x0, #1768]
	adcs x9, x9, x2
	ldr x2, [x0, #1776]
	adcs x10, x10, x2
	ldr x2, [x0, #1784]
	adcs x11, x11, x2
	ldr x2, [x0, #1792]
	adcs x12, x12, x2
	str x8, [x0, #1760]
	str x9, [x0, #1768]
	str x10, [x0, #1776]
	str x11, [x0, #1784]
	str x12, [x0, #1792]
	movz x19, #40, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1760]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #1824]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #1825]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #1826]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #1827]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #1828]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #1829]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #1830]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #1831]
	cbnz x19, 20b
	ldr x1, [x0, #992]
	str x1, [x0, #2848]
	ldr x1, [x0, #1000]
	str x1, [x0, #2856]
	ldr x1, [x0, #1008]
	str x1, [x0, #2864]
	ldr x1, [x0, #1016]
	str x1, [x0, #2872]
	ldr x1, [x0, #1024]
	str x1, [x0, #2880]
	ldr x1, [x0, #1032]
	str x1, [x0, #2888]
	ldr x1, [x0, #1040]
	str x1, [x0, #2896]
	ldr x1, [x0, #1048]
	str x1, [x0, #2904]
	ldr x1, [x0, #224]
	str x1, [x0, #2912]
	ldr x1, [x0, #232]
	str x1, [x0, #2920]
	ldr x1, [x0, #240]
	str x1, [x0, #2928]
	ldr x1, [x0, #248]
	str x1, [x0, #2936]
	ldr x1, [x0, #992]
	str x1, [x0, #704]
	ldr x1, [x0, #1000]
	str x1, [x0, #712]
	ldr x1, [x0, #1008]
	str x1, [x0, #720]
	ldr x1, [x0, #1016]
	str x1, [x0, #728]
	ldr x1, [x0, #1024]
	str x1, [x0, #736]
	ldr x1, [x0, #1032]
	str x1, [x0, #744]
	ldr x1, [x0, #1040]
	str x1, [x0, #752]
	ldr x1, [x0, #1048]
	str x1, [x0, #760]
	ldr x1, [x0, #224]
	str x1, [x0, #768]
	ldr x1, [x0, #232]
	str x1, [x0, #776]
	ldr x1, [x0, #240]
	str x1, [x0, #784]
	ldr x1, [x0, #248]
	str x1, [x0, #792]
	movz x19, #7, lsl #0
21:
	sub x19, x19, #1
	ldr x1, [x0, #992]
	str x1, [x0, #512]
	ldr x1, [x0, #1000]
	str x1, [x0, #520]
	ldr x1, [x0, #1008]
	str x1, [x0, #528]
	ldr x1, [x0, #1016]
	str x1, [x0, #536]
	ldr x1, [x0, #1024]
	str x1, [x0, #544]
	ldr x1, [x0, #1032]
	str x1, [x0, #552]
	ldr x1, [x0, #1040]
	str x1, [x0, #560]
	ldr x1, [x0, #1048]
	str x1, [x0, #568]
	ldr x1, [x0, #224]
	str x1, [x0, #576]
	ldr x1, [x0, #232]
	str x1, [x0, #584]
	ldr x1, [x0, #240]
	str x1, [x0, #592]
	ldr x1, [x0, #248]
	str x1, [x0, #600]
	mov v31.d[0], x30
	bl {vg_secp256k1_verify_add}
	umov x30, v31.d[0]
	ldr x1, [x0, #608]
	str x1, [x0, #704]
	ldr x1, [x0, #616]
	str x1, [x0, #712]
	ldr x1, [x0, #624]
	str x1, [x0, #720]
	ldr x1, [x0, #632]
	str x1, [x0, #728]
	ldr x1, [x0, #640]
	str x1, [x0, #736]
	ldr x1, [x0, #648]
	str x1, [x0, #744]
	ldr x1, [x0, #656]
	str x1, [x0, #752]
	ldr x1, [x0, #664]
	str x1, [x0, #760]
	ldr x1, [x0, #672]
	str x1, [x0, #768]
	ldr x1, [x0, #680]
	str x1, [x0, #776]
	ldr x1, [x0, #688]
	str x1, [x0, #784]
	ldr x1, [x0, #696]
	str x1, [x0, #792]
	movz x2, #96, lsl #0
	mul x2, x19, x2
	movz x1, #3520, lsl #0
	add x1, x0, x1
	sub x1, x1, x2
	ldr x4, [x0, #608]
	str x4, [x1, #0]
	ldr x4, [x0, #616]
	str x4, [x1, #8]
	ldr x4, [x0, #624]
	str x4, [x1, #16]
	ldr x4, [x0, #632]
	str x4, [x1, #24]
	ldr x4, [x0, #640]
	str x4, [x1, #32]
	ldr x4, [x0, #648]
	str x4, [x1, #40]
	ldr x4, [x0, #656]
	str x4, [x1, #48]
	ldr x4, [x0, #664]
	str x4, [x1, #56]
	ldr x4, [x0, #672]
	str x4, [x1, #64]
	ldr x4, [x0, #680]
	str x4, [x1, #72]
	ldr x4, [x0, #688]
	str x4, [x1, #80]
	ldr x4, [x0, #696]
	str x4, [x1, #88]
	cbnz x19, 21b
	movz x1, #0, lsl #48
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	movz x1, #977, lsl #0
	movk x1, #1, lsl #32
	str x1, [x0, #544]
	movz x1, #0, lsl #48
	str x1, [x0, #552]
	str x1, [x0, #560]
	str x1, [x0, #568]
	movz x1, #0, lsl #48
	str x1, [x0, #576]
	str x1, [x0, #584]
	str x1, [x0, #592]
	str x1, [x0, #600]
	movz x19, #65, lsl #0
22:
	sub x19, x19, #1
	movz x2, #4, lsl #32
	add x19, x19, x2
23:
	ldr x1, [x0, #512]
	str x1, [x0, #704]
	ldr x1, [x0, #520]
	str x1, [x0, #712]
	ldr x1, [x0, #528]
	str x1, [x0, #720]
	ldr x1, [x0, #536]
	str x1, [x0, #728]
	ldr x1, [x0, #544]
	str x1, [x0, #736]
	ldr x1, [x0, #552]
	str x1, [x0, #744]
	ldr x1, [x0, #560]
	str x1, [x0, #752]
	ldr x1, [x0, #568]
	str x1, [x0, #760]
	ldr x1, [x0, #576]
	str x1, [x0, #768]
	ldr x1, [x0, #584]
	str x1, [x0, #776]
	ldr x1, [x0, #592]
	str x1, [x0, #784]
	ldr x1, [x0, #600]
	str x1, [x0, #792]
	mov v31.d[0], x30
	bl {vg_secp256k1_verify_add}
	umov x30, v31.d[0]
	movz x2, #1, lsl #32
	sub x19, x19, x2
	lsr x2, x19, #32
	cbnz x2, 23b
	lsl x16, x19, #2
	add x16, x0, x16
	ldrb w2, [x16, #1827]
	add x2, x2, x2
	ldrb w4, [x16, #1826]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1825]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1824]
	add x2, x2, x4
	sub x3, x2, #8
	lsr x4, x3, #63
	movz x9, #0, lsl #0
	sub x4, x9, x4
	eor x2, x3, x4
	sub x2, x2, x4
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	movi v16.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movz x6, #977, lsl #0
	movk x6, #1, lsl #32
	mov v2.d[0], x6
	movz x6, #0, lsl #48
	mov v2.d[1], x6
	movz x6, #0, lsl #48
	mov v3.d[0], x6
	movz x6, #0, lsl #48
	mov v3.d[1], x6
	movz x16, #2848, lsl #0
	add x16, x0, x16
	movz x17, #8, lsl #0
24:
	add v16.2d, v16.2d, v28.2d
	cmeq v17.2d, v16.2d, v19.2d
	ldr q20, [x16, #0]
	ldr q21, [x16, #16]
	ldr q22, [x16, #32]
	ldr q23, [x16, #48]
	ldr q24, [x16, #64]
	ldr q25, [x16, #80]
	bit v0.16b, v20.16b, v17.16b
	bit v1.16b, v21.16b, v17.16b
	bit v2.16b, v22.16b, v17.16b
	bit v3.16b, v23.16b, v17.16b
	bit v4.16b, v24.16b, v17.16b
	bit v5.16b, v25.16b, v17.16b
	add x16, x16, #96
	sub x17, x17, #1
	cbnz x17, 24b
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	str q4, [x0, #768]
	str q5, [x0, #784]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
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
	str x8, [x0, #960]
	str x9, [x0, #968]
	str x10, [x0, #976]
	str x11, [x0, #984]
	lsl x16, x19, #2
	add x16, x0, x16
	ldrb w3, [x16, #1827]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #960]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #968]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #976]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #984]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	mov v31.d[0], x30
	bl {vg_secp256k1_verify_add}
	umov x30, v31.d[0]
	cbnz x19, 22b
	ldr x19, [x0, #480]
	ret
	.p2align 6

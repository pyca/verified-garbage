// The functions of `src/internal/vg_ed448_r56_comb_base.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r56_comb_base:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x3, x0, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	mov v8.d[1], x21
	mov v9.d[1], x22
	mov v10.d[1], x23
	mov v11.d[1], x24
	mov v12.d[1], x25
	mov v13.d[1], x26
	mov v14.d[1], x27
	mov v15.d[1], x28
	str q8, [x3, #2944]
	str q9, [x3, #2960]
	str q10, [x3, #2976]
	str q11, [x3, #2992]
	str q12, [x3, #3008]
	str q13, [x3, #3024]
	str q14, [x3, #3040]
	str q15, [x3, #3056]
	str x19, [x3, #3536]
	str x30, [x3, #3544]
	add x19, x1, #0
	movz x4, #1, lsl #0
	str x4, [x3, #704]
	movz x4, #0, lsl #48
	str x4, [x3, #712]
	movz x4, #0, lsl #48
	str x4, [x3, #720]
	movz x4, #0, lsl #48
	str x4, [x3, #728]
	movz x4, #0, lsl #48
	str x4, [x3, #736]
	movz x4, #0, lsl #48
	str x4, [x3, #744]
	movz x4, #0, lsl #48
	str x4, [x3, #752]
	movz x4, #0, lsl #48
	str x4, [x3, #760]
	movz x4, #1, lsl #0
	str x4, [x3, #2624]
	movz x4, #0, lsl #48
	str x4, [x3, #2632]
	movz x4, #0, lsl #48
	str x4, [x3, #2640]
	movz x4, #0, lsl #48
	str x4, [x3, #2648]
	movz x4, #0, lsl #48
	str x4, [x3, #2656]
	movz x4, #0, lsl #48
	str x4, [x3, #2664]
	movz x4, #0, lsl #48
	str x4, [x3, #2672]
	movz x4, #0, lsl #48
	str x4, [x3, #2680]
	movz x4, #18934, lsl #0
	movk x4, #6517, lsl #16
	movk x4, #31108, lsl #32
	movk x4, #120, lsl #48
	str x4, [x3, #448]
	movz x4, #22253, lsl #0
	movk x4, #28640, lsl #16
	movk x4, #55383, lsl #32
	movk x4, #153, lsl #48
	str x4, [x3, #456]
	movz x4, #60653, lsl #0
	movk x4, #44211, lsl #16
	movk x4, #55128, lsl #32
	movk x4, #15, lsl #48
	str x4, [x3, #464]
	movz x4, #43019, lsl #0
	movk x4, #59025, lsl #16
	movk x4, #23552, lsl #32
	movk x4, #238, lsl #48
	str x4, [x3, #472]
	movz x4, #60872, lsl #0
	movk x4, #63875, lsl #16
	movk x4, #6451, lsl #32
	movk x4, #248, lsl #48
	str x4, [x3, #480]
	movz x4, #7074, lsl #0
	movk x4, #26555, lsl #16
	movk x4, #9578, lsl #32
	movk x4, #89, lsl #48
	str x4, [x3, #488]
	movz x4, #51806, lsl #0
	movk x4, #40784, lsl #16
	movk x4, #63571, lsl #32
	movk x4, #203, lsl #48
	str x4, [x3, #496]
	movz x4, #14923, lsl #0
	movk x4, #60717, lsl #16
	movk x4, #51382, lsl #32
	movk x4, #238, lsl #48
	str x4, [x3, #504]
	movz x4, #27844, lsl #0
	movk x4, #30719, lsl #16
	movk x4, #63797, lsl #32
	movk x4, #46, lsl #48
	str x4, [x3, #576]
	movz x4, #7041, lsl #0
	movk x4, #55574, lsl #16
	movk x4, #11091, lsl #32
	movk x4, #65, lsl #48
	str x4, [x3, #584]
	movz x4, #49540, lsl #0
	movk x4, #30077, lsl #16
	movk x4, #64466, lsl #32
	movk x4, #10, lsl #48
	str x4, [x3, #592]
	movz x4, #28506, lsl #0
	movk x4, #46527, lsl #16
	movk x4, #24103, lsl #32
	movk x4, #49, lsl #48
	str x4, [x3, #600]
	movz x4, #48154, lsl #0
	movk x4, #14944, lsl #16
	movk x4, #10587, lsl #32
	movk x4, #28, lsl #48
	str x4, [x3, #608]
	movz x4, #40961, lsl #0
	movk x4, #19332, lsl #16
	movk x4, #59374, lsl #32
	movk x4, #79, lsl #48
	str x4, [x3, #616]
	movz x4, #17581, lsl #0
	movk x4, #20823, lsl #16
	movk x4, #45637, lsl #32
	movk x4, #135, lsl #48
	str x4, [x3, #624]
	movz x4, #45711, lsl #0
	movk x4, #61834, lsl #16
	movk x4, #5500, lsl #32
	movk x4, #4, lsl #48
	str x4, [x3, #632]
	movz x4, #0, lsl #0
	sub x9, x19, #56
	cbnz x9, 20f
	strb w4, [x3, #3520]
	strb w4, [x3, #3521]
	strb w4, [x3, #3522]
	strb w4, [x3, #3523]
	strb w4, [x3, #3524]
	strb w4, [x3, #3525]
	strb w4, [x3, #3526]
	strb w4, [x3, #3527]
	strb w4, [x3, #3528]
	strb w4, [x3, #3529]
	strb w4, [x3, #3530]
	strb w4, [x3, #3531]
	b 21f
20:
	strb w4, [x3, #3528]
	strb w4, [x3, #3529]
	strb w4, [x3, #3530]
	strb w4, [x3, #3531]
21:
	add x1, x3, #3347
22:
	movz x19, #2, lsl #0
23:
	sub x19, x19, #1
	ldrb w5, [x1, #184]
	movz x2, #0, lsl #0
	movz x7, #1, lsl #0
	ldrb w6, [x1, #0]
	eor x6, x6, x5
	sub x6, x7, x6
	lsl x6, x6, #0
	add x2, x2, x6
	ldrb w6, [x1, #46]
	eor x6, x6, x5
	sub x6, x7, x6
	lsl x6, x6, #1
	add x2, x2, x6
	ldrb w6, [x1, #92]
	eor x6, x6, x5
	sub x6, x7, x6
	lsl x6, x6, #2
	add x2, x2, x6
	ldrb w6, [x1, #138]
	eor x6, x6, x5
	sub x6, x7, x6
	lsl x6, x6, #3
	add x2, x2, x6
	adrp x9, {VG_X448_COMB}
	add x9, x9, {VG_X448_COMB}
	lsl x6, x19, #11
	add x9, x9, x6
	dup v24.2d, x2
	movz x6, #1, lsl #0
	dup v20.2d, x6
	movi v19.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #0]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #32]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1024]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1040]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1056]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1072]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #64]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #80]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #96]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #112]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1088]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1104]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1120]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1136]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #128]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #144]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #160]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #176]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1152]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1168]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1184]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1200]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #192]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #208]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #224]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #240]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1216]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1232]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1248]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1264]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #256]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #272]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #288]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #304]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1280]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1296]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1312]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1328]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #320]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #336]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #352]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #368]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1344]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1360]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1376]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1392]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #384]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #400]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #416]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #432]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1408]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1424]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1440]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1456]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #448]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #464]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #480]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #496]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1472]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1488]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1504]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1520]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #512]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #528]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #544]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #560]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1536]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1552]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1568]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1584]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #576]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #592]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #608]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #624]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1600]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1616]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1632]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1648]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #640]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #656]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #672]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #688]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1664]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1680]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1696]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1712]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #704]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #720]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #736]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #752]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1728]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1744]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1760]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1776]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #768]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #784]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #800]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #816]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1792]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1808]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1824]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1840]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #832]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #848]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #864]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #880]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1856]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1872]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1888]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1904]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #896]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #912]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #928]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #944]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1920]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #1936]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #1952]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #1968]
	bit v7.16b, v17.16b, v18.16b
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q16, [x9, #960]
	bit v0.16b, v16.16b, v18.16b
	ldr q17, [x9, #976]
	bit v1.16b, v17.16b, v18.16b
	ldr q16, [x9, #992]
	bit v2.16b, v16.16b, v18.16b
	ldr q17, [x9, #1008]
	bit v3.16b, v17.16b, v18.16b
	ldr q16, [x9, #1984]
	bit v4.16b, v16.16b, v18.16b
	ldr q17, [x9, #2000]
	bit v5.16b, v17.16b, v18.16b
	ldr q16, [x9, #2016]
	bit v6.16b, v16.16b, v18.16b
	ldr q17, [x9, #2032]
	bit v7.16b, v17.16b, v18.16b
	str q0, [x3, #832]
	str q1, [x3, #848]
	str q2, [x3, #864]
	str q3, [x3, #880]
	str q4, [x3, #960]
	str q5, [x3, #976]
	str q6, [x3, #992]
	str q7, [x3, #1008]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #2496]
	ldr x5, [x3, #832]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1344]
	ldr x4, [x3, #2504]
	ldr x5, [x3, #840]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1352]
	ldr x4, [x3, #2512]
	ldr x5, [x3, #848]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1360]
	ldr x4, [x3, #2520]
	ldr x5, [x3, #856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1368]
	ldr x4, [x3, #2528]
	ldr x5, [x3, #864]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #1376]
	ldr x4, [x3, #2536]
	ldr x5, [x3, #872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1384]
	ldr x4, [x3, #2544]
	ldr x5, [x3, #880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1392]
	ldr x4, [x3, #2552]
	ldr x5, [x3, #888]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1400]
	ldrb w6, [x1, #184]
	sub x6, x6, #1
	ldr x4, [x3, #832]
	ldr x5, [x3, #1344]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #832]
	str x5, [x3, #1344]
	ldr x4, [x3, #840]
	ldr x5, [x3, #1352]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #840]
	str x5, [x3, #1352]
	ldr x4, [x3, #848]
	ldr x5, [x3, #1360]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #848]
	str x5, [x3, #1360]
	ldr x4, [x3, #856]
	ldr x5, [x3, #1368]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #856]
	str x5, [x3, #1368]
	ldr x4, [x3, #864]
	ldr x5, [x3, #1376]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #864]
	str x5, [x3, #1376]
	ldr x4, [x3, #872]
	ldr x5, [x3, #1384]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #872]
	str x5, [x3, #1384]
	ldr x4, [x3, #880]
	ldr x5, [x3, #1392]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #880]
	str x5, [x3, #1392]
	ldr x4, [x3, #888]
	ldr x5, [x3, #1400]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #888]
	str x5, [x3, #1400]
	sub x1, x1, #230
	bl {vg_ed448_r56_add_affine}
	cbnz x19, 23b
	sub x9, x1, x3
	sub x9, x9, #2842
	cbnz x9, 24f
	b 25f
24:
	add x19, x1, #0
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
	add x1, x19, #0
	add x1, x1, #459
	movz x9, #1, lsl #0
25:
	cbnz x9, 22b
	ldr x4, [x3, #448]
	str x4, [x3, #64]
	ldr x4, [x3, #456]
	str x4, [x3, #72]
	ldr x4, [x3, #464]
	str x4, [x3, #80]
	ldr x4, [x3, #472]
	str x4, [x3, #88]
	ldr x4, [x3, #480]
	str x4, [x3, #96]
	ldr x4, [x3, #488]
	str x4, [x3, #104]
	ldr x4, [x3, #496]
	str x4, [x3, #112]
	ldr x4, [x3, #504]
	str x4, [x3, #120]
	ldr x4, [x3, #576]
	str x4, [x3, #192]
	ldr x4, [x3, #584]
	str x4, [x3, #200]
	ldr x4, [x3, #592]
	str x4, [x3, #208]
	ldr x4, [x3, #600]
	str x4, [x3, #216]
	ldr x4, [x3, #608]
	str x4, [x3, #224]
	ldr x4, [x3, #616]
	str x4, [x3, #232]
	ldr x4, [x3, #624]
	str x4, [x3, #240]
	ldr x4, [x3, #632]
	str x4, [x3, #248]
	ldr x4, [x3, #704]
	str x4, [x3, #320]
	ldr x4, [x3, #712]
	str x4, [x3, #328]
	ldr x4, [x3, #720]
	str x4, [x3, #336]
	ldr x4, [x3, #728]
	str x4, [x3, #344]
	ldr x4, [x3, #736]
	str x4, [x3, #352]
	ldr x4, [x3, #744]
	str x4, [x3, #360]
	ldr x4, [x3, #752]
	str x4, [x3, #368]
	ldr x4, [x3, #760]
	str x4, [x3, #376]
	ldr q8, [x3, #2944]
	ldr q9, [x3, #2960]
	ldr q10, [x3, #2976]
	ldr q11, [x3, #2992]
	ldr q12, [x3, #3008]
	ldr q13, [x3, #3024]
	ldr q14, [x3, #3040]
	ldr q15, [x3, #3056]
	umov x21, v8.d[1]
	umov x22, v9.d[1]
	umov x23, v10.d[1]
	umov x24, v11.d[1]
	umov x25, v12.d[1]
	umov x26, v13.d[1]
	umov x27, v14.d[1]
	umov x28, v15.d[1]
	ldr x19, [x3, #3536]
	ldr x30, [x3, #3544]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

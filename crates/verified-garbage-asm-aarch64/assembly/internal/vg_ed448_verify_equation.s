// The functions of `src/internal/vg_ed448_verify_equation.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_verify_equation:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	str x19, [x3, #0]
	str x20, [x3, #8]
	str x30, [x3, #3008]
	movz x20, #0, lsl #0
	add x4, x3, #64
20:
	str x20, [x4, #0]
	str x20, [x4, #8]
	str x20, [x4, #16]
	str x20, [x4, #24]
	str x20, [x4, #32]
	str x20, [x4, #40]
	str x20, [x4, #48]
	str x20, [x4, #56]
	add x4, x4, #64
	sub x12, x4, x3
	sub x12, x12, #2880
	cbnz x12, 20b
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	movz x4, #49246, lsl #0
	movk x4, #50956, lsl #16
	movk x4, #43051, lsl #32
	movk x4, #38, lsl #48
	str x4, [x3, #1088]
	movz x4, #36390, lsl #0
	movk x4, #147, lsl #16
	movk x4, #57739, lsl #32
	movk x4, #128, lsl #48
	str x4, [x3, #1096]
	movz x4, #17211, lsl #0
	movk x4, #25873, lsl #16
	movk x4, #10934, lsl #32
	movk x4, #247, lsl #48
	str x4, [x3, #1104]
	movz x4, #44570, lsl #0
	movk x4, #25618, lsl #16
	movk x4, #54180, lsl #32
	movk x4, #163, lsl #48
	str x4, [x3, #1112]
	movz x4, #58148, lsl #0
	movk x4, #60013, lsl #16
	movk x4, #5991, lsl #32
	movk x4, #15, lsl #48
	str x4, [x3, #1120]
	movz x4, #28743, lsl #0
	movk x4, #5221, lsl #16
	movk x4, #55966, lsl #32
	movk x4, #54, lsl #48
	str x4, [x3, #1128]
	movz x4, #8895, lsl #0
	movk x4, #5542, lsl #16
	movk x4, #8733, lsl #32
	movk x4, #237, lsl #48
	str x4, [x3, #1136]
	movz x4, #60685, lsl #0
	movk x4, #50795, lsl #16
	movk x4, #6512, lsl #32
	movk x4, #79, lsl #48
	str x4, [x3, #1144]
	movz x4, #64020, lsl #0
	movk x4, #62000, lsl #16
	movk x4, #31067, lsl #32
	movk x4, #8, lsl #48
	str x4, [x3, #1216]
	movz x4, #44440, lsl #0
	movk x4, #55240, lsl #16
	movk x4, #11342, lsl #32
	movk x4, #19, lsl #48
	str x4, [x3, #1224]
	movz x4, #64957, lsl #0
	movk x4, #14788, lsl #16
	movk x4, #59004, lsl #32
	movk x4, #28, lsl #48
	str x4, [x3, #1232]
	movz x4, #54271, lsl #0
	movk x4, #55098, lsl #16
	movk x4, #41154, lsl #32
	movk x4, #5, lsl #48
	str x4, [x3, #1240]
	movz x4, #39966, lsl #0
	movk x4, #34680, lsl #16
	movk x4, #38976, lsl #32
	movk x4, #163, lsl #48
	str x4, [x3, #1248]
	movz x4, #29548, lsl #0
	movk x4, #60019, lsl #16
	movk x4, #25163, lsl #32
	movk x4, #199, lsl #48
	str x4, [x3, #1256]
	movz x4, #22217, lsl #0
	movk x4, #8247, lsl #16
	movk x4, #34934, lsl #32
	movk x4, #36, lsl #48
	str x4, [x3, #1264]
	movz x4, #46780, lsl #0
	movk x4, #29038, lsl #16
	movk x4, #16198, lsl #32
	movk x4, #105, lsl #48
	str x4, [x3, #1272]
	movz x4, #1, lsl #0
	str x4, [x3, #1344]
	movz x4, #0, lsl #48
	str x4, [x3, #1352]
	movz x4, #0, lsl #48
	str x4, [x3, #1360]
	movz x4, #0, lsl #48
	str x4, [x3, #1368]
	movz x4, #0, lsl #48
	str x4, [x3, #1376]
	movz x4, #0, lsl #48
	str x4, [x3, #1384]
	movz x4, #0, lsl #48
	str x4, [x3, #1392]
	movz x4, #0, lsl #48
	str x4, [x3, #1400]
	movz x4, #26454, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1472]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1480]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1488]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1496]
	movz x4, #65534, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1504]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1512]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1520]
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #255, lsl #48
	str x4, [x3, #1528]
	ldr x4, [x2, #0]
	str x4, [x3, #2944]
	ldr x4, [x2, #8]
	str x4, [x3, #2952]
	ldr x4, [x2, #16]
	str x4, [x3, #2960]
	ldr x4, [x2, #24]
	str x4, [x3, #2968]
	ldr x4, [x2, #32]
	str x4, [x3, #2976]
	ldr x4, [x2, #40]
	str x4, [x3, #2984]
	ldr x4, [x2, #48]
	str x4, [x3, #2992]
	ldrb w4, [x2, #56]
	strb w4, [x3, #3000]
	str x21, [x3, #2880]
	str x22, [x3, #2888]
	str x23, [x3, #2896]
	str x24, [x3, #2904]
	str x25, [x3, #2912]
	str x26, [x3, #2920]
	str x27, [x3, #2928]
	str x28, [x3, #2936]
	str q8, [x3, #4736]
	str q9, [x3, #4752]
	str q10, [x3, #4768]
	str q11, [x3, #4784]
	str q12, [x3, #4800]
	str q13, [x3, #4816]
	str q14, [x3, #4832]
	str q15, [x3, #4848]
	movz x19, #0, lsl #0
	movz x8, #1, lsl #0
21:
	add x11, x1, x19
	ldrb w4, [x11, #57]
	lsl x11, x19, #3
	add x11, x3, x11
	add x11, x11, #0
	lsr x5, x4, #0
	and x5, x5, x8
	strb w5, [x11, #3072]
	lsr x5, x4, #1
	and x5, x5, x8
	strb w5, [x11, #3073]
	lsr x5, x4, #2
	and x5, x5, x8
	strb w5, [x11, #3074]
	lsr x5, x4, #3
	and x5, x5, x8
	strb w5, [x11, #3075]
	lsr x5, x4, #4
	and x5, x5, x8
	strb w5, [x11, #3076]
	lsr x5, x4, #5
	and x5, x5, x8
	strb w5, [x11, #3077]
	lsr x5, x4, #6
	and x5, x5, x8
	strb w5, [x11, #3078]
	lsr x5, x4, #7
	and x5, x5, x8
	strb w5, [x11, #3079]
	add x19, x19, #1
	sub x11, x19, #57
	cbnz x11, 21b
	movz x5, #0, lsl #0
	add x7, x1, #57
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #47885, lsl #0
	movk x6, #21671, lsl #16
	movk x6, #15725, lsl #32
	movk x6, #135, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #64
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #43740, lsl #0
	movk x6, #14960, lsl #16
	movk x6, #36210, lsl #32
	movk x6, #61, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #71
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #56979, lsl #0
	movk x6, #51567, lsl #16
	movk x6, #20777, lsl #32
	movk x6, #182, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #78
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #45348, lsl #0
	movk x6, #5691, lsl #16
	movk x6, #13788, lsl #32
	movk x6, #131, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #85
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #92
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #99
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x1, #106
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #192, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	orr x20, x20, x5
	ldrb w5, [x1, #113]
	orr x20, x20, x5
22:
	add x7, x0, #0
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1216]
	add x7, x0, #7
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1224]
	add x7, x0, #14
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1232]
	add x7, x0, #21
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1240]
	add x7, x0, #28
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1248]
	add x7, x0, #35
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1256]
	add x7, x0, #42
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1264]
	add x7, x0, #49
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	str x4, [x3, #1272]
	movz x5, #0, lsl #0
	add x7, x0, #0
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #1, lsl #0
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #7
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #14
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #21
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #28
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #1, lsl #0
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #35
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #42
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	add x7, x0, #49
	ldr x4, [x7, #0]
	lsl x4, x4, #8
	lsr x4, x4, #8
	movz x6, #0, lsl #48
	add x4, x4, x6
	add x4, x4, x5
	lsr x5, x4, #56
	orr x20, x20, x5
	ldrb w5, [x0, #56]
	lsr x17, x5, #7
	movz x6, #127, lsl #0
	and x5, x5, x6
	orr x20, x20, x5
	str x17, [x3, #16]
	movz x4, #1, lsl #0
	str x4, [x3, #1344]
	movz x4, #0, lsl #48
	str x4, [x3, #1352]
	movz x4, #0, lsl #48
	str x4, [x3, #1360]
	movz x4, #0, lsl #48
	str x4, [x3, #1368]
	movz x4, #0, lsl #48
	str x4, [x3, #1376]
	movz x4, #0, lsl #48
	str x4, [x3, #1384]
	movz x4, #0, lsl #48
	str x4, [x3, #1392]
	movz x4, #0, lsl #48
	str x4, [x3, #1400]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1600, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1600]
	ldr x5, [x3, #1344]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1728]
	ldr x4, [x3, #1608]
	ldr x5, [x3, #1352]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1736]
	ldr x4, [x3, #1616]
	ldr x5, [x3, #1360]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1744]
	ldr x4, [x3, #1624]
	ldr x5, [x3, #1368]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1752]
	ldr x4, [x3, #1632]
	ldr x5, [x3, #1376]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #1760]
	ldr x4, [x3, #1640]
	ldr x5, [x3, #1384]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1768]
	ldr x4, [x3, #1648]
	ldr x5, [x3, #1392]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1776]
	ldr x4, [x3, #1656]
	ldr x5, [x3, #1400]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1784]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #576, lsl #0
	movz x2, #1472, lsl #0
	movz x3, #1600, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #576]
	ldr x5, [x3, #1344]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #448]
	ldr x4, [x3, #584]
	ldr x5, [x3, #1352]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #456]
	ldr x4, [x3, #592]
	ldr x5, [x3, #1360]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #464]
	ldr x4, [x3, #600]
	ldr x5, [x3, #1368]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #472]
	ldr x4, [x3, #608]
	ldr x5, [x3, #1376]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #480]
	ldr x4, [x3, #616]
	ldr x5, [x3, #1384]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #488]
	ldr x4, [x3, #624]
	ldr x5, [x3, #1392]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #496]
	ldr x4, [x3, #632]
	ldr x5, [x3, #1400]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #504]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #576, lsl #0
	movz x2, #1728, lsl #0
	movz x3, #448, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #576, lsl #0
	movz x2, #576, lsl #0
	movz x3, #1, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #704, lsl #0
	movz x2, #1728, lsl #0
	movz x3, #1, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #704, lsl #0
	movz x2, #704, lsl #0
	movz x3, #1728, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1088, lsl #0
	movz x2, #704, lsl #0
	movz x3, #448, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1600, lsl #0
	movz x2, #1088, lsl #0
	movz x3, #576, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	add x0, x3, #0
	bl {vg_gf448_r56_pow_p34}
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1088, lsl #0
	movz x2, #1088, lsl #0
	movz x3, #2752, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1600, lsl #0
	movz x2, #1088, lsl #0
	movz x3, #1, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1600, lsl #0
	movz x2, #1600, lsl #0
	movz x3, #448, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	movz x8, #2, lsl #0
23:
	sub x8, x8, #1
	cbnz x8, 24f
	ldr x4, [x3, #192]
	str x4, [x3, #4864]
	ldr x4, [x3, #200]
	str x4, [x3, #4872]
	ldr x4, [x3, #208]
	str x4, [x3, #4880]
	ldr x4, [x3, #216]
	str x4, [x3, #4888]
	ldr x4, [x3, #224]
	str x4, [x3, #4896]
	ldr x4, [x3, #232]
	str x4, [x3, #4904]
	ldr x4, [x3, #240]
	str x4, [x3, #4912]
	ldr x4, [x3, #248]
	str x4, [x3, #4920]
	ldr x4, [x3, #256]
	str x4, [x3, #4928]
	ldr x4, [x3, #264]
	str x4, [x3, #4936]
	ldr x4, [x3, #272]
	str x4, [x3, #4944]
	ldr x4, [x3, #280]
	str x4, [x3, #4952]
	ldr x4, [x3, #288]
	str x4, [x3, #4960]
	ldr x4, [x3, #296]
	str x4, [x3, #4968]
	ldr x4, [x3, #304]
	str x4, [x3, #4976]
	ldr x4, [x3, #312]
	str x4, [x3, #4984]
	ldr x4, [x3, #1728]
	str x4, [x3, #192]
	ldr x4, [x3, #1736]
	str x4, [x3, #200]
	ldr x4, [x3, #1744]
	str x4, [x3, #208]
	ldr x4, [x3, #1752]
	str x4, [x3, #216]
	ldr x4, [x3, #1760]
	str x4, [x3, #224]
	ldr x4, [x3, #1768]
	str x4, [x3, #232]
	ldr x4, [x3, #1776]
	str x4, [x3, #240]
	ldr x4, [x3, #1784]
	str x4, [x3, #248]
	b 25f
24:
	ldr x4, [x3, #1600]
	str x4, [x3, #192]
	ldr x4, [x3, #1608]
	str x4, [x3, #200]
	ldr x4, [x3, #1616]
	str x4, [x3, #208]
	ldr x4, [x3, #1624]
	str x4, [x3, #216]
	ldr x4, [x3, #1632]
	str x4, [x3, #224]
	ldr x4, [x3, #1640]
	str x4, [x3, #232]
	ldr x4, [x3, #1648]
	str x4, [x3, #240]
	ldr x4, [x3, #1656]
	str x4, [x3, #248]
25:
	mov v26.d[0], x30
	bl {vg_gf448_r56_reduce_x2}
	umov x30, v26.d[0]
	cbnz x8, 23b
	movz x5, #0, lsl #0
	ldr x4, [x3, #192]
	ldr x6, [x3, #4864]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #200]
	ldr x6, [x3, #4872]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #208]
	ldr x6, [x3, #4880]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #216]
	ldr x6, [x3, #4888]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #224]
	ldr x6, [x3, #4896]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #232]
	ldr x6, [x3, #4904]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #240]
	ldr x6, [x3, #4912]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #248]
	ldr x6, [x3, #4920]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #256]
	ldr x6, [x3, #4928]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #264]
	ldr x6, [x3, #4936]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #272]
	ldr x6, [x3, #4944]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #280]
	ldr x6, [x3, #4952]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #288]
	ldr x6, [x3, #4960]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #296]
	ldr x6, [x3, #4968]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #304]
	ldr x6, [x3, #4976]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #312]
	ldr x6, [x3, #4984]
	eor x4, x4, x6
	orr x5, x5, x4
	orr x20, x20, x5
	movz x4, #0, lsl #48
	str x4, [x3, #1728]
	movz x4, #0, lsl #48
	str x4, [x3, #1736]
	movz x4, #0, lsl #48
	str x4, [x3, #1744]
	movz x4, #0, lsl #48
	str x4, [x3, #1752]
	movz x4, #0, lsl #48
	str x4, [x3, #1760]
	movz x4, #0, lsl #48
	str x4, [x3, #1768]
	movz x4, #0, lsl #48
	str x4, [x3, #1776]
	movz x4, #0, lsl #48
	str x4, [x3, #1784]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1728]
	ldr x5, [x3, #1088]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1600]
	ldr x4, [x3, #1736]
	ldr x5, [x3, #1096]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1608]
	ldr x4, [x3, #1744]
	ldr x5, [x3, #1104]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1616]
	ldr x4, [x3, #1752]
	ldr x5, [x3, #1112]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1624]
	ldr x4, [x3, #1760]
	ldr x5, [x3, #1120]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #1632]
	ldr x4, [x3, #1768]
	ldr x5, [x3, #1128]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1640]
	ldr x4, [x3, #1776]
	ldr x5, [x3, #1136]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1648]
	ldr x4, [x3, #1784]
	ldr x5, [x3, #1144]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1656]
	ldr x4, [x3, #1088]
	str x4, [x3, #192]
	ldr x4, [x3, #1096]
	str x4, [x3, #200]
	ldr x4, [x3, #1104]
	str x4, [x3, #208]
	ldr x4, [x3, #1112]
	str x4, [x3, #216]
	ldr x4, [x3, #1120]
	str x4, [x3, #224]
	ldr x4, [x3, #1128]
	str x4, [x3, #232]
	ldr x4, [x3, #1136]
	str x4, [x3, #240]
	ldr x4, [x3, #1144]
	str x4, [x3, #248]
	mov v26.d[0], x30
	bl {vg_gf448_r56_reduce_x2}
	umov x30, v26.d[0]
	ldr x17, [x3, #16]
	movz x5, #0, lsl #0
	ldr x4, [x3, #192]
	orr x5, x5, x4
	ldr x4, [x3, #200]
	orr x5, x5, x4
	ldr x4, [x3, #208]
	orr x5, x5, x4
	ldr x4, [x3, #216]
	orr x5, x5, x4
	ldr x4, [x3, #224]
	orr x5, x5, x4
	ldr x4, [x3, #232]
	orr x5, x5, x4
	ldr x4, [x3, #240]
	orr x5, x5, x4
	ldr x4, [x3, #248]
	orr x5, x5, x4
	ldr x4, [x3, #256]
	orr x5, x5, x4
	ldr x4, [x3, #264]
	orr x5, x5, x4
	ldr x4, [x3, #272]
	orr x5, x5, x4
	ldr x4, [x3, #280]
	orr x5, x5, x4
	ldr x4, [x3, #288]
	orr x5, x5, x4
	ldr x4, [x3, #296]
	orr x5, x5, x4
	ldr x4, [x3, #304]
	orr x5, x5, x4
	ldr x4, [x3, #312]
	orr x5, x5, x4
	movz x6, #0, lsl #0
	subs x7, x6, x5
	adc x5, x6, x6
	and x5, x5, x17
	orr x20, x20, x5
	ldr x4, [x3, #192]
	movz x6, #1, lsl #0
	and x4, x4, x6
	eor x4, x4, x17
	movz x6, #0, lsl #0
	sub x17, x6, x4
	add x6, x17, #0
	ldr x4, [x3, #1088]
	ldr x5, [x3, #1600]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1088]
	str x5, [x3, #1600]
	ldr x4, [x3, #1096]
	ldr x5, [x3, #1608]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1096]
	str x5, [x3, #1608]
	ldr x4, [x3, #1104]
	ldr x5, [x3, #1616]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1104]
	str x5, [x3, #1616]
	ldr x4, [x3, #1112]
	ldr x5, [x3, #1624]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1112]
	str x5, [x3, #1624]
	ldr x4, [x3, #1120]
	ldr x5, [x3, #1632]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1120]
	str x5, [x3, #1632]
	ldr x4, [x3, #1128]
	ldr x5, [x3, #1640]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1128]
	str x5, [x3, #1640]
	ldr x4, [x3, #1136]
	ldr x5, [x3, #1648]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1136]
	str x5, [x3, #1648]
	ldr x4, [x3, #1144]
	ldr x5, [x3, #1656]
	eor x7, x4, x5
	and x7, x7, x6
	eor x4, x4, x7
	eor x5, x5, x7
	str x4, [x3, #1144]
	str x5, [x3, #1656]
	sub x19, x1, x3
	cbnz x19, 26f
	add x0, x1, #0
	b 27f
26:
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #832, lsl #0
	movz x2, #1088, lsl #0
	movz x3, #1344, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	ldr x4, [x3, #1216]
	str x4, [x3, #960]
	ldr x4, [x3, #1224]
	str x4, [x3, #968]
	ldr x4, [x3, #1232]
	str x4, [x3, #976]
	ldr x4, [x3, #1240]
	str x4, [x3, #984]
	ldr x4, [x3, #1248]
	str x4, [x3, #992]
	ldr x4, [x3, #1256]
	str x4, [x3, #1000]
	ldr x4, [x3, #1264]
	str x4, [x3, #1008]
	ldr x4, [x3, #1272]
	str x4, [x3, #1016]
	movz x4, #0, lsl #48
	str x4, [x3, #1728]
	movz x4, #0, lsl #48
	str x4, [x3, #1736]
	movz x4, #0, lsl #48
	str x4, [x3, #1744]
	movz x4, #0, lsl #48
	str x4, [x3, #1752]
	movz x4, #0, lsl #48
	str x4, [x3, #1760]
	movz x4, #0, lsl #48
	str x4, [x3, #1768]
	movz x4, #0, lsl #48
	str x4, [x3, #1776]
	movz x4, #0, lsl #48
	str x4, [x3, #1784]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1728]
	ldr x5, [x3, #832]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1600]
	ldr x4, [x3, #1736]
	ldr x5, [x3, #840]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1608]
	ldr x4, [x3, #1744]
	ldr x5, [x3, #848]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1616]
	ldr x4, [x3, #1752]
	ldr x5, [x3, #856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1624]
	ldr x4, [x3, #1760]
	ldr x5, [x3, #864]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #1632]
	ldr x4, [x3, #1768]
	ldr x5, [x3, #872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1640]
	ldr x4, [x3, #1776]
	ldr x5, [x3, #880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1648]
	ldr x4, [x3, #1784]
	ldr x5, [x3, #888]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #1656]
	ldr x4, [x3, #1600]
	str x4, [x3, #832]
	ldr x4, [x3, #1608]
	str x4, [x3, #840]
	ldr x4, [x3, #1616]
	str x4, [x3, #848]
	ldr x4, [x3, #1624]
	str x4, [x3, #856]
	ldr x4, [x3, #1632]
	str x4, [x3, #864]
	ldr x4, [x3, #1640]
	str x4, [x3, #872]
	ldr x4, [x3, #1648]
	str x4, [x3, #880]
	ldr x4, [x3, #1656]
	str x4, [x3, #888]
	add x0, x1, #0
	add x1, x3, #0
	sub x19, x0, x3
27:
	cbnz x19, 22b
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
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #832, lsl #0
	movz x2, #832, lsl #0
	movz x3, #2624, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	ldr x4, [x3, #1088]
	str x4, [x3, #8064]
	ldr x4, [x3, #1096]
	str x4, [x3, #8072]
	ldr x4, [x3, #1104]
	str x4, [x3, #8080]
	ldr x4, [x3, #1112]
	str x4, [x3, #8088]
	ldr x4, [x3, #1120]
	str x4, [x3, #8096]
	ldr x4, [x3, #1128]
	str x4, [x3, #8104]
	ldr x4, [x3, #1136]
	str x4, [x3, #8112]
	ldr x4, [x3, #1144]
	str x4, [x3, #8120]
	ldr x4, [x3, #1216]
	str x4, [x3, #4864]
	ldr x4, [x3, #1224]
	str x4, [x3, #4872]
	ldr x4, [x3, #1232]
	str x4, [x3, #4880]
	ldr x4, [x3, #1240]
	str x4, [x3, #4888]
	ldr x4, [x3, #1248]
	str x4, [x3, #4896]
	ldr x4, [x3, #1256]
	str x4, [x3, #4904]
	ldr x4, [x3, #1264]
	str x4, [x3, #4912]
	ldr x4, [x3, #1272]
	str x4, [x3, #4920]
	movz x4, #0, lsl #48
	str x4, [x3, #2496]
	movz x4, #0, lsl #48
	str x4, [x3, #2504]
	movz x4, #0, lsl #48
	str x4, [x3, #2512]
	movz x4, #0, lsl #48
	str x4, [x3, #2520]
	movz x4, #0, lsl #48
	str x4, [x3, #2528]
	movz x4, #0, lsl #48
	str x4, [x3, #2536]
	movz x4, #0, lsl #48
	str x4, [x3, #2544]
	movz x4, #0, lsl #48
	str x4, [x3, #2552]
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
	ldr x4, [x3, #832]
	str x4, [x3, #448]
	ldr x4, [x3, #840]
	str x4, [x3, #456]
	ldr x4, [x3, #848]
	str x4, [x3, #464]
	ldr x4, [x3, #856]
	str x4, [x3, #472]
	ldr x4, [x3, #864]
	str x4, [x3, #480]
	ldr x4, [x3, #872]
	str x4, [x3, #488]
	ldr x4, [x3, #880]
	str x4, [x3, #496]
	ldr x4, [x3, #888]
	str x4, [x3, #504]
	ldr x4, [x3, #960]
	str x4, [x3, #576]
	ldr x4, [x3, #968]
	str x4, [x3, #584]
	ldr x4, [x3, #976]
	str x4, [x3, #592]
	ldr x4, [x3, #984]
	str x4, [x3, #600]
	ldr x4, [x3, #992]
	str x4, [x3, #608]
	ldr x4, [x3, #1000]
	str x4, [x3, #616]
	ldr x4, [x3, #1008]
	str x4, [x3, #624]
	ldr x4, [x3, #1016]
	str x4, [x3, #632]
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
	movz x19, #0, lsl #0
	lsl x8, x19, #7
	lsl x9, x19, #6
	add x8, x8, x9
	add x8, x8, x3
	ldr x4, [x3, #448]
	str x4, [x8, #4992]
	ldr x4, [x3, #456]
	str x4, [x8, #5000]
	ldr x4, [x3, #464]
	str x4, [x8, #5008]
	ldr x4, [x3, #472]
	str x4, [x8, #5016]
	ldr x4, [x3, #480]
	str x4, [x8, #5024]
	ldr x4, [x3, #488]
	str x4, [x8, #5032]
	ldr x4, [x3, #496]
	str x4, [x8, #5040]
	ldr x4, [x3, #504]
	str x4, [x8, #5048]
	ldr x4, [x3, #576]
	str x4, [x8, #5056]
	ldr x4, [x3, #584]
	str x4, [x8, #5064]
	ldr x4, [x3, #592]
	str x4, [x8, #5072]
	ldr x4, [x3, #600]
	str x4, [x8, #5080]
	ldr x4, [x3, #608]
	str x4, [x8, #5088]
	ldr x4, [x3, #616]
	str x4, [x8, #5096]
	ldr x4, [x3, #624]
	str x4, [x8, #5104]
	ldr x4, [x3, #632]
	str x4, [x8, #5112]
	ldr x4, [x3, #704]
	str x4, [x8, #5120]
	ldr x4, [x3, #712]
	str x4, [x8, #5128]
	ldr x4, [x3, #720]
	str x4, [x8, #5136]
	ldr x4, [x3, #728]
	str x4, [x8, #5144]
	ldr x4, [x3, #736]
	str x4, [x8, #5152]
	ldr x4, [x3, #744]
	str x4, [x8, #5160]
	ldr x4, [x3, #752]
	str x4, [x8, #5168]
	ldr x4, [x3, #760]
	str x4, [x8, #5176]
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
	ldr x4, [x3, #448]
	str x4, [x3, #832]
	ldr x4, [x3, #456]
	str x4, [x3, #840]
	ldr x4, [x3, #464]
	str x4, [x3, #848]
	ldr x4, [x3, #472]
	str x4, [x3, #856]
	ldr x4, [x3, #480]
	str x4, [x3, #864]
	ldr x4, [x3, #488]
	str x4, [x3, #872]
	ldr x4, [x3, #496]
	str x4, [x3, #880]
	ldr x4, [x3, #504]
	str x4, [x3, #888]
	ldr x4, [x3, #576]
	str x4, [x3, #960]
	ldr x4, [x3, #584]
	str x4, [x3, #968]
	ldr x4, [x3, #592]
	str x4, [x3, #976]
	ldr x4, [x3, #600]
	str x4, [x3, #984]
	ldr x4, [x3, #608]
	str x4, [x3, #992]
	ldr x4, [x3, #616]
	str x4, [x3, #1000]
	ldr x4, [x3, #624]
	str x4, [x3, #1008]
	ldr x4, [x3, #632]
	str x4, [x3, #1016]
	ldr x4, [x3, #704]
	str x4, [x3, #1088]
	ldr x4, [x3, #712]
	str x4, [x3, #1096]
	ldr x4, [x3, #720]
	str x4, [x3, #1104]
	ldr x4, [x3, #728]
	str x4, [x3, #1112]
	ldr x4, [x3, #736]
	str x4, [x3, #1120]
	ldr x4, [x3, #744]
	str x4, [x3, #1128]
	ldr x4, [x3, #752]
	str x4, [x3, #1136]
	ldr x4, [x3, #760]
	str x4, [x3, #1144]
	ldr x4, [x3, #4992]
	str x4, [x3, #448]
	ldr x4, [x3, #5000]
	str x4, [x3, #456]
	ldr x4, [x3, #5008]
	str x4, [x3, #464]
	ldr x4, [x3, #5016]
	str x4, [x3, #472]
	ldr x4, [x3, #5024]
	str x4, [x3, #480]
	ldr x4, [x3, #5032]
	str x4, [x3, #488]
	ldr x4, [x3, #5040]
	str x4, [x3, #496]
	ldr x4, [x3, #5048]
	str x4, [x3, #504]
	ldr x4, [x3, #5056]
	str x4, [x3, #576]
	ldr x4, [x3, #5064]
	str x4, [x3, #584]
	ldr x4, [x3, #5072]
	str x4, [x3, #592]
	ldr x4, [x3, #5080]
	str x4, [x3, #600]
	ldr x4, [x3, #5088]
	str x4, [x3, #608]
	ldr x4, [x3, #5096]
	str x4, [x3, #616]
	ldr x4, [x3, #5104]
	str x4, [x3, #624]
	ldr x4, [x3, #5112]
	str x4, [x3, #632]
	ldr x4, [x3, #5120]
	str x4, [x3, #704]
	ldr x4, [x3, #5128]
	str x4, [x3, #712]
	ldr x4, [x3, #5136]
	str x4, [x3, #720]
	ldr x4, [x3, #5144]
	str x4, [x3, #728]
	ldr x4, [x3, #5152]
	str x4, [x3, #736]
	ldr x4, [x3, #5160]
	str x4, [x3, #744]
	ldr x4, [x3, #5168]
	str x4, [x3, #752]
	ldr x4, [x3, #5176]
	str x4, [x3, #760]
	movz x19, #1, lsl #0
28:
	add x0, x3, #0
	bl {vg_ed448_r56_point_add}
	lsl x8, x19, #7
	lsl x9, x19, #6
	add x8, x8, x9
	add x8, x8, x3
	ldr x4, [x3, #448]
	str x4, [x8, #4992]
	ldr x4, [x3, #456]
	str x4, [x8, #5000]
	ldr x4, [x3, #464]
	str x4, [x8, #5008]
	ldr x4, [x3, #472]
	str x4, [x8, #5016]
	ldr x4, [x3, #480]
	str x4, [x8, #5024]
	ldr x4, [x3, #488]
	str x4, [x8, #5032]
	ldr x4, [x3, #496]
	str x4, [x8, #5040]
	ldr x4, [x3, #504]
	str x4, [x8, #5048]
	ldr x4, [x3, #576]
	str x4, [x8, #5056]
	ldr x4, [x3, #584]
	str x4, [x8, #5064]
	ldr x4, [x3, #592]
	str x4, [x8, #5072]
	ldr x4, [x3, #600]
	str x4, [x8, #5080]
	ldr x4, [x3, #608]
	str x4, [x8, #5088]
	ldr x4, [x3, #616]
	str x4, [x8, #5096]
	ldr x4, [x3, #624]
	str x4, [x8, #5104]
	ldr x4, [x3, #632]
	str x4, [x8, #5112]
	ldr x4, [x3, #704]
	str x4, [x8, #5120]
	ldr x4, [x3, #712]
	str x4, [x8, #5128]
	ldr x4, [x3, #720]
	str x4, [x8, #5136]
	ldr x4, [x3, #728]
	str x4, [x8, #5144]
	ldr x4, [x3, #736]
	str x4, [x8, #5152]
	ldr x4, [x3, #744]
	str x4, [x8, #5160]
	ldr x4, [x3, #752]
	str x4, [x8, #5168]
	ldr x4, [x3, #760]
	str x4, [x8, #5176]
	add x19, x19, #1
	sub x9, x19, #8
	cbnz x9, 28b
	movz x4, #0, lsl #0
	str x4, [x3, #3528]
	str x4, [x3, #3536]
	movz x19, #0, lsl #0
	movz x6, #128, lsl #0
29:
	add x2, x3, x19
	ldrb w4, [x2, #3079]
	ldrb w5, [x2, #3078]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3077]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3076]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3075]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3074]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3073]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3072]
	lsl x4, x4, #1
	add x4, x4, x5
	add x4, x4, x6
	add x4, x4, #128
	movz x8, #255, lsl #0
	and x4, x4, x8
	sub x7, x4, #256
	movz x8, #128, lsl #0
	tst x4, x8
	csel x7, x4, x7, eq
	movz x8, #1, lsl #0
	tst x4, x8
	movz x9, #0, lsl #0
	csel x7, x9, x7, eq
	add x6, x6, x5
	add x6, x6, #128
	sub x6, x6, x7
	lsr x6, x6, #1
	strb w7, [x2, #3072]
	add x19, x19, #1
	sub x9, x19, #464
	cbnz x9, 29b
	add x10, x3, #3400
	add x10, x10, #3400
	add x2, x3, #3072
	movz x9, #58, lsl #0
210:
	ldr x4, [x2, #0]
	str x4, [x10, #0]
	add x2, x2, #8
	add x10, x10, #8
	sub x9, x9, #1
	cbnz x9, 210b
	movz x19, #0, lsl #0
	movz x8, #1, lsl #0
211:
	add x11, x3, x19
	ldrb w4, [x11, #2944]
	lsl x11, x19, #3
	add x11, x3, x11
	add x11, x11, #0
	lsr x5, x4, #0
	and x5, x5, x8
	strb w5, [x11, #3072]
	lsr x5, x4, #1
	and x5, x5, x8
	strb w5, [x11, #3073]
	lsr x5, x4, #2
	and x5, x5, x8
	strb w5, [x11, #3074]
	lsr x5, x4, #3
	and x5, x5, x8
	strb w5, [x11, #3075]
	lsr x5, x4, #4
	and x5, x5, x8
	strb w5, [x11, #3076]
	lsr x5, x4, #5
	and x5, x5, x8
	strb w5, [x11, #3077]
	lsr x5, x4, #6
	and x5, x5, x8
	strb w5, [x11, #3078]
	lsr x5, x4, #7
	and x5, x5, x8
	strb w5, [x11, #3079]
	add x19, x19, #1
	sub x11, x19, #57
	cbnz x11, 211b
	movz x4, #0, lsl #0
	str x4, [x3, #3528]
	str x4, [x3, #3536]
	movz x19, #0, lsl #0
	movz x6, #16, lsl #0
212:
	add x2, x3, x19
	ldrb w4, [x2, #3076]
	ldrb w5, [x2, #3075]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3074]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3073]
	lsl x4, x4, #1
	add x4, x4, x5
	ldrb w5, [x2, #3072]
	lsl x4, x4, #1
	add x4, x4, x5
	add x4, x4, x6
	add x4, x4, #16
	movz x8, #31, lsl #0
	and x4, x4, x8
	sub x7, x4, #32
	movz x8, #16, lsl #0
	tst x4, x8
	csel x7, x4, x7, eq
	movz x8, #1, lsl #0
	tst x4, x8
	movz x9, #0, lsl #0
	csel x7, x9, x7, eq
	add x6, x6, x5
	add x6, x6, #16
	sub x6, x6, x7
	lsr x6, x6, #1
	strb w7, [x2, #3072]
	add x19, x19, #1
	sub x9, x19, #464
	cbnz x9, 212b
	movz x4, #0, lsl #48
	str x4, [x3, #448]
	movz x4, #0, lsl #48
	str x4, [x3, #456]
	movz x4, #0, lsl #48
	str x4, [x3, #464]
	movz x4, #0, lsl #48
	str x4, [x3, #472]
	movz x4, #0, lsl #48
	str x4, [x3, #480]
	movz x4, #0, lsl #48
	str x4, [x3, #488]
	movz x4, #0, lsl #48
	str x4, [x3, #496]
	movz x4, #0, lsl #48
	str x4, [x3, #504]
	movz x4, #1, lsl #0
	str x4, [x3, #576]
	movz x4, #0, lsl #48
	str x4, [x3, #584]
	movz x4, #0, lsl #48
	str x4, [x3, #592]
	movz x4, #0, lsl #48
	str x4, [x3, #600]
	movz x4, #0, lsl #48
	str x4, [x3, #608]
	movz x4, #0, lsl #48
	str x4, [x3, #616]
	movz x4, #0, lsl #48
	str x4, [x3, #624]
	movz x4, #0, lsl #48
	str x4, [x3, #632]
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
	movz x4, #0, lsl #48
	str x4, [x3, #2496]
	movz x4, #0, lsl #48
	str x4, [x3, #2504]
	movz x4, #0, lsl #48
	str x4, [x3, #2512]
	movz x4, #0, lsl #48
	str x4, [x3, #2520]
	movz x4, #0, lsl #48
	str x4, [x3, #2528]
	movz x4, #0, lsl #48
	str x4, [x3, #2536]
	movz x4, #0, lsl #48
	str x4, [x3, #2544]
	movz x4, #0, lsl #48
	str x4, [x3, #2552]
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
	movz x19, #464, lsl #0
213:
	sub x19, x19, #1
	add x2, x3, x19
	add x2, x2, #3400
	add x2, x2, #3400
	ldrb w11, [x2, #0]
	add x7, x11, #0
	add x2, x3, x19
	ldrb w11, [x2, #3072]
	orr x9, x7, x11
	sub x4, x19, #1
	lsr x4, x4, #63
	orr x9, x9, x4
	cbz x9, 213b
	add x19, x19, #1
214:
	sub x19, x19, #1
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
	add x2, x3, x19
	add x2, x2, #3400
	add x2, x2, #3400
	ldrb w11, [x2, #0]
	cbnz x11, 215f
	b 216f
215:
	lsr x21, x11, #7
	movz x9, #256, lsl #0
	sub x9, x9, x11
	movz x8, #128, lsl #0
	tst x11, x8
	csel x11, x9, x11, ne
	lsr x11, x11, #1
	adrp x8, {VG_ED448_VERIFY_ODD_BASE}
	add x8, x8, {VG_ED448_VERIFY_ODD_BASE}
	lsl x9, x11, #7
	add x8, x8, x9
	ldr x4, [x8, #0]
	str x4, [x3, #832]
	ldr x4, [x8, #8]
	str x4, [x3, #840]
	ldr x4, [x8, #16]
	str x4, [x3, #848]
	ldr x4, [x8, #24]
	str x4, [x3, #856]
	ldr x4, [x8, #32]
	str x4, [x3, #864]
	ldr x4, [x8, #40]
	str x4, [x3, #872]
	ldr x4, [x8, #48]
	str x4, [x3, #880]
	ldr x4, [x8, #56]
	str x4, [x3, #888]
	ldr x4, [x8, #64]
	str x4, [x3, #960]
	ldr x4, [x8, #72]
	str x4, [x3, #968]
	ldr x4, [x8, #80]
	str x4, [x3, #976]
	ldr x4, [x8, #88]
	str x4, [x3, #984]
	ldr x4, [x8, #96]
	str x4, [x3, #992]
	ldr x4, [x8, #104]
	str x4, [x3, #1000]
	ldr x4, [x8, #112]
	str x4, [x3, #1008]
	ldr x4, [x8, #120]
	str x4, [x3, #1016]
	cbnz x21, 217f
	b 218f
217:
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
	str x4, [x3, #832]
	ldr x4, [x3, #2504]
	ldr x5, [x3, #840]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #840]
	ldr x4, [x3, #2512]
	ldr x5, [x3, #848]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #848]
	ldr x4, [x3, #2520]
	ldr x5, [x3, #856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #856]
	ldr x4, [x3, #2528]
	ldr x5, [x3, #864]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #864]
	ldr x4, [x3, #2536]
	ldr x5, [x3, #872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #872]
	ldr x4, [x3, #2544]
	ldr x5, [x3, #880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #880]
	ldr x4, [x3, #2552]
	ldr x5, [x3, #888]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #888]
218:
	str x21, [x3, #7360]
	str x22, [x3, #7368]
	str x23, [x3, #7376]
	str x24, [x3, #7384]
	str x25, [x3, #7392]
	str x26, [x3, #7400]
	str x27, [x3, #7408]
	str x28, [x3, #7416]
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	bl {vg_ed448_r56_add_affine}
	ldr x21, [x3, #7360]
	ldr x22, [x3, #7368]
	ldr x23, [x3, #7376]
	ldr x24, [x3, #7384]
	ldr x25, [x3, #7392]
	ldr x26, [x3, #7400]
	ldr x27, [x3, #7408]
	ldr x28, [x3, #7416]
216:
	add x2, x3, x19
	ldrb w11, [x2, #3072]
	cbnz x11, 219f
	b 220f
219:
	lsr x21, x11, #7
	movz x9, #256, lsl #0
	sub x9, x9, x11
	movz x8, #128, lsl #0
	tst x11, x8
	csel x11, x9, x11, ne
	lsr x11, x11, #1
	lsl x8, x11, #7
	lsl x9, x11, #6
	add x8, x8, x9
	add x8, x8, x3
	ldr x4, [x8, #4992]
	str x4, [x3, #832]
	ldr x4, [x8, #5000]
	str x4, [x3, #840]
	ldr x4, [x8, #5008]
	str x4, [x3, #848]
	ldr x4, [x8, #5016]
	str x4, [x3, #856]
	ldr x4, [x8, #5024]
	str x4, [x3, #864]
	ldr x4, [x8, #5032]
	str x4, [x3, #872]
	ldr x4, [x8, #5040]
	str x4, [x3, #880]
	ldr x4, [x8, #5048]
	str x4, [x3, #888]
	ldr x4, [x8, #5056]
	str x4, [x3, #960]
	ldr x4, [x8, #5064]
	str x4, [x3, #968]
	ldr x4, [x8, #5072]
	str x4, [x3, #976]
	ldr x4, [x8, #5080]
	str x4, [x3, #984]
	ldr x4, [x8, #5088]
	str x4, [x3, #992]
	ldr x4, [x8, #5096]
	str x4, [x3, #1000]
	ldr x4, [x8, #5104]
	str x4, [x3, #1008]
	ldr x4, [x8, #5112]
	str x4, [x3, #1016]
	ldr x4, [x8, #5120]
	str x4, [x3, #1088]
	ldr x4, [x8, #5128]
	str x4, [x3, #1096]
	ldr x4, [x8, #5136]
	str x4, [x3, #1104]
	ldr x4, [x8, #5144]
	str x4, [x3, #1112]
	ldr x4, [x8, #5152]
	str x4, [x3, #1120]
	ldr x4, [x8, #5160]
	str x4, [x3, #1128]
	ldr x4, [x8, #5168]
	str x4, [x3, #1136]
	ldr x4, [x8, #5176]
	str x4, [x3, #1144]
	cbnz x21, 221f
	b 222f
221:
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
	str x4, [x3, #832]
	ldr x4, [x3, #2504]
	ldr x5, [x3, #840]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #840]
	ldr x4, [x3, #2512]
	ldr x5, [x3, #848]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #848]
	ldr x4, [x3, #2520]
	ldr x5, [x3, #856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #856]
	ldr x4, [x3, #2528]
	ldr x5, [x3, #864]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #864]
	ldr x4, [x3, #2536]
	ldr x5, [x3, #872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #872]
	ldr x4, [x3, #2544]
	ldr x5, [x3, #880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #880]
	ldr x4, [x3, #2552]
	ldr x5, [x3, #888]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #888]
222:
	add x0, x3, #0
	bl {vg_ed448_r56_point_add}
220:
	add x9, x19, #0
	cbnz x9, 214b
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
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
	ldr x4, [x3, #8064]
	str x4, [x3, #448]
	ldr x4, [x3, #8072]
	str x4, [x3, #456]
	ldr x4, [x3, #8080]
	str x4, [x3, #464]
	ldr x4, [x3, #8088]
	str x4, [x3, #472]
	ldr x4, [x3, #8096]
	str x4, [x3, #480]
	ldr x4, [x3, #8104]
	str x4, [x3, #488]
	ldr x4, [x3, #8112]
	str x4, [x3, #496]
	ldr x4, [x3, #8120]
	str x4, [x3, #504]
	ldr x4, [x3, #4864]
	str x4, [x3, #576]
	ldr x4, [x3, #4872]
	str x4, [x3, #584]
	ldr x4, [x3, #4880]
	str x4, [x3, #592]
	ldr x4, [x3, #4888]
	str x4, [x3, #600]
	ldr x4, [x3, #4896]
	str x4, [x3, #608]
	ldr x4, [x3, #4904]
	str x4, [x3, #616]
	ldr x4, [x3, #4912]
	str x4, [x3, #624]
	ldr x4, [x3, #4920]
	str x4, [x3, #632]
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
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
	add x0, x3, #0
	bl {vg_ed448_r56_point_double}
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1600, lsl #0
	movz x2, #64, lsl #0
	movz x3, #704, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1728, lsl #0
	movz x2, #448, lsl #0
	movz x3, #320, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1856, lsl #0
	movz x2, #192, lsl #0
	movz x3, #704, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #1984, lsl #0
	movz x2, #576, lsl #0
	movz x3, #320, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	movz x19, #2, lsl #0
223:
	movz x8, #2, lsl #0
224:
	sub x8, x8, #1
	cbnz x8, 225f
	ldr x4, [x3, #192]
	str x4, [x3, #4864]
	ldr x4, [x3, #200]
	str x4, [x3, #4872]
	ldr x4, [x3, #208]
	str x4, [x3, #4880]
	ldr x4, [x3, #216]
	str x4, [x3, #4888]
	ldr x4, [x3, #224]
	str x4, [x3, #4896]
	ldr x4, [x3, #232]
	str x4, [x3, #4904]
	ldr x4, [x3, #240]
	str x4, [x3, #4912]
	ldr x4, [x3, #248]
	str x4, [x3, #4920]
	ldr x4, [x3, #256]
	str x4, [x3, #4928]
	ldr x4, [x3, #264]
	str x4, [x3, #4936]
	ldr x4, [x3, #272]
	str x4, [x3, #4944]
	ldr x4, [x3, #280]
	str x4, [x3, #4952]
	ldr x4, [x3, #288]
	str x4, [x3, #4960]
	ldr x4, [x3, #296]
	str x4, [x3, #4968]
	ldr x4, [x3, #304]
	str x4, [x3, #4976]
	ldr x4, [x3, #312]
	str x4, [x3, #4984]
	ldr x4, [x3, #1728]
	str x4, [x3, #192]
	ldr x4, [x3, #1736]
	str x4, [x3, #200]
	ldr x4, [x3, #1744]
	str x4, [x3, #208]
	ldr x4, [x3, #1752]
	str x4, [x3, #216]
	ldr x4, [x3, #1760]
	str x4, [x3, #224]
	ldr x4, [x3, #1768]
	str x4, [x3, #232]
	ldr x4, [x3, #1776]
	str x4, [x3, #240]
	ldr x4, [x3, #1784]
	str x4, [x3, #248]
	b 226f
225:
	ldr x4, [x3, #1600]
	str x4, [x3, #192]
	ldr x4, [x3, #1608]
	str x4, [x3, #200]
	ldr x4, [x3, #1616]
	str x4, [x3, #208]
	ldr x4, [x3, #1624]
	str x4, [x3, #216]
	ldr x4, [x3, #1632]
	str x4, [x3, #224]
	ldr x4, [x3, #1640]
	str x4, [x3, #232]
	ldr x4, [x3, #1648]
	str x4, [x3, #240]
	ldr x4, [x3, #1656]
	str x4, [x3, #248]
226:
	mov v26.d[0], x30
	bl {vg_gf448_r56_reduce_x2}
	umov x30, v26.d[0]
	cbnz x8, 224b
	movz x5, #0, lsl #0
	ldr x4, [x3, #192]
	ldr x6, [x3, #4864]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #200]
	ldr x6, [x3, #4872]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #208]
	ldr x6, [x3, #4880]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #216]
	ldr x6, [x3, #4888]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #224]
	ldr x6, [x3, #4896]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #232]
	ldr x6, [x3, #4904]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #240]
	ldr x6, [x3, #4912]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #248]
	ldr x6, [x3, #4920]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #256]
	ldr x6, [x3, #4928]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #264]
	ldr x6, [x3, #4936]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #272]
	ldr x6, [x3, #4944]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #280]
	ldr x6, [x3, #4952]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #288]
	ldr x6, [x3, #4960]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #296]
	ldr x6, [x3, #4968]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #304]
	ldr x6, [x3, #4976]
	eor x4, x4, x6
	orr x5, x5, x4
	ldr x4, [x3, #312]
	ldr x6, [x3, #4984]
	eor x4, x4, x6
	orr x5, x5, x4
	orr x20, x20, x5
	ldr x4, [x3, #1856]
	str x4, [x3, #1600]
	ldr x4, [x3, #1864]
	str x4, [x3, #1608]
	ldr x4, [x3, #1872]
	str x4, [x3, #1616]
	ldr x4, [x3, #1880]
	str x4, [x3, #1624]
	ldr x4, [x3, #1888]
	str x4, [x3, #1632]
	ldr x4, [x3, #1896]
	str x4, [x3, #1640]
	ldr x4, [x3, #1904]
	str x4, [x3, #1648]
	ldr x4, [x3, #1912]
	str x4, [x3, #1656]
	ldr x4, [x3, #1984]
	str x4, [x3, #1728]
	ldr x4, [x3, #1992]
	str x4, [x3, #1736]
	ldr x4, [x3, #2000]
	str x4, [x3, #1744]
	ldr x4, [x3, #2008]
	str x4, [x3, #1752]
	ldr x4, [x3, #2016]
	str x4, [x3, #1760]
	ldr x4, [x3, #2024]
	str x4, [x3, #1768]
	ldr x4, [x3, #2032]
	str x4, [x3, #1776]
	ldr x4, [x3, #2040]
	str x4, [x3, #1784]
	sub x19, x19, #1
	cbnz x19, 223b
	add x5, x20, #0
	movz x6, #0, lsl #0
	subs x7, x6, x5
	adc x5, x6, x6
	add x0, x5, #0
	ldr x19, [x3, #0]
	ldr x20, [x3, #8]
	ldr x30, [x3, #3008]
	ldr x21, [x3, #2880]
	ldr x22, [x3, #2888]
	ldr x23, [x3, #2896]
	ldr x24, [x3, #2904]
	ldr x25, [x3, #2912]
	ldr x26, [x3, #2920]
	ldr x27, [x3, #2928]
	ldr x28, [x3, #2936]
	ldr q8, [x3, #4736]
	ldr q9, [x3, #4752]
	ldr q10, [x3, #4768]
	ldr q11, [x3, #4784]
	ldr q12, [x3, #4800]
	ldr q13, [x3, #4816]
	ldr q14, [x3, #4832]
	ldr q15, [x3, #4848]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

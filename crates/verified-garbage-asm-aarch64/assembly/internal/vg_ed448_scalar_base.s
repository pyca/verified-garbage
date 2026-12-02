// The functions of `src/internal/vg_ed448_scalar_base.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_scalar_base:
	add x3, x2, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	str x19, [x3, #0]
	str x20, [x3, #8]
	add x20, x0, #0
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
	movz x5, #0, lsl #0
	add x4, x3, #64
20:
	str x5, [x4, #0]
	str x5, [x4, #8]
	str x5, [x4, #16]
	str x5, [x4, #24]
	str x5, [x4, #32]
	str x5, [x4, #40]
	str x5, [x4, #48]
	str x5, [x4, #56]
	add x4, x4, #64
	sub x6, x4, x3
	sub x6, x6, #2880
	cbnz x6, 20b
	movz x19, #0, lsl #0
	movz x8, #1, lsl #0
21:
	add x11, x1, x19
	ldrb w4, [x11, #0]
	lsl x11, x19, #3
	add x11, x3, x11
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
	add x1, x20, #0
	mov v8.d[0], x30
	movz x1, #57, lsl #0
	add x0, x3, #0
	bl {vg_ed448_r56_comb_base}
	umov x30, v8.d[0]
	mov v8.d[0], x30
	ldr x4, [x3, #64]
	str x4, [x3, #832]
	ldr x4, [x3, #72]
	str x4, [x3, #840]
	ldr x4, [x3, #80]
	str x4, [x3, #848]
	ldr x4, [x3, #88]
	str x4, [x3, #856]
	ldr x4, [x3, #96]
	str x4, [x3, #864]
	ldr x4, [x3, #104]
	str x4, [x3, #872]
	ldr x4, [x3, #112]
	str x4, [x3, #880]
	ldr x4, [x3, #120]
	str x4, [x3, #888]
	ldr x4, [x3, #192]
	str x4, [x3, #960]
	ldr x4, [x3, #200]
	str x4, [x3, #968]
	ldr x4, [x3, #208]
	str x4, [x3, #976]
	ldr x4, [x3, #216]
	str x4, [x3, #984]
	ldr x4, [x3, #224]
	str x4, [x3, #992]
	ldr x4, [x3, #232]
	str x4, [x3, #1000]
	ldr x4, [x3, #240]
	str x4, [x3, #1008]
	ldr x4, [x3, #248]
	str x4, [x3, #1016]
	ldr x4, [x3, #320]
	str x4, [x3, #1088]
	ldr x4, [x3, #328]
	str x4, [x3, #1096]
	ldr x4, [x3, #336]
	str x4, [x3, #1104]
	ldr x4, [x3, #344]
	str x4, [x3, #1112]
	ldr x4, [x3, #352]
	str x4, [x3, #1120]
	ldr x4, [x3, #360]
	str x4, [x3, #1128]
	ldr x4, [x3, #368]
	str x4, [x3, #1136]
	ldr x4, [x3, #376]
	str x4, [x3, #1144]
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
	ldr x4, [x3, #1088]
	str x4, [x3, #704]
	ldr x4, [x3, #1096]
	str x4, [x3, #712]
	ldr x4, [x3, #1104]
	str x4, [x3, #720]
	ldr x4, [x3, #1112]
	str x4, [x3, #728]
	ldr x4, [x3, #1120]
	str x4, [x3, #736]
	ldr x4, [x3, #1128]
	str x4, [x3, #744]
	ldr x4, [x3, #1136]
	str x4, [x3, #752]
	ldr x4, [x3, #1144]
	str x4, [x3, #760]
	movz w19, #4, lsl #0
22:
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
	add x0, x3, #0
	bl {vg_ed448_r56_point_add}
	sub x19, x19, #1
	cbnz x19, 22b
	ldr x4, [x3, #64]
	str x4, [x3, #832]
	ldr x4, [x3, #72]
	str x4, [x3, #840]
	ldr x4, [x3, #80]
	str x4, [x3, #848]
	ldr x4, [x3, #88]
	str x4, [x3, #856]
	ldr x4, [x3, #96]
	str x4, [x3, #864]
	ldr x4, [x3, #104]
	str x4, [x3, #872]
	ldr x4, [x3, #112]
	str x4, [x3, #880]
	ldr x4, [x3, #120]
	str x4, [x3, #888]
	ldr x4, [x3, #192]
	str x4, [x3, #960]
	ldr x4, [x3, #200]
	str x4, [x3, #968]
	ldr x4, [x3, #208]
	str x4, [x3, #976]
	ldr x4, [x3, #216]
	str x4, [x3, #984]
	ldr x4, [x3, #224]
	str x4, [x3, #992]
	ldr x4, [x3, #232]
	str x4, [x3, #1000]
	ldr x4, [x3, #240]
	str x4, [x3, #1008]
	ldr x4, [x3, #248]
	str x4, [x3, #1016]
	ldr x4, [x3, #320]
	str x4, [x3, #1088]
	ldr x4, [x3, #328]
	str x4, [x3, #1096]
	ldr x4, [x3, #336]
	str x4, [x3, #1104]
	ldr x4, [x3, #344]
	str x4, [x3, #1112]
	ldr x4, [x3, #352]
	str x4, [x3, #1120]
	ldr x4, [x3, #360]
	str x4, [x3, #1128]
	ldr x4, [x3, #368]
	str x4, [x3, #1136]
	ldr x4, [x3, #376]
	str x4, [x3, #1144]
	add x0, x3, #0
	bl {vg_ed448_r56_point_add}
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
	umov x30, v8.d[0]
	ldr x4, [x3, #320]
	str x4, [x3, #1600]
	ldr x4, [x3, #328]
	str x4, [x3, #1608]
	ldr x4, [x3, #336]
	str x4, [x3, #1616]
	ldr x4, [x3, #344]
	str x4, [x3, #1624]
	ldr x4, [x3, #352]
	str x4, [x3, #1632]
	ldr x4, [x3, #360]
	str x4, [x3, #1640]
	ldr x4, [x3, #368]
	str x4, [x3, #1648]
	ldr x4, [x3, #376]
	str x4, [x3, #1656]
	mov v8.d[0], x30
	add x0, x3, #0
	bl {vg_gf448_r56_pow_p34}
	umov x30, v8.d[0]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2752, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #2, lsl #0
	bl {vg_gf448_r56_sqr}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #2752, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #320, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	add x1, x20, #0
	ldr x4, [x3, #192]
	str x4, [x3, #448]
	ldr x4, [x3, #200]
	str x4, [x3, #456]
	ldr x4, [x3, #208]
	str x4, [x3, #464]
	ldr x4, [x3, #216]
	str x4, [x3, #472]
	ldr x4, [x3, #224]
	str x4, [x3, #480]
	ldr x4, [x3, #232]
	str x4, [x3, #488]
	ldr x4, [x3, #240]
	str x4, [x3, #496]
	ldr x4, [x3, #248]
	str x4, [x3, #504]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #192, lsl #0
	movz x2, #64, lsl #0
	movz x3, #2752, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x30
	bl {vg_gf448_r56_reduce_x2}
	umov x30, v26.d[0]
	ldr x4, [x3, #192]
	lsl x4, x4, #63
	lsr x4, x4, #56
	strb w4, [x1, #56]
	ldr x4, [x3, #448]
	str x4, [x3, #192]
	ldr x4, [x3, #456]
	str x4, [x3, #200]
	ldr x4, [x3, #464]
	str x4, [x3, #208]
	ldr x4, [x3, #472]
	str x4, [x3, #216]
	ldr x4, [x3, #480]
	str x4, [x3, #224]
	ldr x4, [x3, #488]
	str x4, [x3, #232]
	ldr x4, [x3, #496]
	str x4, [x3, #240]
	ldr x4, [x3, #504]
	str x4, [x3, #248]
	mov v26.d[0], x19
	mov v26.d[1], x30
	add x19, x1, #0
	add x0, x3, #0
	movz x1, #192, lsl #0
	movz x2, #192, lsl #0
	movz x3, #2752, lsl #0
	bl {vg_gf448_r56_mul}
	add x1, x19, #0
	umov x19, v26.d[0]
	umov x30, v26.d[1]
	mov v26.d[0], x30
	bl {vg_gf448_r56_reduce_x2}
	umov x30, v26.d[0]
	ldr x4, [x3, #200]
	lsl x4, x4, #28
	ldr x5, [x3, #192]
	add x4, x4, x5
	strb w4, [x1, #0]
	lsr x4, x4, #8
	strb w4, [x1, #1]
	lsr x4, x4, #8
	strb w4, [x1, #2]
	lsr x4, x4, #8
	strb w4, [x1, #3]
	lsr x4, x4, #8
	strb w4, [x1, #4]
	lsr x4, x4, #8
	strb w4, [x1, #5]
	lsr x4, x4, #8
	strb w4, [x1, #6]
	lsr x4, x4, #8
	ldr x4, [x3, #216]
	lsl x4, x4, #28
	ldr x5, [x3, #208]
	add x4, x4, x5
	strb w4, [x1, #7]
	lsr x4, x4, #8
	strb w4, [x1, #8]
	lsr x4, x4, #8
	strb w4, [x1, #9]
	lsr x4, x4, #8
	strb w4, [x1, #10]
	lsr x4, x4, #8
	strb w4, [x1, #11]
	lsr x4, x4, #8
	strb w4, [x1, #12]
	lsr x4, x4, #8
	strb w4, [x1, #13]
	lsr x4, x4, #8
	ldr x4, [x3, #232]
	lsl x4, x4, #28
	ldr x5, [x3, #224]
	add x4, x4, x5
	strb w4, [x1, #14]
	lsr x4, x4, #8
	strb w4, [x1, #15]
	lsr x4, x4, #8
	strb w4, [x1, #16]
	lsr x4, x4, #8
	strb w4, [x1, #17]
	lsr x4, x4, #8
	strb w4, [x1, #18]
	lsr x4, x4, #8
	strb w4, [x1, #19]
	lsr x4, x4, #8
	strb w4, [x1, #20]
	lsr x4, x4, #8
	ldr x4, [x3, #248]
	lsl x4, x4, #28
	ldr x5, [x3, #240]
	add x4, x4, x5
	strb w4, [x1, #21]
	lsr x4, x4, #8
	strb w4, [x1, #22]
	lsr x4, x4, #8
	strb w4, [x1, #23]
	lsr x4, x4, #8
	strb w4, [x1, #24]
	lsr x4, x4, #8
	strb w4, [x1, #25]
	lsr x4, x4, #8
	strb w4, [x1, #26]
	lsr x4, x4, #8
	strb w4, [x1, #27]
	lsr x4, x4, #8
	ldr x4, [x3, #264]
	lsl x4, x4, #28
	ldr x5, [x3, #256]
	add x4, x4, x5
	strb w4, [x1, #28]
	lsr x4, x4, #8
	strb w4, [x1, #29]
	lsr x4, x4, #8
	strb w4, [x1, #30]
	lsr x4, x4, #8
	strb w4, [x1, #31]
	lsr x4, x4, #8
	strb w4, [x1, #32]
	lsr x4, x4, #8
	strb w4, [x1, #33]
	lsr x4, x4, #8
	strb w4, [x1, #34]
	lsr x4, x4, #8
	ldr x4, [x3, #280]
	lsl x4, x4, #28
	ldr x5, [x3, #272]
	add x4, x4, x5
	strb w4, [x1, #35]
	lsr x4, x4, #8
	strb w4, [x1, #36]
	lsr x4, x4, #8
	strb w4, [x1, #37]
	lsr x4, x4, #8
	strb w4, [x1, #38]
	lsr x4, x4, #8
	strb w4, [x1, #39]
	lsr x4, x4, #8
	strb w4, [x1, #40]
	lsr x4, x4, #8
	strb w4, [x1, #41]
	lsr x4, x4, #8
	ldr x4, [x3, #296]
	lsl x4, x4, #28
	ldr x5, [x3, #288]
	add x4, x4, x5
	strb w4, [x1, #42]
	lsr x4, x4, #8
	strb w4, [x1, #43]
	lsr x4, x4, #8
	strb w4, [x1, #44]
	lsr x4, x4, #8
	strb w4, [x1, #45]
	lsr x4, x4, #8
	strb w4, [x1, #46]
	lsr x4, x4, #8
	strb w4, [x1, #47]
	lsr x4, x4, #8
	strb w4, [x1, #48]
	lsr x4, x4, #8
	ldr x4, [x3, #312]
	lsl x4, x4, #28
	ldr x5, [x3, #304]
	add x4, x4, x5
	strb w4, [x1, #49]
	lsr x4, x4, #8
	strb w4, [x1, #50]
	lsr x4, x4, #8
	strb w4, [x1, #51]
	lsr x4, x4, #8
	strb w4, [x1, #52]
	lsr x4, x4, #8
	strb w4, [x1, #53]
	lsr x4, x4, #8
	strb w4, [x1, #54]
	lsr x4, x4, #8
	strb w4, [x1, #55]
	lsr x4, x4, #8
	ldr x19, [x3, #0]
	ldr x20, [x3, #8]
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
	ret
	.p2align 6

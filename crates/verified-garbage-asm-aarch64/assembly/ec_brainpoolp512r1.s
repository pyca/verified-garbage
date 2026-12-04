// The functions of `src/ec_brainpoolp512r1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_public_key:
	add x4, x2, #0
	add x3, x1, #0
	add x2, x1, #0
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
	ldr x1, [x0, #576]
	str x1, [x0, #960]
	ldr x1, [x0, #584]
	str x1, [x0, #968]
	ldr x1, [x0, #592]
	str x1, [x0, #976]
	ldr x1, [x0, #600]
	str x1, [x0, #984]
	ldr x1, [x0, #608]
	str x1, [x0, #992]
	ldr x1, [x0, #616]
	str x1, [x0, #1000]
	ldr x1, [x0, #624]
	str x1, [x0, #1008]
	ldr x1, [x0, #632]
	str x1, [x0, #1016]
	ldr x1, [x0, #640]
	str x1, [x0, #1024]
	ldr x1, [x0, #648]
	str x1, [x0, #1032]
	ldr x1, [x0, #656]
	str x1, [x0, #1040]
	ldr x1, [x0, #664]
	str x1, [x0, #1048]
	ldr x1, [x0, #672]
	str x1, [x0, #1056]
	ldr x1, [x0, #680]
	str x1, [x0, #1064]
	ldr x1, [x0, #688]
	str x1, [x0, #1072]
	ldr x1, [x0, #696]
	str x1, [x0, #1080]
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
	mov v29.d[0], x30
	bl {vg_brainpoolp512r1_mul}
	umov x30, v29.d[0]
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
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #2496
	add x25, x0, #1024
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
	add x23, x0, #2816
	add x25, x0, #2496
	add x24, x0, #320
	bl {vg_brainpoolp512r1_prod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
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
	sbc x2, x7, x7
	ldr x1, [x0, #2880]
	and x1, x1, x2
	str x1, [x0, #2880]
	ldr x3, [x0, #2880]
	movz x1, #4, lsl #0
	and x1, x1, x3
	strb w1, [x20, #0]
	add x6, x20, #1
	ldr x1, [x0, #2304]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #56]
	ldr x1, [x0, #2312]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #48]
	ldr x1, [x0, #2320]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #40]
	ldr x1, [x0, #2328]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #32]
	ldr x1, [x0, #2336]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #24]
	ldr x1, [x0, #2344]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #16]
	ldr x1, [x0, #2352]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #8]
	ldr x1, [x0, #2360]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #0]
	ldr x1, [x0, #2816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #120]
	ldr x1, [x0, #2824]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #112]
	ldr x1, [x0, #2832]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #104]
	ldr x1, [x0, #2840]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #96]
	ldr x1, [x0, #2848]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #88]
	ldr x1, [x0, #2856]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #80]
	ldr x1, [x0, #2864]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #72]
	ldr x1, [x0, #2872]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #64]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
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
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

// The functions of `src/ecdh_brainpoolp320r1.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_brainpoolp320r1:
	add x4, x3, #0
	add x6, x2, #0
	add x3, x1, #0
	add x2, x2, #1
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp320r1_setup}
	ldr x30, [x0, #56]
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
	movz x1, #21241, lsl #0
	movk x1, #29755, lsl #16
	movk x1, #59530, lsl #32
	movk x1, #39246, lsl #48
	str x1, [x0, #1624]
	movz x1, #30959, lsl #0
	movk x1, #36969, lsl #16
	movk x1, #35469, lsl #32
	movk x1, #49735, lsl #48
	str x1, [x0, #1632]
	movz x1, #46710, lsl #0
	movk x1, #12485, lsl #16
	movk x1, #34847, lsl #32
	movk x1, #8012, lsl #48
	str x1, [x0, #1640]
	movz x1, #54994, lsl #0
	movk x1, #58900, lsl #16
	movk x1, #43364, lsl #32
	movk x1, #21589, lsl #48
	str x1, [x0, #1648]
	movz x1, #37458, lsl #0
	movk x1, #27693, lsl #16
	movk x1, #47690, lsl #32
	movk x1, #41561, lsl #48
	str x1, [x0, #1656]
	movz x1, #56090, lsl #0
	movk x1, #49137, lsl #16
	movk x1, #22776, lsl #32
	movk x1, #51502, lsl #48
	str x1, [x0, #1664]
	movz x1, #31493, lsl #0
	movk x1, #8324, lsl #16
	movk x1, #48094, lsl #32
	movk x1, #5306, lsl #48
	str x1, [x0, #1672]
	movz x1, #36601, lsl #0
	movk x1, #38493, lsl #16
	movk x1, #57818, lsl #32
	movk x1, #6230, lsl #48
	str x1, [x0, #1680]
	movz x1, #269, lsl #0
	movk x1, #8861, lsl #16
	movk x1, #40050, lsl #32
	movk x1, #37242, lsl #48
	str x1, [x0, #1688]
	movz x1, #21352, lsl #0
	movk x1, #10632, lsl #16
	movk x1, #45002, lsl #32
	movk x1, #37686, lsl #48
	str x1, [x0, #1696]
	add x2, x6, #41
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #1504]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1512]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1520]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1528]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1536]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	mov v28.d[0], x30
	bl {vg_brainpoolp320r1_check_point}
	umov x30, v28.d[0]
	movz x1, #13568, lsl #0
	movk x1, #23663, lsl #16
	movk x1, #58758, lsl #32
	movk x1, #25058, lsl #48
	str x1, [x0, #544]
	movz x1, #39103, lsl #0
	movk x1, #28773, lsl #16
	movk x1, #49089, lsl #32
	movk x1, #40714, lsl #48
	str x1, [x0, #552]
	movz x1, #37132, lsl #0
	movk x1, #54576, lsl #16
	movk x1, #1601, lsl #32
	movk x1, #21989, lsl #48
	str x1, [x0, #560]
	movz x1, #16987, lsl #0
	movk x1, #50131, lsl #16
	movk x1, #58520, lsl #32
	movk x1, #61942, lsl #48
	str x1, [x0, #568]
	movz x1, #23241, lsl #0
	movk x1, #3872, lsl #16
	movk x1, #33054, lsl #32
	movk x1, #4839, lsl #48
	str x1, [x0, #576]
	ldr x1, [x0, #1584]
	str x1, [x0, #624]
	ldr x1, [x0, #1592]
	str x1, [x0, #632]
	ldr x1, [x0, #1600]
	str x1, [x0, #640]
	ldr x1, [x0, #1608]
	str x1, [x0, #648]
	ldr x1, [x0, #1616]
	str x1, [x0, #656]
	ldr x1, [x0, #1784]
	str x1, [x0, #664]
	ldr x1, [x0, #1792]
	str x1, [x0, #672]
	ldr x1, [x0, #1800]
	str x1, [x0, #680]
	ldr x1, [x0, #1808]
	str x1, [x0, #688]
	ldr x1, [x0, #1816]
	str x1, [x0, #696]
	movz x1, #13568, lsl #0
	movk x1, #23663, lsl #16
	movk x1, #58758, lsl #32
	movk x1, #25058, lsl #48
	str x1, [x0, #344]
	movz x1, #39103, lsl #0
	movk x1, #28773, lsl #16
	movk x1, #49089, lsl #32
	movk x1, #40714, lsl #48
	str x1, [x0, #352]
	movz x1, #37132, lsl #0
	movk x1, #54576, lsl #16
	movk x1, #1601, lsl #32
	movk x1, #21989, lsl #48
	str x1, [x0, #360]
	movz x1, #16987, lsl #0
	movk x1, #50131, lsl #16
	movk x1, #58520, lsl #32
	movk x1, #61942, lsl #48
	str x1, [x0, #368]
	movz x1, #23241, lsl #0
	movk x1, #3872, lsl #16
	movk x1, #33054, lsl #32
	movk x1, #4839, lsl #48
	str x1, [x0, #376]
	mov v29.d[0], x30
	bl {vg_brainpoolp320r1_mul}
	umov x30, v29.d[0]
	movz x1, #56090, lsl #0
	movk x1, #49137, lsl #16
	movk x1, #22776, lsl #32
	movk x1, #51502, lsl #48
	str x1, [x0, #344]
	movz x1, #31493, lsl #0
	movk x1, #8324, lsl #16
	movk x1, #48094, lsl #32
	movk x1, #5306, lsl #48
	str x1, [x0, #352]
	movz x1, #36601, lsl #0
	movk x1, #38493, lsl #16
	movk x1, #57818, lsl #32
	movk x1, #6230, lsl #48
	str x1, [x0, #360]
	movz x1, #269, lsl #0
	movk x1, #8861, lsl #16
	movk x1, #40050, lsl #32
	movk x1, #37242, lsl #48
	str x1, [x0, #368]
	movz x1, #21352, lsl #0
	movk x1, #10632, lsl #16
	movk x1, #45002, lsl #32
	movk x1, #37686, lsl #48
	str x1, [x0, #376]
	ldr x1, [x0, #64]
	str x1, [x0, #3192]
	ldr x1, [x0, #72]
	str x1, [x0, #3200]
	ldr x1, [x0, #80]
	str x1, [x0, #3208]
	ldr x1, [x0, #88]
	str x1, [x0, #3216]
	ldr x1, [x0, #96]
	str x1, [x0, #3224]
	ldr x1, [x0, #704]
	str x1, [x0, #3232]
	ldr x1, [x0, #712]
	str x1, [x0, #3240]
	ldr x1, [x0, #720]
	str x1, [x0, #3248]
	ldr x1, [x0, #728]
	str x1, [x0, #3256]
	ldr x1, [x0, #736]
	str x1, [x0, #3264]
	movz x1, #57056, lsl #0
	movk x1, #17072, lsl #16
	movk x1, #44433, lsl #32
	movk x1, #20578, lsl #48
	str x1, [x0, #3272]
	movz x1, #7825, lsl #0
	movk x1, #49465, lsl #16
	movk x1, #11222, lsl #32
	movk x1, #53974, lsl #48
	str x1, [x0, #3280]
	movz x1, #61122, lsl #0
	movk x1, #29245, lsl #16
	movk x1, #2164, lsl #32
	movk x1, #55850, lsl #48
	str x1, [x0, #3288]
	movz x1, #6630, lsl #0
	movk x1, #46097, lsl #16
	movk x1, #41195, lsl #32
	movk x1, #1551, lsl #48
	str x1, [x0, #3296]
	movz x1, #28520, lsl #0
	movk x1, #63141, lsl #16
	movk x1, #62281, lsl #32
	movk x1, #25317, lsl #48
	str x1, [x0, #3304]
	movz x1, #40553, lsl #0
	movk x1, #10890, lsl #16
	movk x1, #39842, lsl #32
	movk x1, #15646, lsl #48
	str x1, [x0, #3312]
	mov v29.d[0], x30
	bl {vg_inv5}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1424
	add x22, x0, #624
	add x23, x0, #1224
	bl {vg_brainpoolp320r1_prod}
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
	add x21, x0, #1464
	add x22, x0, #1424
	add x23, x0, #224
	bl {vg_brainpoolp320r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1344]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1352]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1360]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1368]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1376]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1344]
	ldr x2, [x0, #1352]
	orr x1, x1, x2
	ldr x2, [x0, #1360]
	orr x1, x1, x2
	ldr x2, [x0, #1368]
	orr x1, x1, x2
	ldr x2, [x0, #1376]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #704]
	ldr x2, [x0, #712]
	orr x1, x1, x2
	ldr x2, [x0, #720]
	orr x1, x1, x2
	ldr x2, [x0, #728]
	orr x1, x1, x2
	ldr x2, [x0, #736]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x3, [x0, #1824]
	ldr x1, [x0, #1464]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1472]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #1480]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #1488]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #1496]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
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
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

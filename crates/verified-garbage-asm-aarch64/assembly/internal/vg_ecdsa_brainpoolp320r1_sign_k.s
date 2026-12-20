// The functions of `src/internal/vg_ecdsa_brainpoolp320r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp320r1_sign_k:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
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
	bl {vg_brainpoolp320r1_comb}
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
	movz x1, #43482, lsl #0
	movk x1, #52636, lsl #16
	movk x1, #33134, lsl #32
	movk x1, #56023, lsl #48
	str x1, [x0, #3272]
	movz x1, #42234, lsl #0
	movk x1, #52789, lsl #16
	movk x1, #31921, lsl #32
	movk x1, #56833, lsl #48
	str x1, [x0, #3280]
	movz x1, #62979, lsl #0
	movk x1, #24798, lsl #16
	movk x1, #62424, lsl #32
	movk x1, #18097, lsl #48
	str x1, [x0, #3288]
	movz x1, #58742, lsl #0
	movk x1, #44381, lsl #16
	movk x1, #56404, lsl #32
	movk x1, #2965, lsl #48
	str x1, [x0, #3296]
	movz x1, #61114, lsl #0
	movk x1, #60453, lsl #16
	movk x1, #60115, lsl #32
	movk x1, #25388, lsl #48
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
	ldr x8, [x0, #1464]
	ldr x9, [x0, #1472]
	ldr x10, [x0, #1480]
	ldr x11, [x0, #1488]
	ldr x12, [x0, #1496]
	ldr x2, [x0, #184]
	adds x8, x8, x2
	ldr x2, [x0, #192]
	adcs x9, x9, x2
	ldr x2, [x0, #200]
	adcs x10, x10, x2
	ldr x2, [x0, #208]
	adcs x11, x11, x2
	ldr x2, [x0, #216]
	adcs x12, x12, x2
	adc x13, x7, x7
	ldr x2, [x0, #104]
	subs x1, x8, x2
	ldr x2, [x0, #112]
	sbcs x3, x9, x2
	ldr x2, [x0, #120]
	sbcs x4, x10, x2
	ldr x2, [x0, #128]
	sbcs x5, x11, x2
	ldr x2, [x0, #136]
	sbcs x6, x12, x2
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	str x8, [x0, #1504]
	str x9, [x0, #1512]
	str x10, [x0, #1520]
	str x11, [x0, #1528]
	str x12, [x0, #1536]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1544
	add x22, x0, #1304
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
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
	ldr x1, [x0, #1304]
	ldr x2, [x0, #104]
	subs x16, x1, x2
	ldr x1, [x0, #1312]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #1320]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1328]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1336]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1304]
	ldr x2, [x0, #1312]
	orr x1, x1, x2
	ldr x2, [x0, #1320]
	orr x1, x1, x2
	ldr x2, [x0, #1328]
	orr x1, x1, x2
	ldr x2, [x0, #1336]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1504]
	ldr x2, [x0, #1512]
	orr x1, x1, x2
	ldr x2, [x0, #1520]
	orr x1, x1, x2
	ldr x2, [x0, #1528]
	orr x1, x1, x2
	ldr x2, [x0, #1536]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x1, [x0, #104]
	str x1, [x0, #3192]
	ldr x1, [x0, #112]
	str x1, [x0, #3200]
	ldr x1, [x0, #120]
	str x1, [x0, #3208]
	ldr x1, [x0, #128]
	str x1, [x0, #3216]
	ldr x1, [x0, #136]
	str x1, [x0, #3224]
	ldr x1, [x0, #1544]
	str x1, [x0, #3232]
	ldr x1, [x0, #1552]
	str x1, [x0, #3240]
	ldr x1, [x0, #1560]
	str x1, [x0, #3248]
	ldr x1, [x0, #1568]
	str x1, [x0, #3256]
	ldr x1, [x0, #1576]
	str x1, [x0, #3264]
	movz x1, #46319, lsl #0
	movk x1, #18126, lsl #16
	movk x1, #38368, lsl #32
	movk x1, #17808, lsl #48
	str x1, [x0, #3272]
	movz x1, #7050, lsl #0
	movk x1, #4892, lsl #16
	movk x1, #33158, lsl #32
	movk x1, #30945, lsl #48
	str x1, [x0, #3280]
	movz x1, #31573, lsl #0
	movk x1, #17515, lsl #16
	movk x1, #22046, lsl #32
	movk x1, #57734, lsl #48
	str x1, [x0, #3288]
	movz x1, #42042, lsl #0
	movk x1, #20605, lsl #16
	movk x1, #17392, lsl #32
	movk x1, #51332, lsl #48
	str x1, [x0, #3296]
	movz x1, #61463, lsl #0
	movk x1, #45712, lsl #16
	movk x1, #4501, lsl #32
	movk x1, #43032, lsl #48
	str x1, [x0, #3304]
	movz x1, #16911, lsl #0
	movk x1, #64610, lsl #16
	movk x1, #58677, lsl #32
	movk x1, #27970, lsl #48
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
	add x21, x0, #1584
	add x22, x0, #1504
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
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
	add x21, x0, #1624
	add x22, x0, #1344
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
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
	add x21, x0, #1664
	add x22, x0, #1384
	add x23, x0, #464
	bl {vg_brainpoolp320r1_prod_n}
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
	add x21, x0, #1704
	add x22, x0, #1584
	add x23, x0, #1624
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1704]
	ldr x9, [x0, #1712]
	ldr x10, [x0, #1720]
	ldr x11, [x0, #1728]
	ldr x12, [x0, #1736]
	ldr x2, [x0, #1664]
	adds x8, x8, x2
	ldr x2, [x0, #1672]
	adcs x9, x9, x2
	ldr x2, [x0, #1680]
	adcs x10, x10, x2
	ldr x2, [x0, #1688]
	adcs x11, x11, x2
	ldr x2, [x0, #1696]
	adcs x12, x12, x2
	adc x13, x7, x7
	ldr x2, [x0, #104]
	subs x1, x8, x2
	ldr x2, [x0, #112]
	sbcs x3, x9, x2
	ldr x2, [x0, #120]
	sbcs x4, x10, x2
	ldr x2, [x0, #128]
	sbcs x5, x11, x2
	ldr x2, [x0, #136]
	sbcs x6, x12, x2
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	str x8, [x0, #1704]
	str x9, [x0, #1712]
	str x10, [x0, #1720]
	str x11, [x0, #1728]
	str x12, [x0, #1736]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1744
	add x22, x0, #1224
	add x23, x0, #1704
	bl {vg_brainpoolp320r1_prod_n}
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
	add x21, x0, #1784
	add x22, x0, #1744
	add x23, x0, #224
	bl {vg_brainpoolp320r1_prod_n}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1784]
	ldr x2, [x0, #1792]
	orr x1, x1, x2
	ldr x2, [x0, #1800]
	orr x1, x1, x2
	ldr x2, [x0, #1808]
	orr x1, x1, x2
	ldr x2, [x0, #1816]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x3, [x0, #1824]
	ldr x1, [x0, #1504]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1512]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #1520]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #1528]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #1536]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x1, [x0, #1784]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #72]
	ldr x1, [x0, #1792]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #64]
	ldr x1, [x0, #1800]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #56]
	ldr x1, [x0, #1808]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldr x1, [x0, #1816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

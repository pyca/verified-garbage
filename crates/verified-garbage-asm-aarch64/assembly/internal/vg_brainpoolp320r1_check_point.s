// The functions of `src/internal/vg_brainpoolp320r1_check_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_check_point:
	movz x7, #0, lsl #0
	ldr x1, [x0, #1384]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1392]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1400]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1408]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #1416]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1504]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1512]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1520]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1528]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #1536]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1424
	add x22, x0, #1384
	add x23, x0, #1624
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
	add x22, x0, #1504
	add x23, x0, #1624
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
	add x21, x0, #1544
	add x22, x0, #1464
	add x23, x0, #1464
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1704
	add x22, x0, #1424
	add x23, x0, #1424
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1744
	add x22, x0, #1704
	add x23, x0, #1424
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1704
	add x22, x0, #304
	add x23, x0, #1424
	bl {vg_brainpoolp320r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1744]
	ldr x9, [x0, #1752]
	ldr x10, [x0, #1760]
	ldr x11, [x0, #1768]
	ldr x12, [x0, #1776]
	ldr x2, [x0, #1704]
	adds x8, x8, x2
	ldr x2, [x0, #1712]
	adcs x9, x9, x2
	ldr x2, [x0, #1720]
	adcs x10, x10, x2
	ldr x2, [x0, #1728]
	adcs x11, x11, x2
	ldr x2, [x0, #1736]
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
	str x8, [x0, #1584]
	str x9, [x0, #1592]
	str x10, [x0, #1600]
	str x11, [x0, #1608]
	str x12, [x0, #1616]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1584]
	ldr x9, [x0, #1592]
	ldr x10, [x0, #1600]
	ldr x11, [x0, #1608]
	ldr x12, [x0, #1616]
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
	str x8, [x0, #1744]
	str x9, [x0, #1752]
	str x10, [x0, #1760]
	str x11, [x0, #1768]
	str x12, [x0, #1776]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1544]
	ldr x9, [x0, #1552]
	ldr x10, [x0, #1560]
	ldr x11, [x0, #1568]
	ldr x12, [x0, #1576]
	ldr x2, [x0, #1744]
	subs x8, x8, x2
	ldr x2, [x0, #1752]
	sbcs x9, x9, x2
	ldr x2, [x0, #1760]
	sbcs x10, x10, x2
	ldr x2, [x0, #1768]
	sbcs x11, x11, x2
	ldr x2, [x0, #1776]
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
	str x8, [x0, #1704]
	str x9, [x0, #1712]
	str x10, [x0, #1720]
	str x11, [x0, #1728]
	str x12, [x0, #1736]
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1704]
	ldr x2, [x0, #1712]
	orr x1, x1, x2
	ldr x2, [x0, #1720]
	orr x1, x1, x2
	ldr x2, [x0, #1728]
	orr x1, x1, x2
	ldr x2, [x0, #1736]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1824]
	and x1, x1, x2
	str x1, [x0, #1824]
	ldr x3, [x0, #1824]
	ldr x1, [x0, #384]
	ldr x2, [x0, #1424]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1584]
	ldr x1, [x0, #392]
	ldr x2, [x0, #1432]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1592]
	ldr x1, [x0, #400]
	ldr x2, [x0, #1440]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1600]
	ldr x1, [x0, #408]
	ldr x2, [x0, #1448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1608]
	ldr x1, [x0, #416]
	ldr x2, [x0, #1456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1616]
	ldr x1, [x0, #424]
	ldr x2, [x0, #1464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1784]
	ldr x1, [x0, #432]
	ldr x2, [x0, #1472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1792]
	ldr x1, [x0, #440]
	ldr x2, [x0, #1480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1800]
	ldr x1, [x0, #448]
	ldr x2, [x0, #1488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1808]
	ldr x1, [x0, #456]
	ldr x2, [x0, #1496]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1816]
	ret
	.p2align 6

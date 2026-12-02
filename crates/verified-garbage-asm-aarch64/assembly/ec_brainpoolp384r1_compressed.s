// The functions of `src/ec_brainpoolp384r1_compressed.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp384r1_compress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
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
	bl {vg_brainpoolp384r1_setup}
	ldr x30, [x0, #56]
	movz x1, #19422, lsl #0
	movk x1, #16566, lsl #16
	movk x1, #61439, lsl #32
	movk x1, #2172, lsl #48
	str x1, [x0, #1936]
	movz x1, #55653, lsl #0
	movk x1, #15743, lsl #16
	movk x1, #33588, lsl #32
	movk x1, #21330, lsl #48
	str x1, [x0, #1944]
	movz x1, #2201, lsl #0
	movk x1, #51604, lsl #16
	movk x1, #63900, lsl #32
	movk x1, #36392, lsl #48
	str x1, [x0, #1952]
	movz x1, #54703, lsl #0
	movk x1, #39192, lsl #16
	movk x1, #401, lsl #32
	movk x1, #25108, lsl #48
	str x1, [x0, #1960]
	movz x1, #1324, lsl #0
	movk x1, #42366, lsl #16
	movk x1, #61243, lsl #32
	movk x1, #54726, lsl #48
	str x1, [x0, #1968]
	movz x1, #63554, lsl #0
	movk x1, #6029, lsl #16
	movk x1, #26755, lsl #32
	movk x1, #14015, lsl #48
	str x1, [x0, #1976]
	movz x1, #57709, lsl #0
	movk x1, #200, lsl #16
	movk x1, #65002, lsl #32
	movk x1, #7941, lsl #48
	str x1, [x0, #1984]
	movz x1, #4067, lsl #0
	movk x1, #8282, lsl #16
	movk x1, #63432, lsl #32
	movk x1, #13870, lsl #48
	str x1, [x0, #1992]
	movz x1, #28378, lsl #0
	movk x1, #63265, lsl #16
	movk x1, #22211, lsl #32
	movk x1, #52660, lsl #48
	str x1, [x0, #2000]
	movz x1, #65240, lsl #0
	movk x1, #65143, lsl #16
	movk x1, #14375, lsl #32
	movk x1, #5953, lsl #48
	str x1, [x0, #2008]
	movz x1, #9565, lsl #0
	movk x1, #53709, lsl #16
	movk x1, #22145, lsl #32
	movk x1, #11059, lsl #48
	str x1, [x0, #2016]
	movz x1, #34474, lsl #0
	movk x1, #59462, lsl #16
	movk x1, #52986, lsl #32
	movk x1, #17725, lsl #48
	str x1, [x0, #2024]
	add x2, x6, #49
	ldr x5, [x2, #40]
	rev x5, x5
	str x5, [x0, #1792]
	ldr x5, [x2, #32]
	rev x5, x5
	str x5, [x0, #1800]
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1808]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1816]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1824]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1832]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	mov v28.d[0], x30
	bl {vg_brainpoolp384r1_check_point}
	umov x30, v28.d[0]
	ldr x3, [x0, #2176]
	ldr x1, [x0, #1792]
	movz x2, #1, lsl #0
	and x1, x1, x2
	add x1, x1, #2
	and x1, x1, x3
	strb w1, [x20, #0]
	ldr x1, [x0, #1648]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #41
	str x1, [x17, #0]
	ldr x1, [x0, #1656]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #33
	str x1, [x17, #0]
	ldr x1, [x0, #1664]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #25
	str x1, [x17, #0]
	ldr x1, [x0, #1672]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #17
	str x1, [x17, #0]
	ldr x1, [x0, #1680]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #9
	str x1, [x17, #0]
	ldr x1, [x0, #1688]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #1
	str x1, [x17, #0]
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
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ec_brainpoolp384r1_decompress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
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
	bl {vg_brainpoolp384r1_setup}
	ldr x30, [x0, #56]
	movz x1, #19422, lsl #0
	movk x1, #16566, lsl #16
	movk x1, #61439, lsl #32
	movk x1, #2172, lsl #48
	str x1, [x0, #1936]
	movz x1, #55653, lsl #0
	movk x1, #15743, lsl #16
	movk x1, #33588, lsl #32
	movk x1, #21330, lsl #48
	str x1, [x0, #1944]
	movz x1, #2201, lsl #0
	movk x1, #51604, lsl #16
	movk x1, #63900, lsl #32
	movk x1, #36392, lsl #48
	str x1, [x0, #1952]
	movz x1, #54703, lsl #0
	movk x1, #39192, lsl #16
	movk x1, #401, lsl #32
	movk x1, #25108, lsl #48
	str x1, [x0, #1960]
	movz x1, #1324, lsl #0
	movk x1, #42366, lsl #16
	movk x1, #61243, lsl #32
	movk x1, #54726, lsl #48
	str x1, [x0, #1968]
	movz x1, #63554, lsl #0
	movk x1, #6029, lsl #16
	movk x1, #26755, lsl #32
	movk x1, #14015, lsl #48
	str x1, [x0, #1976]
	movz x1, #57709, lsl #0
	movk x1, #200, lsl #16
	movk x1, #65002, lsl #32
	movk x1, #7941, lsl #48
	str x1, [x0, #1984]
	movz x1, #4067, lsl #0
	movk x1, #8282, lsl #16
	movk x1, #63432, lsl #32
	movk x1, #13870, lsl #48
	str x1, [x0, #1992]
	movz x1, #28378, lsl #0
	movk x1, #63265, lsl #16
	movk x1, #22211, lsl #32
	movk x1, #52660, lsl #48
	str x1, [x0, #2000]
	movz x1, #65240, lsl #0
	movk x1, #65143, lsl #16
	movk x1, #14375, lsl #32
	movk x1, #5953, lsl #48
	str x1, [x0, #2008]
	movz x1, #9565, lsl #0
	movk x1, #53709, lsl #16
	movk x1, #22145, lsl #32
	movk x1, #11059, lsl #48
	str x1, [x0, #2016]
	movz x1, #34474, lsl #0
	movk x1, #59462, lsl #16
	movk x1, #52986, lsl #32
	movk x1, #17725, lsl #48
	str x1, [x0, #2024]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	str x1, [x0, #1600]
	movz x5, #1, lsl #0
	orr x1, x1, x5
	movz x5, #3, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1648]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1656]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1664]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1672]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #1680]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #1688]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #1648]
	str x1, [x0, #1456]
	ldr x1, [x0, #1656]
	str x1, [x0, #1464]
	ldr x1, [x0, #1664]
	str x1, [x0, #1472]
	ldr x1, [x0, #1672]
	str x1, [x0, #1480]
	ldr x1, [x0, #1680]
	str x1, [x0, #1488]
	ldr x1, [x0, #1688]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1936, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #1696]
	ldr x1, [x0, #1464]
	str x1, [x0, #1704]
	ldr x1, [x0, #1472]
	str x1, [x0, #1712]
	ldr x1, [x0, #1480]
	str x1, [x0, #1720]
	ldr x1, [x0, #1488]
	str x1, [x0, #1728]
	ldr x1, [x0, #1496]
	str x1, [x0, #1736]
	ldr x1, [x0, #1696]
	str x1, [x0, #1456]
	ldr x1, [x0, #1704]
	str x1, [x0, #1464]
	ldr x1, [x0, #1712]
	str x1, [x0, #1472]
	ldr x1, [x0, #1720]
	str x1, [x0, #1480]
	ldr x1, [x0, #1728]
	str x1, [x0, #1488]
	ldr x1, [x0, #1736]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1696, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #2032]
	ldr x1, [x0, #1464]
	str x1, [x0, #2040]
	ldr x1, [x0, #1472]
	str x1, [x0, #2048]
	ldr x1, [x0, #1480]
	str x1, [x0, #2056]
	ldr x1, [x0, #1488]
	str x1, [x0, #2064]
	ldr x1, [x0, #1496]
	str x1, [x0, #2072]
	ldr x1, [x0, #2032]
	str x1, [x0, #1456]
	ldr x1, [x0, #2040]
	str x1, [x0, #1464]
	ldr x1, [x0, #2048]
	str x1, [x0, #1472]
	ldr x1, [x0, #2056]
	str x1, [x0, #1480]
	ldr x1, [x0, #2064]
	str x1, [x0, #1488]
	ldr x1, [x0, #2072]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1696, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #2080]
	ldr x1, [x0, #1464]
	str x1, [x0, #2088]
	ldr x1, [x0, #1472]
	str x1, [x0, #2096]
	ldr x1, [x0, #1480]
	str x1, [x0, #2104]
	ldr x1, [x0, #1488]
	str x1, [x0, #2112]
	ldr x1, [x0, #1496]
	str x1, [x0, #2120]
	ldr x1, [x0, #352]
	str x1, [x0, #1456]
	ldr x1, [x0, #360]
	str x1, [x0, #1464]
	ldr x1, [x0, #368]
	str x1, [x0, #1472]
	ldr x1, [x0, #376]
	str x1, [x0, #1480]
	ldr x1, [x0, #384]
	str x1, [x0, #1488]
	ldr x1, [x0, #392]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1696, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #2032]
	ldr x1, [x0, #1464]
	str x1, [x0, #2040]
	ldr x1, [x0, #1472]
	str x1, [x0, #2048]
	ldr x1, [x0, #1480]
	str x1, [x0, #2056]
	ldr x1, [x0, #1488]
	str x1, [x0, #2064]
	ldr x1, [x0, #1496]
	str x1, [x0, #2072]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2080]
	ldr x9, [x0, #2088]
	ldr x10, [x0, #2096]
	ldr x11, [x0, #2104]
	ldr x12, [x0, #2112]
	ldr x13, [x0, #2120]
	ldr x2, [x0, #2032]
	adds x8, x8, x2
	ldr x2, [x0, #2040]
	adcs x9, x9, x2
	ldr x2, [x0, #2048]
	adcs x10, x10, x2
	ldr x2, [x0, #2056]
	adcs x11, x11, x2
	ldr x2, [x0, #2064]
	adcs x12, x12, x2
	ldr x2, [x0, #2072]
	adcs x13, x13, x2
	adc x14, x7, x7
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
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #1888]
	str x9, [x0, #1896]
	str x10, [x0, #1904]
	str x11, [x0, #1912]
	str x12, [x0, #1920]
	str x13, [x0, #1928]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1888]
	ldr x9, [x0, #1896]
	ldr x10, [x0, #1904]
	ldr x11, [x0, #1912]
	ldr x12, [x0, #1920]
	ldr x13, [x0, #1928]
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
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #2080]
	str x9, [x0, #2088]
	str x10, [x0, #2096]
	str x11, [x0, #2104]
	str x12, [x0, #2112]
	str x13, [x0, #2120]
	ldr x1, [x0, #2080]
	str x1, [x0, #1456]
	ldr x1, [x0, #2088]
	str x1, [x0, #1464]
	ldr x1, [x0, #2096]
	str x1, [x0, #1472]
	ldr x1, [x0, #2104]
	str x1, [x0, #1480]
	ldr x1, [x0, #2112]
	str x1, [x0, #1488]
	ldr x1, [x0, #2120]
	str x1, [x0, #1496]
	ldr x1, [x0, #1456]
	str x1, [x0, #736]
	ldr x1, [x0, #1464]
	str x1, [x0, #744]
	ldr x1, [x0, #1472]
	str x1, [x0, #752]
	ldr x1, [x0, #1480]
	str x1, [x0, #760]
	ldr x1, [x0, #1488]
	str x1, [x0, #768]
	ldr x1, [x0, #1496]
	str x1, [x0, #776]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1456, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #1120]
	ldr x1, [x0, #1464]
	str x1, [x0, #1128]
	ldr x1, [x0, #1472]
	str x1, [x0, #1136]
	ldr x1, [x0, #1480]
	str x1, [x0, #1144]
	ldr x1, [x0, #1488]
	str x1, [x0, #1152]
	ldr x1, [x0, #1496]
	str x1, [x0, #1160]
	ldr x1, [x0, #2080]
	str x1, [x0, #1456]
	ldr x1, [x0, #2088]
	str x1, [x0, #1464]
	ldr x1, [x0, #2096]
	str x1, [x0, #1472]
	ldr x1, [x0, #2104]
	str x1, [x0, #1480]
	ldr x1, [x0, #2112]
	str x1, [x0, #1488]
	ldr x1, [x0, #2120]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #784]
	ldr x1, [x0, #1464]
	str x1, [x0, #792]
	ldr x1, [x0, #1472]
	str x1, [x0, #800]
	ldr x1, [x0, #1480]
	str x1, [x0, #808]
	ldr x1, [x0, #1488]
	str x1, [x0, #816]
	ldr x1, [x0, #1496]
	str x1, [x0, #824]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #832]
	ldr x1, [x0, #1464]
	str x1, [x0, #840]
	ldr x1, [x0, #1472]
	str x1, [x0, #848]
	ldr x1, [x0, #1480]
	str x1, [x0, #856]
	ldr x1, [x0, #1488]
	str x1, [x0, #864]
	ldr x1, [x0, #1496]
	str x1, [x0, #872]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #880]
	ldr x1, [x0, #1464]
	str x1, [x0, #888]
	ldr x1, [x0, #1472]
	str x1, [x0, #896]
	ldr x1, [x0, #1480]
	str x1, [x0, #904]
	ldr x1, [x0, #1488]
	str x1, [x0, #912]
	ldr x1, [x0, #1496]
	str x1, [x0, #920]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #928]
	ldr x1, [x0, #1464]
	str x1, [x0, #936]
	ldr x1, [x0, #1472]
	str x1, [x0, #944]
	ldr x1, [x0, #1480]
	str x1, [x0, #952]
	ldr x1, [x0, #1488]
	str x1, [x0, #960]
	ldr x1, [x0, #1496]
	str x1, [x0, #968]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #976]
	ldr x1, [x0, #1464]
	str x1, [x0, #984]
	ldr x1, [x0, #1472]
	str x1, [x0, #992]
	ldr x1, [x0, #1480]
	str x1, [x0, #1000]
	ldr x1, [x0, #1488]
	str x1, [x0, #1008]
	ldr x1, [x0, #1496]
	str x1, [x0, #1016]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #1024]
	ldr x1, [x0, #1464]
	str x1, [x0, #1032]
	ldr x1, [x0, #1472]
	str x1, [x0, #1040]
	ldr x1, [x0, #1480]
	str x1, [x0, #1048]
	ldr x1, [x0, #1488]
	str x1, [x0, #1056]
	ldr x1, [x0, #1496]
	str x1, [x0, #1064]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1120, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #1072]
	ldr x1, [x0, #1464]
	str x1, [x0, #1080]
	ldr x1, [x0, #1472]
	str x1, [x0, #1088]
	ldr x1, [x0, #1480]
	str x1, [x0, #1096]
	ldr x1, [x0, #1488]
	str x1, [x0, #1104]
	ldr x1, [x0, #1496]
	str x1, [x0, #1112]
	ldr x1, [x0, #736]
	str x1, [x0, #1456]
	ldr x1, [x0, #744]
	str x1, [x0, #1464]
	ldr x1, [x0, #752]
	str x1, [x0, #1472]
	ldr x1, [x0, #760]
	str x1, [x0, #1480]
	ldr x1, [x0, #768]
	str x1, [x0, #1488]
	ldr x1, [x0, #776]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #976, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #12, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #976, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #9, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #10, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #976, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #976, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #976, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #976, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #4, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #11, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #6, lsl #0
	movz x2, #784, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #8, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #880, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #16, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #928, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #10, lsl #0
	movz x2, #1072, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #5, lsl #0
	movz x2, #1024, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #7, lsl #0
	movz x2, #832, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3, lsl #0
	movz x2, #736, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #256, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #1792]
	ldr x1, [x0, #1464]
	str x1, [x0, #1800]
	ldr x1, [x0, #1472]
	str x1, [x0, #1808]
	ldr x1, [x0, #1480]
	str x1, [x0, #1816]
	ldr x1, [x0, #1488]
	str x1, [x0, #1824]
	ldr x1, [x0, #1496]
	str x1, [x0, #1832]
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1792]
	subs x8, x8, x2
	ldr x2, [x0, #1800]
	sbcs x9, x9, x2
	ldr x2, [x0, #1808]
	sbcs x10, x10, x2
	ldr x2, [x0, #1816]
	sbcs x11, x11, x2
	ldr x2, [x0, #1824]
	sbcs x12, x12, x2
	ldr x2, [x0, #1832]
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
	str x8, [x0, #1840]
	str x9, [x0, #1848]
	str x10, [x0, #1856]
	str x11, [x0, #1864]
	str x12, [x0, #1872]
	str x13, [x0, #1880]
	ldr x1, [x0, #1792]
	ldr x2, [x0, #1600]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	ldr x1, [x0, #1792]
	ldr x2, [x0, #1840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1792]
	ldr x1, [x0, #1800]
	ldr x2, [x0, #1848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1800]
	ldr x1, [x0, #1808]
	ldr x2, [x0, #1856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1808]
	ldr x1, [x0, #1816]
	ldr x2, [x0, #1864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1816]
	ldr x1, [x0, #1824]
	ldr x2, [x0, #1872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1824]
	ldr x1, [x0, #1832]
	ldr x2, [x0, #1880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1832]
	ldr x1, [x0, #1792]
	str x1, [x0, #1456]
	ldr x1, [x0, #1800]
	str x1, [x0, #1464]
	ldr x1, [x0, #1808]
	str x1, [x0, #1472]
	ldr x1, [x0, #1816]
	str x1, [x0, #1480]
	ldr x1, [x0, #1824]
	str x1, [x0, #1488]
	ldr x1, [x0, #1832]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1936, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #1744]
	ldr x1, [x0, #1464]
	str x1, [x0, #1752]
	ldr x1, [x0, #1472]
	str x1, [x0, #1760]
	ldr x1, [x0, #1480]
	str x1, [x0, #1768]
	ldr x1, [x0, #1488]
	str x1, [x0, #1776]
	ldr x1, [x0, #1496]
	str x1, [x0, #1784]
	ldr x1, [x0, #1744]
	str x1, [x0, #1456]
	ldr x1, [x0, #1752]
	str x1, [x0, #1464]
	ldr x1, [x0, #1760]
	str x1, [x0, #1472]
	ldr x1, [x0, #1768]
	str x1, [x0, #1480]
	ldr x1, [x0, #1776]
	str x1, [x0, #1488]
	ldr x1, [x0, #1784]
	str x1, [x0, #1496]
	mov v29.d[0], x30
	movz x1, #1, lsl #0
	movz x2, #1744, lsl #0
	bl {vg_brainpoolp384r1_sqr_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #1456]
	str x1, [x0, #2032]
	ldr x1, [x0, #1464]
	str x1, [x0, #2040]
	ldr x1, [x0, #1472]
	str x1, [x0, #2048]
	ldr x1, [x0, #1480]
	str x1, [x0, #2056]
	ldr x1, [x0, #1488]
	str x1, [x0, #2064]
	ldr x1, [x0, #1496]
	str x1, [x0, #2072]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2032]
	ldr x9, [x0, #2040]
	ldr x10, [x0, #2048]
	ldr x11, [x0, #2056]
	ldr x12, [x0, #2064]
	ldr x13, [x0, #2072]
	ldr x2, [x0, #2080]
	subs x8, x8, x2
	ldr x2, [x0, #2088]
	sbcs x9, x9, x2
	ldr x2, [x0, #2096]
	sbcs x10, x10, x2
	ldr x2, [x0, #2104]
	sbcs x11, x11, x2
	ldr x2, [x0, #2112]
	sbcs x12, x12, x2
	ldr x2, [x0, #2120]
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
	str x8, [x0, #1888]
	str x9, [x0, #1896]
	str x10, [x0, #1904]
	str x11, [x0, #1912]
	str x12, [x0, #1920]
	str x13, [x0, #1928]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1888]
	ldr x2, [x0, #1896]
	orr x1, x1, x2
	ldr x2, [x0, #1904]
	orr x1, x1, x2
	ldr x2, [x0, #1912]
	orr x1, x1, x2
	ldr x2, [x0, #1920]
	orr x1, x1, x2
	ldr x2, [x0, #1928]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #1792]
	ldr x2, [x0, #1600]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	movz x7, #0, lsl #0
	add x2, x3, #1
	sub x2, x7, x2
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x3, [x0, #2176]
	movz x1, #4, lsl #0
	and x1, x1, x3
	strb w1, [x20, #0]
	add x6, x20, #1
	ldr x1, [x0, #1648]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #40]
	ldr x1, [x0, #1656]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #32]
	ldr x1, [x0, #1664]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #24]
	ldr x1, [x0, #1672]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #16]
	ldr x1, [x0, #1680]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #8]
	ldr x1, [x0, #1688]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #0]
	ldr x1, [x0, #1792]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #88]
	ldr x1, [x0, #1800]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #80]
	ldr x1, [x0, #1808]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #72]
	ldr x1, [x0, #1816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #64]
	ldr x1, [x0, #1824]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #56]
	ldr x1, [x0, #1832]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #48]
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
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v29.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

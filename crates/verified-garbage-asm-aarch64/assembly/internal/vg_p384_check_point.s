// The functions of `src/internal/vg_p384_check_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_check_point:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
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
	movz x7, #0, lsl #0
	ldr x1, [x0, #1792]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1800]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1808]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1816]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #1824]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #1832]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	mov v29.d[0], x30
	movz x1, #1696, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1744, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1840, lsl #0
	movz x2, #1744, lsl #0
	movz x3, #1744, lsl #0
	bl {vg_p384_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #1696, lsl #0
	movz x3, #1696, lsl #0
	bl {vg_p384_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #2032, lsl #0
	movz x3, #1696, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #352, lsl #0
	movz x3, #1696, lsl #0
	bl {vg_p384_mul_mod_p}
	umov x30, v29.d[0]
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
	movz x7, #0, lsl #0
	ldr x8, [x0, #1840]
	ldr x9, [x0, #1848]
	ldr x10, [x0, #1856]
	ldr x11, [x0, #1864]
	ldr x12, [x0, #1872]
	ldr x13, [x0, #1880]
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
	str x8, [x0, #2032]
	str x9, [x0, #2040]
	str x10, [x0, #2048]
	str x11, [x0, #2056]
	str x12, [x0, #2064]
	str x13, [x0, #2072]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2032]
	ldr x2, [x0, #2040]
	orr x1, x1, x2
	ldr x2, [x0, #2048]
	orr x1, x1, x2
	ldr x2, [x0, #2056]
	orr x1, x1, x2
	ldr x2, [x0, #2064]
	orr x1, x1, x2
	ldr x2, [x0, #2072]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x3, [x0, #2176]
	ldr x1, [x0, #448]
	ldr x2, [x0, #1696]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1888]
	ldr x1, [x0, #456]
	ldr x2, [x0, #1704]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1896]
	ldr x1, [x0, #464]
	ldr x2, [x0, #1712]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1904]
	ldr x1, [x0, #472]
	ldr x2, [x0, #1720]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1912]
	ldr x1, [x0, #480]
	ldr x2, [x0, #1728]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1920]
	ldr x1, [x0, #488]
	ldr x2, [x0, #1736]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1928]
	ldr x1, [x0, #496]
	ldr x2, [x0, #1744]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2128]
	ldr x1, [x0, #504]
	ldr x2, [x0, #1752]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2136]
	ldr x1, [x0, #512]
	ldr x2, [x0, #1760]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2144]
	ldr x1, [x0, #520]
	ldr x2, [x0, #1768]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #528]
	ldr x2, [x0, #1776]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #536]
	ldr x2, [x0, #1784]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

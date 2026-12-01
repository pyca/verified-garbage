// The functions of `src/internal/vg_brainpoolp512r1_verify_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_verify_add:
	mov v29.d[0], x30
	movz x1, #1536, lsl #0
	movz x2, #2688, lsl #0
	movz x3, #960, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1600, lsl #0
	movz x2, #2752, lsl #0
	movz x3, #1024, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1664, lsl #0
	movz x2, #2432, lsl #0
	movz x3, #1088, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2688]
	ldr x9, [x0, #2696]
	ldr x10, [x0, #2704]
	ldr x11, [x0, #2712]
	ldr x12, [x0, #2720]
	ldr x13, [x0, #2728]
	ldr x14, [x0, #2736]
	ldr x15, [x0, #2744]
	ldr x2, [x0, #2752]
	adds x8, x8, x2
	ldr x2, [x0, #2760]
	adcs x9, x9, x2
	ldr x2, [x0, #2768]
	adcs x10, x10, x2
	ldr x2, [x0, #2776]
	adcs x11, x11, x2
	ldr x2, [x0, #2784]
	adcs x12, x12, x2
	ldr x2, [x0, #2792]
	adcs x13, x13, x2
	ldr x2, [x0, #2800]
	adcs x14, x14, x2
	ldr x2, [x0, #2808]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1728]
	str x9, [x0, #1736]
	str x10, [x0, #1744]
	str x11, [x0, #1752]
	str x12, [x0, #1760]
	str x13, [x0, #1768]
	str x14, [x0, #1776]
	str x15, [x0, #1784]
	movz x7, #0, lsl #0
	ldr x8, [x0, #960]
	ldr x9, [x0, #968]
	ldr x10, [x0, #976]
	ldr x11, [x0, #984]
	ldr x12, [x0, #992]
	ldr x13, [x0, #1000]
	ldr x14, [x0, #1008]
	ldr x15, [x0, #1016]
	ldr x2, [x0, #1024]
	adds x8, x8, x2
	ldr x2, [x0, #1032]
	adcs x9, x9, x2
	ldr x2, [x0, #1040]
	adcs x10, x10, x2
	ldr x2, [x0, #1048]
	adcs x11, x11, x2
	ldr x2, [x0, #1056]
	adcs x12, x12, x2
	ldr x2, [x0, #1064]
	adcs x13, x13, x2
	ldr x2, [x0, #1072]
	adcs x14, x14, x2
	ldr x2, [x0, #1080]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	str x14, [x0, #1840]
	str x15, [x0, #1848]
	mov v29.d[0], x30
	movz x1, #1728, lsl #0
	movz x2, #1728, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1536]
	ldr x9, [x0, #1544]
	ldr x10, [x0, #1552]
	ldr x11, [x0, #1560]
	ldr x12, [x0, #1568]
	ldr x13, [x0, #1576]
	ldr x14, [x0, #1584]
	ldr x15, [x0, #1592]
	ldr x2, [x0, #1600]
	adds x8, x8, x2
	ldr x2, [x0, #1608]
	adcs x9, x9, x2
	ldr x2, [x0, #1616]
	adcs x10, x10, x2
	ldr x2, [x0, #1624]
	adcs x11, x11, x2
	ldr x2, [x0, #1632]
	adcs x12, x12, x2
	ldr x2, [x0, #1640]
	adcs x13, x13, x2
	ldr x2, [x0, #1648]
	adcs x14, x14, x2
	ldr x2, [x0, #1656]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	str x14, [x0, #1840]
	str x15, [x0, #1848]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1728]
	ldr x9, [x0, #1736]
	ldr x10, [x0, #1744]
	ldr x11, [x0, #1752]
	ldr x12, [x0, #1760]
	ldr x13, [x0, #1768]
	ldr x14, [x0, #1776]
	ldr x15, [x0, #1784]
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
	ldr x2, [x0, #1840]
	sbcs x14, x14, x2
	ldr x2, [x0, #1848]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1728]
	str x9, [x0, #1736]
	str x10, [x0, #1744]
	str x11, [x0, #1752]
	str x12, [x0, #1760]
	str x13, [x0, #1768]
	str x14, [x0, #1776]
	str x15, [x0, #1784]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2688]
	ldr x9, [x0, #2696]
	ldr x10, [x0, #2704]
	ldr x11, [x0, #2712]
	ldr x12, [x0, #2720]
	ldr x13, [x0, #2728]
	ldr x14, [x0, #2736]
	ldr x15, [x0, #2744]
	ldr x2, [x0, #2432]
	adds x8, x8, x2
	ldr x2, [x0, #2440]
	adcs x9, x9, x2
	ldr x2, [x0, #2448]
	adcs x10, x10, x2
	ldr x2, [x0, #2456]
	adcs x11, x11, x2
	ldr x2, [x0, #2464]
	adcs x12, x12, x2
	ldr x2, [x0, #2472]
	adcs x13, x13, x2
	ldr x2, [x0, #2480]
	adcs x14, x14, x2
	ldr x2, [x0, #2488]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	str x14, [x0, #1840]
	str x15, [x0, #1848]
	movz x7, #0, lsl #0
	ldr x8, [x0, #960]
	ldr x9, [x0, #968]
	ldr x10, [x0, #976]
	ldr x11, [x0, #984]
	ldr x12, [x0, #992]
	ldr x13, [x0, #1000]
	ldr x14, [x0, #1008]
	ldr x15, [x0, #1016]
	ldr x2, [x0, #1088]
	adds x8, x8, x2
	ldr x2, [x0, #1096]
	adcs x9, x9, x2
	ldr x2, [x0, #1104]
	adcs x10, x10, x2
	ldr x2, [x0, #1112]
	adcs x11, x11, x2
	ldr x2, [x0, #1120]
	adcs x12, x12, x2
	ldr x2, [x0, #1128]
	adcs x13, x13, x2
	ldr x2, [x0, #1136]
	adcs x14, x14, x2
	ldr x2, [x0, #1144]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1856]
	str x9, [x0, #1864]
	str x10, [x0, #1872]
	str x11, [x0, #1880]
	str x12, [x0, #1888]
	str x13, [x0, #1896]
	str x14, [x0, #1904]
	str x15, [x0, #1912]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1856, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1536]
	ldr x9, [x0, #1544]
	ldr x10, [x0, #1552]
	ldr x11, [x0, #1560]
	ldr x12, [x0, #1568]
	ldr x13, [x0, #1576]
	ldr x14, [x0, #1584]
	ldr x15, [x0, #1592]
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
	ldr x2, [x0, #1704]
	adcs x13, x13, x2
	ldr x2, [x0, #1712]
	adcs x14, x14, x2
	ldr x2, [x0, #1720]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1856]
	str x9, [x0, #1864]
	str x10, [x0, #1872]
	str x11, [x0, #1880]
	str x12, [x0, #1888]
	str x13, [x0, #1896]
	str x14, [x0, #1904]
	str x15, [x0, #1912]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1792]
	ldr x9, [x0, #1800]
	ldr x10, [x0, #1808]
	ldr x11, [x0, #1816]
	ldr x12, [x0, #1824]
	ldr x13, [x0, #1832]
	ldr x14, [x0, #1840]
	ldr x15, [x0, #1848]
	ldr x2, [x0, #1856]
	subs x8, x8, x2
	ldr x2, [x0, #1864]
	sbcs x9, x9, x2
	ldr x2, [x0, #1872]
	sbcs x10, x10, x2
	ldr x2, [x0, #1880]
	sbcs x11, x11, x2
	ldr x2, [x0, #1888]
	sbcs x12, x12, x2
	ldr x2, [x0, #1896]
	sbcs x13, x13, x2
	ldr x2, [x0, #1904]
	sbcs x14, x14, x2
	ldr x2, [x0, #1912]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	str x14, [x0, #1840]
	str x15, [x0, #1848]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2752]
	ldr x9, [x0, #2760]
	ldr x10, [x0, #2768]
	ldr x11, [x0, #2776]
	ldr x12, [x0, #2784]
	ldr x13, [x0, #2792]
	ldr x14, [x0, #2800]
	ldr x15, [x0, #2808]
	ldr x2, [x0, #2432]
	adds x8, x8, x2
	ldr x2, [x0, #2440]
	adcs x9, x9, x2
	ldr x2, [x0, #2448]
	adcs x10, x10, x2
	ldr x2, [x0, #2456]
	adcs x11, x11, x2
	ldr x2, [x0, #2464]
	adcs x12, x12, x2
	ldr x2, [x0, #2472]
	adcs x13, x13, x2
	ldr x2, [x0, #2480]
	adcs x14, x14, x2
	ldr x2, [x0, #2488]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1856]
	str x9, [x0, #1864]
	str x10, [x0, #1872]
	str x11, [x0, #1880]
	str x12, [x0, #1888]
	str x13, [x0, #1896]
	str x14, [x0, #1904]
	str x15, [x0, #1912]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1024]
	ldr x9, [x0, #1032]
	ldr x10, [x0, #1040]
	ldr x11, [x0, #1048]
	ldr x12, [x0, #1056]
	ldr x13, [x0, #1064]
	ldr x14, [x0, #1072]
	ldr x15, [x0, #1080]
	ldr x2, [x0, #1088]
	adds x8, x8, x2
	ldr x2, [x0, #1096]
	adcs x9, x9, x2
	ldr x2, [x0, #1104]
	adcs x10, x10, x2
	ldr x2, [x0, #1112]
	adcs x11, x11, x2
	ldr x2, [x0, #1120]
	adcs x12, x12, x2
	ldr x2, [x0, #1128]
	adcs x13, x13, x2
	ldr x2, [x0, #1136]
	adcs x14, x14, x2
	ldr x2, [x0, #1144]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1152]
	str x9, [x0, #1160]
	str x10, [x0, #1168]
	str x11, [x0, #1176]
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x14, [x0, #1200]
	str x15, [x0, #1208]
	mov v29.d[0], x30
	movz x1, #1856, lsl #0
	movz x2, #1856, lsl #0
	movz x3, #1152, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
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
	ldr x2, [x0, #1704]
	adcs x13, x13, x2
	ldr x2, [x0, #1712]
	adcs x14, x14, x2
	ldr x2, [x0, #1720]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1152]
	str x9, [x0, #1160]
	str x10, [x0, #1168]
	str x11, [x0, #1176]
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x14, [x0, #1200]
	str x15, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1856]
	ldr x9, [x0, #1864]
	ldr x10, [x0, #1872]
	ldr x11, [x0, #1880]
	ldr x12, [x0, #1888]
	ldr x13, [x0, #1896]
	ldr x14, [x0, #1904]
	ldr x15, [x0, #1912]
	ldr x2, [x0, #1152]
	subs x8, x8, x2
	ldr x2, [x0, #1160]
	sbcs x9, x9, x2
	ldr x2, [x0, #1168]
	sbcs x10, x10, x2
	ldr x2, [x0, #1176]
	sbcs x11, x11, x2
	ldr x2, [x0, #1184]
	sbcs x12, x12, x2
	ldr x2, [x0, #1192]
	sbcs x13, x13, x2
	ldr x2, [x0, #1200]
	sbcs x14, x14, x2
	ldr x2, [x0, #1208]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1856]
	str x9, [x0, #1864]
	str x10, [x0, #1872]
	str x11, [x0, #1880]
	str x12, [x0, #1888]
	str x13, [x0, #1896]
	str x14, [x0, #1904]
	str x15, [x0, #1912]
	mov v29.d[0], x30
	movz x1, #1280, lsl #0
	movz x2, #448, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1152, lsl #0
	movz x2, #832, lsl #0
	movz x3, #1664, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1152]
	ldr x9, [x0, #1160]
	ldr x10, [x0, #1168]
	ldr x11, [x0, #1176]
	ldr x12, [x0, #1184]
	ldr x13, [x0, #1192]
	ldr x14, [x0, #1200]
	ldr x15, [x0, #1208]
	ldr x2, [x0, #1280]
	adds x8, x8, x2
	ldr x2, [x0, #1288]
	adcs x9, x9, x2
	ldr x2, [x0, #1296]
	adcs x10, x10, x2
	ldr x2, [x0, #1304]
	adcs x11, x11, x2
	ldr x2, [x0, #1312]
	adcs x12, x12, x2
	ldr x2, [x0, #1320]
	adcs x13, x13, x2
	ldr x2, [x0, #1328]
	adcs x14, x14, x2
	ldr x2, [x0, #1336]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	str x12, [x0, #1312]
	str x13, [x0, #1320]
	str x14, [x0, #1328]
	str x15, [x0, #1336]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
	ldr x2, [x0, #1280]
	subs x8, x8, x2
	ldr x2, [x0, #1288]
	sbcs x9, x9, x2
	ldr x2, [x0, #1296]
	sbcs x10, x10, x2
	ldr x2, [x0, #1304]
	sbcs x11, x11, x2
	ldr x2, [x0, #1312]
	sbcs x12, x12, x2
	ldr x2, [x0, #1320]
	sbcs x13, x13, x2
	ldr x2, [x0, #1328]
	sbcs x14, x14, x2
	ldr x2, [x0, #1336]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1152]
	str x9, [x0, #1160]
	str x10, [x0, #1168]
	str x11, [x0, #1176]
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x14, [x0, #1200]
	str x15, [x0, #1208]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
	ldr x2, [x0, #1280]
	adds x8, x8, x2
	ldr x2, [x0, #1288]
	adcs x9, x9, x2
	ldr x2, [x0, #1296]
	adcs x10, x10, x2
	ldr x2, [x0, #1304]
	adcs x11, x11, x2
	ldr x2, [x0, #1312]
	adcs x12, x12, x2
	ldr x2, [x0, #1320]
	adcs x13, x13, x2
	ldr x2, [x0, #1328]
	adcs x14, x14, x2
	ldr x2, [x0, #1336]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	str x12, [x0, #1312]
	str x13, [x0, #1320]
	str x14, [x0, #1328]
	str x15, [x0, #1336]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1152, lsl #0
	movz x3, #1280, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1536]
	ldr x9, [x0, #1544]
	ldr x10, [x0, #1552]
	ldr x11, [x0, #1560]
	ldr x12, [x0, #1568]
	ldr x13, [x0, #1576]
	ldr x14, [x0, #1584]
	ldr x15, [x0, #1592]
	ldr x2, [x0, #1536]
	adds x8, x8, x2
	ldr x2, [x0, #1544]
	adcs x9, x9, x2
	ldr x2, [x0, #1552]
	adcs x10, x10, x2
	ldr x2, [x0, #1560]
	adcs x11, x11, x2
	ldr x2, [x0, #1568]
	adcs x12, x12, x2
	ldr x2, [x0, #1576]
	adcs x13, x13, x2
	ldr x2, [x0, #1584]
	adcs x14, x14, x2
	ldr x2, [x0, #1592]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1600]
	str x9, [x0, #1608]
	str x10, [x0, #1616]
	str x11, [x0, #1624]
	str x12, [x0, #1632]
	str x13, [x0, #1640]
	str x14, [x0, #1648]
	str x15, [x0, #1656]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
	ldr x2, [x0, #1536]
	adds x8, x8, x2
	ldr x2, [x0, #1544]
	adcs x9, x9, x2
	ldr x2, [x0, #1552]
	adcs x10, x10, x2
	ldr x2, [x0, #1560]
	adcs x11, x11, x2
	ldr x2, [x0, #1568]
	adcs x12, x12, x2
	ldr x2, [x0, #1576]
	adcs x13, x13, x2
	ldr x2, [x0, #1584]
	adcs x14, x14, x2
	ldr x2, [x0, #1592]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1600]
	str x9, [x0, #1608]
	str x10, [x0, #1616]
	str x11, [x0, #1624]
	str x12, [x0, #1632]
	str x13, [x0, #1640]
	str x14, [x0, #1648]
	str x15, [x0, #1656]
	mov v29.d[0], x30
	movz x1, #1664, lsl #0
	movz x2, #448, lsl #0
	movz x3, #1664, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #832, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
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
	ldr x2, [x0, #1704]
	adcs x13, x13, x2
	ldr x2, [x0, #1712]
	adcs x14, x14, x2
	ldr x2, [x0, #1720]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1600]
	str x9, [x0, #1608]
	str x10, [x0, #1616]
	str x11, [x0, #1624]
	str x12, [x0, #1632]
	str x13, [x0, #1640]
	str x14, [x0, #1648]
	str x15, [x0, #1656]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1536]
	ldr x9, [x0, #1544]
	ldr x10, [x0, #1552]
	ldr x11, [x0, #1560]
	ldr x12, [x0, #1568]
	ldr x13, [x0, #1576]
	ldr x14, [x0, #1584]
	ldr x15, [x0, #1592]
	ldr x2, [x0, #1664]
	subs x8, x8, x2
	ldr x2, [x0, #1672]
	sbcs x9, x9, x2
	ldr x2, [x0, #1680]
	sbcs x10, x10, x2
	ldr x2, [x0, #1688]
	sbcs x11, x11, x2
	ldr x2, [x0, #1696]
	sbcs x12, x12, x2
	ldr x2, [x0, #1704]
	sbcs x13, x13, x2
	ldr x2, [x0, #1712]
	sbcs x14, x14, x2
	ldr x2, [x0, #1720]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1664]
	str x9, [x0, #1672]
	str x10, [x0, #1680]
	str x11, [x0, #1688]
	str x12, [x0, #1696]
	str x13, [x0, #1704]
	str x14, [x0, #1712]
	str x15, [x0, #1720]
	mov v29.d[0], x30
	movz x1, #1664, lsl #0
	movz x2, #448, lsl #0
	movz x3, #1664, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1792]
	ldr x9, [x0, #1800]
	ldr x10, [x0, #1808]
	ldr x11, [x0, #1816]
	ldr x12, [x0, #1824]
	ldr x13, [x0, #1832]
	ldr x14, [x0, #1840]
	ldr x15, [x0, #1848]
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
	ldr x2, [x0, #1704]
	adcs x13, x13, x2
	ldr x2, [x0, #1712]
	adcs x14, x14, x2
	ldr x2, [x0, #1720]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	str x14, [x0, #1840]
	str x15, [x0, #1848]
	mov v29.d[0], x30
	movz x1, #1536, lsl #0
	movz x2, #1600, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1216]
	ldr x9, [x0, #1224]
	ldr x10, [x0, #1232]
	ldr x11, [x0, #1240]
	ldr x12, [x0, #1248]
	ldr x13, [x0, #1256]
	ldr x14, [x0, #1264]
	ldr x15, [x0, #1272]
	ldr x2, [x0, #1536]
	adds x8, x8, x2
	ldr x2, [x0, #1544]
	adcs x9, x9, x2
	ldr x2, [x0, #1552]
	adcs x10, x10, x2
	ldr x2, [x0, #1560]
	adcs x11, x11, x2
	ldr x2, [x0, #1568]
	adcs x12, x12, x2
	ldr x2, [x0, #1576]
	adcs x13, x13, x2
	ldr x2, [x0, #1584]
	adcs x14, x14, x2
	ldr x2, [x0, #1592]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	mov v29.d[0], x30
	movz x1, #1536, lsl #0
	movz x2, #1856, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1152, lsl #0
	movz x2, #1728, lsl #0
	movz x3, #1152, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1152]
	ldr x9, [x0, #1160]
	ldr x10, [x0, #1168]
	ldr x11, [x0, #1176]
	ldr x12, [x0, #1184]
	ldr x13, [x0, #1192]
	ldr x14, [x0, #1200]
	ldr x15, [x0, #1208]
	ldr x2, [x0, #1536]
	subs x8, x8, x2
	ldr x2, [x0, #1544]
	sbcs x9, x9, x2
	ldr x2, [x0, #1552]
	sbcs x10, x10, x2
	ldr x2, [x0, #1560]
	sbcs x11, x11, x2
	ldr x2, [x0, #1568]
	sbcs x12, x12, x2
	ldr x2, [x0, #1576]
	sbcs x13, x13, x2
	ldr x2, [x0, #1584]
	sbcs x14, x14, x2
	ldr x2, [x0, #1592]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #1152]
	str x9, [x0, #1160]
	str x10, [x0, #1168]
	str x11, [x0, #1176]
	str x12, [x0, #1184]
	str x13, [x0, #1192]
	str x14, [x0, #1200]
	str x15, [x0, #1208]
	mov v29.d[0], x30
	movz x1, #1536, lsl #0
	movz x2, #1728, lsl #0
	movz x3, #1600, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1280, lsl #0
	movz x2, #1856, lsl #0
	movz x3, #1280, lsl #0
	bl {vg_brainpoolp512r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1280]
	ldr x9, [x0, #1288]
	ldr x10, [x0, #1296]
	ldr x11, [x0, #1304]
	ldr x12, [x0, #1312]
	ldr x13, [x0, #1320]
	ldr x14, [x0, #1328]
	ldr x15, [x0, #1336]
	ldr x2, [x0, #1536]
	adds x8, x8, x2
	ldr x2, [x0, #1544]
	adcs x9, x9, x2
	ldr x2, [x0, #1552]
	adcs x10, x10, x2
	ldr x2, [x0, #1560]
	adcs x11, x11, x2
	ldr x2, [x0, #1568]
	adcs x12, x12, x2
	ldr x2, [x0, #1576]
	adcs x13, x13, x2
	ldr x2, [x0, #1584]
	adcs x14, x14, x2
	ldr x2, [x0, #1592]
	adcs x15, x15, x2
	adc x21, x7, x7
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
	ldr x2, [x0, #112]
	sbcs x17, x14, x2
	ldr x2, [x0, #120]
	sbcs x24, x15, x2
	sbcs x2, x21, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	csel x14, x17, x14, hs
	csel x15, x24, x15, hs
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	str x12, [x0, #1312]
	str x13, [x0, #1320]
	str x14, [x0, #1328]
	str x15, [x0, #1336]
	ldr x1, [x0, #1152]
	str x1, [x0, #960]
	ldr x1, [x0, #1160]
	str x1, [x0, #968]
	ldr x1, [x0, #1168]
	str x1, [x0, #976]
	ldr x1, [x0, #1176]
	str x1, [x0, #984]
	ldr x1, [x0, #1184]
	str x1, [x0, #992]
	ldr x1, [x0, #1192]
	str x1, [x0, #1000]
	ldr x1, [x0, #1200]
	str x1, [x0, #1008]
	ldr x1, [x0, #1208]
	str x1, [x0, #1016]
	ldr x1, [x0, #1216]
	str x1, [x0, #1024]
	ldr x1, [x0, #1224]
	str x1, [x0, #1032]
	ldr x1, [x0, #1232]
	str x1, [x0, #1040]
	ldr x1, [x0, #1240]
	str x1, [x0, #1048]
	ldr x1, [x0, #1248]
	str x1, [x0, #1056]
	ldr x1, [x0, #1256]
	str x1, [x0, #1064]
	ldr x1, [x0, #1264]
	str x1, [x0, #1072]
	ldr x1, [x0, #1272]
	str x1, [x0, #1080]
	ldr x1, [x0, #1280]
	str x1, [x0, #1088]
	ldr x1, [x0, #1288]
	str x1, [x0, #1096]
	ldr x1, [x0, #1296]
	str x1, [x0, #1104]
	ldr x1, [x0, #1304]
	str x1, [x0, #1112]
	ldr x1, [x0, #1312]
	str x1, [x0, #1120]
	ldr x1, [x0, #1320]
	str x1, [x0, #1128]
	ldr x1, [x0, #1328]
	str x1, [x0, #1136]
	ldr x1, [x0, #1336]
	str x1, [x0, #1144]
	ret
	.p2align 6

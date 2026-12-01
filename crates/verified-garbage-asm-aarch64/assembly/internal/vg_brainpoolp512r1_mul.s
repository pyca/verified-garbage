// The functions of `src/internal/vg_brainpoolp512r1_mul.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_mul:
	str x19, [x0, #3456]
	str x21, [x0, #3464]
	str x22, [x0, #3472]
	str x23, [x0, #3480]
	str x24, [x0, #3488]
	str x25, [x0, #3496]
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
	ldr x1, [x0, #960]
	str x1, [x0, #1920]
	ldr x1, [x0, #968]
	str x1, [x0, #1928]
	ldr x1, [x0, #976]
	str x1, [x0, #1936]
	ldr x1, [x0, #984]
	str x1, [x0, #1944]
	ldr x1, [x0, #992]
	str x1, [x0, #1952]
	ldr x1, [x0, #1000]
	str x1, [x0, #1960]
	ldr x1, [x0, #1008]
	str x1, [x0, #1968]
	ldr x1, [x0, #1016]
	str x1, [x0, #1976]
	ldr x1, [x0, #1024]
	str x1, [x0, #1984]
	ldr x1, [x0, #1032]
	str x1, [x0, #1992]
	ldr x1, [x0, #1040]
	str x1, [x0, #2000]
	ldr x1, [x0, #1048]
	str x1, [x0, #2008]
	ldr x1, [x0, #1056]
	str x1, [x0, #2016]
	ldr x1, [x0, #1064]
	str x1, [x0, #2024]
	ldr x1, [x0, #1072]
	str x1, [x0, #2032]
	ldr x1, [x0, #1080]
	str x1, [x0, #2040]
	ldr x1, [x0, #256]
	str x1, [x0, #960]
	ldr x1, [x0, #264]
	str x1, [x0, #968]
	ldr x1, [x0, #272]
	str x1, [x0, #976]
	ldr x1, [x0, #280]
	str x1, [x0, #984]
	ldr x1, [x0, #288]
	str x1, [x0, #992]
	ldr x1, [x0, #296]
	str x1, [x0, #1000]
	ldr x1, [x0, #304]
	str x1, [x0, #1008]
	ldr x1, [x0, #312]
	str x1, [x0, #1016]
	ldr x1, [x0, #384]
	str x1, [x0, #1024]
	ldr x1, [x0, #392]
	str x1, [x0, #1032]
	ldr x1, [x0, #400]
	str x1, [x0, #1040]
	ldr x1, [x0, #408]
	str x1, [x0, #1048]
	ldr x1, [x0, #416]
	str x1, [x0, #1056]
	ldr x1, [x0, #424]
	str x1, [x0, #1064]
	ldr x1, [x0, #432]
	str x1, [x0, #1072]
	ldr x1, [x0, #440]
	str x1, [x0, #1080]
	ldr x1, [x0, #256]
	str x1, [x0, #1088]
	ldr x1, [x0, #264]
	str x1, [x0, #1096]
	ldr x1, [x0, #272]
	str x1, [x0, #1104]
	ldr x1, [x0, #280]
	str x1, [x0, #1112]
	ldr x1, [x0, #288]
	str x1, [x0, #1120]
	ldr x1, [x0, #296]
	str x1, [x0, #1128]
	ldr x1, [x0, #304]
	str x1, [x0, #1136]
	ldr x1, [x0, #312]
	str x1, [x0, #1144]
	movz x19, #512, lsl #0
21:
	sub x19, x19, #1
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #1536
	add x25, x0, #960
	add x24, x0, #960
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1600
	add x25, x0, #1024
	add x24, x0, #1024
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1664
	add x25, x0, #1088
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1728
	add x25, x0, #1728
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #1856
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1856
	add x25, x0, #1856
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1280
	add x25, x0, #448
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1152
	add x25, x0, #512
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1216
	add x25, x0, #1152
	add x24, x0, #1280
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1664
	add x25, x0, #448
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1792
	add x25, x0, #512
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1664
	add x25, x0, #448
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1536
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1536
	add x25, x0, #1856
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1152
	add x25, x0, #1728
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1536
	add x25, x0, #1728
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1280
	add x25, x0, #1856
	add x24, x0, #1280
	bl {vg_brainpoolp512r1_prod}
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
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	add x23, x0, #1536
	add x25, x0, #1152
	add x24, x0, #1920
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1600
	add x25, x0, #1216
	add x24, x0, #1984
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1664
	add x25, x0, #1280
	add x24, x0, #384
	bl {vg_brainpoolp512r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1152]
	ldr x9, [x0, #1160]
	ldr x10, [x0, #1168]
	ldr x11, [x0, #1176]
	ldr x12, [x0, #1184]
	ldr x13, [x0, #1192]
	ldr x14, [x0, #1200]
	ldr x15, [x0, #1208]
	ldr x2, [x0, #1216]
	adds x8, x8, x2
	ldr x2, [x0, #1224]
	adcs x9, x9, x2
	ldr x2, [x0, #1232]
	adcs x10, x10, x2
	ldr x2, [x0, #1240]
	adcs x11, x11, x2
	ldr x2, [x0, #1248]
	adcs x12, x12, x2
	ldr x2, [x0, #1256]
	adcs x13, x13, x2
	ldr x2, [x0, #1264]
	adcs x14, x14, x2
	ldr x2, [x0, #1272]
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
	ldr x8, [x0, #1920]
	ldr x9, [x0, #1928]
	ldr x10, [x0, #1936]
	ldr x11, [x0, #1944]
	ldr x12, [x0, #1952]
	ldr x13, [x0, #1960]
	ldr x14, [x0, #1968]
	ldr x15, [x0, #1976]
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
	ldr x2, [x0, #2032]
	adcs x14, x14, x2
	ldr x2, [x0, #2040]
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
	add x23, x0, #1728
	add x25, x0, #1728
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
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
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	str x14, [x0, #1840]
	str x15, [x0, #1848]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1920]
	ldr x9, [x0, #1928]
	ldr x10, [x0, #1936]
	ldr x11, [x0, #1944]
	ldr x12, [x0, #1952]
	ldr x13, [x0, #1960]
	ldr x14, [x0, #1968]
	ldr x15, [x0, #1976]
	ldr x2, [x0, #384]
	adds x8, x8, x2
	ldr x2, [x0, #392]
	adcs x9, x9, x2
	ldr x2, [x0, #400]
	adcs x10, x10, x2
	ldr x2, [x0, #408]
	adcs x11, x11, x2
	ldr x2, [x0, #416]
	adcs x12, x12, x2
	ldr x2, [x0, #424]
	adcs x13, x13, x2
	ldr x2, [x0, #432]
	adcs x14, x14, x2
	ldr x2, [x0, #440]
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
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #1856
	bl {vg_brainpoolp512r1_prod}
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
	ldr x8, [x0, #1216]
	ldr x9, [x0, #1224]
	ldr x10, [x0, #1232]
	ldr x11, [x0, #1240]
	ldr x12, [x0, #1248]
	ldr x13, [x0, #1256]
	ldr x14, [x0, #1264]
	ldr x15, [x0, #1272]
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
	str x8, [x0, #1856]
	str x9, [x0, #1864]
	str x10, [x0, #1872]
	str x11, [x0, #1880]
	str x12, [x0, #1888]
	str x13, [x0, #1896]
	str x14, [x0, #1904]
	str x15, [x0, #1912]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1984]
	ldr x9, [x0, #1992]
	ldr x10, [x0, #2000]
	ldr x11, [x0, #2008]
	ldr x12, [x0, #2016]
	ldr x13, [x0, #2024]
	ldr x14, [x0, #2032]
	ldr x15, [x0, #2040]
	ldr x2, [x0, #384]
	adds x8, x8, x2
	ldr x2, [x0, #392]
	adcs x9, x9, x2
	ldr x2, [x0, #400]
	adcs x10, x10, x2
	ldr x2, [x0, #408]
	adcs x11, x11, x2
	ldr x2, [x0, #416]
	adcs x12, x12, x2
	ldr x2, [x0, #424]
	adcs x13, x13, x2
	ldr x2, [x0, #432]
	adcs x14, x14, x2
	ldr x2, [x0, #440]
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
	str x8, [x0, #1344]
	str x9, [x0, #1352]
	str x10, [x0, #1360]
	str x11, [x0, #1368]
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x14, [x0, #1392]
	str x15, [x0, #1400]
	add x23, x0, #1856
	add x25, x0, #1856
	add x24, x0, #1344
	bl {vg_brainpoolp512r1_prod}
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
	str x8, [x0, #1344]
	str x9, [x0, #1352]
	str x10, [x0, #1360]
	str x11, [x0, #1368]
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x14, [x0, #1392]
	str x15, [x0, #1400]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1856]
	ldr x9, [x0, #1864]
	ldr x10, [x0, #1872]
	ldr x11, [x0, #1880]
	ldr x12, [x0, #1888]
	ldr x13, [x0, #1896]
	ldr x14, [x0, #1904]
	ldr x15, [x0, #1912]
	ldr x2, [x0, #1344]
	subs x8, x8, x2
	ldr x2, [x0, #1352]
	sbcs x9, x9, x2
	ldr x2, [x0, #1360]
	sbcs x10, x10, x2
	ldr x2, [x0, #1368]
	sbcs x11, x11, x2
	ldr x2, [x0, #1376]
	sbcs x12, x12, x2
	ldr x2, [x0, #1384]
	sbcs x13, x13, x2
	ldr x2, [x0, #1392]
	sbcs x14, x14, x2
	ldr x2, [x0, #1400]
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
	add x23, x0, #1472
	add x25, x0, #448
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1344
	add x25, x0, #512
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1344]
	ldr x9, [x0, #1352]
	ldr x10, [x0, #1360]
	ldr x11, [x0, #1368]
	ldr x12, [x0, #1376]
	ldr x13, [x0, #1384]
	ldr x14, [x0, #1392]
	ldr x15, [x0, #1400]
	ldr x2, [x0, #1472]
	adds x8, x8, x2
	ldr x2, [x0, #1480]
	adcs x9, x9, x2
	ldr x2, [x0, #1488]
	adcs x10, x10, x2
	ldr x2, [x0, #1496]
	adcs x11, x11, x2
	ldr x2, [x0, #1504]
	adcs x12, x12, x2
	ldr x2, [x0, #1512]
	adcs x13, x13, x2
	ldr x2, [x0, #1520]
	adcs x14, x14, x2
	ldr x2, [x0, #1528]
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
	str x8, [x0, #1472]
	str x9, [x0, #1480]
	str x10, [x0, #1488]
	str x11, [x0, #1496]
	str x12, [x0, #1504]
	str x13, [x0, #1512]
	str x14, [x0, #1520]
	str x15, [x0, #1528]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
	ldr x2, [x0, #1472]
	subs x8, x8, x2
	ldr x2, [x0, #1480]
	sbcs x9, x9, x2
	ldr x2, [x0, #1488]
	sbcs x10, x10, x2
	ldr x2, [x0, #1496]
	sbcs x11, x11, x2
	ldr x2, [x0, #1504]
	sbcs x12, x12, x2
	ldr x2, [x0, #1512]
	sbcs x13, x13, x2
	ldr x2, [x0, #1520]
	sbcs x14, x14, x2
	ldr x2, [x0, #1528]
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
	str x8, [x0, #1344]
	str x9, [x0, #1352]
	str x10, [x0, #1360]
	str x11, [x0, #1368]
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x14, [x0, #1392]
	str x15, [x0, #1400]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1600]
	ldr x9, [x0, #1608]
	ldr x10, [x0, #1616]
	ldr x11, [x0, #1624]
	ldr x12, [x0, #1632]
	ldr x13, [x0, #1640]
	ldr x14, [x0, #1648]
	ldr x15, [x0, #1656]
	ldr x2, [x0, #1472]
	adds x8, x8, x2
	ldr x2, [x0, #1480]
	adcs x9, x9, x2
	ldr x2, [x0, #1488]
	adcs x10, x10, x2
	ldr x2, [x0, #1496]
	adcs x11, x11, x2
	ldr x2, [x0, #1504]
	adcs x12, x12, x2
	ldr x2, [x0, #1512]
	adcs x13, x13, x2
	ldr x2, [x0, #1520]
	adcs x14, x14, x2
	ldr x2, [x0, #1528]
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
	str x8, [x0, #1472]
	str x9, [x0, #1480]
	str x10, [x0, #1488]
	str x11, [x0, #1496]
	str x12, [x0, #1504]
	str x13, [x0, #1512]
	str x14, [x0, #1520]
	str x15, [x0, #1528]
	add x23, x0, #1408
	add x25, x0, #1344
	add x24, x0, #1472
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1664
	add x25, x0, #448
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1792
	add x25, x0, #512
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1664
	add x25, x0, #448
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod}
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
	add x23, x0, #1536
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1408]
	ldr x9, [x0, #1416]
	ldr x10, [x0, #1424]
	ldr x11, [x0, #1432]
	ldr x12, [x0, #1440]
	ldr x13, [x0, #1448]
	ldr x14, [x0, #1456]
	ldr x15, [x0, #1464]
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
	str x8, [x0, #1408]
	str x9, [x0, #1416]
	str x10, [x0, #1424]
	str x11, [x0, #1432]
	str x12, [x0, #1440]
	str x13, [x0, #1448]
	str x14, [x0, #1456]
	str x15, [x0, #1464]
	add x23, x0, #1536
	add x25, x0, #1856
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1344
	add x25, x0, #1728
	add x24, x0, #1344
	bl {vg_brainpoolp512r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1344]
	ldr x9, [x0, #1352]
	ldr x10, [x0, #1360]
	ldr x11, [x0, #1368]
	ldr x12, [x0, #1376]
	ldr x13, [x0, #1384]
	ldr x14, [x0, #1392]
	ldr x15, [x0, #1400]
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
	str x8, [x0, #1344]
	str x9, [x0, #1352]
	str x10, [x0, #1360]
	str x11, [x0, #1368]
	str x12, [x0, #1376]
	str x13, [x0, #1384]
	str x14, [x0, #1392]
	str x15, [x0, #1400]
	add x23, x0, #1536
	add x25, x0, #1728
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1472
	add x25, x0, #1856
	add x24, x0, #1472
	bl {vg_brainpoolp512r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1472]
	ldr x9, [x0, #1480]
	ldr x10, [x0, #1488]
	ldr x11, [x0, #1496]
	ldr x12, [x0, #1504]
	ldr x13, [x0, #1512]
	ldr x14, [x0, #1520]
	ldr x15, [x0, #1528]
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
	str x8, [x0, #1472]
	str x9, [x0, #1480]
	str x10, [x0, #1488]
	str x11, [x0, #1496]
	str x12, [x0, #1504]
	str x13, [x0, #1512]
	str x14, [x0, #1520]
	str x15, [x0, #1528]
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	movz x7, #0, lsl #0
	add x16, x0, x19
	ldrb w1, [x16, #2944]
	sub x3, x7, x1
	ldr x1, [x0, #1152]
	ldr x2, [x0, #1344]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #960]
	ldr x1, [x0, #1160]
	ldr x2, [x0, #1352]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #968]
	ldr x1, [x0, #1168]
	ldr x2, [x0, #1360]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #976]
	ldr x1, [x0, #1176]
	ldr x2, [x0, #1368]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #984]
	ldr x1, [x0, #1184]
	ldr x2, [x0, #1376]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #992]
	ldr x1, [x0, #1192]
	ldr x2, [x0, #1384]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1000]
	ldr x1, [x0, #1200]
	ldr x2, [x0, #1392]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1008]
	ldr x1, [x0, #1208]
	ldr x2, [x0, #1400]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1016]
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1408]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1024]
	ldr x1, [x0, #1224]
	ldr x2, [x0, #1416]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1032]
	ldr x1, [x0, #1232]
	ldr x2, [x0, #1424]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1040]
	ldr x1, [x0, #1240]
	ldr x2, [x0, #1432]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1048]
	ldr x1, [x0, #1248]
	ldr x2, [x0, #1440]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1056]
	ldr x1, [x0, #1256]
	ldr x2, [x0, #1448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1064]
	ldr x1, [x0, #1264]
	ldr x2, [x0, #1456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1272]
	ldr x2, [x0, #1464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1280]
	ldr x2, [x0, #1472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1288]
	ldr x2, [x0, #1480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1296]
	ldr x2, [x0, #1488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1304]
	ldr x2, [x0, #1496]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	ldr x1, [x0, #1312]
	ldr x2, [x0, #1504]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1120]
	ldr x1, [x0, #1320]
	ldr x2, [x0, #1512]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1128]
	ldr x1, [x0, #1328]
	ldr x2, [x0, #1520]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1136]
	ldr x1, [x0, #1336]
	ldr x2, [x0, #1528]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1144]
	cbnz x19, 21b
	ldr x19, [x0, #3456]
	ldr x21, [x0, #3464]
	ldr x22, [x0, #3472]
	ldr x23, [x0, #3480]
	ldr x24, [x0, #3488]
	ldr x25, [x0, #3496]
	ret
	.p2align 6

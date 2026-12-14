// The functions of `src/internal/vg_slhdsa_shake_xmsspk_256s_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_256s_sha3:
	str x19, [x0, #1152]
	str x20, [x0, #1160]
	str x21, [x0, #1168]
	str x22, [x0, #1176]
	str x23, [x0, #1184]
	str x24, [x0, #1192]
	str x25, [x0, #1200]
	str x26, [x0, #1208]
	str x30, [x0, #1216]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x2, #0
	movz x12, #0, lsl #0
	movz x11, #15, lsl #0
	ldrb w9, [x19, #1984]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1856]
	strb w9, [x19, #1857]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1985]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1858]
	strb w9, [x19, #1859]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1986]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1860]
	strb w9, [x19, #1861]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1987]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1862]
	strb w9, [x19, #1863]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1988]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1864]
	strb w9, [x19, #1865]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1989]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1866]
	strb w9, [x19, #1867]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1990]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1868]
	strb w9, [x19, #1869]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1991]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1870]
	strb w9, [x19, #1871]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1992]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1872]
	strb w9, [x19, #1873]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1993]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1874]
	strb w9, [x19, #1875]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1994]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1876]
	strb w9, [x19, #1877]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1995]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1878]
	strb w9, [x19, #1879]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1996]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1880]
	strb w9, [x19, #1881]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1997]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1882]
	strb w9, [x19, #1883]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1998]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1884]
	strb w9, [x19, #1885]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #1999]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1886]
	strb w9, [x19, #1887]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2000]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1888]
	strb w9, [x19, #1889]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2001]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1890]
	strb w9, [x19, #1891]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2002]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1892]
	strb w9, [x19, #1893]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2003]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1894]
	strb w9, [x19, #1895]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2004]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1896]
	strb w9, [x19, #1897]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2005]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1898]
	strb w9, [x19, #1899]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2006]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1900]
	strb w9, [x19, #1901]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2007]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1902]
	strb w9, [x19, #1903]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2008]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1904]
	strb w9, [x19, #1905]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2009]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1906]
	strb w9, [x19, #1907]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2010]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1908]
	strb w9, [x19, #1909]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2011]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1910]
	strb w9, [x19, #1911]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2012]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1912]
	strb w9, [x19, #1913]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2013]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1914]
	strb w9, [x19, #1915]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2014]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1916]
	strb w9, [x19, #1917]
	add x12, x12, x10
	add x12, x12, x9
	ldrb w9, [x19, #2015]
	lsr x10, x9, #4
	and x9, x9, x11
	strb w10, [x19, #1918]
	strb w9, [x19, #1919]
	add x12, x12, x10
	add x12, x12, x9
	movz x13, #960, lsl #0
	sub x13, x13, x12
	lsr x10, x13, #8
	and x10, x10, x11
	strb w10, [x19, #1920]
	lsr x10, x13, #4
	and x10, x10, x11
	strb w10, [x19, #1921]
	and x10, x13, x11
	strb w10, [x19, #1922]
	movz x22, #0, lsl #0
	movz x14, #0, lsl #0
	movz x12, #0, lsl #0
20:
	movz x10, #0, lsl #0
21:
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	eor x11, x11, x14
	sub x11, x11, #1
	lsr x11, x11, #63
	add x13, x19, x12
	strb w10, [x13, #1280]
	add x12, x12, x11
	add x10, x10, #1
	sub x9, x10, #67
	cbnz x9, 21b
	add x14, x14, #1
	sub x9, x14, #16
	cbnz x9, 20b
22:
	movz x24, #15, lsl #0
	add x10, x22, #0
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3184]
	rev w9, w20
	str w9, [x19, #3188]
	rev w9, w10
	str w9, [x19, #3192]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
	ldr q16, [x12, #16]
	str q16, [x19, #3216]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x10, x22, #1
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3312]
	rev w9, w20
	str w9, [x19, #3316]
	rev w9, w10
	str w9, [x19, #3320]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3328]
	ldr q16, [x12, #16]
	str q16, [x19, #3344]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x10, x22, #2
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3440]
	rev w9, w20
	str w9, [x19, #3444]
	rev w9, w10
	str w9, [x19, #3448]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3456]
	ldr q16, [x12, #16]
	str q16, [x19, #3472]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x10, x22, #3
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	movz w9, #0, lsl #16
	str w9, [x19, #3568]
	rev w9, w20
	str w9, [x19, #3572]
	rev w9, w10
	str w9, [x19, #3576]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3584]
	ldr q16, [x12, #16]
	str q16, [x19, #3600]
	sub x13, x24, x11
	lsr x13, x13, #63
	movz x15, #0, lsl #0
	sub x15, x15, x13
	eor x13, x11, x24
	and x13, x13, x15
	eor x24, x13, x11
	add x23, x24, #0
	sub x9, x24, #15
	cbz x9, 23f
24:
	rev w9, w23
	str w9, [x19, #3196]
	rev w9, w23
	str w9, [x19, #3324]
	rev w9, w23
	str w9, [x19, #3452]
	rev w9, w23
	str w9, [x19, #3580]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #96, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	bl {vg_slhdsa_shake_thash4_n32_sha3}
	add x10, x22, #0
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 25f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
	ldr q16, [x12, #16]
	str q16, [x19, #3216]
25:
	add x10, x22, #1
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 26f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3328]
	ldr q16, [x12, #16]
	str q16, [x19, #3344]
26:
	add x10, x22, #2
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 27f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3456]
	ldr q16, [x12, #16]
	str q16, [x19, #3472]
27:
	add x10, x22, #3
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	sub x13, x23, x11
	lsr x13, x13, #63
	cbz x13, 28f
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x21
	ldr q16, [x12, #0]
	str q16, [x19, #3584]
	ldr q16, [x12, #16]
	str q16, [x19, #3600]
28:
	add x23, x23, #1
	sub x9, x23, #15
	cbnz x9, 24b
23:
	add x10, x22, #0
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3200]
	str q16, [x12, #3712]
	ldr q16, [x19, #3216]
	str q16, [x12, #3728]
	add x10, x22, #1
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3328]
	str q16, [x12, #3712]
	ldr q16, [x19, #3344]
	str q16, [x12, #3728]
	add x10, x22, #2
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3456]
	str q16, [x12, #3712]
	ldr q16, [x19, #3472]
	str q16, [x12, #3728]
	add x10, x22, #3
	movz x13, #66, lsl #0
	sub x13, x13, x10
	lsr x13, x13, #63
	sub x14, x10, #66
	movz x15, #0, lsl #0
	sub x15, x15, x13
	and x14, x14, x15
	sub x10, x10, x14
	add x10, x19, x10
	ldrb w10, [x10, #1280]
	add x11, x19, x10
	ldrb w11, [x11, #1856]
	add x12, x10, #0
	lsl x12, x12, #5
	add x12, x12, x19
	ldr q16, [x19, #3584]
	str q16, [x12, #3712]
	ldr q16, [x19, #3600]
	str q16, [x12, #3728]
	add x22, x22, #4
	sub x9, x22, #67
	lsr x9, x9, #63
	cbnz x9, 22b
	movz w9, #256, lsl #16
	str w9, [x19, #3696]
	rev w9, w20
	str w9, [x19, #3700]
	movz w9, #0, lsl #16
	str w9, [x19, #3704]
	movz w9, #0, lsl #16
	str w9, [x19, #3708]
	add x0, x19, #3648
	movz x1, #2208, lsl #0
	movz x2, #2208, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	bl {vg_slhdsa_shake_thash4_n32_sha3}
	ldr q16, [x19, #3712]
	str q16, [x19, #3200]
	ldr q16, [x19, #3728]
	str q16, [x19, #3216]
	movz x25, #0, lsl #0
	add x26, x20, #0
29:
	add x12, x25, #0
	lsl x12, x12, #5
	add x12, x12, x21
	add x12, x12, #2144
	movz x9, #1, lsl #0
	and x9, x26, x9
	cbz x9, 210f
	ldr q16, [x19, #3200]
	str q16, [x19, #3232]
	ldr q16, [x19, #3216]
	str q16, [x19, #3248]
	ldr q16, [x12, #0]
	str q16, [x19, #3200]
	ldr q16, [x12, #16]
	str q16, [x19, #3216]
	b 211f
210:
	ldr q16, [x12, #0]
	str q16, [x19, #3232]
	ldr q16, [x12, #16]
	str q16, [x19, #3248]
211:
	movz w9, #512, lsl #16
	str w9, [x19, #3184]
	movz w9, #0, lsl #16
	str w9, [x19, #3188]
	add x10, x25, #1
	rev w9, w10
	str w9, [x19, #3192]
	lsr x26, x26, #1
	rev w9, w26
	str w9, [x19, #3196]
	add x0, x19, #3136
	movz x1, #128, lsl #0
	movz x2, #128, lsl #0
	add x3, x0, #64
	add x4, x19, #0
	bl {vg_slhdsa_shake_thash4_n32_sha3}
	add x25, x25, #1
	sub x9, x25, #8
	cbnz x9, 29b
	ldr q16, [x19, #3200]
	str q16, [x19, #1984]
	ldr q16, [x19, #3216]
	str q16, [x19, #2000]
	ldr x20, [x19, #1160]
	ldr x21, [x19, #1168]
	ldr x22, [x19, #1176]
	ldr x23, [x19, #1184]
	ldr x24, [x19, #1192]
	ldr x25, [x19, #1200]
	ldr x26, [x19, #1208]
	ldr x30, [x19, #1216]
	ldr x19, [x19, #1152]
	ret
	.p2align 6

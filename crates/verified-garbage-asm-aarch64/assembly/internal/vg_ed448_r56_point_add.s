// The functions of `src/internal/vg_ed448_r56_point_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r56_point_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x3, x0, #0
	movz x12, #65535, lsl #0
	movk x12, #4095, lsl #16
	mov v16.d[0], x21
	mov v16.d[1], x22
	mov v17.d[0], x23
	mov v17.d[1], x24
	mov v18.d[0], x25
	mov v18.d[1], x26
	mov v19.d[0], x27
	mov v19.d[1], x28
	mov v20.d[1], x30
	add x10, x3, #704
	add x12, x3, #1088
	add x1, x3, #1344
	bl {vg_gf448_r56_prod}
	add x10, x3, #1344
	add x1, x3, #1472
	bl {vg_gf448_r56_square}
	add x10, x3, #448
	add x12, x3, #832
	add x1, x3, #1600
	bl {vg_gf448_r56_prod}
	add x10, x3, #576
	add x12, x3, #960
	add x1, x3, #1728
	bl {vg_gf448_r56_prod}
	add x10, x3, #1600
	add x12, x3, #1728
	add x1, x3, #1856
	bl {vg_gf448_r56_prod}
	movz x0, #39081, lsl #0
	movz x2, #43264, lsl #0
	movk x2, #152, lsl #16
	ldr x24, [x3, #1856]
	ldr x13, [x3, #1472]
	madd x13, x24, x0, x13
	umulh x4, x24, x2
	lsl x24, x4, #56
	sub x13, x13, x24
	ldr x24, [x3, #1864]
	ldr x14, [x3, #1480]
	madd x14, x24, x0, x14
	umulh x5, x24, x2
	lsl x24, x5, #56
	sub x14, x14, x24
	ldr x24, [x3, #1872]
	ldr x15, [x3, #1488]
	madd x15, x24, x0, x15
	umulh x6, x24, x2
	lsl x24, x6, #56
	sub x15, x15, x24
	ldr x24, [x3, #1880]
	ldr x16, [x3, #1496]
	madd x16, x24, x0, x16
	umulh x7, x24, x2
	lsl x24, x7, #56
	sub x16, x16, x24
	ldr x24, [x3, #1888]
	ldr x17, [x3, #1504]
	madd x17, x24, x0, x17
	umulh x8, x24, x2
	lsl x24, x8, #56
	sub x17, x17, x24
	ldr x24, [x3, #1896]
	ldr x21, [x3, #1512]
	madd x21, x24, x0, x21
	umulh x9, x24, x2
	lsl x24, x9, #56
	sub x21, x21, x24
	ldr x24, [x3, #1904]
	ldr x22, [x3, #1520]
	madd x22, x24, x0, x22
	umulh x10, x24, x2
	lsl x24, x10, #56
	sub x22, x22, x24
	ldr x24, [x3, #1912]
	ldr x23, [x3, #1528]
	madd x23, x24, x0, x23
	umulh x11, x24, x2
	lsl x24, x11, #56
	sub x23, x23, x24
	add x13, x13, x11
	str x13, [x3, #1984]
	add x14, x14, x4
	str x14, [x3, #1992]
	add x15, x15, x5
	str x15, [x3, #2000]
	add x16, x16, x6
	str x16, [x3, #2008]
	add x17, x17, x7
	add x17, x17, x11
	str x17, [x3, #2016]
	add x21, x21, x8
	str x21, [x3, #2024]
	add x22, x22, x9
	str x22, [x3, #2032]
	add x23, x23, x10
	str x23, [x3, #2040]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #2496]
	ldr x5, [x3, #1856]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2112]
	ldr x4, [x3, #2504]
	ldr x5, [x3, #1864]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2120]
	ldr x4, [x3, #2512]
	ldr x5, [x3, #1872]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2128]
	ldr x4, [x3, #2520]
	ldr x5, [x3, #1880]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2136]
	ldr x4, [x3, #2528]
	ldr x5, [x3, #1888]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #2144]
	ldr x4, [x3, #2536]
	ldr x5, [x3, #1896]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2152]
	ldr x4, [x3, #2544]
	ldr x5, [x3, #1904]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2160]
	ldr x4, [x3, #2552]
	ldr x5, [x3, #1912]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2168]
	movz x0, #39081, lsl #0
	movz x2, #43264, lsl #0
	movk x2, #152, lsl #16
	ldr x24, [x3, #2112]
	ldr x13, [x3, #1472]
	madd x13, x24, x0, x13
	umulh x4, x24, x2
	lsl x24, x4, #56
	sub x13, x13, x24
	ldr x24, [x3, #2120]
	ldr x14, [x3, #1480]
	madd x14, x24, x0, x14
	umulh x5, x24, x2
	lsl x24, x5, #56
	sub x14, x14, x24
	ldr x24, [x3, #2128]
	ldr x15, [x3, #1488]
	madd x15, x24, x0, x15
	umulh x6, x24, x2
	lsl x24, x6, #56
	sub x15, x15, x24
	ldr x24, [x3, #2136]
	ldr x16, [x3, #1496]
	madd x16, x24, x0, x16
	umulh x7, x24, x2
	lsl x24, x7, #56
	sub x16, x16, x24
	ldr x24, [x3, #2144]
	ldr x17, [x3, #1504]
	madd x17, x24, x0, x17
	umulh x8, x24, x2
	lsl x24, x8, #56
	sub x17, x17, x24
	ldr x24, [x3, #2152]
	ldr x21, [x3, #1512]
	madd x21, x24, x0, x21
	umulh x9, x24, x2
	lsl x24, x9, #56
	sub x21, x21, x24
	ldr x24, [x3, #2160]
	ldr x22, [x3, #1520]
	madd x22, x24, x0, x22
	umulh x10, x24, x2
	lsl x24, x10, #56
	sub x22, x22, x24
	ldr x24, [x3, #2168]
	ldr x23, [x3, #1528]
	madd x23, x24, x0, x23
	umulh x11, x24, x2
	lsl x24, x11, #56
	sub x23, x23, x24
	add x13, x13, x11
	str x13, [x3, #1472]
	add x14, x14, x4
	str x14, [x3, #1480]
	add x15, x15, x5
	str x15, [x3, #1488]
	add x16, x16, x6
	str x16, [x3, #1496]
	add x17, x17, x7
	add x17, x17, x11
	str x17, [x3, #1504]
	add x21, x21, x8
	str x21, [x3, #1512]
	add x22, x22, x9
	str x22, [x3, #1520]
	add x23, x23, x10
	str x23, [x3, #1528]
	add x10, x3, #448
	add x12, x3, #960
	add x1, x3, #1856
	bl {vg_gf448_r56_prod}
	add x10, x3, #576
	add x12, x3, #832
	add x1, x3, #2112
	bl {vg_gf448_r56_prod}
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1856]
	ldr x5, [x3, #2112]
	add x6, x4, x5
	str x6, [x3, #2240]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2368]
	ldr x4, [x3, #1864]
	ldr x5, [x3, #2120]
	add x6, x4, x5
	str x6, [x3, #2248]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2376]
	ldr x4, [x3, #1872]
	ldr x5, [x3, #2128]
	add x6, x4, x5
	str x6, [x3, #2256]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2384]
	ldr x4, [x3, #1880]
	ldr x5, [x3, #2136]
	add x6, x4, x5
	str x6, [x3, #2264]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2392]
	ldr x4, [x3, #1888]
	ldr x5, [x3, #2144]
	add x6, x4, x5
	str x6, [x3, #2272]
	add x7, x4, x2
	sub x7, x7, x5
	str x7, [x3, #2400]
	ldr x4, [x3, #1896]
	ldr x5, [x3, #2152]
	add x6, x4, x5
	str x6, [x3, #2280]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2408]
	ldr x4, [x3, #1904]
	ldr x5, [x3, #2160]
	add x6, x4, x5
	str x6, [x3, #2288]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2416]
	ldr x4, [x3, #1912]
	ldr x5, [x3, #2168]
	add x6, x4, x5
	str x6, [x3, #2296]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2424]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1728]
	ldr x5, [x3, #1600]
	add x6, x4, x5
	str x6, [x3, #1856]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2112]
	ldr x4, [x3, #1736]
	ldr x5, [x3, #1608]
	add x6, x4, x5
	str x6, [x3, #1864]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2120]
	ldr x4, [x3, #1744]
	ldr x5, [x3, #1616]
	add x6, x4, x5
	str x6, [x3, #1872]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2128]
	ldr x4, [x3, #1752]
	ldr x5, [x3, #1624]
	add x6, x4, x5
	str x6, [x3, #1880]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2136]
	ldr x4, [x3, #1760]
	ldr x5, [x3, #1632]
	add x6, x4, x5
	str x6, [x3, #1888]
	add x7, x4, x2
	sub x7, x7, x5
	str x7, [x3, #2144]
	ldr x4, [x3, #1768]
	ldr x5, [x3, #1640]
	add x6, x4, x5
	str x6, [x3, #1896]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2152]
	ldr x4, [x3, #1776]
	ldr x5, [x3, #1648]
	add x6, x4, x5
	str x6, [x3, #1904]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2160]
	ldr x4, [x3, #1784]
	ldr x5, [x3, #1656]
	add x6, x4, x5
	str x6, [x3, #1912]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2168]
	add x10, x3, #1344
	add x12, x3, #1984
	add x1, x3, #1600
	bl {vg_gf448_r56_prod}
	add x10, x3, #1600
	add x12, x3, #2240
	add x1, x3, #448
	bl {vg_gf448_r56_prod}
	add x10, x3, #1344
	add x12, x3, #1472
	add x1, x3, #1728
	bl {vg_gf448_r56_prod}
	add x10, x3, #1728
	add x12, x3, #2112
	add x1, x3, #576
	bl {vg_gf448_r56_prod}
	add x10, x3, #1984
	add x12, x3, #1472
	add x1, x3, #704
	bl {vg_gf448_r56_prod}
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x28, v19.d[1]
	umov x30, v20.d[1]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

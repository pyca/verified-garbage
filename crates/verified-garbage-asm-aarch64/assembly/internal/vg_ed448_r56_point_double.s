// The functions of `src/internal/vg_ed448_r56_point_double.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r56_point_double:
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
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #704]
	ldr x5, [x3, #704]
	add x6, x4, x5
	str x6, [x3, #2112]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2240]
	ldr x4, [x3, #712]
	ldr x5, [x3, #712]
	add x6, x4, x5
	str x6, [x3, #2120]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2248]
	ldr x4, [x3, #720]
	ldr x5, [x3, #720]
	add x6, x4, x5
	str x6, [x3, #2128]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2256]
	ldr x4, [x3, #728]
	ldr x5, [x3, #728]
	add x6, x4, x5
	str x6, [x3, #2136]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2264]
	ldr x4, [x3, #736]
	ldr x5, [x3, #736]
	add x6, x4, x5
	str x6, [x3, #2144]
	add x7, x4, x2
	sub x7, x7, x5
	str x7, [x3, #2272]
	ldr x4, [x3, #744]
	ldr x5, [x3, #744]
	add x6, x4, x5
	str x6, [x3, #2152]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2280]
	ldr x4, [x3, #752]
	ldr x5, [x3, #752]
	add x6, x4, x5
	str x6, [x3, #2160]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2288]
	ldr x4, [x3, #760]
	ldr x5, [x3, #760]
	add x6, x4, x5
	str x6, [x3, #2168]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2296]
	add x10, x3, #448
	add x12, x3, #576
	add x1, x3, #1344
	bl {vg_gf448_r56_prod}
	add x10, x3, #448
	add x1, x3, #1472
	bl {vg_gf448_r56_square}
	add x10, x3, #576
	add x1, x3, #1600
	bl {vg_gf448_r56_square}
	add x10, x3, #704
	add x12, x3, #2112
	add x1, x3, #2368
	bl {vg_gf448_r56_prod}
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1472]
	ldr x5, [x3, #1600]
	add x6, x4, x5
	str x6, [x3, #1728]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1856]
	ldr x4, [x3, #1480]
	ldr x5, [x3, #1608]
	add x6, x4, x5
	str x6, [x3, #1736]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1864]
	ldr x4, [x3, #1488]
	ldr x5, [x3, #1616]
	add x6, x4, x5
	str x6, [x3, #1744]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1872]
	ldr x4, [x3, #1496]
	ldr x5, [x3, #1624]
	add x6, x4, x5
	str x6, [x3, #1752]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1880]
	ldr x4, [x3, #1504]
	ldr x5, [x3, #1632]
	add x6, x4, x5
	str x6, [x3, #1760]
	add x7, x4, x2
	sub x7, x7, x5
	str x7, [x3, #1888]
	ldr x4, [x3, #1512]
	ldr x5, [x3, #1640]
	add x6, x4, x5
	str x6, [x3, #1768]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1896]
	ldr x4, [x3, #1520]
	ldr x5, [x3, #1648]
	add x6, x4, x5
	str x6, [x3, #1776]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1904]
	ldr x4, [x3, #1528]
	ldr x5, [x3, #1656]
	add x6, x4, x5
	str x6, [x3, #1784]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #1912]
	add x10, x3, #1728
	add x12, x3, #2624
	add x1, x3, #1984
	bl {vg_gf448_r56_prod}
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1344]
	ldr x5, [x3, #1344]
	add x6, x4, x5
	str x6, [x3, #2112]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2240]
	ldr x4, [x3, #1352]
	ldr x5, [x3, #1352]
	add x6, x4, x5
	str x6, [x3, #2120]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2248]
	ldr x4, [x3, #1360]
	ldr x5, [x3, #1360]
	add x6, x4, x5
	str x6, [x3, #2128]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2256]
	ldr x4, [x3, #1368]
	ldr x5, [x3, #1368]
	add x6, x4, x5
	str x6, [x3, #2136]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2264]
	ldr x4, [x3, #1376]
	ldr x5, [x3, #1376]
	add x6, x4, x5
	str x6, [x3, #2144]
	add x7, x4, x2
	sub x7, x7, x5
	str x7, [x3, #2272]
	ldr x4, [x3, #1384]
	ldr x5, [x3, #1384]
	add x6, x4, x5
	str x6, [x3, #2152]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2280]
	ldr x4, [x3, #1392]
	ldr x5, [x3, #1392]
	add x6, x4, x5
	str x6, [x3, #2160]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2288]
	ldr x4, [x3, #1400]
	ldr x5, [x3, #1400]
	add x6, x4, x5
	str x6, [x3, #2168]
	add x7, x4, x0
	sub x7, x7, x5
	str x7, [x3, #2296]
	movz x0, #65534, lsl #0
	movk x0, #65535, lsl #16
	movk x0, #65535, lsl #32
	movk x0, #511, lsl #48
	movz x2, #65532, lsl #0
	movk x2, #65535, lsl #16
	movk x2, #65535, lsl #32
	movk x2, #511, lsl #48
	ldr x4, [x3, #1984]
	ldr x5, [x3, #2368]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2240]
	ldr x4, [x3, #1992]
	ldr x5, [x3, #2376]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2248]
	ldr x4, [x3, #2000]
	ldr x5, [x3, #2384]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2256]
	ldr x4, [x3, #2008]
	ldr x5, [x3, #2392]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2264]
	ldr x4, [x3, #2016]
	ldr x5, [x3, #2400]
	add x4, x4, x2
	sub x4, x4, x5
	str x4, [x3, #2272]
	ldr x4, [x3, #2024]
	ldr x5, [x3, #2408]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2280]
	ldr x4, [x3, #2032]
	ldr x5, [x3, #2416]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2288]
	ldr x4, [x3, #2040]
	ldr x5, [x3, #2424]
	add x4, x4, x0
	sub x4, x4, x5
	str x4, [x3, #2296]
	add x10, x3, #1728
	add x12, x3, #1856
	add x1, x3, #576
	bl {vg_gf448_r56_prod}
	add x10, x3, #2112
	add x12, x3, #2240
	add x1, x3, #448
	bl {vg_gf448_r56_prod}
	add x10, x3, #1728
	add x12, x3, #2240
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

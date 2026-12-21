// The functions of `src/internal/vg_brainpoolp384r1_check_point.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_check_point:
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
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1696
	add x22, x0, #1648
	add x23, x0, #1936
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1744
	add x22, x0, #1792
	add x23, x0, #1936
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1840
	add x22, x0, #1744
	add x23, x0, #1744
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #2032
	add x22, x0, #1696
	add x23, x0, #1696
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #2080
	add x22, x0, #2032
	add x23, x0, #1696
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #2032
	add x22, x0, #352
	add x23, x0, #1696
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1888
	add x22, x0, #2080
	add x23, x0, #2032
	bl {vg_add6_mod}
	add x21, x0, #2080
	add x22, x0, #1888
	add x23, x0, #1984
	bl {vg_add6_mod}
	add x21, x0, #2032
	add x22, x0, #1840
	add x23, x0, #2080
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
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

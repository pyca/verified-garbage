// The functions of `src/internal/vg_ecdsa_brainpoolp384r1_sign_k.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp384r1_sign_k:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp384r1_setup}
	ldr x30, [x0, #56]
	movz x19, #48, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #1552]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #2224]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #2225]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #2226]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #2227]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #2228]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #2229]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #2230]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #2231]
	cbnz x19, 20b
	bl {vg_brainpoolp384r1_comb}
	ldr x1, [x0, #64]
	str x1, [x0, #3816]
	ldr x1, [x0, #72]
	str x1, [x0, #3824]
	ldr x1, [x0, #80]
	str x1, [x0, #3832]
	ldr x1, [x0, #88]
	str x1, [x0, #3840]
	ldr x1, [x0, #96]
	str x1, [x0, #3848]
	ldr x1, [x0, #104]
	str x1, [x0, #3856]
	ldr x1, [x0, #832]
	str x1, [x0, #3864]
	ldr x1, [x0, #840]
	str x1, [x0, #3872]
	ldr x1, [x0, #848]
	str x1, [x0, #3880]
	ldr x1, [x0, #856]
	str x1, [x0, #3888]
	ldr x1, [x0, #864]
	str x1, [x0, #3896]
	ldr x1, [x0, #872]
	str x1, [x0, #3904]
	movz x1, #1411, lsl #0
	movk x1, #4350, lsl #16
	movk x1, #24978, lsl #32
	movk x1, #63452, lsl #48
	str x1, [x0, #3912]
	movz x1, #14475, lsl #0
	movk x1, #11817, lsl #16
	movk x1, #60883, lsl #32
	movk x1, #24039, lsl #48
	str x1, [x0, #3920]
	movz x1, #29515, lsl #0
	movk x1, #57326, lsl #16
	movk x1, #55026, lsl #32
	movk x1, #33180, lsl #48
	str x1, [x0, #3928]
	movz x1, #22989, lsl #0
	movk x1, #30919, lsl #16
	movk x1, #58461, lsl #32
	movk x1, #45722, lsl #48
	str x1, [x0, #3936]
	movz x1, #49877, lsl #0
	movk x1, #12429, lsl #16
	movk x1, #33311, lsl #32
	movk x1, #10194, lsl #48
	str x1, [x0, #3944]
	movz x1, #12245, lsl #0
	movk x1, #31483, lsl #16
	movk x1, #23915, lsl #32
	movk x1, #7238, lsl #48
	str x1, [x0, #3952]
	movz x1, #51237, lsl #0
	movk x1, #60062, lsl #16
	movk x1, #43372, lsl #32
	movk x1, #39534, lsl #48
	str x1, [x0, #3960]
	mov v29.d[0], x30
	bl {vg_inv6}
	umov x30, v29.d[0]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1696
	add x22, x0, #736
	add x23, x0, #1456
	bl {vg_brainpoolp384r1_prod}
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
	add x21, x0, #1744
	add x22, x0, #1696
	add x23, x0, #256
	bl {vg_brainpoolp384r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1744]
	ldr x9, [x0, #1752]
	ldr x10, [x0, #1760]
	ldr x11, [x0, #1768]
	ldr x12, [x0, #1776]
	ldr x13, [x0, #1784]
	ldr x2, [x0, #208]
	adds x8, x8, x2
	ldr x2, [x0, #216]
	adcs x9, x9, x2
	ldr x2, [x0, #224]
	adcs x10, x10, x2
	ldr x2, [x0, #232]
	adcs x11, x11, x2
	ldr x2, [x0, #240]
	adcs x12, x12, x2
	ldr x2, [x0, #248]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #112]
	subs x1, x8, x2
	ldr x2, [x0, #120]
	sbcs x3, x9, x2
	ldr x2, [x0, #128]
	sbcs x4, x10, x2
	ldr x2, [x0, #136]
	sbcs x5, x11, x2
	ldr x2, [x0, #144]
	sbcs x6, x12, x2
	ldr x2, [x0, #152]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #1792]
	str x9, [x0, #1800]
	str x10, [x0, #1808]
	str x11, [x0, #1816]
	str x12, [x0, #1824]
	str x13, [x0, #1832]
	mov v29.d[0], x30
	movz x1, #1840, lsl #0
	movz x2, #1552, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1600]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1608]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1616]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1624]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1632]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1640]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1600]
	ldr x2, [x0, #1608]
	orr x1, x1, x2
	ldr x2, [x0, #1616]
	orr x1, x1, x2
	ldr x2, [x0, #1624]
	orr x1, x1, x2
	ldr x2, [x0, #1632]
	orr x1, x1, x2
	ldr x2, [x0, #1640]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #112]
	subs x16, x1, x2
	ldr x1, [x0, #1560]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #1568]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	ldr x1, [x0, #1576]
	ldr x2, [x0, #136]
	sbcs x16, x1, x2
	ldr x1, [x0, #1584]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #1592]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1552]
	ldr x2, [x0, #1560]
	orr x1, x1, x2
	ldr x2, [x0, #1568]
	orr x1, x1, x2
	ldr x2, [x0, #1576]
	orr x1, x1, x2
	ldr x2, [x0, #1584]
	orr x1, x1, x2
	ldr x2, [x0, #1592]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1792]
	ldr x2, [x0, #1800]
	orr x1, x1, x2
	ldr x2, [x0, #1808]
	orr x1, x1, x2
	ldr x2, [x0, #1816]
	orr x1, x1, x2
	ldr x2, [x0, #1824]
	orr x1, x1, x2
	ldr x2, [x0, #1832]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #112]
	str x1, [x0, #3816]
	ldr x1, [x0, #120]
	str x1, [x0, #3824]
	ldr x1, [x0, #128]
	str x1, [x0, #3832]
	ldr x1, [x0, #136]
	str x1, [x0, #3840]
	ldr x1, [x0, #144]
	str x1, [x0, #3848]
	ldr x1, [x0, #152]
	str x1, [x0, #3856]
	ldr x1, [x0, #1840]
	str x1, [x0, #3864]
	ldr x1, [x0, #1848]
	str x1, [x0, #3872]
	ldr x1, [x0, #1856]
	str x1, [x0, #3880]
	ldr x1, [x0, #1864]
	str x1, [x0, #3888]
	ldr x1, [x0, #1872]
	str x1, [x0, #3896]
	ldr x1, [x0, #1880]
	str x1, [x0, #3904]
	movz x1, #15548, lsl #0
	movk x1, #1812, lsl #16
	movk x1, #52619, lsl #32
	movk x1, #17915, lsl #48
	str x1, [x0, #3912]
	movz x1, #27909, lsl #0
	movk x1, #36993, lsl #16
	movk x1, #34363, lsl #32
	movk x1, #1856, lsl #48
	str x1, [x0, #3920]
	movz x1, #271, lsl #0
	movk x1, #32264, lsl #16
	movk x1, #665, lsl #32
	movk x1, #19908, lsl #48
	str x1, [x0, #3928]
	movz x1, #52452, lsl #0
	movk x1, #39863, lsl #16
	movk x1, #14003, lsl #32
	movk x1, #42884, lsl #48
	str x1, [x0, #3936]
	movz x1, #14629, lsl #0
	movk x1, #37464, lsl #16
	movk x1, #23889, lsl #32
	movk x1, #17818, lsl #48
	str x1, [x0, #3944]
	movz x1, #6957, lsl #0
	movk x1, #65374, lsl #16
	movk x1, #3314, lsl #32
	movk x1, #33775, lsl #48
	str x1, [x0, #3952]
	movz x1, #48019, lsl #0
	movk x1, #23733, lsl #16
	movk x1, #56618, lsl #32
	movk x1, #23806, lsl #48
	str x1, [x0, #3960]
	mov v29.d[0], x30
	bl {vg_inv6}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1888, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1600, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1984, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #1888, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2032]
	ldr x9, [x0, #2040]
	ldr x10, [x0, #2048]
	ldr x11, [x0, #2056]
	ldr x12, [x0, #2064]
	ldr x13, [x0, #2072]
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
	ldr x2, [x0, #112]
	subs x1, x8, x2
	ldr x2, [x0, #120]
	sbcs x3, x9, x2
	ldr x2, [x0, #128]
	sbcs x4, x10, x2
	ldr x2, [x0, #136]
	sbcs x5, x11, x2
	ldr x2, [x0, #144]
	sbcs x6, x12, x2
	ldr x2, [x0, #152]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #2032]
	str x9, [x0, #2040]
	str x10, [x0, #2048]
	str x11, [x0, #2056]
	str x12, [x0, #2064]
	str x13, [x0, #2072]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #1456, lsl #0
	movz x3, #2032, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2128, lsl #0
	movz x2, #2080, lsl #0
	movz x3, #256, lsl #0
	bl {vg_brainpoolp384r1_mul_mod_n}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2128]
	ldr x2, [x0, #2136]
	orr x1, x1, x2
	ldr x2, [x0, #2144]
	orr x1, x1, x2
	ldr x2, [x0, #2152]
	orr x1, x1, x2
	ldr x2, [x0, #2160]
	orr x1, x1, x2
	ldr x2, [x0, #2168]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x3, [x0, #2176]
	ldr x1, [x0, #1792]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #40]
	ldr x1, [x0, #1800]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #32]
	ldr x1, [x0, #1808]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #24]
	ldr x1, [x0, #1816]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #16]
	ldr x1, [x0, #1824]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #8]
	ldr x1, [x0, #1832]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #0]
	ldr x1, [x0, #2128]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #88]
	ldr x1, [x0, #2136]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #80]
	ldr x1, [x0, #2144]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #72]
	ldr x1, [x0, #2152]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #64]
	ldr x1, [x0, #2160]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #56]
	ldr x1, [x0, #2168]
	and x1, x1, x3
	rev x1, x1
	str x1, [x20, #48]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

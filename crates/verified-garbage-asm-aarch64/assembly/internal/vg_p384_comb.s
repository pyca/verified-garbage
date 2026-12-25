// The functions of `src/internal/vg_p384_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_comb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v27.d[0], x30
	ldr x1, [x0, #1552]
	str x1, [x0, #4576]
	ldr x1, [x0, #1560]
	str x1, [x0, #4584]
	ldr x1, [x0, #1568]
	str x1, [x0, #4592]
	ldr x1, [x0, #1576]
	str x1, [x0, #4600]
	ldr x1, [x0, #1584]
	str x1, [x0, #4608]
	ldr x1, [x0, #1592]
	str x1, [x0, #4616]
	ldr x1, [x0, #112]
	str x1, [x0, #4624]
	ldr x1, [x0, #120]
	str x1, [x0, #4632]
	ldr x1, [x0, #128]
	str x1, [x0, #4640]
	ldr x1, [x0, #136]
	str x1, [x0, #4648]
	ldr x1, [x0, #144]
	str x1, [x0, #4656]
	ldr x1, [x0, #152]
	str x1, [x0, #4664]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	mov v30.d[1], x20
	ldr x1, [x0, #480]
	ldr x2, [x0, #488]
	ldr x3, [x0, #496]
	ldr x4, [x0, #504]
	ldr x5, [x0, #512]
	ldr x6, [x0, #520]
	movz x7, #0, lsl #0
	movz x8, #27462, lsl #0
	movk x8, #39325, lsl #16
	movk x8, #62282, lsl #32
	movk x8, #35209, lsl #48
	adds x1, x1, x8
	movz x8, #44098, lsl #0
	movk x8, #56231, lsl #16
	movk x8, #63782, lsl #32
	movk x8, #21490, lsl #48
	adcs x2, x2, x8
	movz x8, #26896, lsl #0
	movk x8, #1508, lsl #16
	movk x8, #22847, lsl #32
	movk x8, #7246, lsl #48
	adcs x3, x3, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x4, x4, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x5, x5, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x6, x6, x8
	movz x8, #0, lsl #0
	movk x8, #0, lsl #16
	movk x8, #0, lsl #32
	movk x8, #0, lsl #48
	adcs x7, x7, x8
	add x13, x0, #1312
	movz x14, #12, lsl #0
20:
	movz x9, #0, lsl #0
	and x8, x1, #0x1
	orr x9, x9, x8, ror #0
	and x8, x1, #0x1000
	orr x9, x9, x8, ror #11
	and x8, x1, #0x1000000
	orr x9, x9, x8, ror #22
	and x8, x1, #0x1000000000
	orr x9, x9, x8, ror #33
	and x8, x1, #0x1000000000000
	orr x9, x9, x8, ror #44
	and x8, x1, #0x1000000000000000
	orr x9, x9, x8, ror #55
	and x8, x2, #0x100
	orr x9, x9, x8, ror #2
	and x8, x2, #0x100000
	orr x9, x9, x8, ror #13
	lsr x10, x9, #7
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x7f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	str x9, [x13, #0]
	movz x9, #0, lsl #0
	and x8, x2, #0x100000000
	orr x9, x9, x8, ror #32
	and x8, x2, #0x100000000000
	orr x9, x9, x8, ror #43
	and x8, x2, #0x100000000000000
	orr x9, x9, x8, ror #54
	and x8, x3, #0x10
	orr x9, x9, x8, ror #1
	and x8, x3, #0x10000
	orr x9, x9, x8, ror #12
	and x8, x3, #0x10000000
	orr x9, x9, x8, ror #23
	and x8, x3, #0x10000000000
	orr x9, x9, x8, ror #34
	and x8, x3, #0x10000000000000
	orr x9, x9, x8, ror #45
	lsr x10, x9, #7
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x7f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	str x9, [x13, #8]
	movz x9, #0, lsl #0
	and x8, x4, #0x1
	orr x9, x9, x8, ror #0
	and x8, x4, #0x1000
	orr x9, x9, x8, ror #11
	and x8, x4, #0x1000000
	orr x9, x9, x8, ror #22
	and x8, x4, #0x1000000000
	orr x9, x9, x8, ror #33
	and x8, x4, #0x1000000000000
	orr x9, x9, x8, ror #44
	and x8, x4, #0x1000000000000000
	orr x9, x9, x8, ror #55
	and x8, x5, #0x100
	orr x9, x9, x8, ror #2
	and x8, x5, #0x100000
	orr x9, x9, x8, ror #13
	lsr x10, x9, #7
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x7f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	str x9, [x13, #16]
	movz x9, #0, lsl #0
	and x8, x5, #0x100000000
	orr x9, x9, x8, ror #32
	and x8, x5, #0x100000000000
	orr x9, x9, x8, ror #43
	and x8, x5, #0x100000000000000
	orr x9, x9, x8, ror #54
	and x8, x6, #0x10
	orr x9, x9, x8, ror #1
	and x8, x6, #0x10000
	orr x9, x9, x8, ror #12
	and x8, x6, #0x10000000
	orr x9, x9, x8, ror #23
	and x8, x6, #0x10000000000
	orr x9, x9, x8, ror #34
	and x8, x6, #0x10000000000000
	orr x9, x9, x8, ror #45
	lsr x10, x9, #7
	sub x10, x10, #1
	eor x9, x9, x10
	and x9, x9, #0x7f
	and x10, x10, #0x1
	orr x9, x9, x10, ror #57
	str x9, [x13, #24]
	extr x1, x2, x1, #1
	extr x2, x3, x2, #1
	extr x3, x4, x3, #1
	extr x4, x5, x4, #1
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	lsr x7, x7, #1
	sub x13, x13, #32
	sub x14, x14, #1
	cbnz x14, 20b
	movz x9, #0, lsl #0
	str x9, [x0, #1344]
	movz x1, #0, lsl #0
	mov v30.d[0], x1
	umov x2, v30.d[0]
	lsl x4, x2, #5
	add x4, x4, x0
	movz x1, #0, lsl #0
	ldr x2, [x4, #960]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #992]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1024]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1056]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1088]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1120]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1360]
	movz x2, #0, lsl #0
	str x2, [x0, #1368]
	movz x1, #0, lsl #0
	ldr x2, [x4, #968]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1000]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1032]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1064]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1096]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1128]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1376]
	movz x2, #0, lsl #0
	str x2, [x0, #1384]
	movz x1, #0, lsl #0
	ldr x2, [x4, #976]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1008]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1040]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1072]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1104]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1136]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1392]
	movz x2, #0, lsl #0
	str x2, [x0, #1400]
	movz x1, #0, lsl #0
	ldr x2, [x4, #984]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1016]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1048]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1080]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1112]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1144]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1408]
	movz x2, #0, lsl #0
	str x2, [x0, #1416]
	bl {vg_p384_tree_look}
	umov x2, v30.d[0]
	lsl x4, x2, #5
	add x4, x4, x0
	movz x3, #43, lsl #0
	mul x3, x2, x3
	lsr x3, x3, #8
	movz x5, #6, lsl #0
	mul x3, x3, x5
	sub x2, x2, x3
	lsl x3, x2, #8
	lsl x2, x2, #7
	add x3, x3, x2
	add x3, x3, x0
	add x3, x3, #1424
	ldp x17, x22, [x3, #0]
	ldp x23, x11, [x3, #16]
	ldp x12, x13, [x3, #32]
	add x26, x0, #0
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #960]
	lsr x5, x5, #7
	ldp x17, x22, [x3, #48]
	ldp x23, x11, [x3, #64]
	ldp x12, x13, [x3, #80]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #192
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldp x17, x22, [x3, #96]
	ldp x23, x11, [x3, #112]
	ldp x12, x13, [x3, #128]
	add x26, x0, #48
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #968]
	lsr x5, x5, #7
	ldp x17, x22, [x3, #144]
	ldp x23, x11, [x3, #160]
	ldp x12, x13, [x3, #176]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #240
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldp x17, x22, [x3, #192]
	ldp x23, x11, [x3, #208]
	ldp x12, x13, [x3, #224]
	add x26, x0, #96
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #976]
	lsr x5, x5, #7
	ldp x17, x22, [x3, #240]
	ldp x23, x11, [x3, #256]
	ldp x12, x13, [x3, #272]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #288
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldp x17, x22, [x3, #288]
	ldp x23, x11, [x3, #304]
	ldp x12, x13, [x3, #320]
	add x26, x0, #144
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #984]
	lsr x5, x5, #7
	ldp x17, x22, [x3, #336]
	ldp x23, x11, [x3, #352]
	ldp x12, x13, [x3, #368]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #336
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	bl {vg_p384_tree_first}
	movz x1, #1, lsl #0
	mov v30.d[0], x1
21:
	umov x2, v30.d[0]
	lsl x4, x2, #5
	add x4, x4, x0
	movz x3, #43, lsl #0
	mul x3, x2, x3
	lsr x3, x3, #8
	movz x5, #6, lsl #0
	mul x3, x3, x5
	sub x2, x2, x3
	lsl x3, x2, #8
	lsl x2, x2, #7
	add x3, x3, x2
	add x3, x3, x0
	add x3, x3, #1424
	ldp x17, x22, [x3, #0]
	ldp x23, x11, [x3, #16]
	ldp x12, x13, [x3, #32]
	add x26, x0, #0
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #960]
	lsr x5, x5, #7
	movz x6, #1, lsl #0
	sub x5, x6, x5
	ldp x17, x22, [x3, #48]
	ldp x23, x11, [x3, #64]
	ldp x12, x13, [x3, #80]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #192
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldp x17, x22, [x3, #96]
	ldp x23, x11, [x3, #112]
	ldp x12, x13, [x3, #128]
	add x26, x0, #48
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #968]
	lsr x5, x5, #7
	movz x6, #1, lsl #0
	sub x5, x6, x5
	ldp x17, x22, [x3, #144]
	ldp x23, x11, [x3, #160]
	ldp x12, x13, [x3, #176]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #240
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldp x17, x22, [x3, #192]
	ldp x23, x11, [x3, #208]
	ldp x12, x13, [x3, #224]
	add x26, x0, #96
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #976]
	lsr x5, x5, #7
	movz x6, #1, lsl #0
	sub x5, x6, x5
	ldp x17, x22, [x3, #240]
	ldp x23, x11, [x3, #256]
	ldp x12, x13, [x3, #272]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #288
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldp x17, x22, [x3, #288]
	ldp x23, x11, [x3, #304]
	ldp x12, x13, [x3, #320]
	add x26, x0, #144
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	ldr x5, [x4, #984]
	lsr x5, x5, #7
	movz x6, #1, lsl #0
	sub x5, x6, x5
	ldp x17, x22, [x3, #336]
	ldp x23, x11, [x3, #352]
	ldp x12, x13, [x3, #368]
	movn x24, #0, lsl #0
	lsr x14, x24, #32
	lsl x15, x24, #32
	add x21, x24, x24
	subs x1, x14, x17
	sbcs x2, x15, x22
	sbcs x8, x21, x23
	sbcs x9, x24, x11
	sbcs x10, x24, x12
	sbcs x16, x24, x13
	movz x20, #1, lsl #0
	subs x5, x5, x20
	csel x17, x1, x17, hs
	csel x22, x2, x22, hs
	csel x23, x8, x23, hs
	csel x11, x9, x11, hs
	csel x12, x10, x12, hs
	csel x13, x16, x13, hs
	add x26, x0, #336
	stp x17, x22, [x26, #0]
	stp x23, x11, [x26, #16]
	stp x12, x13, [x26, #32]
	umov x2, v30.d[0]
	sub x16, x2, #5
	cbnz x16, 22f
	umov x2, v30.d[0]
	lsl x4, x2, #5
	add x4, x4, x0
	movz x1, #0, lsl #0
	ldr x2, [x4, #992]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1024]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1056]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1088]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1120]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1152]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1360]
	movz x2, #0, lsl #0
	str x2, [x0, #1368]
	movz x1, #0, lsl #0
	ldr x2, [x4, #1000]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1032]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1064]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1096]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1128]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1160]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1376]
	movz x2, #0, lsl #0
	str x2, [x0, #1384]
	movz x1, #0, lsl #0
	ldr x2, [x4, #1008]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1040]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1072]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1104]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1136]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1168]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1392]
	movz x2, #0, lsl #0
	str x2, [x0, #1400]
	movz x1, #0, lsl #0
	ldr x2, [x4, #1016]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x4, #1048]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x4, #1080]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x4, #1112]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x4, #1144]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x4, #1176]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	str x1, [x0, #1408]
	movz x2, #0, lsl #0
	str x2, [x0, #1416]
	bl {vg_p384_tree_look}
22:
	bl {vg_p384_tree_col}
	umov x2, v30.d[0]
	add x2, x2, #1
	mov v30.d[0], x2
	movz x16, #12, lsl #0
	sub x16, x16, x2
	cbnz x16, 21b
	movz x1, #1, lsl #0
	movz x2, #0, lsl #0
	add x26, x0, #672
	stp x1, x2, [x26, #0]
	stp x2, x2, [x26, #16]
	stp x2, x2, [x26, #32]
	add x26, x0, #624
	mov v22.d[0], x26
	add x26, x0, #576
	add x27, x0, #0
	bl {vg_p384_plain_sqr}
	add x26, x0, #96
	mov v22.d[0], x26
	add x26, x0, #624
	add x27, x0, #576
	bl {vg_p384_plain_mul}
	add x26, x0, #0
	mov v22.d[0], x26
	add x26, x0, #480
	add x27, x0, #576
	bl {vg_p384_plain_mul}
	add x26, x0, #48
	mov v22.d[0], x26
	add x26, x0, #528
	add x27, x0, #672
	bl {vg_p384_plain_mul}
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x1, [x0, #4096]
	str x1, [x0, #736]
	ldr x1, [x0, #4104]
	str x1, [x0, #744]
	ldr x1, [x0, #4112]
	str x1, [x0, #752]
	ldr x1, [x0, #4120]
	str x1, [x0, #760]
	ldr x1, [x0, #4128]
	str x1, [x0, #768]
	ldr x1, [x0, #4136]
	str x1, [x0, #776]
	ldr x1, [x0, #4144]
	str x1, [x0, #784]
	ldr x1, [x0, #4152]
	str x1, [x0, #792]
	ldr x1, [x0, #4160]
	str x1, [x0, #800]
	ldr x1, [x0, #4168]
	str x1, [x0, #808]
	ldr x1, [x0, #4176]
	str x1, [x0, #816]
	ldr x1, [x0, #4184]
	str x1, [x0, #824]
	ldr x1, [x0, #4192]
	str x1, [x0, #832]
	ldr x1, [x0, #4200]
	str x1, [x0, #840]
	ldr x1, [x0, #4208]
	str x1, [x0, #848]
	ldr x1, [x0, #4216]
	str x1, [x0, #856]
	ldr x1, [x0, #4224]
	str x1, [x0, #864]
	ldr x1, [x0, #4232]
	str x1, [x0, #872]
	umov x30, v27.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

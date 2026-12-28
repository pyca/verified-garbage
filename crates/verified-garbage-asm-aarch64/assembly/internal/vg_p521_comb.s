// The functions of `src/internal/vg_p521_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v27.d[0], x30
	ldr x1, [x0, #2296]
	str x1, [x0, #5392]
	ldr x1, [x0, #2304]
	str x1, [x0, #5400]
	ldr x1, [x0, #2312]
	str x1, [x0, #5408]
	ldr x1, [x0, #2320]
	str x1, [x0, #5416]
	ldr x1, [x0, #2328]
	str x1, [x0, #5424]
	ldr x1, [x0, #2336]
	str x1, [x0, #5432]
	ldr x1, [x0, #2344]
	str x1, [x0, #5440]
	ldr x1, [x0, #2352]
	str x1, [x0, #5448]
	ldr x1, [x0, #2360]
	str x1, [x0, #5456]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #3960]
	str x27, [x0, #3968]
	mov v30.d[1], x20
	ldr x1, [x0, #1296]
	ldr x2, [x0, #1304]
	ldr x3, [x0, #1312]
	ldr x4, [x0, #1320]
	ldr x5, [x0, #1328]
	ldr x6, [x0, #1336]
	ldr x7, [x0, #1344]
	ldr x8, [x0, #1352]
	ldr x9, [x0, #1360]
	movz x15, #0, lsl #0
	movz x10, #52731, lsl #0
	movk x10, #46947, lsl #16
	movk x10, #9328, lsl #32
	movk x10, #41544, lsl #48
	adds x1, x1, x10
	movz x10, #56360, lsl #0
	movk x10, #47921, lsl #16
	movk x10, #6947, lsl #32
	movk x10, #57893, lsl #48
	adcs x2, x2, x10
	movz x10, #11543, lsl #0
	movk x10, #33915, lsl #16
	movk x10, #65371, lsl #32
	movk x10, #16409, lsl #48
	adcs x3, x3, x10
	movz x10, #13514, lsl #0
	movk x10, #8296, lsl #16
	movk x10, #48190, lsl #32
	movk x10, #55100, lsl #48
	adcs x4, x4, x10
	movz x10, #2, lsl #0
	movk x10, #0, lsl #16
	movk x10, #0, lsl #32
	movk x10, #0, lsl #48
	adcs x5, x5, x10
	movz x10, #0, lsl #0
	movk x10, #0, lsl #16
	movk x10, #0, lsl #32
	movk x10, #0, lsl #48
	adcs x6, x6, x10
	movz x10, #0, lsl #0
	movk x10, #0, lsl #16
	movk x10, #0, lsl #32
	movk x10, #0, lsl #48
	adcs x7, x7, x10
	movz x10, #0, lsl #0
	movk x10, #0, lsl #16
	movk x10, #0, lsl #32
	movk x10, #0, lsl #48
	adcs x8, x8, x10
	movz x10, #65280, lsl #0
	movk x10, #7, lsl #16
	movk x10, #0, lsl #32
	movk x10, #0, lsl #48
	adcs x9, x9, x10
	movz x10, #0, lsl #0
	movk x10, #0, lsl #16
	movk x10, #0, lsl #32
	movk x10, #0, lsl #48
	adcs x15, x15, x10
	add x13, x0, #2776
	movz x14, #19, lsl #0
20:
	movz x11, #0, lsl #0
	and x10, x1, #0x1
	orr x11, x11, x10, ror #0
	and x10, x1, #0x80000
	orr x11, x11, x10, ror #18
	and x10, x1, #0x4000000000
	orr x11, x11, x10, ror #36
	and x10, x1, #0x200000000000000
	orr x11, x11, x10, ror #54
	and x10, x2, #0x1000
	orr x11, x11, x10, ror #8
	and x10, x2, #0x80000000
	orr x11, x11, x10, ror #26
	and x10, x2, #0x4000000000000
	orr x11, x11, x10, ror #44
	lsr x12, x11, #6
	sub x12, x12, #1
	eor x11, x11, x12
	and x11, x11, #0x3f
	and x12, x12, #0x1
	orr x11, x11, x12, ror #57
	str x11, [x13, #0]
	movz x11, #0, lsl #0
	and x10, x3, #0x20
	orr x11, x11, x10, ror #5
	and x10, x3, #0x1000000
	orr x11, x11, x10, ror #23
	and x10, x3, #0x80000000000
	orr x11, x11, x10, ror #41
	and x10, x3, #0x4000000000000000
	orr x11, x11, x10, ror #59
	and x10, x4, #0x20000
	orr x11, x11, x10, ror #13
	and x10, x4, #0x1000000000
	orr x11, x11, x10, ror #31
	and x10, x4, #0x80000000000000
	orr x11, x11, x10, ror #49
	lsr x12, x11, #6
	sub x12, x12, #1
	eor x11, x11, x12
	and x11, x11, #0x3f
	and x12, x12, #0x1
	orr x11, x11, x12, ror #57
	str x11, [x13, #8]
	movz x11, #0, lsl #0
	and x10, x5, #0x400
	orr x11, x11, x10, ror #10
	and x10, x5, #0x20000000
	orr x11, x11, x10, ror #28
	and x10, x5, #0x1000000000000
	orr x11, x11, x10, ror #46
	and x10, x6, #0x8
	orr x11, x11, x10, ror #0
	and x10, x6, #0x400000
	orr x11, x11, x10, ror #18
	and x10, x6, #0x20000000000
	orr x11, x11, x10, ror #36
	and x10, x6, #0x1000000000000000
	orr x11, x11, x10, ror #54
	lsr x12, x11, #6
	sub x12, x12, #1
	eor x11, x11, x12
	and x11, x11, #0x3f
	and x12, x12, #0x1
	orr x11, x11, x12, ror #57
	str x11, [x13, #16]
	movz x11, #0, lsl #0
	and x10, x7, #0x8000
	orr x11, x11, x10, ror #15
	and x10, x7, #0x400000000
	orr x11, x11, x10, ror #33
	and x10, x7, #0x20000000000000
	orr x11, x11, x10, ror #51
	and x10, x8, #0x100
	orr x11, x11, x10, ror #5
	and x10, x8, #0x8000000
	orr x11, x11, x10, ror #23
	and x10, x8, #0x400000000000
	orr x11, x11, x10, ror #41
	and x10, x9, #0x2
	orr x11, x11, x10, ror #59
	lsr x12, x11, #6
	sub x12, x12, #1
	eor x11, x11, x12
	and x11, x11, #0x3f
	and x12, x12, #0x1
	orr x11, x11, x12, ror #57
	str x11, [x13, #24]
	extr x1, x2, x1, #1
	extr x2, x3, x2, #1
	extr x3, x4, x3, #1
	extr x4, x5, x4, #1
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x15, x9, #1
	lsr x15, x15, #1
	sub x13, x13, #32
	sub x14, x14, #1
	cbnz x14, 20b
	movz x11, #0, lsl #0
	str x11, [x0, #2808]
	movz x16, #77, lsl #0
	mov v30.d[0], x16
	bl {vg_p521_comb_point}
	bl {vg_p521_comb_fill}
	add x27, x0, #1080
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1656
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1512
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1368]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1376]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1384]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1392]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1400]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1408]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1416]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1424]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1432]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1656]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1664]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1672]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1680]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1688]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1696]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1704]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1712]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1720]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl {vg_p521_mul58}
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_sqr58}
	add x27, x0, #1512
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1368]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1376]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1384]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1392]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1400]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1408]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1416]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1424]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1432]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1296
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1728]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1736]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1744]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1752]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1760]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1768]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1776]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1784]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1792]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #792
	bl {vg_p521_mul58}
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1800
	bl {vg_p521_mul58}
	add x27, x0, #1656
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1224]
	add x10, x10, x16
	ldr x16, [x0, #1232]
	add x11, x11, x16
	ldr x16, [x0, #1240]
	add x12, x12, x16
	ldr x16, [x0, #1248]
	add x13, x13, x16
	ldr x16, [x0, #1256]
	add x14, x14, x16
	ldr x16, [x0, #1264]
	add x15, x15, x16
	ldr x16, [x0, #1272]
	add x19, x19, x16
	ldr x16, [x0, #1280]
	add x20, x20, x16
	ldr x16, [x0, #1288]
	add x21, x21, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1872
	bl {vg_p521_mul58}
	add x27, x0, #1728
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1296]
	add x10, x10, x16
	ldr x16, [x0, #1304]
	add x11, x11, x16
	ldr x16, [x0, #1312]
	add x12, x12, x16
	ldr x16, [x0, #1320]
	add x13, x13, x16
	ldr x16, [x0, #1328]
	add x14, x14, x16
	ldr x16, [x0, #1336]
	add x15, x15, x16
	ldr x16, [x0, #1344]
	add x19, x19, x16
	ldr x16, [x0, #1352]
	add x20, x20, x16
	ldr x16, [x0, #1360]
	add x21, x21, x16
	add x27, x0, #1800
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	bl {vg_p521_mul58}
	add x27, x0, #1872
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_sqr58_add}
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #1872
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58_add}
	add x27, x0, #1224
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1656]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1664]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1672]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1680]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1688]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1696]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1704]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1712]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1720]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1584
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1440]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1448]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1456]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1464]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1472]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1480]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1488]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1496]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1504]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #1656
	bl {vg_p521_mul58}
	add x27, x0, #1368
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1512]
	add x10, x10, x16
	ldr x16, [x0, #1520]
	add x11, x11, x16
	ldr x16, [x0, #1528]
	add x12, x12, x16
	ldr x16, [x0, #1536]
	add x13, x13, x16
	ldr x16, [x0, #1544]
	add x14, x14, x16
	ldr x16, [x0, #1552]
	add x15, x15, x16
	ldr x16, [x0, #1560]
	add x19, x19, x16
	ldr x16, [x0, #1568]
	add x20, x20, x16
	ldr x16, [x0, #1576]
	add x21, x21, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	bl {vg_p521_mul58}
	add x27, x0, #1440
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1584]
	add x10, x10, x16
	ldr x16, [x0, #1592]
	add x11, x11, x16
	ldr x16, [x0, #1600]
	add x12, x12, x16
	ldr x16, [x0, #1608]
	add x13, x13, x16
	ldr x16, [x0, #1616]
	add x14, x14, x16
	ldr x16, [x0, #1624]
	add x15, x15, x16
	ldr x16, [x0, #1632]
	add x19, x19, x16
	ldr x16, [x0, #1640]
	add x20, x20, x16
	ldr x16, [x0, #1648]
	add x21, x21, x16
	add x27, x0, #1800
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_mul58}
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #1656
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl {vg_p521_sqr58_add}
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #1728
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1656
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58_add}
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58}
	bl {vg_p521_comb_fill}
21:
	add x27, x0, #1080
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1656
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1512
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1368]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1376]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1384]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1392]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1400]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1408]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1416]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1424]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1432]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1656]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1664]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1672]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1680]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1688]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1696]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1704]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1712]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1720]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl {vg_p521_mul58_select}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl {vg_p521_mul58_select}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl {vg_p521_mul58_select}
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	bl {vg_p521_sqr58}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #432]
	add x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x16
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #288
	bl {vg_p521_mul58_select}
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #432
	bl {vg_p521_mul58_select}
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58_select}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #432
	bl {vg_p521_sqr58_add}
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #288
	bl {vg_p521_mul58_add}
	add x27, x0, #1512
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1368]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1376]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1384]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1392]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1400]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1408]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1416]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1424]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1432]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #360
	bl {vg_p521_mul58_select}
	bl {vg_p521_comb_point}
	add x27, x0, #1224
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1656]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1664]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1672]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1680]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1688]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1696]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1704]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1712]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1720]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #504
	bl {vg_p521_mul58_select}
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1656]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1664]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1672]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1680]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1688]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1696]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1704]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1712]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1720]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #576
	bl {vg_p521_mul58_select}
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	bl {vg_p521_sqr58}
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1296
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1728]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1736]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1744]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1752]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1760]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1768]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1776]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1784]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1792]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	bl {vg_p521_mul58_select}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_mul58_select}
	add x27, x0, #1656
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1224]
	add x10, x10, x16
	ldr x16, [x0, #1232]
	add x11, x11, x16
	ldr x16, [x0, #1240]
	add x12, x12, x16
	ldr x16, [x0, #1248]
	add x13, x13, x16
	ldr x16, [x0, #1256]
	add x14, x14, x16
	ldr x16, [x0, #1264]
	add x15, x15, x16
	ldr x16, [x0, #1272]
	add x19, x19, x16
	ldr x16, [x0, #1280]
	add x20, x20, x16
	ldr x16, [x0, #1288]
	add x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1656
	bl {vg_p521_mul58_select}
	add x27, x0, #1728
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1296]
	add x10, x10, x16
	ldr x16, [x0, #1304]
	add x11, x11, x16
	ldr x16, [x0, #1312]
	add x12, x12, x16
	ldr x16, [x0, #1320]
	add x13, x13, x16
	ldr x16, [x0, #1328]
	add x14, x14, x16
	ldr x16, [x0, #1336]
	add x15, x15, x16
	ldr x16, [x0, #1344]
	add x19, x19, x16
	ldr x16, [x0, #1352]
	add x20, x20, x16
	ldr x16, [x0, #1360]
	add x21, x21, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	bl {vg_p521_mul58_select}
	add x27, x0, #1656
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	bl {vg_p521_sqr58_add}
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #1656
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #800]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #808]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #816]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #824]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #832]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #840]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #848]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #856]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1656
	bl {vg_p521_mul58_add}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1584
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1440]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #1448]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #1456]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #1464]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #1472]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #1480]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #1488]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #1496]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #1504]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #1728
	bl {vg_p521_mul58_select}
	bl {vg_p521_comb_point}
	add x27, x0, #1368
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1512]
	add x10, x10, x16
	ldr x16, [x0, #1520]
	add x11, x11, x16
	ldr x16, [x0, #1528]
	add x12, x12, x16
	ldr x16, [x0, #1536]
	add x13, x13, x16
	ldr x16, [x0, #1544]
	add x14, x14, x16
	ldr x16, [x0, #1552]
	add x15, x15, x16
	ldr x16, [x0, #1560]
	add x19, x19, x16
	ldr x16, [x0, #1568]
	add x20, x20, x16
	ldr x16, [x0, #1576]
	add x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58_select}
	add x27, x0, #1440
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1584]
	add x10, x10, x16
	ldr x16, [x0, #1592]
	add x11, x11, x16
	ldr x16, [x0, #1600]
	add x12, x12, x16
	ldr x16, [x0, #1608]
	add x13, x13, x16
	ldr x16, [x0, #1616]
	add x14, x14, x16
	ldr x16, [x0, #1624]
	add x15, x15, x16
	ldr x16, [x0, #1632]
	add x19, x19, x16
	ldr x16, [x0, #1640]
	add x20, x20, x16
	ldr x16, [x0, #1648]
	add x21, x21, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58_select}
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	bl {vg_p521_sqr58_add}
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #648]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #656]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #664]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #672]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #680]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #688]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #696]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #704]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #712]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	bl {vg_p521_mul58_add}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	bl {vg_p521_mul58_select}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1656
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	bl {vg_p521_mul58_select}
	add x27, x0, #792
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl {vg_p521_mul58_select}
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1800
	bl {vg_p521_sqr58}
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	add x27, x0, #1800
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #1872
	bl {vg_p521_mul58_select}
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #792]
	add x10, x10, x16
	ldr x16, [x0, #800]
	add x11, x11, x16
	ldr x16, [x0, #808]
	add x12, x12, x16
	ldr x16, [x0, #816]
	add x13, x13, x16
	ldr x16, [x0, #824]
	add x14, x14, x16
	ldr x16, [x0, #832]
	add x15, x15, x16
	ldr x16, [x0, #840]
	add x19, x19, x16
	ldr x16, [x0, #848]
	add x20, x20, x16
	ldr x16, [x0, #856]
	add x21, x21, x16
	add x27, x0, #1800
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	bl {vg_p521_mul58_select}
	bl {vg_p521_comb_point}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1656]
	add x10, x10, x16
	ldr x16, [x0, #1664]
	add x11, x11, x16
	ldr x16, [x0, #1672]
	add x12, x12, x16
	ldr x16, [x0, #1680]
	add x13, x13, x16
	ldr x16, [x0, #1688]
	add x14, x14, x16
	ldr x16, [x0, #1696]
	add x15, x15, x16
	ldr x16, [x0, #1704]
	add x19, x19, x16
	ldr x16, [x0, #1712]
	add x20, x20, x16
	ldr x16, [x0, #1720]
	add x21, x21, x16
	add x27, x0, #1872
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1656
	bl {vg_p521_mul58_select}
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #648]
	add x10, x10, x16
	ldr x16, [x0, #656]
	add x11, x11, x16
	ldr x16, [x0, #664]
	add x12, x12, x16
	ldr x16, [x0, #672]
	add x13, x13, x16
	ldr x16, [x0, #680]
	add x14, x14, x16
	ldr x16, [x0, #688]
	add x15, x15, x16
	ldr x16, [x0, #696]
	add x19, x19, x16
	ldr x16, [x0, #704]
	add x20, x20, x16
	ldr x16, [x0, #712]
	add x21, x21, x16
	add x27, x0, #1800
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #648
	bl {vg_p521_mul58_select}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #1728]
	add x10, x10, x16
	ldr x16, [x0, #1736]
	add x11, x11, x16
	ldr x16, [x0, #1744]
	add x12, x12, x16
	ldr x16, [x0, #1752]
	add x13, x13, x16
	ldr x16, [x0, #1760]
	add x14, x14, x16
	ldr x16, [x0, #1768]
	add x15, x15, x16
	ldr x16, [x0, #1776]
	add x19, x19, x16
	ldr x16, [x0, #1784]
	add x20, x20, x16
	ldr x16, [x0, #1792]
	add x21, x21, x16
	add x27, x0, #1872
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	bl {vg_p521_mul58_select}
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58_select}
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #288
	bl {vg_p521_sqr58_add}
	add x27, x0, #1656
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #792
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #360
	bl {vg_p521_mul58_add}
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #432
	bl {vg_p521_sqr58_add}
	add x27, x0, #1728
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #504
	bl {vg_p521_mul58_add}
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58_select}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_scan}
	bl {vg_p521_comb_point}
	umov x16, v30.d[0]
	add x16, x16, #4
	cbnz x16, 21b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl {vg_p521_sqr58}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_mul58}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	bl {vg_p521_mul58}
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #432
	bl {vg_p521_sqr58_add}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #432]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #440]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #448]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #456]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #464]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #472]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #480]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #488]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #496]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	bl {vg_p521_mul58_add}
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_sqr58}
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1584
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1728
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1872
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3960]
	ldr x27, [x0, #3968]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5680]
	ldr x9, [x0, #5688]
	ldr x10, [x0, #5696]
	ldr x11, [x0, #5704]
	ldr x12, [x0, #5712]
	ldr x13, [x0, #5720]
	ldr x14, [x0, #5728]
	ldr x15, [x0, #5736]
	ldr x21, [x0, #5744]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5752]
	adds x8, x8, x2
	ldr x2, [x0, #5760]
	adcs x9, x9, x2
	ldr x2, [x0, #5768]
	adcs x10, x10, x2
	ldr x2, [x0, #5776]
	adcs x11, x11, x2
	ldr x2, [x0, #5784]
	adcs x12, x12, x2
	ldr x2, [x0, #5792]
	adcs x13, x13, x2
	ldr x2, [x0, #5800]
	adcs x14, x14, x2
	ldr x2, [x0, #5808]
	adcs x15, x15, x2
	ldr x2, [x0, #5816]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1072]
	str x9, [x0, #1080]
	str x10, [x0, #1088]
	str x11, [x0, #1096]
	str x12, [x0, #1104]
	str x13, [x0, #1112]
	str x14, [x0, #1120]
	str x15, [x0, #1128]
	str x21, [x0, #1136]
	ldr x8, [x0, #5824]
	ldr x9, [x0, #5832]
	ldr x10, [x0, #5840]
	ldr x11, [x0, #5848]
	ldr x12, [x0, #5856]
	ldr x13, [x0, #5864]
	ldr x14, [x0, #5872]
	ldr x15, [x0, #5880]
	ldr x21, [x0, #5888]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5896]
	adds x8, x8, x2
	ldr x2, [x0, #5904]
	adcs x9, x9, x2
	ldr x2, [x0, #5912]
	adcs x10, x10, x2
	ldr x2, [x0, #5920]
	adcs x11, x11, x2
	ldr x2, [x0, #5928]
	adcs x12, x12, x2
	ldr x2, [x0, #5936]
	adcs x13, x13, x2
	ldr x2, [x0, #5944]
	adcs x14, x14, x2
	ldr x2, [x0, #5952]
	adcs x15, x15, x2
	ldr x2, [x0, #5960]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	str x13, [x0, #1184]
	str x14, [x0, #1192]
	str x15, [x0, #1200]
	str x21, [x0, #1208]
	ldr x8, [x0, #5968]
	ldr x9, [x0, #5976]
	ldr x10, [x0, #5984]
	ldr x11, [x0, #5992]
	ldr x12, [x0, #6000]
	ldr x13, [x0, #6008]
	ldr x14, [x0, #6016]
	ldr x15, [x0, #6024]
	ldr x21, [x0, #6032]
	movz x7, #0, lsl #0
	ldr x2, [x0, #6040]
	adds x8, x8, x2
	ldr x2, [x0, #6048]
	adcs x9, x9, x2
	ldr x2, [x0, #6056]
	adcs x10, x10, x2
	ldr x2, [x0, #6064]
	adcs x11, x11, x2
	ldr x2, [x0, #6072]
	adcs x12, x12, x2
	ldr x2, [x0, #6080]
	adcs x13, x13, x2
	ldr x2, [x0, #6088]
	adcs x14, x14, x2
	ldr x2, [x0, #6096]
	adcs x15, x15, x2
	ldr x2, [x0, #6104]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	umov x30, v27.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

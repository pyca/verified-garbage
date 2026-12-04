// The functions of `src/internal/vg_p521_comb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb:
	mov v27.d[0], x30
	movz x7, #0, lsl #0
	strb w7, [x0, #3825]
	strb w7, [x0, #3826]
	strb w7, [x0, #3827]
	strb w7, [x0, #3828]
	movz x7, #0, lsl #0
	movz x19, #0, lsl #0
	movz x16, #7, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3310]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3309]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3308]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3307]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3306]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3305]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3304]
	add x2, x2, x4
	movz x7, #0, lsl #0
	ldrb w4, [x16, #3310]
	sub x3, x7, x4
	eor x2, x2, x3
	sub x2, x2, x3
	movz x9, #128, lsl #0
	and x3, x3, x9
	add x2, x2, x3
	bl {vg_p521_comb_select}
	movz x7, #0, lsl #0
	ldr x8, [x0, #280]
	ldr x9, [x0, #288]
	ldr x10, [x0, #296]
	ldr x11, [x0, #304]
	ldr x12, [x0, #312]
	ldr x13, [x0, #320]
	ldr x14, [x0, #328]
	ldr x15, [x0, #336]
	ldr x21, [x0, #344]
	ldr x2, [x0, #1576]
	subs x8, x8, x2
	ldr x2, [x0, #1584]
	sbcs x9, x9, x2
	ldr x2, [x0, #1592]
	sbcs x10, x10, x2
	ldr x2, [x0, #1600]
	sbcs x11, x11, x2
	ldr x2, [x0, #1608]
	sbcs x12, x12, x2
	ldr x2, [x0, #1616]
	sbcs x13, x13, x2
	ldr x2, [x0, #1624]
	sbcs x14, x14, x2
	ldr x2, [x0, #1632]
	sbcs x15, x15, x2
	ldr x2, [x0, #1640]
	sbcs x21, x21, x2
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
	ldr x2, [x0, #128]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2224]
	str x9, [x0, #2232]
	str x10, [x0, #2240]
	str x11, [x0, #2248]
	str x12, [x0, #2256]
	str x13, [x0, #2264]
	str x14, [x0, #2272]
	str x15, [x0, #2280]
	str x21, [x0, #2288]
	movz x16, #7, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x7, #0, lsl #0
	ldrb w4, [x16, #3310]
	sub x3, x7, x4
	ldr x1, [x0, #1576]
	ldr x2, [x0, #2224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1576]
	ldr x1, [x0, #1584]
	ldr x2, [x0, #2232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1584]
	ldr x1, [x0, #1592]
	ldr x2, [x0, #2240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1592]
	ldr x1, [x0, #1600]
	ldr x2, [x0, #2248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1600]
	ldr x1, [x0, #1608]
	ldr x2, [x0, #2256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1608]
	ldr x1, [x0, #1616]
	ldr x2, [x0, #2264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1616]
	ldr x1, [x0, #1624]
	ldr x2, [x0, #2272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1624]
	ldr x1, [x0, #1632]
	ldr x2, [x0, #2280]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1632]
	ldr x1, [x0, #1640]
	ldr x2, [x0, #2288]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1640]
	ldr x1, [x0, #1504]
	str x1, [x0, #1072]
	ldr x1, [x0, #1512]
	str x1, [x0, #1080]
	ldr x1, [x0, #1520]
	str x1, [x0, #1088]
	ldr x1, [x0, #1528]
	str x1, [x0, #1096]
	ldr x1, [x0, #1536]
	str x1, [x0, #1104]
	ldr x1, [x0, #1544]
	str x1, [x0, #1112]
	ldr x1, [x0, #1552]
	str x1, [x0, #1120]
	ldr x1, [x0, #1560]
	str x1, [x0, #1128]
	ldr x1, [x0, #1568]
	str x1, [x0, #1136]
	ldr x1, [x0, #1576]
	str x1, [x0, #1144]
	ldr x1, [x0, #1584]
	str x1, [x0, #1152]
	ldr x1, [x0, #1592]
	str x1, [x0, #1160]
	ldr x1, [x0, #1600]
	str x1, [x0, #1168]
	ldr x1, [x0, #1608]
	str x1, [x0, #1176]
	ldr x1, [x0, #1616]
	str x1, [x0, #1184]
	ldr x1, [x0, #1624]
	str x1, [x0, #1192]
	ldr x1, [x0, #1632]
	str x1, [x0, #1200]
	ldr x1, [x0, #1640]
	str x1, [x0, #1208]
	ldr x1, [x0, #1648]
	str x1, [x0, #1216]
	ldr x1, [x0, #1656]
	str x1, [x0, #1224]
	ldr x1, [x0, #1664]
	str x1, [x0, #1232]
	ldr x1, [x0, #1672]
	str x1, [x0, #1240]
	ldr x1, [x0, #1680]
	str x1, [x0, #1248]
	ldr x1, [x0, #1688]
	str x1, [x0, #1256]
	ldr x1, [x0, #1696]
	str x1, [x0, #1264]
	ldr x1, [x0, #1704]
	str x1, [x0, #1272]
	ldr x1, [x0, #1712]
	str x1, [x0, #1280]
	movz x19, #1, lsl #0
20:
	movz x16, #7, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3310]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3309]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3308]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3307]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3306]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3305]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3304]
	add x2, x2, x4
	ldrb w4, [x16, #3303]
	add x2, x2, x4
	movz x7, #0, lsl #0
	ldrb w4, [x16, #3310]
	sub x3, x7, x4
	eor x2, x2, x3
	sub x2, x2, x3
	movz x9, #128, lsl #0
	and x3, x3, x9
	add x2, x2, x3
	bl {vg_p521_comb_select}
	movz x7, #0, lsl #0
	ldr x8, [x0, #280]
	ldr x9, [x0, #288]
	ldr x10, [x0, #296]
	ldr x11, [x0, #304]
	ldr x12, [x0, #312]
	ldr x13, [x0, #320]
	ldr x14, [x0, #328]
	ldr x15, [x0, #336]
	ldr x21, [x0, #344]
	ldr x2, [x0, #1576]
	subs x8, x8, x2
	ldr x2, [x0, #1584]
	sbcs x9, x9, x2
	ldr x2, [x0, #1592]
	sbcs x10, x10, x2
	ldr x2, [x0, #1600]
	sbcs x11, x11, x2
	ldr x2, [x0, #1608]
	sbcs x12, x12, x2
	ldr x2, [x0, #1616]
	sbcs x13, x13, x2
	ldr x2, [x0, #1624]
	sbcs x14, x14, x2
	ldr x2, [x0, #1632]
	sbcs x15, x15, x2
	ldr x2, [x0, #1640]
	sbcs x21, x21, x2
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
	ldr x2, [x0, #128]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2224]
	str x9, [x0, #2232]
	str x10, [x0, #2240]
	str x11, [x0, #2248]
	str x12, [x0, #2256]
	str x13, [x0, #2264]
	str x14, [x0, #2272]
	str x15, [x0, #2280]
	str x21, [x0, #2288]
	movz x16, #7, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x7, #0, lsl #0
	ldrb w4, [x16, #3310]
	sub x3, x7, x4
	ldr x1, [x0, #1576]
	ldr x2, [x0, #2224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1576]
	ldr x1, [x0, #1584]
	ldr x2, [x0, #2232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1584]
	ldr x1, [x0, #1592]
	ldr x2, [x0, #2240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1592]
	ldr x1, [x0, #1600]
	ldr x2, [x0, #2248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1600]
	ldr x1, [x0, #1608]
	ldr x2, [x0, #2256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1608]
	ldr x1, [x0, #1616]
	ldr x2, [x0, #2264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1616]
	ldr x1, [x0, #1624]
	ldr x2, [x0, #2272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1624]
	ldr x1, [x0, #1632]
	ldr x2, [x0, #2280]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1632]
	ldr x1, [x0, #1640]
	ldr x2, [x0, #2288]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1640]
	mov v30.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1864, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1864, lsl #0
	movz x2, #1576, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1792
	add x3, x0, #1792
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1864
	add x3, x0, #1864
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2008, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1288, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1288
	add x3, x0, #1288
	add x4, x0, #2008
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2080
	add x3, x0, #1936
	add x4, x0, #1936
	bl {vg_p521_add_mod_p}
	add x5, x0, #1288
	add x3, x0, #1288
	add x4, x0, #2080
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1936
	add x4, x0, #1288
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2008, lsl #0
	movz x2, #1144, lsl #0
	movz x3, #2008, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1360
	add x3, x0, #1936
	add x4, x0, #2008
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1432, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	umov x30, v30.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x3, x7, x7
	ldr x1, [x0, #1504]
	ldr x2, [x0, #1288]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1288]
	ldr x1, [x0, #1512]
	ldr x2, [x0, #1296]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1296]
	ldr x1, [x0, #1520]
	ldr x2, [x0, #1304]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1304]
	ldr x1, [x0, #1528]
	ldr x2, [x0, #1312]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1312]
	ldr x1, [x0, #1536]
	ldr x2, [x0, #1320]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1320]
	ldr x1, [x0, #1544]
	ldr x2, [x0, #1328]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1328]
	ldr x1, [x0, #1552]
	ldr x2, [x0, #1336]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1336]
	ldr x1, [x0, #1560]
	ldr x2, [x0, #1344]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1344]
	ldr x1, [x0, #1568]
	ldr x2, [x0, #1352]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1352]
	ldr x1, [x0, #1576]
	ldr x2, [x0, #1360]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1360]
	ldr x1, [x0, #1584]
	ldr x2, [x0, #1368]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1368]
	ldr x1, [x0, #1592]
	ldr x2, [x0, #1376]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1376]
	ldr x1, [x0, #1600]
	ldr x2, [x0, #1384]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1384]
	ldr x1, [x0, #1608]
	ldr x2, [x0, #1392]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1392]
	ldr x1, [x0, #1616]
	ldr x2, [x0, #1400]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1400]
	ldr x1, [x0, #1624]
	ldr x2, [x0, #1408]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1632]
	ldr x2, [x0, #1416]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1640]
	ldr x2, [x0, #1424]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1648]
	ldr x2, [x0, #1432]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1656]
	ldr x2, [x0, #1440]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1664]
	ldr x2, [x0, #1448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1672]
	ldr x2, [x0, #1456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1680]
	ldr x2, [x0, #1464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	ldr x1, [x0, #1688]
	ldr x2, [x0, #1472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #1696]
	ldr x2, [x0, #1480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1480]
	ldr x1, [x0, #1704]
	ldr x2, [x0, #1488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1488]
	ldr x1, [x0, #1712]
	ldr x2, [x0, #1496]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1496]
	movz x16, #7, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3310]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3309]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3308]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3307]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3306]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3305]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3304]
	add x2, x2, x4
	ldrb w4, [x16, #3303]
	add x2, x2, x4
	movz x7, #0, lsl #0
	ldrb w4, [x16, #3310]
	sub x3, x7, x4
	eor x2, x2, x3
	sub x2, x2, x3
	movz x9, #128, lsl #0
	and x3, x3, x9
	add x2, x2, x3
	movz x7, #0, lsl #0
	movz x5, #1, lsl #0
	subs x16, x2, x5
	sbc x3, x7, x7
	ldr x1, [x0, #1288]
	ldr x2, [x0, #1072]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1296]
	ldr x2, [x0, #1080]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1304]
	ldr x2, [x0, #1088]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1312]
	ldr x2, [x0, #1096]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1320]
	ldr x2, [x0, #1104]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1328]
	ldr x2, [x0, #1112]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	ldr x1, [x0, #1336]
	ldr x2, [x0, #1120]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1120]
	ldr x1, [x0, #1344]
	ldr x2, [x0, #1128]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1128]
	ldr x1, [x0, #1352]
	ldr x2, [x0, #1136]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1136]
	ldr x1, [x0, #1360]
	ldr x2, [x0, #1144]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1144]
	ldr x1, [x0, #1368]
	ldr x2, [x0, #1152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1152]
	ldr x1, [x0, #1376]
	ldr x2, [x0, #1160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1160]
	ldr x1, [x0, #1384]
	ldr x2, [x0, #1168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1168]
	ldr x1, [x0, #1392]
	ldr x2, [x0, #1176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1176]
	ldr x1, [x0, #1400]
	ldr x2, [x0, #1184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1184]
	ldr x1, [x0, #1408]
	ldr x2, [x0, #1192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1192]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #1200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1200]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #1208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1208]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #1216]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1216]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #1224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #1232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #1240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1248]
	ldr x1, [x0, #1472]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1256]
	ldr x1, [x0, #1480]
	ldr x2, [x0, #1264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1264]
	ldr x1, [x0, #1488]
	ldr x2, [x0, #1272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1272]
	ldr x1, [x0, #1496]
	ldr x2, [x0, #1280]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1280]
	add x19, x19, #1
	sub x4, x19, #75
	cbnz x4, 20b
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x3, x7, x7
	ldr x1, [x0, #280]
	ldr x2, [x0, #1144]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1144]
	ldr x1, [x0, #288]
	ldr x2, [x0, #1152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1152]
	ldr x1, [x0, #296]
	ldr x2, [x0, #1160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1160]
	ldr x1, [x0, #304]
	ldr x2, [x0, #1168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1168]
	ldr x1, [x0, #312]
	ldr x2, [x0, #1176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1176]
	ldr x1, [x0, #320]
	ldr x2, [x0, #1184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1184]
	ldr x1, [x0, #328]
	ldr x2, [x0, #1192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1192]
	ldr x1, [x0, #336]
	ldr x2, [x0, #1200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1200]
	ldr x1, [x0, #344]
	ldr x2, [x0, #1208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1208]
	sub x4, x7, #1
	eor x3, x3, x4
	movz x1, #128, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1144]
	orr x1, x1, x2
	str x1, [x0, #1144]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1152]
	orr x1, x1, x2
	str x1, [x0, #1152]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1160]
	orr x1, x1, x2
	str x1, [x0, #1160]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1168]
	orr x1, x1, x2
	str x1, [x0, #1168]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1176]
	orr x1, x1, x2
	str x1, [x0, #1176]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1184]
	orr x1, x1, x2
	str x1, [x0, #1184]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1192]
	orr x1, x1, x2
	str x1, [x0, #1192]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1200]
	orr x1, x1, x2
	str x1, [x0, #1200]
	movz x1, #0, lsl #48
	and x1, x1, x3
	ldr x2, [x0, #1208]
	orr x1, x1, x2
	str x1, [x0, #1208]
	mov v30.d[0], x30
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	umov x30, v30.d[0]
	umov x30, v27.d[0]
	ret
	.p2align 6

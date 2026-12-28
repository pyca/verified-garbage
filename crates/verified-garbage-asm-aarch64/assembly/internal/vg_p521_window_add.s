// The functions of `src/internal/vg_p521_window_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_window_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #1432]
	ldr x2, [x0, #1440]
	orr x1, x1, x2
	ldr x2, [x0, #1448]
	orr x1, x1, x2
	ldr x2, [x0, #1456]
	orr x1, x1, x2
	ldr x2, [x0, #1464]
	orr x1, x1, x2
	ldr x2, [x0, #1472]
	orr x1, x1, x2
	ldr x2, [x0, #1480]
	orr x1, x1, x2
	ldr x2, [x0, #1488]
	orr x1, x1, x2
	ldr x2, [x0, #1496]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 20f
	movz x7, #0, lsl #0
	ldr x1, [x0, #1648]
	ldr x2, [x0, #1656]
	orr x1, x1, x2
	ldr x2, [x0, #1664]
	orr x1, x1, x2
	ldr x2, [x0, #1672]
	orr x1, x1, x2
	ldr x2, [x0, #1680]
	orr x1, x1, x2
	ldr x2, [x0, #1688]
	orr x1, x1, x2
	ldr x2, [x0, #1696]
	orr x1, x1, x2
	ldr x2, [x0, #1704]
	orr x1, x1, x2
	ldr x2, [x0, #1712]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 22f
	mov v28.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1432, lsl #0
	movz x3, #1432, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1864, lsl #0
	movz x2, #1288, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2008, lsl #0
	movz x2, #1360, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #1576, lsl #0
	movz x3, #1432, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #2080, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1936
	add x3, x0, #1936
	add x4, x0, #1864
	bl {vg_p521_sub_mod_p}
	add x5, x0, #2080
	add x3, x0, #2080
	add x4, x0, #2008
	bl {vg_p521_sub_mod_p}
	umov x30, v28.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1936]
	ldr x2, [x0, #1944]
	orr x1, x1, x2
	ldr x2, [x0, #1952]
	orr x1, x1, x2
	ldr x2, [x0, #1960]
	orr x1, x1, x2
	ldr x2, [x0, #1968]
	orr x1, x1, x2
	ldr x2, [x0, #1976]
	orr x1, x1, x2
	ldr x2, [x0, #1984]
	orr x1, x1, x2
	ldr x2, [x0, #1992]
	orr x1, x1, x2
	ldr x2, [x0, #2000]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 24f
	mov v28.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1936, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1864, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #2080, lsl #0
	movz x3, #2080, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1792
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1864
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1864
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1144
	add x3, x0, #1864
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #2080, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2008, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #2008
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1432, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	umov x30, v28.d[0]
	b 25f
24:
	movz x7, #0, lsl #0
	ldr x1, [x0, #2080]
	ldr x2, [x0, #2088]
	orr x1, x1, x2
	ldr x2, [x0, #2096]
	orr x1, x1, x2
	ldr x2, [x0, #2104]
	orr x1, x1, x2
	ldr x2, [x0, #2112]
	orr x1, x1, x2
	ldr x2, [x0, #2120]
	orr x1, x1, x2
	ldr x2, [x0, #2128]
	orr x1, x1, x2
	ldr x2, [x0, #2136]
	orr x1, x1, x2
	ldr x2, [x0, #2144]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 26f
	str xzr, [x0, #1072]
	str xzr, [x0, #1080]
	str xzr, [x0, #1088]
	str xzr, [x0, #1096]
	str xzr, [x0, #1104]
	str xzr, [x0, #1112]
	str xzr, [x0, #1120]
	str xzr, [x0, #1128]
	str xzr, [x0, #1136]
	movz x1, #128, lsl #48
	str x1, [x0, #1144]
	str xzr, [x0, #1152]
	str xzr, [x0, #1160]
	str xzr, [x0, #1168]
	str xzr, [x0, #1176]
	str xzr, [x0, #1184]
	str xzr, [x0, #1192]
	str xzr, [x0, #1200]
	str xzr, [x0, #1208]
	str xzr, [x0, #1216]
	str xzr, [x0, #1224]
	str xzr, [x0, #1232]
	str xzr, [x0, #1240]
	str xzr, [x0, #1248]
	str xzr, [x0, #1256]
	str xzr, [x0, #1264]
	str xzr, [x0, #1272]
	str xzr, [x0, #1280]
	b 27f
26:
	ldr x1, [x0, #1288]
	str x1, [x0, #1072]
	ldr x1, [x0, #1296]
	str x1, [x0, #1080]
	ldr x1, [x0, #1304]
	str x1, [x0, #1088]
	ldr x1, [x0, #1312]
	str x1, [x0, #1096]
	ldr x1, [x0, #1320]
	str x1, [x0, #1104]
	ldr x1, [x0, #1328]
	str x1, [x0, #1112]
	ldr x1, [x0, #1336]
	str x1, [x0, #1120]
	ldr x1, [x0, #1344]
	str x1, [x0, #1128]
	ldr x1, [x0, #1352]
	str x1, [x0, #1136]
	ldr x1, [x0, #1360]
	str x1, [x0, #1144]
	ldr x1, [x0, #1368]
	str x1, [x0, #1152]
	ldr x1, [x0, #1376]
	str x1, [x0, #1160]
	ldr x1, [x0, #1384]
	str x1, [x0, #1168]
	ldr x1, [x0, #1392]
	str x1, [x0, #1176]
	ldr x1, [x0, #1400]
	str x1, [x0, #1184]
	ldr x1, [x0, #1408]
	str x1, [x0, #1192]
	ldr x1, [x0, #1416]
	str x1, [x0, #1200]
	ldr x1, [x0, #1424]
	str x1, [x0, #1208]
	ldr x1, [x0, #1432]
	str x1, [x0, #1216]
	ldr x1, [x0, #1440]
	str x1, [x0, #1224]
	ldr x1, [x0, #1448]
	str x1, [x0, #1232]
	ldr x1, [x0, #1456]
	str x1, [x0, #1240]
	ldr x1, [x0, #1464]
	str x1, [x0, #1248]
	ldr x1, [x0, #1472]
	str x1, [x0, #1256]
	ldr x1, [x0, #1480]
	str x1, [x0, #1264]
	ldr x1, [x0, #1488]
	str x1, [x0, #1272]
	ldr x1, [x0, #1496]
	str x1, [x0, #1280]
	mov v31.d[1], x30
	bl {vg_p521_window_double}
	umov x30, v31.d[1]
27:
25:
	b 23f
22:
	ldr x1, [x0, #1288]
	str x1, [x0, #1072]
	ldr x1, [x0, #1296]
	str x1, [x0, #1080]
	ldr x1, [x0, #1304]
	str x1, [x0, #1088]
	ldr x1, [x0, #1312]
	str x1, [x0, #1096]
	ldr x1, [x0, #1320]
	str x1, [x0, #1104]
	ldr x1, [x0, #1328]
	str x1, [x0, #1112]
	ldr x1, [x0, #1336]
	str x1, [x0, #1120]
	ldr x1, [x0, #1344]
	str x1, [x0, #1128]
	ldr x1, [x0, #1352]
	str x1, [x0, #1136]
	ldr x1, [x0, #1360]
	str x1, [x0, #1144]
	ldr x1, [x0, #1368]
	str x1, [x0, #1152]
	ldr x1, [x0, #1376]
	str x1, [x0, #1160]
	ldr x1, [x0, #1384]
	str x1, [x0, #1168]
	ldr x1, [x0, #1392]
	str x1, [x0, #1176]
	ldr x1, [x0, #1400]
	str x1, [x0, #1184]
	ldr x1, [x0, #1408]
	str x1, [x0, #1192]
	ldr x1, [x0, #1416]
	str x1, [x0, #1200]
	ldr x1, [x0, #1424]
	str x1, [x0, #1208]
	ldr x1, [x0, #1432]
	str x1, [x0, #1216]
	ldr x1, [x0, #1440]
	str x1, [x0, #1224]
	ldr x1, [x0, #1448]
	str x1, [x0, #1232]
	ldr x1, [x0, #1456]
	str x1, [x0, #1240]
	ldr x1, [x0, #1464]
	str x1, [x0, #1248]
	ldr x1, [x0, #1472]
	str x1, [x0, #1256]
	ldr x1, [x0, #1480]
	str x1, [x0, #1264]
	ldr x1, [x0, #1488]
	str x1, [x0, #1272]
	ldr x1, [x0, #1496]
	str x1, [x0, #1280]
23:
	b 21f
20:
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
21:
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

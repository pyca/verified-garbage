// The functions of `src/internal/vg_p521_verify_slow.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_verify_slow:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	ldr x5, [x0, #2512]
	ldr x6, [x0, #2520]
	ldr x7, [x0, #2528]
	ldr x8, [x0, #2536]
	ldr x9, [x0, #2544]
	ldr x10, [x0, #2552]
	ldr x11, [x0, #2560]
	ldr x12, [x0, #2568]
	ldr x13, [x0, #2576]
	movz x14, #0, lsl #0
	movz x15, #127, lsl #0
	movz x21, #64, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #3304
20:
	and x1, x5, x23
	cbnz x1, 21f
	movz x2, #0, lsl #0
	b 22f
21:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
22:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 20b
	ldr x5, [x0, #2584]
	ldr x6, [x0, #2592]
	ldr x7, [x0, #2600]
	ldr x8, [x0, #2608]
	ldr x9, [x0, #2616]
	ldr x10, [x0, #2624]
	ldr x11, [x0, #2632]
	ldr x12, [x0, #2640]
	ldr x13, [x0, #2648]
	movz x14, #0, lsl #0
	movz x15, #31, lsl #0
	movz x21, #16, lsl #0
	movz x22, #0, lsl #0
	movz x23, #1, lsl #0
	movz x19, #577, lsl #0
	add x20, x0, #4024
23:
	and x1, x5, x23
	cbnz x1, 24f
	movz x2, #0, lsl #0
	b 25f
24:
	and x2, x5, x15
	and x3, x2, x21
	lsl x3, x3, #1
	sub x2, x2, x3
25:
	strb w2, [x20, #0]
	add x20, x20, #1
	lsr x3, x2, #63
	sub x3, x22, x3
	subs x5, x5, x2
	sbcs x6, x6, x3
	sbcs x7, x7, x3
	sbcs x8, x8, x3
	sbcs x9, x9, x3
	sbcs x10, x10, x3
	sbcs x11, x11, x3
	sbcs x12, x12, x3
	sbcs x13, x13, x3
	sbcs x14, x14, x3
	extr x5, x6, x5, #1
	extr x6, x7, x6, #1
	extr x7, x8, x7, #1
	extr x8, x9, x8, #1
	extr x9, x10, x9, #1
	extr x10, x11, x10, #1
	extr x11, x12, x11, #1
	extr x12, x13, x12, #1
	extr x13, x14, x13, #1
	lsr x14, x14, #1
	sub x19, x19, #1
	cbnz x19, 23b
	ldr x1, [x0, #2800]
	str x1, [x0, #1072]
	ldr x1, [x0, #2808]
	str x1, [x0, #1080]
	ldr x1, [x0, #2816]
	str x1, [x0, #1088]
	ldr x1, [x0, #2824]
	str x1, [x0, #1096]
	ldr x1, [x0, #2832]
	str x1, [x0, #1104]
	ldr x1, [x0, #2840]
	str x1, [x0, #1112]
	ldr x1, [x0, #2848]
	str x1, [x0, #1120]
	ldr x1, [x0, #2856]
	str x1, [x0, #1128]
	ldr x1, [x0, #2864]
	str x1, [x0, #1136]
	ldr x1, [x0, #3160]
	str x1, [x0, #1144]
	ldr x1, [x0, #3168]
	str x1, [x0, #1152]
	ldr x1, [x0, #3176]
	str x1, [x0, #1160]
	ldr x1, [x0, #3184]
	str x1, [x0, #1168]
	ldr x1, [x0, #3192]
	str x1, [x0, #1176]
	ldr x1, [x0, #3200]
	str x1, [x0, #1184]
	ldr x1, [x0, #3208]
	str x1, [x0, #1192]
	ldr x1, [x0, #3216]
	str x1, [x0, #1200]
	ldr x1, [x0, #3224]
	str x1, [x0, #1208]
	ldr x1, [x0, #424]
	str x1, [x0, #1216]
	ldr x1, [x0, #432]
	str x1, [x0, #1224]
	ldr x1, [x0, #440]
	str x1, [x0, #1232]
	ldr x1, [x0, #448]
	str x1, [x0, #1240]
	ldr x1, [x0, #456]
	str x1, [x0, #1248]
	ldr x1, [x0, #464]
	str x1, [x0, #1256]
	ldr x1, [x0, #472]
	str x1, [x0, #1264]
	ldr x1, [x0, #480]
	str x1, [x0, #1272]
	ldr x1, [x0, #488]
	str x1, [x0, #1280]
	add x20, x0, #0
	ldr x4, [x0, #1072]
	str x4, [x20, #5176]
	ldr x4, [x0, #1080]
	str x4, [x20, #5184]
	ldr x4, [x0, #1088]
	str x4, [x20, #5192]
	ldr x4, [x0, #1096]
	str x4, [x20, #5200]
	ldr x4, [x0, #1104]
	str x4, [x20, #5208]
	ldr x4, [x0, #1112]
	str x4, [x20, #5216]
	ldr x4, [x0, #1120]
	str x4, [x20, #5224]
	ldr x4, [x0, #1128]
	str x4, [x20, #5232]
	ldr x4, [x0, #1136]
	str x4, [x20, #5240]
	ldr x4, [x0, #1144]
	str x4, [x20, #5248]
	ldr x4, [x0, #1152]
	str x4, [x20, #5256]
	ldr x4, [x0, #1160]
	str x4, [x20, #5264]
	ldr x4, [x0, #1168]
	str x4, [x20, #5272]
	ldr x4, [x0, #1176]
	str x4, [x20, #5280]
	ldr x4, [x0, #1184]
	str x4, [x20, #5288]
	ldr x4, [x0, #1192]
	str x4, [x20, #5296]
	ldr x4, [x0, #1200]
	str x4, [x20, #5304]
	ldr x4, [x0, #1208]
	str x4, [x20, #5312]
	ldr x4, [x0, #1216]
	str x4, [x20, #5320]
	ldr x4, [x0, #1224]
	str x4, [x20, #5328]
	ldr x4, [x0, #1232]
	str x4, [x20, #5336]
	ldr x4, [x0, #1240]
	str x4, [x20, #5344]
	ldr x4, [x0, #1248]
	str x4, [x20, #5352]
	ldr x4, [x0, #1256]
	str x4, [x20, #5360]
	ldr x4, [x0, #1264]
	str x4, [x20, #5368]
	ldr x4, [x0, #1272]
	str x4, [x20, #5376]
	ldr x4, [x0, #1280]
	str x4, [x20, #5384]
	add x20, x20, #216
	movz x19, #7, lsl #0
	mov v30.d[0], x30
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #2800, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #3160, lsl #0
	movz x3, #3160, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1072
	bl {vg_p521_add_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1072
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1720
	add x4, x0, #424
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1864
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	add x5, x0, #1864
	add x3, x0, #1936
	add x4, x0, #1864
	bl {vg_p521_add_mod_p}
	mov v29.d[0], x30
	movz x1, #1504, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1504
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1504
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1936
	add x3, x0, #1072
	add x4, x0, #1504
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1576, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1936, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1144
	bl {vg_p521_add_mod_p}
	add x5, x0, #1576
	add x3, x0, #1576
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1216
	add x3, x0, #3160
	add x4, x0, #3160
	bl {vg_p521_add_mod_p}
	umov x30, v30.d[0]
26:
	mov v30.d[0], x30
	add x5, x0, #1720
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1216, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1504, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1936, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #1792, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #2008
	add x3, x0, #1576
	add x4, x0, #1144
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #2008, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1864
	add x3, x0, #1504
	add x4, x0, #1936
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1576, lsl #0
	movz x2, #1576, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1072
	add x3, x0, #2080
	add x4, x0, #1504
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1072
	add x3, x0, #1072
	add x4, x0, #1936
	bl {vg_p521_sub_mod_p}
	add x5, x0, #1144
	add x3, x0, #1504
	add x4, x0, #1072
	bl {vg_p521_sub_mod_p}
	mov v29.d[0], x30
	movz x1, #1144, lsl #0
	movz x2, #2008, lsl #0
	movz x3, #1144, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	add x5, x0, #1144
	add x3, x0, #1144
	add x4, x0, #1576
	bl {vg_p521_sub_mod_p}
	umov x30, v30.d[0]
	ldr x4, [x0, #1072]
	str x4, [x20, #5176]
	ldr x4, [x0, #1080]
	str x4, [x20, #5184]
	ldr x4, [x0, #1088]
	str x4, [x20, #5192]
	ldr x4, [x0, #1096]
	str x4, [x20, #5200]
	ldr x4, [x0, #1104]
	str x4, [x20, #5208]
	ldr x4, [x0, #1112]
	str x4, [x20, #5216]
	ldr x4, [x0, #1120]
	str x4, [x20, #5224]
	ldr x4, [x0, #1128]
	str x4, [x20, #5232]
	ldr x4, [x0, #1136]
	str x4, [x20, #5240]
	ldr x4, [x0, #1144]
	str x4, [x20, #5248]
	ldr x4, [x0, #1152]
	str x4, [x20, #5256]
	ldr x4, [x0, #1160]
	str x4, [x20, #5264]
	ldr x4, [x0, #1168]
	str x4, [x20, #5272]
	ldr x4, [x0, #1176]
	str x4, [x20, #5280]
	ldr x4, [x0, #1184]
	str x4, [x20, #5288]
	ldr x4, [x0, #1192]
	str x4, [x20, #5296]
	ldr x4, [x0, #1200]
	str x4, [x20, #5304]
	ldr x4, [x0, #1208]
	str x4, [x20, #5312]
	ldr x4, [x0, #1216]
	str x4, [x20, #5320]
	ldr x4, [x0, #1224]
	str x4, [x20, #5328]
	ldr x4, [x0, #1232]
	str x4, [x20, #5336]
	ldr x4, [x0, #1240]
	str x4, [x20, #5344]
	ldr x4, [x0, #1248]
	str x4, [x20, #5352]
	ldr x4, [x0, #1256]
	str x4, [x20, #5360]
	ldr x4, [x0, #1264]
	str x4, [x20, #5368]
	ldr x4, [x0, #1272]
	str x4, [x20, #5376]
	ldr x4, [x0, #1280]
	str x4, [x20, #5384]
	add x20, x20, #216
	sub x19, x19, #1
	cbnz x19, 26b
	add x20, x0, #0
	movz x19, #8, lsl #0
27:
	movz x2, #8, lsl #0
	sub x2, x2, x19
	movz x17, #216, lsl #0
	mul x2, x2, x17
	add x16, x0, x2
	ldr x4, [x16, #5320]
	str x4, [x0, #1864]
	ldr x4, [x16, #5328]
	str x4, [x0, #1872]
	ldr x4, [x16, #5336]
	str x4, [x0, #1880]
	ldr x4, [x16, #5344]
	str x4, [x0, #1888]
	ldr x4, [x16, #5352]
	str x4, [x0, #1896]
	ldr x4, [x16, #5360]
	str x4, [x0, #1904]
	ldr x4, [x16, #5368]
	str x4, [x0, #1912]
	ldr x4, [x16, #5376]
	str x4, [x0, #1920]
	ldr x4, [x16, #5384]
	str x4, [x0, #1928]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1864, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1792, lsl #0
	movz x2, #1864, lsl #0
	movz x3, #1720, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x4, [x0, #1720]
	str x4, [x20, #6904]
	ldr x4, [x0, #1728]
	str x4, [x20, #6912]
	ldr x4, [x0, #1736]
	str x4, [x20, #6920]
	ldr x4, [x0, #1744]
	str x4, [x20, #6928]
	ldr x4, [x0, #1752]
	str x4, [x20, #6936]
	ldr x4, [x0, #1760]
	str x4, [x20, #6944]
	ldr x4, [x0, #1768]
	str x4, [x20, #6952]
	ldr x4, [x0, #1776]
	str x4, [x20, #6960]
	ldr x4, [x0, #1784]
	str x4, [x20, #6968]
	ldr x4, [x0, #1792]
	str x4, [x20, #6976]
	ldr x4, [x0, #1800]
	str x4, [x20, #6984]
	ldr x4, [x0, #1808]
	str x4, [x20, #6992]
	ldr x4, [x0, #1816]
	str x4, [x20, #7000]
	ldr x4, [x0, #1824]
	str x4, [x20, #7008]
	ldr x4, [x0, #1832]
	str x4, [x20, #7016]
	ldr x4, [x0, #1840]
	str x4, [x20, #7024]
	ldr x4, [x0, #1848]
	str x4, [x20, #7032]
	ldr x4, [x0, #1856]
	str x4, [x20, #7040]
	add x20, x20, #144
	sub x19, x19, #1
	cbnz x19, 27b
	movz x1, #0, lsl #48
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	movz x1, #128, lsl #48
	str x1, [x0, #1144]
	movz x1, #0, lsl #48
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	movz x1, #0, lsl #48
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movz x19, #521, lsl #0
	mov v30.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v30.d[1]
28:
	sub x19, x19, #1
	mov v31.d[1], x30
	bl {vg_p521_window_double}
	umov x30, v31.d[1]
	mov v30.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v30.d[1]
	cbnz x19, 28b
	ldr x1, [x0, #1072]
	str x1, [x0, #1504]
	ldr x1, [x0, #1080]
	str x1, [x0, #1512]
	ldr x1, [x0, #1088]
	str x1, [x0, #1520]
	ldr x1, [x0, #1096]
	str x1, [x0, #1528]
	ldr x1, [x0, #1104]
	str x1, [x0, #1536]
	ldr x1, [x0, #1112]
	str x1, [x0, #1544]
	ldr x1, [x0, #1120]
	str x1, [x0, #1552]
	ldr x1, [x0, #1128]
	str x1, [x0, #1560]
	ldr x1, [x0, #1136]
	str x1, [x0, #1568]
	ldr x1, [x0, #1144]
	str x1, [x0, #1576]
	ldr x1, [x0, #1152]
	str x1, [x0, #1584]
	ldr x1, [x0, #1160]
	str x1, [x0, #1592]
	ldr x1, [x0, #1168]
	str x1, [x0, #1600]
	ldr x1, [x0, #1176]
	str x1, [x0, #1608]
	ldr x1, [x0, #1184]
	str x1, [x0, #1616]
	ldr x1, [x0, #1192]
	str x1, [x0, #1624]
	ldr x1, [x0, #1200]
	str x1, [x0, #1632]
	ldr x1, [x0, #1208]
	str x1, [x0, #1640]
	ldr x1, [x0, #1216]
	str x1, [x0, #1648]
	ldr x1, [x0, #1224]
	str x1, [x0, #1656]
	ldr x1, [x0, #1232]
	str x1, [x0, #1664]
	ldr x1, [x0, #1240]
	str x1, [x0, #1672]
	ldr x1, [x0, #1248]
	str x1, [x0, #1680]
	ldr x1, [x0, #1256]
	str x1, [x0, #1688]
	ldr x1, [x0, #1264]
	str x1, [x0, #1696]
	ldr x1, [x0, #1272]
	str x1, [x0, #1704]
	ldr x1, [x0, #1280]
	str x1, [x0, #1712]
	mov v29.d[0], x30
	movz x1, #1072, lsl #0
	movz x2, #1504, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1720, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1216, lsl #0
	movz x2, #1720, lsl #0
	movz x3, #1648, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1576]
	ldr x9, [x0, #1584]
	ldr x10, [x0, #1592]
	ldr x11, [x0, #1600]
	ldr x12, [x0, #1608]
	ldr x13, [x0, #1616]
	ldr x14, [x0, #1624]
	ldr x15, [x0, #1632]
	ldr x21, [x0, #1640]
	movz x7, #0, lsl #0
	ldr x2, [x0, #280]
	adds x8, x8, x2
	ldr x2, [x0, #288]
	adcs x9, x9, x2
	ldr x2, [x0, #296]
	adcs x10, x10, x2
	ldr x2, [x0, #304]
	adcs x11, x11, x2
	ldr x2, [x0, #312]
	adcs x12, x12, x2
	ldr x2, [x0, #320]
	adcs x13, x13, x2
	ldr x2, [x0, #328]
	adcs x14, x14, x2
	ldr x2, [x0, #336]
	adcs x15, x15, x2
	ldr x2, [x0, #344]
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
	ldr x9, [x0, #1144]
	bic x9, x9, x2, ror #0
	movz x4, #128, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1144]
	ldr x9, [x0, #1152]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1152]
	ldr x9, [x0, #1160]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1160]
	ldr x9, [x0, #1168]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1168]
	ldr x9, [x0, #1176]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1176]
	ldr x9, [x0, #1184]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1184]
	ldr x9, [x0, #1192]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1192]
	ldr x9, [x0, #1200]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1200]
	ldr x9, [x0, #1208]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #1208]
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

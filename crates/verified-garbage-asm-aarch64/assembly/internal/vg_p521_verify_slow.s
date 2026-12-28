// The functions of `src/internal/vg_p521_verify_slow.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_verify_slow:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	str xzr, [x0, #2152]
	str xzr, [x0, #2160]
	str xzr, [x0, #2168]
	str xzr, [x0, #2176]
	str xzr, [x0, #2184]
	str xzr, [x0, #2192]
	str xzr, [x0, #2200]
	str xzr, [x0, #2208]
	str xzr, [x0, #2216]
	movz x1, #128, lsl #48
	str x1, [x0, #2224]
	str xzr, [x0, #2232]
	str xzr, [x0, #2240]
	str xzr, [x0, #2248]
	str xzr, [x0, #2256]
	str xzr, [x0, #2264]
	str xzr, [x0, #2272]
	str xzr, [x0, #2280]
	str xzr, [x0, #2288]
	str xzr, [x0, #2296]
	str xzr, [x0, #2304]
	str xzr, [x0, #2312]
	str xzr, [x0, #2320]
	str xzr, [x0, #2328]
	str xzr, [x0, #2336]
	str xzr, [x0, #2344]
	str xzr, [x0, #2352]
	str xzr, [x0, #2360]
	movz x19, #521, lsl #0
	mov v23.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v23.d[1]
20:
	sub x19, x19, #1
	mov v31.d[1], x30
	bl {vg_p521_window_double}
	umov x30, v31.d[1]
	mov v23.d[1], x30
	bl {vg_ecdsa_p521_verify_digits}
	umov x30, v23.d[1]
	cbnz x19, 20b
	ldr x1, [x0, #2152]
	str x1, [x0, #2584]
	ldr x1, [x0, #2160]
	str x1, [x0, #2592]
	ldr x1, [x0, #2168]
	str x1, [x0, #2600]
	ldr x1, [x0, #2176]
	str x1, [x0, #2608]
	ldr x1, [x0, #2184]
	str x1, [x0, #2616]
	ldr x1, [x0, #2192]
	str x1, [x0, #2624]
	ldr x1, [x0, #2200]
	str x1, [x0, #2632]
	ldr x1, [x0, #2208]
	str x1, [x0, #2640]
	ldr x1, [x0, #2216]
	str x1, [x0, #2648]
	ldr x1, [x0, #2224]
	str x1, [x0, #2656]
	ldr x1, [x0, #2232]
	str x1, [x0, #2664]
	ldr x1, [x0, #2240]
	str x1, [x0, #2672]
	ldr x1, [x0, #2248]
	str x1, [x0, #2680]
	ldr x1, [x0, #2256]
	str x1, [x0, #2688]
	ldr x1, [x0, #2264]
	str x1, [x0, #2696]
	ldr x1, [x0, #2272]
	str x1, [x0, #2704]
	ldr x1, [x0, #2280]
	str x1, [x0, #2712]
	ldr x1, [x0, #2288]
	str x1, [x0, #2720]
	ldr x1, [x0, #2296]
	str x1, [x0, #2728]
	ldr x1, [x0, #2304]
	str x1, [x0, #2736]
	ldr x1, [x0, #2312]
	str x1, [x0, #2744]
	ldr x1, [x0, #2320]
	str x1, [x0, #2752]
	ldr x1, [x0, #2328]
	str x1, [x0, #2760]
	ldr x1, [x0, #2336]
	str x1, [x0, #2768]
	ldr x1, [x0, #2344]
	str x1, [x0, #2776]
	ldr x1, [x0, #2352]
	str x1, [x0, #2784]
	ldr x1, [x0, #2360]
	str x1, [x0, #2792]
	mov v29.d[0], x30
	movz x1, #2152, lsl #0
	movz x2, #2584, lsl #0
	movz x3, #2728, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2800, lsl #0
	movz x2, #2728, lsl #0
	movz x3, #2728, lsl #0
	bl {vg_p521_sqr_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2296, lsl #0
	movz x2, #2800, lsl #0
	movz x3, #2728, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #2656]
	ldr x9, [x0, #2664]
	ldr x10, [x0, #2672]
	ldr x11, [x0, #2680]
	ldr x12, [x0, #2688]
	ldr x13, [x0, #2696]
	ldr x14, [x0, #2704]
	ldr x15, [x0, #2712]
	ldr x21, [x0, #2720]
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
	str x8, [x0, #2224]
	str x9, [x0, #2232]
	str x10, [x0, #2240]
	str x11, [x0, #2248]
	str x12, [x0, #2256]
	str x13, [x0, #2264]
	str x14, [x0, #2272]
	str x15, [x0, #2280]
	str x21, [x0, #2288]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2728]
	ldr x2, [x0, #2736]
	orr x1, x1, x2
	ldr x2, [x0, #2744]
	orr x1, x1, x2
	ldr x2, [x0, #2752]
	orr x1, x1, x2
	ldr x2, [x0, #2760]
	orr x1, x1, x2
	ldr x2, [x0, #2768]
	orr x1, x1, x2
	ldr x2, [x0, #2776]
	orr x1, x1, x2
	ldr x2, [x0, #2784]
	orr x1, x1, x2
	ldr x2, [x0, #2792]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x9, [x0, #2224]
	bic x9, x9, x2, ror #0
	movz x4, #128, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2224]
	ldr x9, [x0, #2232]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2232]
	ldr x9, [x0, #2240]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2240]
	ldr x9, [x0, #2248]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2248]
	ldr x9, [x0, #2256]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2256]
	ldr x9, [x0, #2264]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2264]
	ldr x9, [x0, #2272]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2272]
	ldr x9, [x0, #2280]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2280]
	ldr x9, [x0, #2288]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #2288]
	ldr x1, [x0, #2152]
	str x1, [x0, #1072]
	ldr x1, [x0, #2160]
	str x1, [x0, #1080]
	ldr x1, [x0, #2168]
	str x1, [x0, #1088]
	ldr x1, [x0, #2176]
	str x1, [x0, #1096]
	ldr x1, [x0, #2184]
	str x1, [x0, #1104]
	ldr x1, [x0, #2192]
	str x1, [x0, #1112]
	ldr x1, [x0, #2200]
	str x1, [x0, #1120]
	ldr x1, [x0, #2208]
	str x1, [x0, #1128]
	ldr x1, [x0, #2216]
	str x1, [x0, #1136]
	ldr x1, [x0, #2224]
	str x1, [x0, #1144]
	ldr x1, [x0, #2232]
	str x1, [x0, #1152]
	ldr x1, [x0, #2240]
	str x1, [x0, #1160]
	ldr x1, [x0, #2248]
	str x1, [x0, #1168]
	ldr x1, [x0, #2256]
	str x1, [x0, #1176]
	ldr x1, [x0, #2264]
	str x1, [x0, #1184]
	ldr x1, [x0, #2272]
	str x1, [x0, #1192]
	ldr x1, [x0, #2280]
	str x1, [x0, #1200]
	ldr x1, [x0, #2288]
	str x1, [x0, #1208]
	ldr x1, [x0, #2296]
	str x1, [x0, #1216]
	ldr x1, [x0, #2304]
	str x1, [x0, #1224]
	ldr x1, [x0, #2312]
	str x1, [x0, #1232]
	ldr x1, [x0, #2320]
	str x1, [x0, #1240]
	ldr x1, [x0, #2328]
	str x1, [x0, #1248]
	ldr x1, [x0, #2336]
	str x1, [x0, #1256]
	ldr x1, [x0, #2344]
	str x1, [x0, #1264]
	ldr x1, [x0, #2352]
	str x1, [x0, #1272]
	ldr x1, [x0, #2360]
	str x1, [x0, #1280]
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

// The functions of `src/internal/vg_p521_verify_final.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_verify_final:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	umov x30, v25.d[0]
	str xzr, [x0, #2512]
	movz x1, #16384, lsl #32
	str x1, [x0, #2520]
	str xzr, [x0, #2528]
	str xzr, [x0, #2536]
	str xzr, [x0, #2544]
	str xzr, [x0, #2552]
	str xzr, [x0, #2560]
	str xzr, [x0, #2568]
	str xzr, [x0, #2576]
	movn x1, #64256, lsl #48
	str x1, [x0, #2152]
	movz x1, #39986, lsl #0
	movk x1, #36680, lsl #16
	movk x1, #47067, lsl #32
	movk x1, #55133, lsl #48
	str x1, [x0, #2160]
	movz x1, #52771, lsl #0
	movk x1, #56388, lsl #16
	movk x1, #56036, lsl #32
	movk x1, #59421, lsl #48
	str x1, [x0, #2168]
	movz x1, #34002, lsl #0
	movk x1, #42107, lsl #16
	movk x1, #58880, lsl #32
	movk x1, #13759, lsl #48
	str x1, [x0, #2176]
	movz x1, #38859, lsl #0
	movk x1, #49631, lsl #16
	movk x1, #49987, lsl #32
	movk x1, #64808, lsl #48
	str x1, [x0, #2184]
	movn x1, #0, lsl #48
	str x1, [x0, #2192]
	str x1, [x0, #2200]
	str x1, [x0, #2208]
	movz x1, #511, lsl #0
	str x1, [x0, #2216]
	movz x1, #39926, lsl #0
	movk x1, #28359, lsl #16
	movk x1, #18657, lsl #32
	movk x1, #17552, lsl #48
	str x1, [x0, #136]
	movz x1, #47185, lsl #0
	movk x1, #30307, lsl #16
	movk x1, #13895, lsl #32
	movk x1, #50250, lsl #48
	str x1, [x0, #144]
	movz x1, #23087, lsl #0
	movk x1, #2294, lsl #16
	movk x1, #65207, lsl #32
	movk x1, #32819, lsl #48
	str x1, [x0, #152]
	movz x1, #27028, lsl #0
	movk x1, #16592, lsl #16
	movk x1, #30844, lsl #32
	movk x1, #44665, lsl #48
	str x1, [x0, #160]
	movz x1, #5, lsl #0
	str x1, [x0, #168]
	str xzr, [x0, #176]
	str xzr, [x0, #184]
	str xzr, [x0, #192]
	str xzr, [x0, #200]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #2512, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1072]
	ldr x9, [x0, #1080]
	ldr x10, [x0, #1088]
	ldr x11, [x0, #1096]
	ldr x12, [x0, #1104]
	ldr x13, [x0, #1112]
	ldr x14, [x0, #1120]
	ldr x15, [x0, #1128]
	ldr x21, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2584]
	subs x8, x8, x2
	ldr x2, [x0, #2592]
	sbcs x9, x9, x2
	ldr x2, [x0, #2600]
	sbcs x10, x10, x2
	ldr x2, [x0, #2608]
	sbcs x11, x11, x2
	ldr x2, [x0, #2616]
	sbcs x12, x12, x2
	ldr x2, [x0, #2624]
	sbcs x13, x13, x2
	ldr x2, [x0, #2632]
	sbcs x14, x14, x2
	ldr x2, [x0, #2640]
	sbcs x15, x15, x2
	ldr x2, [x0, #2648]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #2944]
	str x9, [x0, #2952]
	str x10, [x0, #2960]
	str x11, [x0, #2968]
	str x12, [x0, #2976]
	str x13, [x0, #2984]
	str x14, [x0, #2992]
	str x15, [x0, #3000]
	str x21, [x0, #3008]
	ldr x8, [x0, #2512]
	ldr x9, [x0, #2520]
	ldr x10, [x0, #2528]
	ldr x11, [x0, #2536]
	ldr x12, [x0, #2544]
	ldr x13, [x0, #2552]
	ldr x14, [x0, #2560]
	ldr x15, [x0, #2568]
	ldr x21, [x0, #2576]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2152]
	adds x8, x8, x2
	ldr x2, [x0, #2160]
	adcs x9, x9, x2
	ldr x2, [x0, #2168]
	adcs x10, x10, x2
	ldr x2, [x0, #2176]
	adcs x11, x11, x2
	ldr x2, [x0, #2184]
	adcs x12, x12, x2
	ldr x2, [x0, #2192]
	adcs x13, x13, x2
	ldr x2, [x0, #2200]
	adcs x14, x14, x2
	ldr x2, [x0, #2208]
	adcs x15, x15, x2
	ldr x2, [x0, #2216]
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
	str x8, [x0, #2512]
	str x9, [x0, #2520]
	str x10, [x0, #2528]
	str x11, [x0, #2536]
	str x12, [x0, #2544]
	str x13, [x0, #2552]
	str x14, [x0, #2560]
	str x15, [x0, #2568]
	str x21, [x0, #2576]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #1216, lsl #0
	bl {vg_p521_prod_mod_p}
	umov x30, v29.d[0]
	ldr x8, [x0, #1072]
	ldr x9, [x0, #1080]
	ldr x10, [x0, #1088]
	ldr x11, [x0, #1096]
	ldr x12, [x0, #1104]
	ldr x13, [x0, #1112]
	ldr x14, [x0, #1120]
	ldr x15, [x0, #1128]
	ldr x21, [x0, #1136]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2584]
	subs x8, x8, x2
	ldr x2, [x0, #2592]
	sbcs x9, x9, x2
	ldr x2, [x0, #2600]
	sbcs x10, x10, x2
	ldr x2, [x0, #2608]
	sbcs x11, x11, x2
	ldr x2, [x0, #2616]
	sbcs x12, x12, x2
	ldr x2, [x0, #2624]
	sbcs x13, x13, x2
	ldr x2, [x0, #2632]
	sbcs x14, x14, x2
	ldr x2, [x0, #2640]
	sbcs x15, x15, x2
	ldr x2, [x0, #2648]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #2800]
	str x9, [x0, #2808]
	str x10, [x0, #2816]
	str x11, [x0, #2824]
	str x12, [x0, #2832]
	str x13, [x0, #2840]
	str x14, [x0, #2848]
	str x15, [x0, #2856]
	str x21, [x0, #2864]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2944]
	ldr x2, [x0, #2952]
	orr x1, x1, x2
	ldr x2, [x0, #2960]
	orr x1, x1, x2
	ldr x2, [x0, #2968]
	orr x1, x1, x2
	ldr x2, [x0, #2976]
	orr x1, x1, x2
	ldr x2, [x0, #2984]
	orr x1, x1, x2
	ldr x2, [x0, #2992]
	orr x1, x1, x2
	ldr x2, [x0, #3000]
	orr x1, x1, x2
	ldr x2, [x0, #3008]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2304]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2312]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2320]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2328]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2336]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2344]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2352]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2360]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x6, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2800]
	ldr x2, [x0, #2808]
	orr x1, x1, x2
	ldr x2, [x0, #2816]
	orr x1, x1, x2
	ldr x2, [x0, #2824]
	orr x1, x1, x2
	ldr x2, [x0, #2832]
	orr x1, x1, x2
	ldr x2, [x0, #2840]
	orr x1, x1, x2
	ldr x2, [x0, #2848]
	orr x1, x1, x2
	ldr x2, [x0, #2856]
	orr x1, x1, x2
	ldr x2, [x0, #2864]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	and x2, x2, x6
	orr x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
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
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	dup v25.2d, x30
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

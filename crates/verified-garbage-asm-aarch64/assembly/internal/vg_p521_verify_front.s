// The functions of `src/internal/vg_p521_verify_front.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_verify_front:
	dup v27.2d, x30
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
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2296]
	ldr x2, [x0, #2304]
	orr x1, x1, x2
	ldr x2, [x0, #2312]
	orr x1, x1, x2
	ldr x2, [x0, #2320]
	orr x1, x1, x2
	ldr x2, [x0, #2328]
	orr x1, x1, x2
	ldr x2, [x0, #2336]
	orr x1, x1, x2
	ldr x2, [x0, #2344]
	orr x1, x1, x2
	ldr x2, [x0, #2352]
	orr x1, x1, x2
	ldr x2, [x0, #2360]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2232]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2240]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2248]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2256]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2264]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2272]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2280]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2288]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2224]
	ldr x2, [x0, #2232]
	orr x1, x1, x2
	ldr x2, [x0, #2240]
	orr x1, x1, x2
	ldr x2, [x0, #2248]
	orr x1, x1, x2
	ldr x2, [x0, #2256]
	orr x1, x1, x2
	ldr x2, [x0, #2264]
	orr x1, x1, x2
	ldr x2, [x0, #2272]
	orr x1, x1, x2
	ldr x2, [x0, #2280]
	orr x1, x1, x2
	ldr x2, [x0, #2288]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2224, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	ldr x1, [x0, #136]
	str x1, [x0, #5728]
	ldr x1, [x0, #144]
	str x1, [x0, #5736]
	ldr x1, [x0, #152]
	str x1, [x0, #5744]
	ldr x1, [x0, #160]
	str x1, [x0, #5752]
	ldr x1, [x0, #168]
	str x1, [x0, #5760]
	ldr x1, [x0, #176]
	str x1, [x0, #5768]
	ldr x1, [x0, #184]
	str x1, [x0, #5776]
	ldr x1, [x0, #192]
	str x1, [x0, #5784]
	ldr x1, [x0, #200]
	str x1, [x0, #5792]
	ldr x1, [x0, #2728]
	str x1, [x0, #5800]
	ldr x1, [x0, #2736]
	str x1, [x0, #5808]
	ldr x1, [x0, #2744]
	str x1, [x0, #5816]
	ldr x1, [x0, #2752]
	str x1, [x0, #5824]
	ldr x1, [x0, #2760]
	str x1, [x0, #5832]
	ldr x1, [x0, #2768]
	str x1, [x0, #5840]
	ldr x1, [x0, #2776]
	str x1, [x0, #5848]
	ldr x1, [x0, #2784]
	str x1, [x0, #5856]
	ldr x1, [x0, #2792]
	str x1, [x0, #5864]
	movz x1, #17303, lsl #0
	movk x1, #3294, lsl #16
	movk x1, #27050, lsl #32
	movk x1, #30684, lsl #48
	str x1, [x0, #5872]
	movz x1, #4984, lsl #0
	movk x1, #45568, lsl #16
	movk x1, #43093, lsl #32
	movk x1, #30410, lsl #48
	str x1, [x0, #5880]
	movz x1, #40140, lsl #0
	movk x1, #25439, lsl #16
	movk x1, #6621, lsl #32
	movk x1, #53496, lsl #48
	str x1, [x0, #5888]
	movz x1, #27766, lsl #0
	movk x1, #54997, lsl #16
	movk x1, #33521, lsl #32
	movk x1, #25016, lsl #48
	str x1, [x0, #5896]
	movz x1, #37505, lsl #0
	movk x1, #47494, lsl #16
	movk x1, #14080, lsl #32
	movk x1, #35339, lsl #48
	str x1, [x0, #5904]
	movz x1, #55178, lsl #0
	movk x1, #31233, lsl #16
	movk x1, #47362, lsl #32
	movk x1, #37775, lsl #48
	str x1, [x0, #5912]
	movz x1, #45148, lsl #0
	movk x1, #56391, lsl #16
	movk x1, #32186, lsl #32
	movk x1, #60124, lsl #48
	str x1, [x0, #5920]
	movz x1, #34158, lsl #0
	movk x1, #59298, lsl #16
	movk x1, #31135, lsl #32
	movk x1, #51919, lsl #48
	str x1, [x0, #5928]
	movz x1, #337, lsl #0
	str x1, [x0, #5936]
	movz x1, #38343, lsl #0
	movk x1, #31145, lsl #16
	movk x1, #23757, lsl #32
	movk x1, #7471, lsl #48
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2944, lsl #0
	movz x2, #2368, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2872, lsl #0
	movz x2, #2296, lsl #0
	movz x3, #784, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2944, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #2872, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #3088, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_n}
	umov x30, v29.d[0]
	umov x30, v27.d[0]
	ret
	.p2align 6

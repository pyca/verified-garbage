// The functions of `src/internal/vg_inv5.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv5:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #3184]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #13, lsl #0
	ldr x2, [x0, #3192]
	str x2, [x0, #2832]
	ldr x2, [x0, #3200]
	str x2, [x0, #2840]
	ldr x2, [x0, #3208]
	str x2, [x0, #2848]
	ldr x2, [x0, #3216]
	str x2, [x0, #2856]
	ldr x2, [x0, #3224]
	str x2, [x0, #2864]
	str x12, [x0, #2872]
	ldr x2, [x0, #3232]
	str x2, [x0, #2888]
	ldr x2, [x0, #3240]
	str x2, [x0, #2896]
	ldr x2, [x0, #3248]
	str x2, [x0, #2904]
	ldr x2, [x0, #3256]
	str x2, [x0, #2912]
	ldr x2, [x0, #3264]
	str x2, [x0, #2920]
	str x12, [x0, #2928]
	str x12, [x0, #2944]
	str x12, [x0, #2952]
	str x12, [x0, #2960]
	str x12, [x0, #2968]
	str x12, [x0, #2976]
	str x12, [x0, #2984]
	ldr x2, [x0, #3272]
	str x2, [x0, #3000]
	ldr x2, [x0, #3280]
	str x2, [x0, #3008]
	ldr x2, [x0, #3288]
	str x2, [x0, #3016]
	ldr x2, [x0, #3296]
	str x2, [x0, #3024]
	ldr x2, [x0, #3304]
	str x2, [x0, #3032]
	str x12, [x0, #3040]
	str x21, [x0, #3056]
	str x22, [x0, #3064]
	str x23, [x0, #3072]
	str x24, [x0, #3080]
	str x25, [x0, #3088]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2832]
	ldr x3, [x0, #2888]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	add x24, x0, #2824
	add x21, x0, #2880
	movz x22, #6, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_fg}
	umov x30, v31.d[0]
	str x1, [x0, #3048]
	add x21, x0, #2992
	add x1, x0, #3192
	movz x22, #5, lsl #0
	ldr x8, [x0, #3312]
	movz x24, #2936, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl {vg_inv_ab}
	umov x30, v31.d[0]
	movz x17, #2976, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #3048]
	cbnz x19, 20b
	ldr x21, [x0, #3056]
	ldr x22, [x0, #3064]
	ldr x23, [x0, #3072]
	ldr x24, [x0, #3080]
	ldr x25, [x0, #3088]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2984]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2968]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2968]
	ldr x3, [x0, #2976]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2976]
	ldr x3, [x0, #2984]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2984]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3192]
	subs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3200]
	sbcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	ldr x2, [x0, #3208]
	sbcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2968]
	ldr x2, [x0, #3216]
	sbcs x3, x3, x2
	str x3, [x0, #2968]
	ldr x3, [x0, #2976]
	ldr x2, [x0, #3224]
	sbcs x3, x3, x2
	str x3, [x0, #2976]
	ldr x3, [x0, #2984]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2984]
	ldr x3, [x0, #2984]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2968]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2968]
	ldr x3, [x0, #2976]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2976]
	ldr x3, [x0, #2984]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2984]
	str x12, [x0, #2888]
	str x12, [x0, #2896]
	str x12, [x0, #2904]
	str x12, [x0, #2912]
	str x12, [x0, #2920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2888]
	ldr x9, [x0, #2896]
	ldr x10, [x0, #2904]
	ldr x11, [x0, #2912]
	ldr x12, [x0, #2920]
	ldr x2, [x0, #2944]
	subs x8, x8, x2
	ldr x2, [x0, #2952]
	sbcs x9, x9, x2
	ldr x2, [x0, #2960]
	sbcs x10, x10, x2
	ldr x2, [x0, #2968]
	sbcs x11, x11, x2
	ldr x2, [x0, #2976]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3192]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3200]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3208]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3216]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3224]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #1224]
	str x9, [x0, #1232]
	str x10, [x0, #1240]
	str x11, [x0, #1248]
	str x12, [x0, #1256]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2872]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2944]
	ldr x2, [x0, #1224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #2952]
	ldr x2, [x0, #1232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #2960]
	ldr x2, [x0, #1240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	ldr x1, [x0, #2968]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1248]
	ldr x1, [x0, #2976]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1256]
	ldr x19, [x0, #3184]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

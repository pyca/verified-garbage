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
	str x2, [x0, #2824]
	ldr x2, [x0, #3200]
	str x2, [x0, #2832]
	ldr x2, [x0, #3208]
	str x2, [x0, #2840]
	ldr x2, [x0, #3216]
	str x2, [x0, #2848]
	ldr x2, [x0, #3224]
	str x2, [x0, #2856]
	str x12, [x0, #2864]
	ldr x2, [x0, #3232]
	str x2, [x0, #2872]
	ldr x2, [x0, #3240]
	str x2, [x0, #2880]
	ldr x2, [x0, #3248]
	str x2, [x0, #2888]
	ldr x2, [x0, #3256]
	str x2, [x0, #2896]
	ldr x2, [x0, #3264]
	str x2, [x0, #2904]
	str x12, [x0, #2912]
	str x12, [x0, #2920]
	str x12, [x0, #2928]
	str x12, [x0, #2936]
	str x12, [x0, #2944]
	str x12, [x0, #2952]
	str x12, [x0, #2960]
	ldr x2, [x0, #3272]
	str x2, [x0, #2968]
	ldr x2, [x0, #3280]
	str x2, [x0, #2976]
	ldr x2, [x0, #3288]
	str x2, [x0, #2984]
	ldr x2, [x0, #3296]
	str x2, [x0, #2992]
	ldr x2, [x0, #3304]
	str x2, [x0, #3000]
	str x12, [x0, #3008]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2824]
	ldr x3, [x0, #2872]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	movz x12, #0, lsl #0
	add x2, x0, #2824
	add x3, x0, #2872
	add x8, x0, #3112
	movz x9, #6, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
	umov x30, v31.d[0]
	ldr x2, [x0, #3112]
	ldr x3, [x0, #3120]
	extr x8, x3, x2, #59
	str x8, [x0, #3016]
	ldr x2, [x0, #3120]
	ldr x3, [x0, #3128]
	extr x8, x3, x2, #59
	str x8, [x0, #3024]
	ldr x2, [x0, #3128]
	ldr x3, [x0, #3136]
	extr x8, x3, x2, #59
	str x8, [x0, #3032]
	ldr x2, [x0, #3136]
	ldr x3, [x0, #3144]
	extr x8, x3, x2, #59
	str x8, [x0, #3040]
	ldr x2, [x0, #3144]
	ldr x3, [x0, #3152]
	extr x8, x3, x2, #59
	str x8, [x0, #3048]
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3056]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #2824
	add x3, x0, #2872
	add x8, x0, #3112
	movz x9, #6, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #3112]
	ldr x3, [x0, #3120]
	extr x8, x3, x2, #59
	str x8, [x0, #3064]
	ldr x2, [x0, #3120]
	ldr x3, [x0, #3128]
	extr x8, x3, x2, #59
	str x8, [x0, #3072]
	ldr x2, [x0, #3128]
	ldr x3, [x0, #3136]
	extr x8, x3, x2, #59
	str x8, [x0, #3080]
	ldr x2, [x0, #3136]
	ldr x3, [x0, #3144]
	extr x8, x3, x2, #59
	str x8, [x0, #3088]
	ldr x2, [x0, #3144]
	ldr x3, [x0, #3152]
	extr x8, x3, x2, #59
	str x8, [x0, #3096]
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3104]
	ldr x2, [x0, #3016]
	str x2, [x0, #2824]
	ldr x2, [x0, #3024]
	str x2, [x0, #2832]
	ldr x2, [x0, #3032]
	str x2, [x0, #2840]
	ldr x2, [x0, #3040]
	str x2, [x0, #2848]
	ldr x2, [x0, #3048]
	str x2, [x0, #2856]
	ldr x2, [x0, #3056]
	str x2, [x0, #2864]
	ldr x2, [x0, #3064]
	str x2, [x0, #2872]
	ldr x2, [x0, #3072]
	str x2, [x0, #2880]
	ldr x2, [x0, #3080]
	str x2, [x0, #2888]
	ldr x2, [x0, #3088]
	str x2, [x0, #2896]
	ldr x2, [x0, #3096]
	str x2, [x0, #2904]
	ldr x2, [x0, #3104]
	str x2, [x0, #2912]
	add x2, x0, #2920
	add x3, x0, #2968
	add x8, x0, #3112
	movz x9, #6, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
	umov x30, v31.d[0]
	ldr x2, [x0, #3112]
	ldr x17, [x0, #3312]
	mul x16, x2, x17
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3160]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3192]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #3200]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #3208]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #3216]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3224]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	adds x3, x3, x10
	str x3, [x0, #3152]
	ldr x3, [x0, #3160]
	adcs x3, x3, x12
	str x3, [x0, #3160]
	ldr x2, [x0, #3120]
	str x2, [x0, #3016]
	ldr x2, [x0, #3128]
	str x2, [x0, #3024]
	ldr x2, [x0, #3136]
	str x2, [x0, #3032]
	ldr x2, [x0, #3144]
	str x2, [x0, #3040]
	ldr x2, [x0, #3152]
	str x2, [x0, #3048]
	ldr x2, [x0, #3160]
	str x2, [x0, #3056]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #2920
	add x3, x0, #2968
	add x8, x0, #3112
	movz x9, #6, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_lin}
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #3112]
	ldr x17, [x0, #3312]
	mul x16, x2, x17
	ldr x3, [x0, #3152]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3160]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3192]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3112]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3112]
	ldr x2, [x0, #3200]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3120]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3120]
	ldr x2, [x0, #3208]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3128]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3128]
	ldr x2, [x0, #3216]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3136]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3136]
	ldr x2, [x0, #3224]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3144]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3144]
	ldr x3, [x0, #3152]
	adds x3, x3, x10
	str x3, [x0, #3152]
	ldr x3, [x0, #3160]
	adcs x3, x3, x12
	str x3, [x0, #3160]
	ldr x2, [x0, #3120]
	str x2, [x0, #2968]
	ldr x2, [x0, #3128]
	str x2, [x0, #2976]
	ldr x2, [x0, #3136]
	str x2, [x0, #2984]
	ldr x2, [x0, #3144]
	str x2, [x0, #2992]
	ldr x2, [x0, #3152]
	str x2, [x0, #3000]
	ldr x2, [x0, #3160]
	str x2, [x0, #3008]
	ldr x2, [x0, #3016]
	str x2, [x0, #2920]
	ldr x2, [x0, #3024]
	str x2, [x0, #2928]
	ldr x2, [x0, #3032]
	str x2, [x0, #2936]
	ldr x2, [x0, #3040]
	str x2, [x0, #2944]
	ldr x2, [x0, #3048]
	str x2, [x0, #2952]
	ldr x2, [x0, #3056]
	str x2, [x0, #2960]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #2960]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	subs x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	sbcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	sbcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	sbcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	sbcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2960]
	ldr x3, [x0, #2960]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2920]
	ldr x2, [x0, #3192]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2920]
	ldr x3, [x0, #2928]
	ldr x2, [x0, #3200]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2928]
	ldr x3, [x0, #2936]
	ldr x2, [x0, #3208]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2936]
	ldr x3, [x0, #2944]
	ldr x2, [x0, #3216]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2944]
	ldr x3, [x0, #2952]
	ldr x2, [x0, #3224]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2952]
	ldr x3, [x0, #2960]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2960]
	str x12, [x0, #2872]
	str x12, [x0, #2880]
	str x12, [x0, #2888]
	str x12, [x0, #2896]
	str x12, [x0, #2904]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2872]
	ldr x9, [x0, #2880]
	ldr x10, [x0, #2888]
	ldr x11, [x0, #2896]
	ldr x12, [x0, #2904]
	ldr x2, [x0, #2920]
	subs x8, x8, x2
	ldr x2, [x0, #2928]
	sbcs x9, x9, x2
	ldr x2, [x0, #2936]
	sbcs x10, x10, x2
	ldr x2, [x0, #2944]
	sbcs x11, x11, x2
	ldr x2, [x0, #2952]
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
	ldr x3, [x0, #2864]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2920]
	ldr x2, [x0, #1224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #2928]
	ldr x2, [x0, #1232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #2936]
	ldr x2, [x0, #1240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	ldr x1, [x0, #2944]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1248]
	ldr x1, [x0, #2952]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1256]
	ldr x19, [x0, #3184]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

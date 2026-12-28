// The functions of `src/internal/vg_inv6.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv6:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #3088]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #15, lsl #0
	ldr x2, [x0, #3096]
	str x2, [x0, #2664]
	ldr x2, [x0, #3104]
	str x2, [x0, #2672]
	ldr x2, [x0, #3112]
	str x2, [x0, #2680]
	ldr x2, [x0, #3120]
	str x2, [x0, #2688]
	ldr x2, [x0, #3128]
	str x2, [x0, #2696]
	ldr x2, [x0, #3136]
	str x2, [x0, #2704]
	str x12, [x0, #2712]
	ldr x2, [x0, #3144]
	str x2, [x0, #2728]
	ldr x2, [x0, #3152]
	str x2, [x0, #2736]
	ldr x2, [x0, #3160]
	str x2, [x0, #2744]
	ldr x2, [x0, #3168]
	str x2, [x0, #2752]
	ldr x2, [x0, #3176]
	str x2, [x0, #2760]
	ldr x2, [x0, #3184]
	str x2, [x0, #2768]
	str x12, [x0, #2776]
	str x12, [x0, #2792]
	str x12, [x0, #2800]
	str x12, [x0, #2808]
	str x12, [x0, #2816]
	str x12, [x0, #2824]
	str x12, [x0, #2832]
	str x12, [x0, #2840]
	ldr x2, [x0, #3192]
	str x2, [x0, #2856]
	ldr x2, [x0, #3200]
	str x2, [x0, #2864]
	ldr x2, [x0, #3208]
	str x2, [x0, #2872]
	ldr x2, [x0, #3216]
	str x2, [x0, #2880]
	ldr x2, [x0, #3224]
	str x2, [x0, #2888]
	ldr x2, [x0, #3232]
	str x2, [x0, #2896]
	str x12, [x0, #2904]
	str x21, [x0, #2920]
	str x22, [x0, #2928]
	str x23, [x0, #2936]
	str x24, [x0, #2944]
	str x25, [x0, #2952]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2664]
	ldr x3, [x0, #2728]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	add x24, x0, #2656
	add x21, x0, #2720
	movz x22, #7, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_fg}
	umov x30, v31.d[0]
	str x1, [x0, #2912]
	add x21, x0, #2848
	add x1, x0, #3096
	movz x22, #6, lsl #0
	ldr x8, [x0, #3240]
	movz x24, #2784, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl {vg_inv_ab}
	umov x30, v31.d[0]
	movz x17, #2832, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #2912]
	cbnz x19, 20b
	ldr x21, [x0, #2920]
	ldr x22, [x0, #2928]
	ldr x23, [x0, #2936]
	ldr x24, [x0, #2944]
	ldr x25, [x0, #2952]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2840]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2792]
	ldr x2, [x0, #3096]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2792]
	ldr x3, [x0, #2800]
	ldr x2, [x0, #3104]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2800]
	ldr x3, [x0, #2808]
	ldr x2, [x0, #3112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2808]
	ldr x3, [x0, #2816]
	ldr x2, [x0, #3120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2816]
	ldr x3, [x0, #2824]
	ldr x2, [x0, #3128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2824]
	ldr x3, [x0, #2832]
	ldr x2, [x0, #3136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2832]
	ldr x3, [x0, #2840]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2840]
	ldr x3, [x0, #2792]
	ldr x2, [x0, #3096]
	subs x3, x3, x2
	str x3, [x0, #2792]
	ldr x3, [x0, #2800]
	ldr x2, [x0, #3104]
	sbcs x3, x3, x2
	str x3, [x0, #2800]
	ldr x3, [x0, #2808]
	ldr x2, [x0, #3112]
	sbcs x3, x3, x2
	str x3, [x0, #2808]
	ldr x3, [x0, #2816]
	ldr x2, [x0, #3120]
	sbcs x3, x3, x2
	str x3, [x0, #2816]
	ldr x3, [x0, #2824]
	ldr x2, [x0, #3128]
	sbcs x3, x3, x2
	str x3, [x0, #2824]
	ldr x3, [x0, #2832]
	ldr x2, [x0, #3136]
	sbcs x3, x3, x2
	str x3, [x0, #2832]
	ldr x3, [x0, #2840]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2840]
	ldr x3, [x0, #2840]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2792]
	ldr x2, [x0, #3096]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2792]
	ldr x3, [x0, #2800]
	ldr x2, [x0, #3104]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2800]
	ldr x3, [x0, #2808]
	ldr x2, [x0, #3112]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2808]
	ldr x3, [x0, #2816]
	ldr x2, [x0, #3120]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2816]
	ldr x3, [x0, #2824]
	ldr x2, [x0, #3128]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2824]
	ldr x3, [x0, #2832]
	ldr x2, [x0, #3136]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2832]
	ldr x3, [x0, #2840]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2840]
	str x12, [x0, #2728]
	str x12, [x0, #2736]
	str x12, [x0, #2744]
	str x12, [x0, #2752]
	str x12, [x0, #2760]
	str x12, [x0, #2768]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2728]
	ldr x9, [x0, #2736]
	ldr x10, [x0, #2744]
	ldr x11, [x0, #2752]
	ldr x12, [x0, #2760]
	ldr x13, [x0, #2768]
	ldr x2, [x0, #2792]
	subs x8, x8, x2
	ldr x2, [x0, #2800]
	sbcs x9, x9, x2
	ldr x2, [x0, #2808]
	sbcs x10, x10, x2
	ldr x2, [x0, #2816]
	sbcs x11, x11, x2
	ldr x2, [x0, #2824]
	sbcs x12, x12, x2
	ldr x2, [x0, #2832]
	sbcs x13, x13, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3096]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3104]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3112]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3120]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3128]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #3136]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #1456]
	str x9, [x0, #1464]
	str x10, [x0, #1472]
	str x11, [x0, #1480]
	str x12, [x0, #1488]
	str x13, [x0, #1496]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2712]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2792]
	ldr x2, [x0, #1456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #2800]
	ldr x2, [x0, #1464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	ldr x1, [x0, #2808]
	ldr x2, [x0, #1472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #2816]
	ldr x2, [x0, #1480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1480]
	ldr x1, [x0, #2824]
	ldr x2, [x0, #1488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1488]
	ldr x1, [x0, #2832]
	ldr x2, [x0, #1496]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1496]
	ldr x19, [x0, #3088]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

// The functions of `src/internal/vg_brainpoolp320r1_comb_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_comb_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1900]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1891]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1882]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1873]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1864]
	add x2, x2, x4
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	lsr x3, x3, #59
	eor x2, x2, x3
	add x2, x2, #1
	add x3, x21, #0
	movz x5, #1, lsl #0
	dup v19.2d, x2
	dup v28.2d, x5
	add v18.2d, v28.2d, v28.2d
	add x19, x19, x3, lsl #12
	movi v17.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movz x6, #0, lsl #48
	mov v2.d[0], x6
	movz x6, #53721, lsl #0
	movk x6, #3660, lsl #16
	movk x6, #60750, lsl #32
	movk x6, #811, lsl #48
	mov v2.d[1], x6
	movz x6, #5079, lsl #0
	movk x6, #34668, lsl #16
	movk x6, #17939, lsl #32
	movk x6, #45165, lsl #48
	mov v3.d[0], x6
	movz x6, #61968, lsl #0
	movk x6, #2315, lsl #16
	movk x6, #12377, lsl #32
	movk x6, #1648, lsl #48
	mov v3.d[1], x6
	movz x6, #8090, lsl #0
	movk x6, #11774, lsl #16
	movk x6, #34721, lsl #32
	movk x6, #7875, lsl #48
	mov v4.d[0], x6
	movz x6, #45128, lsl #0
	movk x6, #51523, lsl #16
	movk x6, #47327, lsl #32
	movk x6, #11425, lsl #48
	mov v4.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #984
	add x22, x0, #864
	add x23, x0, #704
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #320, lsl #0
	add x21, x0, #1024
	add x22, x0, #904
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #984
	add x22, x0, #984
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #664
	bl {vg_sub5_mod}
	movz x1, #640, lsl #0
	add x21, x0, #1064
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #960, lsl #0
	add x21, x0, #1104
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1280, lsl #0
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1600, lsl #0
	add x21, x0, #704
	add x22, x0, #704
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #1920, lsl #0
	add x21, x0, #744
	add x22, x0, #744
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod_select}
	movz x1, #2240, lsl #0
	add x21, x0, #624
	add x22, x0, #1024
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod_select}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1104
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #624
	add x22, x0, #624
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #624
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #664
	add x23, x0, #1104
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #664
	add x22, x0, #1144
	add x23, x0, #1104
	bl {vg_sub5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #864]
	str q1, [x0, #880]
	str q2, [x0, #896]
	str q3, [x0, #912]
	str q4, [x0, #928]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #184]
	ldr x9, [x0, #192]
	ldr x10, [x0, #200]
	ldr x11, [x0, #208]
	ldr x12, [x0, #216]
	ldr x2, [x0, #904]
	subs x8, x8, x2
	ldr x2, [x0, #912]
	sbcs x9, x9, x2
	ldr x2, [x0, #920]
	sbcs x10, x10, x2
	ldr x2, [x0, #928]
	sbcs x11, x11, x2
	ldr x2, [x0, #936]
	sbcs x12, x12, x2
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
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	str x12, [x0, #576]
	movz x16, #54, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1909]
	sub x3, x3, #1
	ldr x1, [x0, #904]
	ldr x2, [x0, #544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #904]
	ldr x1, [x0, #912]
	ldr x2, [x0, #552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #912]
	ldr x1, [x0, #920]
	ldr x2, [x0, #560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #920]
	ldr x1, [x0, #928]
	ldr x2, [x0, #568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #928]
	ldr x1, [x0, #936]
	ldr x2, [x0, #576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #936]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

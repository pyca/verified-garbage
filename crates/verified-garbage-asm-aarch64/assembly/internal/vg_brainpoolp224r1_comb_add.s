// The functions of `src/internal/vg_brainpoolp224r1_comb_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_comb_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x16, #30, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #1524]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1519]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1514]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1509]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1504]
	add x2, x2, x4
	ldrb w3, [x16, #1529]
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
	movz x6, #25335, lsl #0
	movk x6, #8373, lsl #16
	movk x6, #30814, lsl #32
	movk x6, #54914, lsl #48
	mov v2.d[0], x6
	movz x6, #905, lsl #0
	movk x6, #23743, lsl #16
	movk x6, #17039, lsl #32
	movk x6, #43240, lsl #48
	mov v2.d[1], x6
	movz x6, #27893, lsl #0
	movk x6, #31575, lsl #16
	movk x6, #45636, lsl #32
	movk x6, #7231, lsl #48
	mov v3.d[0], x6
	movz x6, #1553, lsl #0
	movk x6, #31030, lsl #16
	mov v3.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	ldr x14, [x0, #64]
	ldr x15, [x0, #72]
	ldr x24, [x0, #80]
	ldr x25, [x0, #88]
	movz x6, #49409, lsl #0
	movk x6, #57673, lsl #16
	movk x6, #8554, lsl #32
	movk x6, #57933, lsl #48
	movz x1, #0, lsl #0
	add x21, x0, #800
	add x22, x0, #704
	add x23, x0, #576
	bl {vg_brainpoolp224r1_prod_select}
	movz x1, #256, lsl #0
	add x21, x0, #832
	add x22, x0, #736
	add x23, x0, #608
	bl {vg_brainpoolp224r1_prod_select}
	add x21, x0, #800
	add x22, x0, #800
	add x23, x0, #512
	bl {vg_sub4_mod}
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #544
	bl {vg_sub4_mod}
	movz x1, #512, lsl #0
	add x21, x0, #864
	add x22, x0, #800
	add x23, x0, #800
	bl {vg_brainpoolp224r1_prod_select}
	movz x1, #768, lsl #0
	add x21, x0, #896
	add x22, x0, #800
	add x23, x0, #864
	bl {vg_brainpoolp224r1_prod_select}
	movz x1, #1024, lsl #0
	add x21, x0, #928
	add x22, x0, #512
	add x23, x0, #864
	bl {vg_brainpoolp224r1_prod_select}
	movz x1, #1280, lsl #0
	add x21, x0, #576
	add x22, x0, #576
	add x23, x0, #864
	bl {vg_brainpoolp224r1_prod_select}
	movz x1, #1536, lsl #0
	add x21, x0, #608
	add x22, x0, #608
	add x23, x0, #896
	bl {vg_brainpoolp224r1_prod_select}
	movz x1, #1792, lsl #0
	add x21, x0, #512
	add x22, x0, #832
	add x23, x0, #832
	bl {vg_brainpoolp224r1_prod_select}
	add x21, x0, #512
	add x22, x0, #512
	add x23, x0, #896
	bl {vg_sub4_mod}
	add x21, x0, #512
	add x22, x0, #512
	add x23, x0, #928
	bl {vg_sub4_mod}
	add x21, x0, #512
	add x22, x0, #512
	add x23, x0, #928
	bl {vg_sub4_mod}
	add x21, x0, #928
	add x22, x0, #928
	add x23, x0, #512
	bl {vg_sub4_mod}
	add x21, x0, #928
	add x22, x0, #832
	add x23, x0, #928
	bl {vg_brainpoolp224r1_prod}
	add x21, x0, #896
	add x22, x0, #544
	add x23, x0, #896
	bl {vg_brainpoolp224r1_prod}
	add x21, x0, #544
	add x22, x0, #928
	add x23, x0, #896
	bl {vg_sub4_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #704]
	str q1, [x0, #720]
	str q2, [x0, #736]
	str q3, [x0, #752]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #448]
	str x9, [x0, #456]
	str x10, [x0, #464]
	str x11, [x0, #472]
	movz x16, #30, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #1529]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #448]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

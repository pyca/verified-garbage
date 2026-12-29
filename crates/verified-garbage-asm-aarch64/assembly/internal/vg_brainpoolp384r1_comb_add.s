// The functions of `src/internal/vg_brainpoolp384r1_comb_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_comb_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #2294]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2280]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2266]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2252]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2238]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2224]
	add x2, x2, x4
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	lsr x3, x3, #58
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
	movi v2.2d, #0
	movz x6, #5037, lsl #0
	movk x6, #52984, lsl #16
	movk x6, #65516, lsl #32
	movk x6, #30904, lsl #48
	mov v3.d[0], x6
	movz x6, #58766, lsl #0
	movk x6, #28642, lsl #16
	movk x6, #22742, lsl #32
	movk x6, #21292, lsl #48
	mov v3.d[1], x6
	movz x6, #61148, lsl #0
	movk x6, #32840, lsl #16
	movk x6, #9702, lsl #32
	movk x6, #60750, lsl #48
	mov v4.d[0], x6
	movz x6, #43339, lsl #0
	movk x6, #4779, lsl #16
	movk x6, #36598, lsl #32
	movk x6, #60112, lsl #48
	mov v4.d[1], x6
	movz x6, #48672, lsl #0
	movk x6, #44825, lsl #16
	movk x6, #36993, lsl #32
	movk x6, #61602, lsl #48
	mov v5.d[0], x6
	movz x6, #37591, lsl #0
	movk x6, #23751, lsl #16
	movk x6, #57725, lsl #32
	movk x6, #29510, lsl #48
	mov v5.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	movz x1, #0, lsl #0
	add x21, x0, #1168
	add x22, x0, #1024
	add x23, x0, #832
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #768, lsl #0
	add x21, x0, #1216
	add x22, x0, #1072
	add x23, x0, #880
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #1168
	add x22, x0, #1168
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1216
	add x22, x0, #1216
	add x23, x0, #784
	bl {vg_sub6_mod}
	movz x1, #1536, lsl #0
	add x21, x0, #1264
	add x22, x0, #1168
	add x23, x0, #1168
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #2304, lsl #0
	add x21, x0, #1312
	add x22, x0, #1168
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3072, lsl #0
	add x21, x0, #1360
	add x22, x0, #736
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #3840, lsl #0
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #1264
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #4608, lsl #0
	add x21, x0, #880
	add x22, x0, #880
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod_select}
	movz x1, #5376, lsl #0
	add x21, x0, #736
	add x22, x0, #1216
	add x23, x0, #1216
	bl {vg_brainpoolp384r1_prod_select}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1312
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #736
	add x22, x0, #736
	add x23, x0, #1360
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1360
	add x23, x0, #736
	bl {vg_sub6_mod}
	add x21, x0, #1360
	add x22, x0, #1216
	add x23, x0, #1360
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #1312
	add x22, x0, #784
	add x23, x0, #1312
	bl {vg_brainpoolp384r1_prod}
	add x21, x0, #784
	add x22, x0, #1360
	add x23, x0, #1312
	bl {vg_sub6_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	str q0, [x0, #1024]
	str q1, [x0, #1040]
	str q2, [x0, #1056]
	str q3, [x0, #1072]
	str q4, [x0, #1088]
	str q5, [x0, #1104]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #208]
	ldr x9, [x0, #216]
	ldr x10, [x0, #224]
	ldr x11, [x0, #232]
	ldr x12, [x0, #240]
	ldr x13, [x0, #248]
	ldr x2, [x0, #1072]
	subs x8, x8, x2
	ldr x2, [x0, #1080]
	sbcs x9, x9, x2
	ldr x2, [x0, #1088]
	sbcs x10, x10, x2
	ldr x2, [x0, #1096]
	sbcs x11, x11, x2
	ldr x2, [x0, #1104]
	sbcs x12, x12, x2
	ldr x2, [x0, #1112]
	sbcs x13, x13, x2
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
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	str x12, [x0, #672]
	str x13, [x0, #680]
	movz x16, #98, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #2308]
	sub x3, x3, #1
	ldr x1, [x0, #1072]
	ldr x2, [x0, #640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1072]
	ldr x1, [x0, #1080]
	ldr x2, [x0, #648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1080]
	ldr x1, [x0, #1088]
	ldr x2, [x0, #656]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1088]
	ldr x1, [x0, #1096]
	ldr x2, [x0, #664]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1096]
	ldr x1, [x0, #1104]
	ldr x2, [x0, #672]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1104]
	ldr x1, [x0, #1112]
	ldr x2, [x0, #680]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1112]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

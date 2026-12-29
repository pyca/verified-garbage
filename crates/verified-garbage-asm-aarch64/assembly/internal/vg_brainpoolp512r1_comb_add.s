// The functions of `src/internal/vg_brainpoolp512r1_comb_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_comb_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	movz x2, #0, lsl #0
	add x2, x2, x2
	ldrb w4, [x16, #3039]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3020]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #3001]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2982]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2963]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #2944]
	add x2, x2, x4
	ldrb w3, [x16, #3058]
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
	movi v3.2d, #0
	movz x6, #46861, lsl #0
	movk x6, #42949, lsl #16
	movk x6, #40873, lsl #32
	movk x6, #55125, lsl #48
	mov v4.d[0], x6
	movz x6, #14714, lsl #0
	movk x6, #53885, lsl #16
	movk x6, #208, lsl #32
	movk x6, #55166, lsl #48
	mov v4.d[1], x6
	movz x6, #32537, lsl #0
	movk x6, #6492, lsl #16
	movk x6, #24277, lsl #32
	movk x6, #20786, lsl #48
	mov v5.d[0], x6
	movz x6, #38845, lsl #0
	movk x6, #25657, lsl #16
	movk x6, #25855, lsl #32
	movk x6, #33458, lsl #48
	mov v5.d[1], x6
	movz x6, #63374, lsl #0
	movk x6, #36812, lsl #16
	movk x6, #25397, lsl #32
	movk x6, #10652, lsl #48
	mov v6.d[0], x6
	movz x6, #11761, lsl #0
	movk x6, #19510, lsl #16
	movk x6, #29260, lsl #32
	movk x6, #13519, lsl #48
	mov v6.d[1], x6
	movz x6, #1016, lsl #0
	movk x6, #52278, lsl #16
	movk x6, #6481, lsl #32
	movk x6, #49195, lsl #48
	mov v7.d[0], x6
	movz x6, #15220, lsl #0
	movk x6, #9238, lsl #16
	movk x6, #25159, lsl #32
	movk x6, #21794, lsl #48
	mov v7.d[1], x6
	mov v31.d[1], x30
	mov v31.d[0], x23
	mov v30.d[0], x25
	mov v30.d[1], x24
	movz x1, #0, lsl #0
	add x23, x0, #1536
	add x25, x0, #1344
	add x24, x0, #1088
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #1024, lsl #0
	add x23, x0, #1600
	add x25, x0, #1408
	add x24, x0, #1152
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #1536
	add x25, x0, #1536
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1600
	add x25, x0, #1600
	add x24, x0, #1024
	bl {vg_sub8_mod}
	movz x1, #2048, lsl #0
	add x23, x0, #1664
	add x25, x0, #1536
	add x24, x0, #1536
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #3072, lsl #0
	add x23, x0, #1728
	add x25, x0, #1536
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #4096, lsl #0
	add x23, x0, #1792
	add x25, x0, #960
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #5120, lsl #0
	add x23, x0, #1088
	add x25, x0, #1088
	add x24, x0, #1664
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #6144, lsl #0
	add x23, x0, #1152
	add x25, x0, #1152
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod_select}
	movz x1, #7168, lsl #0
	add x23, x0, #960
	add x25, x0, #1600
	add x24, x0, #1600
	bl {vg_brainpoolp512r1_prod_select}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1728
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #960
	add x25, x0, #960
	add x24, x0, #1792
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1792
	add x24, x0, #960
	bl {vg_sub8_mod}
	add x23, x0, #1792
	add x25, x0, #1600
	add x24, x0, #1792
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1728
	add x25, x0, #1024
	add x24, x0, #1728
	bl {vg_brainpoolp512r1_prod}
	add x23, x0, #1024
	add x25, x0, #1792
	add x24, x0, #1728
	bl {vg_sub8_mod}
	umov x30, v31.d[1]
	umov x23, v31.d[0]
	umov x25, v30.d[0]
	umov x24, v30.d[1]
	str q0, [x0, #1344]
	str q1, [x0, #1360]
	str q2, [x0, #1376]
	str q3, [x0, #1392]
	str q4, [x0, #1408]
	str q5, [x0, #1424]
	str q6, [x0, #1440]
	str q7, [x0, #1456]
	lsr x21, x19, #12
	ubfx x19, x19, #0, #12
	movz x7, #0, lsl #0
	ldr x8, [x0, #256]
	ldr x9, [x0, #264]
	ldr x10, [x0, #272]
	ldr x11, [x0, #280]
	ldr x12, [x0, #288]
	ldr x13, [x0, #296]
	ldr x14, [x0, #304]
	ldr x15, [x0, #312]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
	sbcs x11, x11, x2
	ldr x2, [x0, #1440]
	sbcs x12, x12, x2
	ldr x2, [x0, #1448]
	sbcs x13, x13, x2
	ldr x2, [x0, #1456]
	sbcs x14, x14, x2
	ldr x2, [x0, #1464]
	sbcs x15, x15, x2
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
	ldr x2, [x0, #112]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #120]
	and x2, x2, x17
	adcs x15, x15, x2
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x14, [x0, #880]
	str x15, [x0, #888]
	movz x16, #133, lsl #0
	mul x16, x19, x16
	add x16, x0, x16
	add x16, x16, x21
	ldrb w3, [x16, #3058]
	sub x3, x3, #1
	ldr x1, [x0, #1408]
	ldr x2, [x0, #832]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1408]
	ldr x1, [x0, #1416]
	ldr x2, [x0, #840]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1416]
	ldr x1, [x0, #1424]
	ldr x2, [x0, #848]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1424]
	ldr x1, [x0, #1432]
	ldr x2, [x0, #856]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1432]
	ldr x1, [x0, #1440]
	ldr x2, [x0, #864]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1440]
	ldr x1, [x0, #1448]
	ldr x2, [x0, #872]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1448]
	ldr x1, [x0, #1456]
	ldr x2, [x0, #880]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #1464]
	ldr x2, [x0, #888]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

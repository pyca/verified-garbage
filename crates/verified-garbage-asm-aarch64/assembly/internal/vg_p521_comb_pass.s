// The functions of `src/internal/vg_p521_comb_pass.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_pass:
	str x30, [x0, #1664]
	bl {vg_p521_comb_point}
	ldr x10, [x0, #1520]
	lsr x16, x10, #7
	movz x17, #0, lsl #0
	sub x17, x17, x16
	eor x11, x10, x17
	movz x17, #255, lsl #0
	and x11, x11, x17
	add x11, x11, #1
	lsr x11, x11, #1
	sub x11, x11, #1
	lsr x16, x11, #63
	movz x17, #0, lsl #0
	sub x16, x17, x16
	str x16, [x0, #1528]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
20:
	add x27, x0, #1440
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movz x17, #255, lsl #0
	and x10, x1, x17
	str x10, [x0, #1520]
	extr x1, x2, x1, #14
	extr x2, x3, x2, #14
	extr x3, x4, x3, #14
	extr x4, x5, x4, #14
	extr x5, x6, x5, #14
	extr x6, x7, x6, #14
	extr x7, x8, x7, #14
	extr x8, x9, x8, #14
	lsr x9, x9, #14
	add x27, x0, #1440
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	lsr x16, x10, #7
	movz x17, #0, lsl #0
	sub x17, x17, x16
	eor x11, x10, x17
	movz x17, #255, lsl #0
	and x11, x11, x17
	add x11, x11, #1
	lsr x11, x11, #1
	sub x11, x11, #1
	umov x16, v30.d[0]
	sub x17, x16, #2
	lsr x17, x17, #63
	add x16, x16, x17
	movz x17, #39, lsl #0
	sub x16, x17, x16
	movz x17, #9216, lsl #0
	mul x16, x16, x17
	adrp x17, {VG_P521_COMB}
	add x17, x17, {VG_P521_COMB}
	add x16, x16, x17
	movz x17, #1, lsl #0
	dup v24.2d, x11
	dup v20.2d, x17
	movi v19.2d, #0
	cmeq v18.2d, v19.2d, v24.2d
	mov v19.16b, v20.16b
	ldr q0, [x16, #0]
	and v0.16b, v0.16b, v18.16b
	ldr q1, [x16, #16]
	and v1.16b, v1.16b, v18.16b
	ldr q2, [x16, #32]
	and v2.16b, v2.16b, v18.16b
	ldr q3, [x16, #48]
	and v3.16b, v3.16b, v18.16b
	ldr q4, [x16, #64]
	and v4.16b, v4.16b, v18.16b
	ldr q5, [x16, #80]
	and v5.16b, v5.16b, v18.16b
	ldr q6, [x16, #96]
	and v6.16b, v6.16b, v18.16b
	ldr q7, [x16, #112]
	and v7.16b, v7.16b, v18.16b
	ldr q16, [x16, #128]
	and v16.16b, v16.16b, v18.16b
	add x16, x16, #144
	mov v29.d[1], x16
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl {vg_p521_mul58_select}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	bl {vg_p521_mul58_select}
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl {vg_p521_sqr58}
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #792
	bl {vg_p521_mul58_select}
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1080
	bl {vg_p521_mul58_select}
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	bl {vg_p521_mul58_select}
	add x27, x0, #792
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1368
	bl {vg_p521_mul58_select}
	add x27, x0, #792
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl {vg_p521_mul58_select}
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1080
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #1152
	bl {vg_p521_sqr58_add}
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #1080
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #1152]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #1160]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #1168]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #1176]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #1184]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #1192]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #1200]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #1208]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #1216]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #1224
	bl {vg_p521_mul58_add}
	ldr x16, [x0, #1656]
	dup v18.2d, x16
	add x16, x0, #1152
	add x17, x0, #576
	ldr q21, [x16, #0]
	ldr q17, [x17, #0]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #0]
	ldr q21, [x16, #16]
	ldr q17, [x17, #16]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #16]
	ldr q21, [x16, #32]
	ldr q17, [x17, #32]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #32]
	ldr q21, [x16, #48]
	ldr q17, [x17, #48]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #48]
	ldr q21, [x16, #64]
	ldr q17, [x17, #64]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #64]
	ldr q21, [x16, #80]
	ldr q17, [x17, #80]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #80]
	ldr q21, [x16, #96]
	ldr q17, [x17, #96]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #96]
	ldr q21, [x16, #112]
	ldr q17, [x17, #112]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #112]
	ldr q21, [x16, #128]
	ldr q17, [x17, #128]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #128]
	ldr x16, [x0, #1656]
	dup v18.2d, x16
	add x16, x0, #1296
	add x17, x0, #432
	ldr q21, [x16, #0]
	ldr q17, [x17, #0]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #0]
	ldr q21, [x16, #16]
	ldr q17, [x17, #16]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #16]
	ldr q21, [x16, #32]
	ldr q17, [x17, #32]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #32]
	ldr q21, [x16, #48]
	ldr q17, [x17, #48]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #48]
	ldr q21, [x16, #64]
	ldr q17, [x17, #64]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #64]
	ldr q21, [x16, #80]
	ldr q17, [x17, #80]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #80]
	ldr q21, [x16, #96]
	ldr q17, [x17, #96]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #96]
	ldr q21, [x16, #112]
	ldr q17, [x17, #112]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #112]
	ldr q21, [x16, #128]
	ldr q17, [x17, #128]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #128]
	ldr x16, [x0, #1528]
	dup v18.2d, x16
	add x16, x0, #288
	add x17, x0, #1152
	ldr q21, [x16, #0]
	ldr q17, [x17, #0]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #0]
	ldr q21, [x16, #16]
	ldr q17, [x17, #16]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #16]
	ldr q21, [x16, #32]
	ldr q17, [x17, #32]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #32]
	ldr q21, [x16, #48]
	ldr q17, [x17, #48]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #48]
	ldr q21, [x16, #64]
	ldr q17, [x17, #64]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #64]
	ldr q21, [x16, #80]
	ldr q17, [x17, #80]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #80]
	ldr q21, [x16, #96]
	ldr q17, [x17, #96]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #96]
	ldr q21, [x16, #112]
	ldr q17, [x17, #112]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #112]
	ldr q21, [x16, #128]
	ldr q17, [x17, #128]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #128]
	ldr q21, [x16, #144]
	ldr q17, [x17, #144]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #144]
	ldr q21, [x16, #160]
	ldr q17, [x17, #160]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #160]
	ldr q21, [x16, #176]
	ldr q17, [x17, #176]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #176]
	ldr q21, [x16, #192]
	ldr q17, [x17, #192]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #192]
	ldr q21, [x16, #208]
	ldr q17, [x17, #208]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #208]
	ldr q21, [x16, #224]
	ldr q17, [x17, #224]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #224]
	ldr q21, [x16, #240]
	ldr q17, [x17, #240]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #240]
	ldr q21, [x16, #256]
	ldr q17, [x17, #256]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #256]
	ldr q21, [x16, #272]
	ldr q17, [x17, #272]
	bif v21.16b, v17.16b, v18.16b
	str q21, [x16, #272]
	ldr x16, [x0, #1528]
	movn x17, #0, lsl #0
	eor x16, x16, x17
	ldr x17, [x0, #1656]
	orr x16, x16, x17
	str x16, [x0, #1656]
	ldr x10, [x0, #1520]
	lsr x16, x10, #7
	movz x17, #0, lsl #0
	sub x17, x17, x16
	eor x11, x10, x17
	movz x17, #255, lsl #0
	and x11, x11, x17
	add x11, x11, #1
	lsr x11, x11, #1
	sub x11, x11, #1
	lsr x16, x11, #63
	movz x17, #0, lsl #0
	sub x16, x17, x16
	str x16, [x0, #1528]
	add x16, x0, #936
	str q0, [x16, #0]
	str q1, [x16, #16]
	str q2, [x16, #32]
	str q3, [x16, #48]
	str q4, [x16, #64]
	str q5, [x16, #80]
	str q6, [x16, #96]
	str q7, [x16, #112]
	str q16, [x16, #128]
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldr x16, [x0, #1520]
	lsr x16, x16, #7
	movz x17, #1, lsl #0
	sub x16, x17, x16
	lsl x10, x16, #3
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	ldr x30, [x0, #1664]
	ret
	.p2align 6

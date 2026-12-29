// The functions of `src/ecdsa_p521.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_verify:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	add x5, sp, #0
	lsr x10, x2, #7
	movz x11, #127, lsl #0
	and x12, x2, x11
	add x12, x12, #62
	lsr x12, x12, #7
	orr x11, x10, x12
	cbnz x11, 20f
	b 21f
20:
	movz x2, #66, lsl #0
21:
	movz x12, #0, lsl #0
	str x12, [x5, #0]
	str x12, [x5, #8]
	str x12, [x5, #16]
	str x12, [x5, #24]
	str x12, [x5, #32]
	str x12, [x5, #40]
	str x12, [x5, #48]
	str x12, [x5, #56]
	str x12, [x5, #64]
	add x13, x5, #66
	sub x13, x13, x2
	cbz x2, 22f
23:
	ldrb w9, [x1, #0]
	strb w9, [x13, #0]
	add x1, x1, #1
	add x13, x13, #1
	sub x2, x2, #1
	cbnz x2, 23b
22:
	cbnz x11, 24f
	add x13, x5, #0
	movz x2, #66, lsl #0
25:
	ldrb w9, [x13, #0]
	ldrb w10, [x13, #1]
	lsl x9, x9, #7
	lsr x10, x10, #1
	add x9, x9, x10
	strb w9, [x13, #0]
	add x13, x13, #1
	sub x2, x2, #1
	cbnz x2, 25b
24:
	add x1, x5, #0
	add x2, x3, #0
	add x3, x4, #0
	dup v25.2d, x30
	bl {vg_p521_verify_scalars}
	umov x30, v25.d[0]
	bl {vg_p521_verify_table58}
	add x0, x0, #2112
	str x26, [x0, #3672]
	str x27, [x0, #3680]
	mov v30.d[1], x20
	movz x16, #8, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tback58}
	movz x16, #0, lsl #0
	str x16, [x0, #1080]
	str x16, [x0, #1088]
	umov x16, v30.d[1]
	mov v9.d[1], x16
	movz x1, #1, lsl #0
	movz x2, #0, lsl #0
	movn x3, #5, lsl #0
	movn x4, #56, lsl #0
	movn x5, #57, lsl #0
	movn x6, #0, lsl #0
	lsr x6, x6, #6
	lsr x7, x6, #1
	mov v27.d[0], x1
	mov v27.d[1], x2
	mov v28.d[0], x3
	mov v28.d[1], x2
	mov v29.d[0], x4
	mov v29.d[1], x5
	mov v30.d[0], x6
	mov v30.d[1], x6
	mov v31.d[0], x6
	mov v31.d[1], x7
	add x26, x0, #1536
	movz x1, #4, lsl #0
	lsl x2, x1, #58
	sub x3, x2, #4
	sub x4, x2, #9
	movz x5, #9, lsl #0
	lsl x5, x5, #57
	sub x5, x5, #4
	stp x3, x3, [x26, #272]
	stp x3, x3, [x26, #288]
	stp x3, x5, [x26, #304]
	stp x4, x3, [x26, #320]
	stp x3, x3, [x26, #336]
	movz x1, #14, lsl #0
	lsl x2, x1, #58
	sub x3, x2, #14
	sub x4, x2, #29
	movz x5, #29, lsl #0
	lsl x5, x5, #57
	sub x5, x5, #14
	stp x3, x3, [x26, #352]
	stp x3, x3, [x26, #368]
	stp x3, x5, [x26, #384]
	stp x4, x3, [x26, #400]
	stp x3, x3, [x26, #416]
	movz x1, #22, lsl #0
	lsl x2, x1, #58
	sub x3, x2, #22
	sub x4, x2, #45
	movz x5, #45, lsl #0
	lsl x5, x5, #57
	sub x5, x5, #22
	stp x3, x3, [x26, #432]
	stp x3, x3, [x26, #448]
	stp x3, x5, [x26, #464]
	stp x4, x3, [x26, #480]
	stp x3, x3, [x26, #496]
	movi v0.2d, #0
	str q0, [x0, #1152]
	str q0, [x0, #1168]
	str q0, [x0, #1184]
	str q0, [x0, #1200]
	str q0, [x0, #1216]
	str q0, [x0, #1232]
	str q0, [x0, #1248]
	str q0, [x0, #1264]
	str q0, [x0, #1280]
	str q0, [x0, #1296]
	str q0, [x0, #1312]
	str q0, [x0, #1328]
	str q0, [x0, #1344]
	str q0, [x0, #1360]
	str q0, [x0, #1376]
	str q0, [x0, #1392]
	str q0, [x0, #1408]
	str q0, [x0, #1424]
	str q0, [x0, #1440]
	str q0, [x0, #1456]
	str q0, [x0, #1472]
	str q0, [x0, #1488]
	str q0, [x0, #1504]
	str q0, [x0, #1520]
	str q0, [x0, #1536]
	str q0, [x0, #1552]
	str q0, [x0, #368]
	str q0, [x0, #384]
	str q0, [x0, #400]
	str q0, [x0, #416]
	str q0, [x0, #432]
	movz x16, #522, lsl #0
	mov v8.d[1], x16
26:
	ldr x16, [x0, #1088]
	movz x17, #8, lsl #0
	eor x16, x16, x17
	str x16, [x0, #1088]
	ldr x11, [x0, #1080]
	cbnz x11, 27f
	b 28f
27:
	add x24, x0, #512
	add x25, x0, #1024
	add x26, x0, #1536
	bl {vg_p521_double58}
28:
	umov x16, v8.d[1]
	movz x17, #1114, lsl #0
	sub x17, x0, x17
	add x17, x17, x16
	add x17, x17, x16
	ldrb w10, [x17, #1]
	lsr x10, x10, #1
	ldr x11, [x0, #1080]
	cbnz x10, 29f
	b 210f
29:
	lsr x16, x10, #6
	lsr x17, x10, #1
	movz x22, #0, lsl #0
	sub x22, x22, x16
	eor x17, x17, x22
	movz x22, #63, lsl #0
	and x17, x17, x22
	movz x22, #1, lsl #0
	sub x16, x22, x16
	lsl x10, x16, #3
	movz x16, #144, lsl #0
	mul x17, x17, x16
	add x17, x17, x0
	add x17, x17, #2520
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldr x16, [x0, #1088]
	eor x10, x10, x16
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
	ldr x16, [x0, #1088]
	movz x17, #8, lsl #0
	eor x16, x16, x17
	str x16, [x0, #1088]
	cbnz x11, 211f
	add x16, x0, #936
	ldp q0, q1, [x16, #0]
	ldp q2, q3, [x16, #32]
	ldr q4, [x16, #64]
	ext v5.16b, v0.16b, v1.16b, #8
	ext v6.16b, v3.16b, v4.16b, #8
	ext v7.16b, v1.16b, v1.16b, #8
	zip1 v16.2d, v0.2d, v7.2d
	zip1 v17.2d, v16.2d, v5.2d
	ext v18.16b, v16.16b, v2.16b, #8
	zip1 v19.2d, v3.2d, v6.2d
	zip2 v20.2d, v6.2d, v5.2d
	ext v21.16b, v2.16b, v2.16b, #8
	ushl v22.2d, v20.2d, v29.2d
	and v23.16b, v5.16b, v30.16b
	usra v23.2d, v17.2d, #58
	and v24.16b, v2.16b, v30.16b
	usra v24.2d, v18.2d, #58
	and v25.16b, v6.16b, v31.16b
	usra v25.2d, v19.2d, #58
	and v26.16b, v16.16b, v30.16b
	add v1.2d, v26.2d, v22.2d
	and v0.16b, v3.16b, v30.16b
	usra v0.2d, v21.2d, #58
	shl v7.2d, v23.2d, #3
	shl v20.2d, v24.2d, #3
	shl v5.2d, v25.2d, #3
	shl v17.2d, v1.2d, #3
	shl v2.2d, v0.2d, #3
	str q7, [x0, #2256]
	str q20, [x0, #2272]
	str q5, [x0, #2288]
	str q17, [x0, #2304]
	str q2, [x0, #2320]
	ldp q18, q6, [x16, #80]
	ldp q19, q16, [x16, #112]
	ext v26.16b, v4.16b, v6.16b, #8
	ext v22.16b, v6.16b, v19.16b, #8
	ext v3.16b, v19.16b, v19.16b, #8
	zip1 v21.2d, v26.2d, v18.2d
	ext v23.16b, v26.16b, v22.16b, #8
	zip1 v24.2d, v3.2d, v16.2d
	zip2 v25.2d, v16.2d, v18.2d
	ext v1.16b, v22.16b, v22.16b, #8
	ushl v0.2d, v25.2d, v29.2d
	and v7.16b, v18.16b, v30.16b
	usra v7.2d, v21.2d, #58
	and v20.16b, v22.16b, v30.16b
	usra v20.2d, v23.2d, #58
	and v5.16b, v16.16b, v31.16b
	usra v5.2d, v24.2d, #58
	and v17.16b, v26.16b, v30.16b
	add v2.2d, v17.2d, v0.2d
	and v4.16b, v3.16b, v30.16b
	usra v4.2d, v1.2d, #58
	shl v6.2d, v7.2d, #3
	shl v19.2d, v20.2d, #3
	shl v25.2d, v5.2d, #3
	shl v18.2d, v2.2d, #3
	shl v21.2d, v4.2d, #3
	stp q6, q19, [x0, #288]
	stp q25, q18, [x0, #320]
	str q21, [x0, #352]
	ldr q0, [x0, #2256]
	ldr q1, [x0, #2272]
	ldr q2, [x0, #2288]
	ldr q3, [x0, #2304]
	ldr q4, [x0, #2320]
	str q0, [x0, #1152]
	str q1, [x0, #1168]
	str q2, [x0, #1184]
	str q3, [x0, #1200]
	str q4, [x0, #1216]
	ldr q0, [x0, #288]
	ushr v1.2d, v0.2d, #3
	ldr q2, [x0, #304]
	ushr v3.2d, v2.2d, #3
	ldr q4, [x0, #320]
	ushr v5.2d, v4.2d, #3
	ldr q6, [x0, #336]
	ushr v7.2d, v6.2d, #3
	ldr q16, [x0, #352]
	ushr v17.2d, v16.2d, #3
	shl v18.2d, v1.2d, #1
	shl v19.2d, v3.2d, #1
	shl v20.2d, v5.2d, #1
	shl v21.2d, v7.2d, #1
	shl v22.2d, v17.2d, #1
	zip1 v23.2d, v21.2d, v18.2d
	ext v24.16b, v21.16b, v19.16b, #8
	zip1 v25.2d, v22.2d, v20.2d
	zip2 v26.2d, v20.2d, v18.2d
	ext v0.16b, v19.16b, v19.16b, #8
	ushl v2.2d, v26.2d, v29.2d
	and v4.16b, v18.16b, v30.16b
	usra v4.2d, v23.2d, #58
	and v6.16b, v19.16b, v30.16b
	usra v6.2d, v24.2d, #58
	and v16.16b, v20.16b, v31.16b
	usra v16.2d, v25.2d, #58
	and v1.16b, v21.16b, v30.16b
	add v3.2d, v1.2d, v2.2d
	and v5.16b, v22.16b, v30.16b
	usra v5.2d, v0.2d, #58
	shl v7.2d, v4.2d, #3
	shl v17.2d, v6.2d, #3
	shl v26.2d, v16.2d, #3
	shl v18.2d, v3.2d, #3
	shl v23.2d, v5.2d, #3
	stp q7, q17, [x0, #368]
	stp q26, q18, [x0, #400]
	str q23, [x0, #432]
	movi v0.2d, #0
	str q0, [x0, #80]
	str q0, [x0, #96]
	str q0, [x0, #112]
	str q0, [x0, #128]
	str q0, [x0, #144]
	str q0, [x0, #1360]
	str q0, [x0, #1376]
	str q0, [x0, #1392]
	str q0, [x0, #1408]
	str q0, [x0, #1424]
	str q0, [x0, #1440]
	str q0, [x0, #1456]
	str q0, [x0, #1472]
	str q0, [x0, #1488]
	str q0, [x0, #1504]
	str q0, [x0, #1520]
	str q0, [x0, #1536]
	str q0, [x0, #1552]
	movz x16, #8, lsl #0
	str x16, [x0, #128]
	str x16, [x0, #1408]
	str x16, [x0, #1536]
	str x16, [x0, #1544]
	str x16, [x0, #1560]
	bl {vg_p521_start58}
	movz x16, #1, lsl #0
	str x16, [x0, #1080]
	b 212f
211:
	bl {vg_p521_add58}
212:
210:
	umov x16, v8.d[1]
	movz x17, #1114, lsl #0
	sub x17, x0, x17
	add x17, x17, x16
	add x17, x17, x16
	ldrb w10, [x17, #0]
	ldrb w16, [x17, #1]
	ldr x11, [x0, #1080]
	cbnz x10, 213f
	b 214f
213:
	movz x22, #1, lsl #0
	and x16, x16, x22
	lsr x17, x10, #1
	movz x22, #0, lsl #0
	sub x22, x22, x16
	eor x17, x17, x22
	movz x22, #127, lsl #0
	and x17, x17, x22
	movz x22, #1, lsl #0
	sub x16, x22, x16
	lsl x10, x16, #3
	movz x16, #144, lsl #0
	mul x17, x17, x16
	adrp x16, {VG_P521_GTAB}
	add x16, x16, {VG_P521_GTAB}
	add x17, x17, x16
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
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
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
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
	ldr x16, [x0, #1088]
	eor x10, x10, x16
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
	ldr x16, [x0, #1088]
	movz x17, #8, lsl #0
	eor x16, x16, x17
	str x16, [x0, #1088]
	cbnz x11, 215f
	add x16, x0, #936
	ldp q0, q1, [x16, #0]
	ldp q2, q3, [x16, #32]
	ldr q4, [x16, #64]
	ext v5.16b, v0.16b, v1.16b, #8
	ext v6.16b, v3.16b, v4.16b, #8
	ext v7.16b, v1.16b, v1.16b, #8
	zip1 v16.2d, v0.2d, v7.2d
	zip1 v17.2d, v16.2d, v5.2d
	ext v18.16b, v16.16b, v2.16b, #8
	zip1 v19.2d, v3.2d, v6.2d
	zip2 v20.2d, v6.2d, v5.2d
	ext v21.16b, v2.16b, v2.16b, #8
	ushl v22.2d, v20.2d, v29.2d
	and v23.16b, v5.16b, v30.16b
	usra v23.2d, v17.2d, #58
	and v24.16b, v2.16b, v30.16b
	usra v24.2d, v18.2d, #58
	and v25.16b, v6.16b, v31.16b
	usra v25.2d, v19.2d, #58
	and v26.16b, v16.16b, v30.16b
	add v1.2d, v26.2d, v22.2d
	and v0.16b, v3.16b, v30.16b
	usra v0.2d, v21.2d, #58
	shl v7.2d, v23.2d, #3
	shl v20.2d, v24.2d, #3
	shl v5.2d, v25.2d, #3
	shl v17.2d, v1.2d, #3
	shl v2.2d, v0.2d, #3
	str q7, [x0, #2256]
	str q20, [x0, #2272]
	str q5, [x0, #2288]
	str q17, [x0, #2304]
	str q2, [x0, #2320]
	ldp q18, q6, [x16, #80]
	ldp q19, q16, [x16, #112]
	ext v26.16b, v4.16b, v6.16b, #8
	ext v22.16b, v6.16b, v19.16b, #8
	ext v3.16b, v19.16b, v19.16b, #8
	zip1 v21.2d, v26.2d, v18.2d
	ext v23.16b, v26.16b, v22.16b, #8
	zip1 v24.2d, v3.2d, v16.2d
	zip2 v25.2d, v16.2d, v18.2d
	ext v1.16b, v22.16b, v22.16b, #8
	ushl v0.2d, v25.2d, v29.2d
	and v7.16b, v18.16b, v30.16b
	usra v7.2d, v21.2d, #58
	and v20.16b, v22.16b, v30.16b
	usra v20.2d, v23.2d, #58
	and v5.16b, v16.16b, v31.16b
	usra v5.2d, v24.2d, #58
	and v17.16b, v26.16b, v30.16b
	add v2.2d, v17.2d, v0.2d
	and v4.16b, v3.16b, v30.16b
	usra v4.2d, v1.2d, #58
	shl v6.2d, v7.2d, #3
	shl v19.2d, v20.2d, #3
	shl v25.2d, v5.2d, #3
	shl v18.2d, v2.2d, #3
	shl v21.2d, v4.2d, #3
	stp q6, q19, [x0, #288]
	stp q25, q18, [x0, #320]
	str q21, [x0, #352]
	ldr q0, [x0, #2256]
	ldr q1, [x0, #2272]
	ldr q2, [x0, #2288]
	ldr q3, [x0, #2304]
	ldr q4, [x0, #2320]
	str q0, [x0, #1152]
	str q1, [x0, #1168]
	str q2, [x0, #1184]
	str q3, [x0, #1200]
	str q4, [x0, #1216]
	ldr q0, [x0, #288]
	ushr v1.2d, v0.2d, #3
	ldr q2, [x0, #304]
	ushr v3.2d, v2.2d, #3
	ldr q4, [x0, #320]
	ushr v5.2d, v4.2d, #3
	ldr q6, [x0, #336]
	ushr v7.2d, v6.2d, #3
	ldr q16, [x0, #352]
	ushr v17.2d, v16.2d, #3
	shl v18.2d, v1.2d, #1
	shl v19.2d, v3.2d, #1
	shl v20.2d, v5.2d, #1
	shl v21.2d, v7.2d, #1
	shl v22.2d, v17.2d, #1
	zip1 v23.2d, v21.2d, v18.2d
	ext v24.16b, v21.16b, v19.16b, #8
	zip1 v25.2d, v22.2d, v20.2d
	zip2 v26.2d, v20.2d, v18.2d
	ext v0.16b, v19.16b, v19.16b, #8
	ushl v2.2d, v26.2d, v29.2d
	and v4.16b, v18.16b, v30.16b
	usra v4.2d, v23.2d, #58
	and v6.16b, v19.16b, v30.16b
	usra v6.2d, v24.2d, #58
	and v16.16b, v20.16b, v31.16b
	usra v16.2d, v25.2d, #58
	and v1.16b, v21.16b, v30.16b
	add v3.2d, v1.2d, v2.2d
	and v5.16b, v22.16b, v30.16b
	usra v5.2d, v0.2d, #58
	shl v7.2d, v4.2d, #3
	shl v17.2d, v6.2d, #3
	shl v26.2d, v16.2d, #3
	shl v18.2d, v3.2d, #3
	shl v23.2d, v5.2d, #3
	stp q7, q17, [x0, #368]
	stp q26, q18, [x0, #400]
	str q23, [x0, #432]
	movi v0.2d, #0
	str q0, [x0, #80]
	str q0, [x0, #96]
	str q0, [x0, #112]
	str q0, [x0, #128]
	str q0, [x0, #144]
	str q0, [x0, #1360]
	str q0, [x0, #1376]
	str q0, [x0, #1392]
	str q0, [x0, #1408]
	str q0, [x0, #1424]
	str q0, [x0, #1440]
	str q0, [x0, #1456]
	str q0, [x0, #1472]
	str q0, [x0, #1488]
	str q0, [x0, #1504]
	str q0, [x0, #1520]
	str q0, [x0, #1536]
	str q0, [x0, #1552]
	movz x16, #8, lsl #0
	str x16, [x0, #128]
	str x16, [x0, #1408]
	str x16, [x0, #1536]
	str x16, [x0, #1544]
	str x16, [x0, #1560]
	bl {vg_p521_start58}
	movz x16, #1, lsl #0
	str x16, [x0, #1080]
	b 216f
215:
	bl {vg_p521_add58}
216:
214:
	umov x16, v8.d[1]
	sub x16, x16, #1
	mov v8.d[1], x16
	cbnz x16, 26b
	umov x16, v9.d[1]
	mov v30.d[1], x16
	ldr x16, [x0, #1200]
	lsr x16, x16, #3
	str x16, [x0, #288]
	ldr x16, [x0, #1152]
	lsr x16, x16, #3
	str x16, [x0, #296]
	ldr x16, [x0, #1160]
	lsr x16, x16, #3
	str x16, [x0, #304]
	ldr x16, [x0, #1208]
	lsr x16, x16, #3
	str x16, [x0, #312]
	ldr x16, [x0, #1168]
	lsr x16, x16, #3
	str x16, [x0, #320]
	ldr x16, [x0, #1176]
	lsr x16, x16, #3
	str x16, [x0, #328]
	ldr x16, [x0, #1216]
	lsr x16, x16, #3
	str x16, [x0, #336]
	ldr x16, [x0, #1184]
	lsr x16, x16, #3
	str x16, [x0, #344]
	ldr x16, [x0, #1192]
	lsr x16, x16, #3
	str x16, [x0, #352]
	ldr x16, [x0, #416]
	lsr x16, x16, #3
	str x16, [x0, #1008]
	ldr x16, [x0, #368]
	lsr x16, x16, #3
	str x16, [x0, #1016]
	ldr x16, [x0, #376]
	lsr x16, x16, #3
	str x16, [x0, #1024]
	ldr x16, [x0, #424]
	lsr x16, x16, #3
	str x16, [x0, #1032]
	ldr x16, [x0, #384]
	lsr x16, x16, #3
	str x16, [x0, #1040]
	ldr x16, [x0, #392]
	lsr x16, x16, #3
	str x16, [x0, #1048]
	ldr x16, [x0, #432]
	lsr x16, x16, #3
	str x16, [x0, #1056]
	ldr x16, [x0, #400]
	lsr x16, x16, #3
	str x16, [x0, #1064]
	ldr x16, [x0, #408]
	lsr x16, x16, #3
	str x16, [x0, #1072]
	ldr x16, [x0, #1408]
	lsr x16, x16, #3
	str x16, [x0, #432]
	ldr x16, [x0, #1360]
	lsr x16, x16, #3
	str x16, [x0, #440]
	ldr x16, [x0, #1368]
	lsr x16, x16, #3
	str x16, [x0, #448]
	ldr x16, [x0, #1416]
	lsr x16, x16, #3
	str x16, [x0, #456]
	ldr x16, [x0, #1376]
	lsr x16, x16, #3
	str x16, [x0, #464]
	ldr x16, [x0, #1384]
	lsr x16, x16, #3
	str x16, [x0, #472]
	ldr x16, [x0, #1424]
	lsr x16, x16, #3
	str x16, [x0, #480]
	ldr x16, [x0, #1392]
	lsr x16, x16, #3
	str x16, [x0, #488]
	ldr x16, [x0, #1400]
	lsr x16, x16, #3
	str x16, [x0, #496]
	ldr x10, [x0, #1088]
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
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #360]
	str x16, [x0, #368]
	str x16, [x0, #376]
	str x16, [x0, #384]
	str x16, [x0, #392]
	str x16, [x0, #400]
	str x16, [x0, #408]
	str x16, [x0, #416]
	str x16, [x0, #424]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #432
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
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl {vg_p521_mul58}
	add x27, x0, #360
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x16, x10, #1
	add x10, x10, x16
	lsl x16, x11, #1
	add x11, x11, x16
	lsl x16, x12, #1
	add x12, x12, x16
	lsl x16, x13, #1
	add x13, x13, x16
	lsl x16, x14, #1
	add x14, x14, x16
	lsl x16, x15, #1
	add x15, x15, x16
	lsl x16, x19, #1
	add x19, x19, x16
	lsl x16, x20, #1
	add x20, x20, x16
	lsl x16, x21, #1
	add x21, x21, x16
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	bl {vg_p521_mul58}
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x16, x10, #1
	add x10, x10, x16
	lsl x16, x11, #1
	add x11, x11, x16
	lsl x16, x12, #1
	add x12, x12, x16
	lsl x16, x13, #1
	add x13, x13, x16
	lsl x16, x14, #1
	add x14, x14, x16
	lsl x16, x15, #1
	add x15, x15, x16
	lsl x16, x19, #1
	add x19, x19, x16
	lsl x16, x20, #1
	add x20, x20, x16
	lsl x16, x21, #1
	add x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #432
	bl {vg_p521_mul58}
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1440
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #3672]
	ldr x27, [x0, #3680]
	sub x0, x0, #2112
	ldr x8, [x0, #3552]
	ldr x9, [x0, #3560]
	ldr x10, [x0, #3568]
	ldr x11, [x0, #3576]
	ldr x12, [x0, #3584]
	ldr x13, [x0, #3592]
	ldr x14, [x0, #3600]
	ldr x15, [x0, #3608]
	ldr x21, [x0, #3616]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3624]
	adds x8, x8, x2
	ldr x2, [x0, #3632]
	adcs x9, x9, x2
	ldr x2, [x0, #3640]
	adcs x10, x10, x2
	ldr x2, [x0, #3648]
	adcs x11, x11, x2
	ldr x2, [x0, #3656]
	adcs x12, x12, x2
	ldr x2, [x0, #3664]
	adcs x13, x13, x2
	ldr x2, [x0, #3672]
	adcs x14, x14, x2
	ldr x2, [x0, #3680]
	adcs x15, x15, x2
	ldr x2, [x0, #3688]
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
	str x8, [x0, #2224]
	str x9, [x0, #2232]
	str x10, [x0, #2240]
	str x11, [x0, #2248]
	str x12, [x0, #2256]
	str x13, [x0, #2264]
	str x14, [x0, #2272]
	str x15, [x0, #2280]
	str x21, [x0, #2288]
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
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	cbnz x2, 217f
	ldr x8, [x0, #3264]
	ldr x9, [x0, #3272]
	ldr x10, [x0, #3280]
	ldr x11, [x0, #3288]
	ldr x12, [x0, #3296]
	ldr x13, [x0, #3304]
	ldr x14, [x0, #3312]
	ldr x15, [x0, #3320]
	ldr x21, [x0, #3328]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3336]
	adds x8, x8, x2
	ldr x2, [x0, #3344]
	adcs x9, x9, x2
	ldr x2, [x0, #3352]
	adcs x10, x10, x2
	ldr x2, [x0, #3360]
	adcs x11, x11, x2
	ldr x2, [x0, #3368]
	adcs x12, x12, x2
	ldr x2, [x0, #3376]
	adcs x13, x13, x2
	ldr x2, [x0, #3384]
	adcs x14, x14, x2
	ldr x2, [x0, #3392]
	adcs x15, x15, x2
	ldr x2, [x0, #3400]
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
	str x8, [x0, #1072]
	str x9, [x0, #1080]
	str x10, [x0, #1088]
	str x11, [x0, #1096]
	str x12, [x0, #1104]
	str x13, [x0, #1112]
	str x14, [x0, #1120]
	str x15, [x0, #1128]
	str x21, [x0, #1136]
	ldr x8, [x0, #3408]
	ldr x9, [x0, #3416]
	ldr x10, [x0, #3424]
	ldr x11, [x0, #3432]
	ldr x12, [x0, #3440]
	ldr x13, [x0, #3448]
	ldr x14, [x0, #3456]
	ldr x15, [x0, #3464]
	ldr x21, [x0, #3472]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3480]
	adds x8, x8, x2
	ldr x2, [x0, #3488]
	adcs x9, x9, x2
	ldr x2, [x0, #3496]
	adcs x10, x10, x2
	ldr x2, [x0, #3504]
	adcs x11, x11, x2
	ldr x2, [x0, #3512]
	adcs x12, x12, x2
	ldr x2, [x0, #3520]
	adcs x13, x13, x2
	ldr x2, [x0, #3528]
	adcs x14, x14, x2
	ldr x2, [x0, #3536]
	adcs x15, x15, x2
	ldr x2, [x0, #3544]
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
	str x8, [x0, #1144]
	str x9, [x0, #1152]
	str x10, [x0, #1160]
	str x11, [x0, #1168]
	str x12, [x0, #1176]
	str x13, [x0, #1184]
	str x14, [x0, #1192]
	str x15, [x0, #1200]
	str x21, [x0, #1208]
	ldr x1, [x0, #2224]
	str x1, [x0, #1216]
	ldr x1, [x0, #2232]
	str x1, [x0, #1224]
	ldr x1, [x0, #2240]
	str x1, [x0, #1232]
	ldr x1, [x0, #2248]
	str x1, [x0, #1240]
	ldr x1, [x0, #2256]
	str x1, [x0, #1248]
	ldr x1, [x0, #2264]
	str x1, [x0, #1256]
	ldr x1, [x0, #2272]
	str x1, [x0, #1264]
	ldr x1, [x0, #2280]
	str x1, [x0, #1272]
	ldr x1, [x0, #2288]
	str x1, [x0, #1280]
	b 218f
217:
	bl {vg_p521_verify_slow}
218:
	ldr x1, [x0, #928]
	str x1, [x0, #2296]
	ldr x1, [x0, #936]
	str x1, [x0, #2304]
	ldr x1, [x0, #944]
	str x1, [x0, #2312]
	ldr x1, [x0, #952]
	str x1, [x0, #2320]
	ldr x1, [x0, #960]
	str x1, [x0, #2328]
	ldr x1, [x0, #968]
	str x1, [x0, #2336]
	ldr x1, [x0, #976]
	str x1, [x0, #2344]
	ldr x1, [x0, #984]
	str x1, [x0, #2352]
	ldr x1, [x0, #992]
	str x1, [x0, #2360]
	ldr x1, [x0, #2048]
	str x1, [x0, #3232]
	dup v25.2d, x30
	bl {vg_p521_verify_final}
	umov x30, v25.d[0]
	add sp, sp, #80
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	mov v8.d[1], v31.d[0]
	mov v9.d[1], v31.d[0]
	add w0, w0, #0
	sub sp, sp, #80
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	stp q31, q31, [x9, #0]
	stp q31, q31, [x9, #32]
	str q31, [x9, #64]
	add sp, sp, #80
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ecdsa_p521_sign:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	ldr x6, [x5, #32]
	ldr x7, [x5, #40]
	str x30, [sp, #-16]!
	sub sp, sp, #608
	ldr xzr, [sp]
	add x15, sp, #0
	str x0, [x15, #208]
	str x1, [x15, #200]
	str x2, [x15, #192]
	str x4, [x15, #184]
	str x6, [x15, #216]
	str x7, [x15, #224]
	str x5, [x15, #600]
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #320]
	str x14, [x15, #328]
	str x14, [x15, #336]
	str x14, [x15, #344]
	str x14, [x15, #352]
	str x14, [x15, #360]
	str x14, [x15, #368]
	str x14, [x15, #376]
	str x14, [x15, #384]
	ldr x13, [sp, #216]
	movz x9, #66, lsl #0
	subs x10, x13, x9
	csel x13, x9, x13, hs
	add x12, sp, #386
	sub x12, x12, x13
	ldr x11, [sp, #192]
20:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 20b
	add x15, sp, #0
	movz x14, #0, lsl #0
	str x14, [x15, #392]
	str x14, [x15, #400]
	str x14, [x15, #408]
	str x14, [x15, #416]
	str x14, [x15, #424]
	str x14, [x15, #432]
	str x14, [x15, #440]
	str x14, [x15, #448]
	str x14, [x15, #456]
	ldr x13, [sp, #216]
	add x12, sp, #457
	sub x12, x12, x13
	ldr x11, [sp, #192]
21:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 21b
	ldr x0, [sp, #184]
	add x6, sp, #392
	add x17, x6, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #320]
	add x17, x6, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #328]
	add x17, x6, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #336]
	add x17, x6, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #344]
	add x17, x6, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #352]
	add x17, x6, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #360]
	add x17, x6, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #368]
	add x17, x6, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #376]
	ldr x5, [x6, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #384]
	ldr x1, [x0, #320]
	ldr x2, [x0, #328]
	extr x1, x2, x1, #1
	str x1, [x0, #320]
	ldr x1, [x0, #328]
	ldr x2, [x0, #336]
	extr x1, x2, x1, #1
	str x1, [x0, #328]
	ldr x1, [x0, #336]
	ldr x2, [x0, #344]
	extr x1, x2, x1, #1
	str x1, [x0, #336]
	ldr x1, [x0, #344]
	ldr x2, [x0, #352]
	extr x1, x2, x1, #1
	str x1, [x0, #344]
	ldr x1, [x0, #352]
	ldr x2, [x0, #360]
	extr x1, x2, x1, #1
	str x1, [x0, #352]
	ldr x1, [x0, #360]
	ldr x2, [x0, #368]
	extr x1, x2, x1, #1
	str x1, [x0, #360]
	ldr x1, [x0, #368]
	ldr x2, [x0, #376]
	extr x1, x2, x1, #1
	str x1, [x0, #368]
	ldr x1, [x0, #376]
	ldr x2, [x0, #384]
	extr x1, x2, x1, #1
	str x1, [x0, #376]
	ldr x1, [x0, #384]
	lsr x1, x1, #1
	str x1, [x0, #384]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	ldr x1, [x0, #320]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #58
	str x1, [x17, #0]
	ldr x1, [x0, #328]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #50
	str x1, [x17, #0]
	ldr x1, [x0, #336]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #42
	str x1, [x17, #0]
	ldr x1, [x0, #344]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #34
	str x1, [x17, #0]
	ldr x1, [x0, #352]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #26
	str x1, [x17, #0]
	ldr x1, [x0, #360]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #18
	str x1, [x17, #0]
	ldr x1, [x0, #368]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #10
	str x1, [x17, #0]
	ldr x1, [x0, #376]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #2
	str x1, [x17, #0]
	ldr x1, [x0, #384]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x6, #0]
	strb w1, [x6, #1]
	movz x9, #257, lsl #0
	movk x9, #257, lsl #16
	movk x9, #257, lsl #32
	movk x9, #257, lsl #48
	movz x10, #0, lsl #0
	add x15, sp, #0
	str x9, [x15, #64]
	str x10, [x15, #0]
	str x9, [x15, #72]
	str x10, [x15, #8]
	str x9, [x15, #80]
	str x10, [x15, #16]
	str x9, [x15, #88]
	str x10, [x15, #24]
	str x9, [x15, #96]
	str x10, [x15, #32]
	str x9, [x15, #104]
	str x10, [x15, #40]
	str x9, [x15, #112]
	str x10, [x15, #48]
	str x9, [x15, #120]
	str x10, [x15, #56]
	movz x9, #0, lsl #0
	add x15, sp, #0
	str x9, [x15, #136]
22:
	ldr x9, [sp, #184]
	ldr x10, [sp, #200]
	add x15, sp, #0
	ldr x11, [sp, #136]
	strb w11, [x9, #16]
	add x12, x9, #17
	ldr x11, [x10, #0]
	str x11, [x12, #0]
	ldr x11, [x10, #8]
	str x11, [x12, #8]
	ldr x11, [x10, #16]
	str x11, [x12, #16]
	ldr x11, [x10, #24]
	str x11, [x12, #24]
	ldr x11, [x10, #32]
	str x11, [x12, #32]
	ldr x11, [x10, #40]
	str x11, [x12, #40]
	ldr x11, [x10, #48]
	str x11, [x12, #48]
	ldr x11, [x10, #56]
	str x11, [x12, #56]
	add x13, x10, #58
	add x14, x12, #58
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	add x13, x15, #320
	add x14, x12, #66
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x11, [x13, #8]
	str x11, [x14, #8]
	ldr x11, [x13, #16]
	str x11, [x14, #16]
	ldr x11, [x13, #24]
	str x11, [x14, #24]
	ldr x11, [x13, #32]
	str x11, [x14, #32]
	ldr x11, [x13, #40]
	str x11, [x14, #40]
	ldr x11, [x13, #48]
	str x11, [x14, #48]
	ldr x11, [x13, #56]
	str x11, [x14, #56]
	add x13, x13, #58
	add x14, x14, #58
	ldr x11, [x13, #0]
	str x11, [x14, #0]
	ldr x12, [sp, #136]
	cbnz x12, 23f
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	b 24f
23:
	ldr x9, [sp, #184]
	add x11, x9, #832
	add x12, x9, #1216
	movz x13, #384, lsl #0
25:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 25b
24:
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	ldr x9, [sp, #216]
	add x1, x1, x9
	ldr x2, [sp, #184]
	add x2, x2, #16
	movz x3, #133, lsl #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #133
	add x3, sp, #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x9, [sp, #184]
	add x11, x9, #1216
	add x12, x9, #832
	movz x13, #384, lsl #0
26:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 26b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x9, [sp, #136]
	add x9, x9, #1
	add x15, sp, #0
	str x9, [x15, #136]
	sub x12, x9, #2
	cbnz x12, 22b
	movz x9, #8, lsl #0
	add x15, sp, #0
	str x9, [x15, #176]
27:
	movz x9, #0, lsl #0
	add x15, sp, #0
	str x9, [x15, #128]
28:
	ldr x9, [sp, #184]
	add x11, x9, #832
	add x12, x9, #1216
	movz x13, #384, lsl #0
29:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 29b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	add x11, sp, #64
	add x12, sp, #464
	ldr x9, [sp, #128]
	add x12, x12, x9
	ldr x13, [sp, #216]
210:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 210b
	ldr x9, [sp, #128]
	ldr x10, [sp, #216]
	add x9, x9, x10
	add x15, sp, #0
	str x9, [x15, #128]
	movz x10, #66, lsl #0
	subs x12, x9, x10
	sbc x12, x12, x12
	cbnz x12, 28b
	ldr x0, [sp, #184]
	add x6, sp, #464
	add x17, x6, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #320]
	add x17, x6, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #328]
	add x17, x6, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #336]
	add x17, x6, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #344]
	add x17, x6, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #352]
	add x17, x6, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #360]
	add x17, x6, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #368]
	add x17, x6, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #376]
	ldr x5, [x6, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #384]
	ldr x1, [x0, #320]
	ldr x2, [x0, #328]
	extr x1, x2, x1, #7
	str x1, [x0, #320]
	ldr x1, [x0, #328]
	ldr x2, [x0, #336]
	extr x1, x2, x1, #7
	str x1, [x0, #328]
	ldr x1, [x0, #336]
	ldr x2, [x0, #344]
	extr x1, x2, x1, #7
	str x1, [x0, #336]
	ldr x1, [x0, #344]
	ldr x2, [x0, #352]
	extr x1, x2, x1, #7
	str x1, [x0, #344]
	ldr x1, [x0, #352]
	ldr x2, [x0, #360]
	extr x1, x2, x1, #7
	str x1, [x0, #352]
	ldr x1, [x0, #360]
	ldr x2, [x0, #368]
	extr x1, x2, x1, #7
	str x1, [x0, #360]
	ldr x1, [x0, #368]
	ldr x2, [x0, #376]
	extr x1, x2, x1, #7
	str x1, [x0, #368]
	ldr x1, [x0, #376]
	ldr x2, [x0, #384]
	extr x1, x2, x1, #7
	str x1, [x0, #376]
	ldr x1, [x0, #384]
	lsr x1, x1, #7
	str x1, [x0, #384]
	movz x3, #0, lsl #0
	sub x3, x3, #1
	ldr x1, [x0, #320]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #58
	str x1, [x17, #0]
	ldr x1, [x0, #328]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #50
	str x1, [x17, #0]
	ldr x1, [x0, #336]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #42
	str x1, [x17, #0]
	ldr x1, [x0, #344]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #34
	str x1, [x17, #0]
	ldr x1, [x0, #352]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #26
	str x1, [x17, #0]
	ldr x1, [x0, #360]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #18
	str x1, [x17, #0]
	ldr x1, [x0, #368]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #10
	str x1, [x17, #0]
	ldr x1, [x0, #376]
	and x1, x1, x3
	rev x1, x1
	add x17, x6, #2
	str x1, [x17, #0]
	ldr x1, [x0, #384]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x6, #0]
	strb w1, [x6, #1]
	ldr x0, [sp, #208]
	ldr x1, [sp, #200]
	add x2, sp, #392
	add x3, sp, #464
	ldr x4, [sp, #184]
	bl {vg_ecdsa_p521_sign_k}
	ldr x9, [sp, #176]
	sub x9, x9, #1
	add x15, sp, #0
	str x9, [x15, #176]
	movz x7, #0, lsl #0
	movz x10, #1, lsl #0
	subs w16, w0, w10
	sbc x11, x7, x7
	and x12, x11, x9
	cbnz x12, 211f
	movz x12, #0, lsl #0
	b 212f
211:
	ldr x9, [sp, #184]
	ldr x10, [sp, #200]
	add x15, sp, #0
	movz x11, #0, lsl #0
	strb w11, [x9, #16]
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	ldr x9, [sp, #216]
	add x1, x1, x9
	ldr x2, [sp, #184]
	add x2, x2, #16
	movz x3, #1, lsl #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #1
	add x3, sp, #0
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	add x2, sp, #0
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #0]
	blr x16
	ldr x9, [sp, #184]
	add x11, x9, #1216
	add x12, x9, #832
	movz x13, #384, lsl #0
213:
	ldrb w10, [x11, #0]
	strb w10, [x12, #0]
	add x11, x11, #1
	add x12, x12, #1
	sub x13, x13, #1
	cbnz x13, 213b
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #224]
	add x2, sp, #64
	ldr x3, [sp, #216]
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #8]
	blr x16
	ldr x0, [sp, #184]
	add x0, x0, #1216
	ldr x1, [sp, #184]
	add x1, x1, #1408
	ldr x2, [sp, #224]
	ldr x9, [sp, #216]
	add x2, x2, x9
	add x2, x2, #0
	add x3, sp, #64
	ldr x4, [sp, #184]
	add x4, x4, #1600
	ldr x16, [sp, #600]
	ldr x16, [x16, #16]
	blr x16
	movz x12, #1, lsl #0
212:
	cbnz x12, 27b
	add sp, sp, #608
	ldr x30, [sp], #16
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	sub sp, sp, #640
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #10, lsl #0
214:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 214b
	add sp, sp, #640
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

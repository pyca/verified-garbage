// The functions of `src/ecdh_p521.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p521:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	bl {vg_p521_ecdh_start}
	umov x30, v25.d[0]
	ldr x1, [x0, #2296]
	str x1, [x0, #928]
	ldr x1, [x0, #2304]
	str x1, [x0, #936]
	ldr x1, [x0, #2312]
	str x1, [x0, #944]
	ldr x1, [x0, #2320]
	str x1, [x0, #952]
	ldr x1, [x0, #2328]
	str x1, [x0, #960]
	ldr x1, [x0, #2336]
	str x1, [x0, #968]
	ldr x1, [x0, #2344]
	str x1, [x0, #976]
	ldr x1, [x0, #2352]
	str x1, [x0, #984]
	ldr x1, [x0, #2360]
	str x1, [x0, #992]
	ldr x1, [x0, #2368]
	str x1, [x0, #1000]
	ldr x1, [x0, #2376]
	str x1, [x0, #1008]
	ldr x1, [x0, #2384]
	str x1, [x0, #1016]
	ldr x1, [x0, #2392]
	str x1, [x0, #1024]
	ldr x1, [x0, #2400]
	str x1, [x0, #1032]
	ldr x1, [x0, #2408]
	str x1, [x0, #1040]
	ldr x1, [x0, #2416]
	str x1, [x0, #1048]
	ldr x1, [x0, #2424]
	str x1, [x0, #1056]
	ldr x1, [x0, #2432]
	str x1, [x0, #1064]
	ldr x1, [x0, #3232]
	str x1, [x0, #1072]
	bl {vg_p521_ecdh_table58}
	ldr x1, [x0, #928]
	str x1, [x0, #2384]
	ldr x1, [x0, #936]
	str x1, [x0, #2392]
	ldr x1, [x0, #944]
	str x1, [x0, #2400]
	ldr x1, [x0, #952]
	str x1, [x0, #2408]
	ldr x1, [x0, #960]
	str x1, [x0, #2416]
	ldr x1, [x0, #968]
	str x1, [x0, #2424]
	ldr x1, [x0, #976]
	str x1, [x0, #2432]
	ldr x1, [x0, #984]
	str x1, [x0, #2440]
	ldr x1, [x0, #992]
	str x1, [x0, #2448]
	ldr x1, [x0, #136]
	str x1, [x0, #2456]
	ldr x1, [x0, #144]
	str x1, [x0, #2464]
	ldr x1, [x0, #152]
	str x1, [x0, #2472]
	ldr x1, [x0, #160]
	str x1, [x0, #2480]
	ldr x1, [x0, #168]
	str x1, [x0, #2488]
	ldr x1, [x0, #176]
	str x1, [x0, #2496]
	ldr x1, [x0, #184]
	str x1, [x0, #2504]
	ldr x1, [x0, #192]
	str x1, [x0, #2512]
	ldr x1, [x0, #200]
	str x1, [x0, #2520]
	add x0, x0, #1088
	str x26, [x0, #4824]
	str x27, [x0, #4832]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tback58}
	add x27, x0, #1296
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1368
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	subs x10, x10, x1
	sbcs x11, x11, x2
	sbcs x12, x12, x3
	sbcs x13, x13, x4
	sbcs x14, x14, x5
	sbcs x15, x15, x6
	sbcs x19, x19, x7
	sbcs x20, x20, x8
	sbcs x21, x21, x9
	movz x17, #1, lsl #0
	and x16, x1, x17
	subs x16, x16, x17
	csel x1, x1, x10, hs
	csel x2, x2, x11, hs
	csel x3, x3, x12, hs
	csel x4, x4, x13, hs
	csel x5, x5, x14, hs
	csel x6, x6, x15, hs
	csel x7, x7, x19, hs
	csel x8, x8, x20, hs
	csel x9, x9, x21, hs
	extr x9, x9, x8, #9
	extr x8, x8, x7, #9
	extr x7, x7, x6, #9
	extr x6, x6, x5, #9
	extr x5, x5, x4, #9
	extr x4, x4, x3, #9
	extr x3, x3, x2, #9
	extr x2, x2, x1, #9
	lsl x1, x1, #55
	add x27, x0, #1080
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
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
	add x27, x0, #2520
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #936
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #2592
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #104, lsl #0
	mov v8.d[1], x16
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
20:
	add x24, x0, #512
	add x25, x0, #1024
	add x26, x0, #1536
	bl {vg_p521_double58}
	bl {vg_p521_double58}
	bl {vg_p521_double58}
	bl {vg_p521_double58}
	bl {vg_p521_double58}
	bl {vg_p521_ecdh_digit58}
	bl {vg_p521_add58}
	umov x16, v8.d[1]
	sub x16, x16, #1
	mov v8.d[1], x16
	cbnz x16, 20b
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
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #504
	bl {vg_p521_sqr58}
	add x27, x0, #360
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
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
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
	add x27, x0, #504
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
	umov x20, v30.d[1]
	ldr x26, [x0, #4824]
	ldr x27, [x0, #4832]
	sub x0, x0, #1088
	ldr x1, [x0, #1072]
	str x1, [x0, #3232]
	ldr x8, [x0, #2240]
	ldr x9, [x0, #2248]
	ldr x10, [x0, #2256]
	ldr x11, [x0, #2264]
	ldr x12, [x0, #2272]
	ldr x13, [x0, #2280]
	ldr x14, [x0, #2288]
	ldr x15, [x0, #2296]
	ldr x21, [x0, #2304]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2312]
	adds x8, x8, x2
	ldr x2, [x0, #2320]
	adcs x9, x9, x2
	ldr x2, [x0, #2328]
	adcs x10, x10, x2
	ldr x2, [x0, #2336]
	adcs x11, x11, x2
	ldr x2, [x0, #2344]
	adcs x12, x12, x2
	ldr x2, [x0, #2352]
	adcs x13, x13, x2
	ldr x2, [x0, #2360]
	adcs x14, x14, x2
	ldr x2, [x0, #2368]
	adcs x15, x15, x2
	ldr x2, [x0, #2376]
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
	ldr x8, [x0, #2384]
	ldr x9, [x0, #2392]
	ldr x10, [x0, #2400]
	ldr x11, [x0, #2408]
	ldr x12, [x0, #2416]
	ldr x13, [x0, #2424]
	ldr x14, [x0, #2432]
	ldr x15, [x0, #2440]
	ldr x21, [x0, #2448]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2456]
	adds x8, x8, x2
	ldr x2, [x0, #2464]
	adcs x9, x9, x2
	ldr x2, [x0, #2472]
	adcs x10, x10, x2
	ldr x2, [x0, #2480]
	adcs x11, x11, x2
	ldr x2, [x0, #2488]
	adcs x12, x12, x2
	ldr x2, [x0, #2496]
	adcs x13, x13, x2
	ldr x2, [x0, #2504]
	adcs x14, x14, x2
	ldr x2, [x0, #2512]
	adcs x15, x15, x2
	ldr x2, [x0, #2520]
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
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	ldr x1, [x0, #1000]
	str x1, [x0, #2368]
	ldr x1, [x0, #1008]
	str x1, [x0, #2376]
	ldr x1, [x0, #1016]
	str x1, [x0, #2384]
	ldr x1, [x0, #1024]
	str x1, [x0, #2392]
	ldr x1, [x0, #1032]
	str x1, [x0, #2400]
	ldr x1, [x0, #1040]
	str x1, [x0, #2408]
	ldr x1, [x0, #1048]
	str x1, [x0, #2416]
	ldr x1, [x0, #1056]
	str x1, [x0, #2424]
	ldr x1, [x0, #1064]
	str x1, [x0, #2432]
	dup v25.2d, x30
	bl {vg_p521_ecdh_finish}
	umov x30, v25.d[0]
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	mov v8.d[1], v31.d[0]
	mov v9.d[1], v31.d[0]
	add w0, w0, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

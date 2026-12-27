// The functions of `src/internal/vg_p521_dbl58_neon.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_dbl58_neon:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str q8, [x0, #1744]
	str q9, [x0, #1760]
	str q10, [x0, #1776]
	str q11, [x0, #1792]
	str q12, [x0, #1808]
	str q13, [x0, #1824]
	str q14, [x0, #1840]
	str q15, [x0, #1856]
	movi v29.2d, #0
	not v29.16b, v29.16b
	ushr v29.2d, v29.2d, #6
	ushr v31.2d, v29.2d, #29
	shl v29.2d, v29.2d, #2
	movz x16, #4, lsl #0
	movi v28.2d, #0
	mov v28.d[0], x16
	sub v28.2d, v29.2d, v28.2d
	str q28, [x0, #1728]
	ldr q9, [x0, #432]
	ldr q10, [x0, #352]
	ldr q11, [x0, #368]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #448]
	ldr q10, [x0, #368]
	ldr q11, [x0, #384]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #464]
	ldr q10, [x0, #384]
	ldr q11, [x0, #400]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #480]
	ldr q10, [x0, #400]
	ldr q11, [x0, #416]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #496]
	ldr q10, [x0, #416]
	ldr q11, [x0, #432]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #432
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
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	mul x25, x1, x10
	shl v27.4s, v0.4s, #1
	umulh x26, x1, x10
	str q27, [x0, #1296]
	stp x25, x26, [x0, #0]
	shl v28.4s, v0.4s, #2
	mul x16, x2, x11
	str q28, [x0, #1440]
	umulh x17, x2, x11
	shl v27.4s, v1.4s, #1
	stp x16, x17, [x0, #16]
	str q27, [x0, #1312]
	adds x25, x25, x16
	shl v28.4s, v1.4s, #2
	adc x26, x26, x17
	str q28, [x0, #1456]
	mul x16, x3, x12
	umulh x17, x3, x12
	shl v27.4s, v2.4s, #1
	stp x16, x17, [x0, #32]
	str q27, [x0, #1328]
	adds x25, x25, x16
	shl v28.4s, v2.4s, #2
	adc x26, x26, x17
	str q28, [x0, #1472]
	mul x16, x4, x13
	shl v27.4s, v3.4s, #1
	umulh x17, x4, x13
	str q27, [x0, #1344]
	stp x16, x17, [x0, #48]
	shl v28.4s, v3.4s, #2
	adds x25, x25, x16
	str q28, [x0, #1488]
	adc x26, x26, x17
	mul x16, x5, x14
	shl v27.4s, v4.4s, #1
	umulh x17, x5, x14
	str q27, [x0, #1360]
	stp x16, x17, [x0, #64]
	shl v28.4s, v4.4s, #2
	adds x25, x25, x16
	str q28, [x0, #1504]
	adc x26, x26, x17
	shl v27.4s, v5.4s, #1
	mul x16, x6, x15
	str q27, [x0, #1376]
	umulh x17, x6, x15
	shl v28.4s, v5.4s, #2
	stp x16, x17, [x0, #80]
	str q28, [x0, #1520]
	adds x25, x25, x16
	adc x26, x26, x17
	shl v27.4s, v6.4s, #1
	mul x16, x7, x19
	str q27, [x0, #1392]
	umulh x17, x7, x19
	shl v28.4s, v6.4s, #2
	stp x16, x17, [x0, #96]
	str q28, [x0, #1536]
	adds x25, x25, x16
	shl v27.4s, v7.4s, #1
	adc x26, x26, x17
	str q27, [x0, #1408]
	mul x16, x8, x20
	shl v28.4s, v7.4s, #2
	umulh x17, x8, x20
	str q28, [x0, #1552]
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	shl v27.4s, v8.4s, #1
	adc x26, x26, x17
	str q27, [x0, #1424]
	mul x16, x9, x21
	shl v28.4s, v8.4s, #2
	umulh x17, x9, x21
	str q28, [x0, #1568]
	stp x16, x17, [x0, #128]
	ext v9.16b, v8.16b, v0.16b, #8
	adds x25, x25, x16
	ext v10.16b, v0.16b, v1.16b, #8
	adc x26, x26, x17
	ext v11.16b, v1.16b, v2.16b, #8
	adds x25, x25, x25
	ext v12.16b, v2.16b, v3.16b, #8
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	ext v13.16b, v3.16b, v4.16b, #8
	subs x25, x25, x16
	ext v14.16b, v4.16b, v5.16b, #8
	sbc x26, x26, x17
	ext v15.16b, v5.16b, v6.16b, #8
	stp x25, x26, [x0, #144]
	ext v16.16b, v6.16b, v7.16b, #8
	ldp x16, x17, [x0, #16]
	ext v17.16b, v7.16b, v8.16b, #8
	subs x25, x25, x16
	umull v18.2d, v0.2s, v0.2s
	sbc x26, x26, x17
	umull2 v20.2d, v0.4s, v0.4s
	stp x25, x26, [x0, #160]
	ldr q27, [x0, #1296]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	umull v19.2d, v27.2s, v10.2s
	sbc x26, x26, x17
	umlal v20.2d, v27.2s, v1.2s
	stp x25, x26, [x0, #176]
	umull v21.2d, v27.2s, v11.2s
	ldp x16, x17, [x0, #48]
	umull v22.2d, v27.2s, v2.2s
	subs x25, x25, x16
	umull v23.2d, v27.2s, v12.2s
	sbc x26, x26, x17
	umull v24.2d, v27.2s, v3.2s
	stp x25, x26, [x0, #192]
	umull v25.2d, v27.2s, v13.2s
	ldp x16, x17, [x0, #64]
	umull v26.2d, v27.2s, v4.2s
	subs x25, x25, x16
	sbc x26, x26, x17
	umlal2 v21.2d, v27.4s, v10.4s
	stp x25, x26, [x0, #208]
	umlal2 v22.2d, v27.4s, v1.4s
	ldp x16, x17, [x0, #80]
	umlal2 v23.2d, v27.4s, v11.4s
	subs x25, x25, x16
	umlal2 v24.2d, v27.4s, v2.4s
	sbc x26, x26, x17
	umlal2 v25.2d, v27.4s, v12.4s
	stp x25, x26, [x0, #224]
	umlal2 v26.2d, v27.4s, v3.4s
	ldp x16, x17, [x0, #96]
	ldr q27, [x0, #1440]
	subs x25, x25, x16
	umlal2 v18.2d, v27.4s, v8.4s
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	umlal v22.2d, v1.2s, v1.2s
	ldp x16, x17, [x0, #112]
	umlal2 v24.2d, v1.4s, v1.4s
	subs x25, x25, x16
	ldr q27, [x0, #1312]
	sbc x26, x26, x17
	umlal v23.2d, v27.2s, v11.2s
	stp x25, x26, [x0, #256]
	umlal v24.2d, v27.2s, v2.2s
	ldp x16, x17, [x0, #128]
	umlal v25.2d, v27.2s, v12.2s
	subs x25, x25, x16
	umlal v26.2d, v27.2s, v3.2s
	sbc x26, x26, x17
	umlal2 v25.2d, v27.4s, v11.4s
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	umlal2 v26.2d, v27.4s, v2.4s
	add x16, x2, x9
	ldr q27, [x0, #1456]
	add x17, x11, x21
	umlal v18.2d, v27.2s, v8.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v9.2s
	umulh x17, x16, x17
	umlal2 v18.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v8.4s
	add x16, x3, x8
	add x17, x12, x20
	umlal v26.2d, v2.2s, v2.2s
	mul x24, x16, x17
	ldr q27, [x0, #1472]
	umulh x17, x16, x17
	umlal v18.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v8.2s
	add x16, x4, x7
	umlal v21.2d, v27.2s, v9.2s
	add x17, x13, x19
	umlal2 v18.2d, v27.4s, v6.4s
	mul x24, x16, x17
	umlal2 v19.2d, v27.4s, v16.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v20.2d, v27.4s, v7.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v17.4s
	add x16, x5, x6
	umlal2 v22.2d, v27.4s, v8.4s
	add x17, x14, x15
	ldr q27, [x0, #1488]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v17.2s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal v22.2d, v27.2s, v8.2s
	ldp x16, x17, [x0, #144]
	umlal v23.2d, v27.2s, v9.2s
	subs x22, x22, x16
	umlal2 v18.2d, v27.4s, v5.4s
	sbc x23, x23, x17
	umlal2 v19.2d, v27.4s, v15.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v20.2d, v27.4s, v6.4s
	extr x25, x23, x22, #58
	umlal2 v21.2d, v27.4s, v16.4s
	str x16, [x0, #432]
	umlal2 v22.2d, v27.4s, v7.4s
	lsr x26, x23, #58
	umlal2 v23.2d, v27.4s, v17.4s
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	umlal2 v24.2d, v27.4s, v8.4s
	lsl x22, x22, #1
	ldr q27, [x0, #1360]
	add x16, x3, x9
	umlal2 v18.2d, v27.4s, v4.4s
	add x17, x12, x21
	ldr q27, [x0, #1504]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v5.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v15.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v6.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v16.2s
	add x16, x4, x8
	add x17, x13, x20
	umlal v22.2d, v27.2s, v7.2s
	mul x24, x16, x17
	umlal v23.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v24.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v14.4s
	add x16, x5, x7
	umlal2 v20.2d, v27.4s, v5.4s
	add x17, x14, x19
	umlal2 v21.2d, v27.4s, v15.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v6.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v16.4s
	adc x23, x23, x17
	umlal2 v24.2d, v27.4s, v7.4s
	extr x23, x23, x22, #63
	umlal2 v25.2d, v27.4s, v17.4s
	lsl x22, x22, #1
	umlal2 v26.2d, v27.4s, v8.4s
	add x16, x1, x2
	ldr q27, [x0, #1376]
	add x17, x10, x11
	umlal v20.2d, v27.2s, v5.2s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v5.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1520]
	adds x22, x22, x24
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v15.2s
	ldp x16, x17, [x0, #160]
	umlal v22.2d, v27.2s, v6.2s
	subs x22, x22, x16
	umlal v23.2d, v27.2s, v16.2s
	sbc x23, x23, x17
	umlal v24.2d, v27.2s, v7.2s
	adds x22, x22, x25
	umlal v25.2d, v27.2s, v17.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v8.2s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v23.2d, v27.4s, v15.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v6.4s
	str x16, [x0, #440]
	lsr x26, x23, #58
	umlal2 v25.2d, v27.4s, v16.4s
	ldp x22, x23, [x0, #16]
	umlal2 v26.2d, v27.4s, v7.4s
	add x16, x4, x9
	ldr q27, [x0, #1392]
	add x17, x13, x21
	umlal v24.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v6.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1536]
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v16.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v7.2s
	add x16, x5, x8
	add x17, x14, x20
	str q18, [x0, #1584]
	mul x24, x16, x17
	str q19, [x0, #1600]
	umulh x17, x16, x17
	str q20, [x0, #1616]
	adds x22, x22, x24
	str q21, [x0, #1632]
	adc x23, x23, x17
	str q22, [x0, #1648]
	add x16, x6, x7
	str q23, [x0, #1664]
	add x17, x15, x19
	str q24, [x0, #1680]
	mul x24, x16, x17
	umulh x17, x16, x17
	str q25, [x0, #1696]
	adds x22, x22, x24
	str q26, [x0, #1712]
	adc x23, x23, x17
	ldr q27, [x0, #1296]
	extr x23, x23, x22, #63
	umull v18.2d, v27.2s, v14.2s
	lsl x22, x22, #1
	umull v19.2d, v27.2s, v5.2s
	add x16, x1, x3
	umull v20.2d, v27.2s, v15.2s
	add x17, x10, x12
	umull v21.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umull v22.2d, v27.2s, v16.2s
	umulh x17, x16, x17
	adds x22, x22, x24
	umull v23.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umull v24.2d, v27.2s, v17.2s
	ldp x16, x17, [x0, #176]
	umull v25.2d, v27.2s, v8.2s
	subs x22, x22, x16
	umull v26.2d, v27.2s, v9.2s
	sbc x23, x23, x17
	umlal2 v18.2d, v27.4s, v13.4s
	adds x22, x22, x25
	umlal2 v19.2d, v27.4s, v4.4s
	adc x23, x23, x26
	umlal2 v20.2d, v27.4s, v14.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v21.2d, v27.4s, v5.4s
	extr x25, x23, x22, #58
	str x16, [x0, #448]
	umlal2 v22.2d, v27.4s, v15.4s
	lsr x26, x23, #58
	umlal2 v23.2d, v27.4s, v6.4s
	ldp x22, x23, [x0, #96]
	umlal2 v24.2d, v27.4s, v16.4s
	extr x23, x23, x22, #63
	umlal2 v25.2d, v27.4s, v7.4s
	lsl x22, x22, #1
	umlal2 v26.2d, v27.4s, v17.4s
	add x16, x5, x9
	ldr q27, [x0, #1312]
	add x17, x14, x21
	umlal v18.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v14.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v5.2s
	add x16, x6, x8
	umlal v22.2d, v27.2s, v15.2s
	add x17, x15, x20
	umlal v23.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umlal v24.2d, v27.2s, v16.2s
	umulh x17, x16, x17
	umlal v25.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umlal v26.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal2 v19.2d, v27.4s, v3.4s
	add x16, x1, x4
	umlal2 v20.2d, v27.4s, v13.4s
	add x17, x10, x13
	umlal2 v21.2d, v27.4s, v4.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v14.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v6.4s
	add x16, x2, x3
	umlal2 v26.2d, v27.4s, v16.4s
	add x17, x11, x12
	mul x24, x16, x17
	umlal2 v19.2d, v2.4s, v2.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1328]
	adds x22, x22, x24
	umlal v18.2d, v27.2s, v12.2s
	adc x23, x23, x17
	umlal v19.2d, v27.2s, v3.2s
	ldp x16, x17, [x0, #192]
	umlal v20.2d, v27.2s, v13.2s
	subs x22, x22, x16
	umlal v21.2d, v27.2s, v4.2s
	sbc x23, x23, x17
	umlal v22.2d, v27.2s, v14.2s
	adds x22, x22, x25
	umlal v23.2d, v27.2s, v5.2s
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	umlal v24.2d, v27.2s, v15.2s
	extr x25, x23, x22, #58
	umlal v25.2d, v27.2s, v6.2s
	str x16, [x0, #456]
	umlal v26.2d, v27.2s, v16.2s
	lsr x26, x23, #58
	umlal2 v20.2d, v27.4s, v12.4s
	ldp x22, x23, [x0, #32]
	umlal2 v21.2d, v27.4s, v3.4s
	add x16, x6, x9
	umlal2 v22.2d, v27.4s, v13.4s
	add x17, x15, x21
	umlal2 v23.2d, v27.4s, v4.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v14.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v15.4s
	add x16, x7, x8
	umlal v21.2d, v3.2s, v3.2s
	add x17, x19, x20
	umlal2 v23.2d, v3.4s, v3.4s
	mul x24, x16, x17
	ldr q27, [x0, #1344]
	umulh x17, x16, x17
	umlal v22.2d, v27.2s, v13.2s
	adds x22, x22, x24
	umlal v23.2d, v27.2s, v4.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v14.2s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal v25.2d, v27.2s, v5.2s
	add x16, x1, x5
	umlal v26.2d, v27.2s, v15.2s
	add x17, x10, x14
	umlal2 v24.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v26.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal v25.2d, v4.2s, v4.2s
	adc x23, x23, x17
	ldr q27, [x0, #1360]
	add x16, x2, x4
	umlal v26.2d, v27.2s, v14.2s
	add x17, x11, x13
	mul x24, x16, x17
	ldr q27, [x0, #1520]
	umulh x17, x16, x17
	umlal v18.2d, v27.2s, v9.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v8.4s
	ldp x16, x17, [x0, #208]
	ldr q27, [x0, #1536]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v17.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v8.2s
	adds x22, x22, x25
	adc x23, x23, x26
	umlal v20.2d, v27.2s, v9.2s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v18.2d, v27.4s, v16.4s
	extr x25, x23, x22, #58
	umlal2 v19.2d, v27.4s, v7.4s
	str x16, [x0, #464]
	umlal2 v20.2d, v27.4s, v17.4s
	lsr x26, x23, #58
	umlal2 v21.2d, v27.4s, v8.4s
	ldp x22, x23, [x0, #112]
	ldr q27, [x0, #1408]
	extr x23, x23, x22, #63
	umlal v19.2d, v27.2s, v7.2s
	lsl x22, x22, #1
	umlal2 v21.2d, v27.4s, v7.4s
	add x16, x7, x9
	add x17, x19, x21
	ldr q27, [x0, #1552]
	mul x24, x16, x17
	umlal v20.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v21.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v17.4s
	extr x23, x23, x22, #63
	umlal2 v23.2d, v27.4s, v8.4s
	lsl x22, x22, #1
	ldr q27, [x0, #1424]
	add x16, x1, x6
	umlal v23.2d, v27.2s, v8.2s
	add x17, x10, x15
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v8.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1568]
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v9.2s
	adc x23, x23, x17
	ldr q0, [x0, #1584]
	add x16, x2, x5
	ldr q1, [x0, #1600]
	add x17, x11, x14
	ldr q2, [x0, #1616]
	mul x24, x16, x17
	ldr q3, [x0, #1632]
	umulh x17, x16, x17
	ldr q4, [x0, #1648]
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q5, [x0, #1664]
	add x16, x3, x4
	ldr q6, [x0, #1680]
	add x17, x12, x13
	ldr q7, [x0, #1696]
	mul x24, x16, x17
	ldr q8, [x0, #1712]
	umulh x17, x16, x17
	ushr v27.2d, v26.2d, #29
	adds x22, x22, x24
	shl v27.2d, v27.2d, #1
	adc x23, x23, x17
	and v26.16b, v26.16b, v31.16b
	ldp x16, x17, [x0, #224]
	usra v26.2d, v25.2d, #29
	subs x22, x22, x16
	sbc x23, x23, x17
	and v25.16b, v25.16b, v31.16b
	adds x22, x22, x25
	usra v25.2d, v24.2d, #29
	adc x23, x23, x26
	and v24.16b, v24.16b, v31.16b
	and x16, x22, #0x3ffffffffffffff
	usra v24.2d, v23.2d, #29
	extr x25, x23, x22, #58
	and v23.16b, v23.16b, v31.16b
	str x16, [x0, #472]
	usra v23.2d, v22.2d, #29
	lsr x26, x23, #58
	and v22.16b, v22.16b, v31.16b
	ldp x22, x23, [x0, #48]
	usra v22.2d, v21.2d, #29
	add x16, x8, x9
	add x17, x20, x21
	and v21.16b, v21.16b, v31.16b
	mul x24, x16, x17
	usra v21.2d, v20.2d, #29
	umulh x17, x16, x17
	and v20.16b, v20.16b, v31.16b
	adds x22, x22, x24
	usra v20.2d, v19.2d, #29
	adc x23, x23, x17
	and v19.16b, v19.16b, v31.16b
	extr x23, x23, x22, #63
	usra v19.2d, v18.2d, #29
	lsl x22, x22, #1
	and v18.16b, v18.16b, v31.16b
	add x16, x1, x7
	usra v18.2d, v8.2d, #29
	add x17, x10, x19
	mul x24, x16, x17
	and v8.16b, v8.16b, v31.16b
	umulh x17, x16, x17
	usra v8.2d, v7.2d, #29
	adds x22, x22, x24
	and v7.16b, v7.16b, v31.16b
	adc x23, x23, x17
	usra v7.2d, v6.2d, #29
	add x16, x2, x6
	and v6.16b, v6.16b, v31.16b
	add x17, x11, x15
	usra v6.2d, v5.2d, #29
	mul x24, x16, x17
	and v5.16b, v5.16b, v31.16b
	umulh x17, x16, x17
	usra v5.2d, v4.2d, #29
	adds x22, x22, x24
	adc x23, x23, x17
	and v4.16b, v4.16b, v31.16b
	add x16, x3, x5
	usra v4.2d, v3.2d, #29
	add x17, x12, x14
	and v3.16b, v3.16b, v31.16b
	mul x24, x16, x17
	usra v3.2d, v2.2d, #29
	umulh x17, x16, x17
	and v2.16b, v2.16b, v31.16b
	adds x22, x22, x24
	usra v2.2d, v1.2d, #29
	adc x23, x23, x17
	and v1.16b, v1.16b, v31.16b
	ldp x16, x17, [x0, #240]
	usra v1.2d, v0.2d, #29
	subs x22, x22, x16
	sbc x23, x23, x17
	and v0.16b, v0.16b, v31.16b
	adds x22, x22, x25
	add v0.2d, v0.2d, v27.2d
	adc x23, x23, x26
	ushr v27.2d, v26.2d, #29
	and x16, x22, #0x3ffffffffffffff
	shl v27.2d, v27.2d, #1
	extr x25, x23, x22, #58
	and v26.16b, v26.16b, v31.16b
	str x16, [x0, #480]
	usra v26.2d, v25.2d, #29
	lsr x26, x23, #58
	and v25.16b, v25.16b, v31.16b
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	usra v25.2d, v24.2d, #29
	lsl x22, x22, #1
	and v24.16b, v24.16b, v31.16b
	extr x23, x23, x22, #63
	usra v24.2d, v23.2d, #29
	lsl x22, x22, #1
	and v23.16b, v23.16b, v31.16b
	add x16, x1, x8
	usra v23.2d, v22.2d, #29
	add x17, x10, x20
	and v22.16b, v22.16b, v31.16b
	mul x24, x16, x17
	usra v22.2d, v21.2d, #29
	umulh x17, x16, x17
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	adc x23, x23, x17
	usra v21.2d, v20.2d, #29
	add x16, x2, x7
	and v20.16b, v20.16b, v31.16b
	add x17, x11, x19
	usra v20.2d, v19.2d, #29
	mul x24, x16, x17
	and v19.16b, v19.16b, v31.16b
	umulh x17, x16, x17
	usra v19.2d, v18.2d, #29
	adds x22, x22, x24
	and v18.16b, v18.16b, v31.16b
	adc x23, x23, x17
	usra v18.2d, v8.2d, #29
	add x16, x3, x6
	and v8.16b, v8.16b, v31.16b
	add x17, x12, x15
	mul x24, x16, x17
	usra v8.2d, v7.2d, #29
	umulh x17, x16, x17
	and v7.16b, v7.16b, v31.16b
	adds x22, x22, x24
	usra v7.2d, v6.2d, #29
	adc x23, x23, x17
	and v6.16b, v6.16b, v31.16b
	add x16, x4, x5
	usra v6.2d, v5.2d, #29
	add x17, x13, x14
	and v5.16b, v5.16b, v31.16b
	mul x24, x16, x17
	usra v5.2d, v4.2d, #29
	umulh x17, x16, x17
	and v4.16b, v4.16b, v31.16b
	adds x22, x22, x24
	adc x23, x23, x17
	usra v4.2d, v3.2d, #29
	ldp x16, x17, [x0, #256]
	and v3.16b, v3.16b, v31.16b
	subs x22, x22, x16
	usra v3.2d, v2.2d, #29
	sbc x23, x23, x17
	and v2.16b, v2.16b, v31.16b
	adds x22, x22, x25
	usra v2.2d, v1.2d, #29
	adc x23, x23, x26
	and v1.16b, v1.16b, v31.16b
	and x16, x22, #0x3ffffffffffffff
	usra v1.2d, v0.2d, #29
	extr x25, x23, x22, #58
	and v0.16b, v0.16b, v31.16b
	str x16, [x0, #488]
	lsr x26, x23, #58
	add v0.2d, v0.2d, v27.2d
	ldp x22, x23, [x0, #64]
	shl v1.2d, v1.2d, #29
	extr x23, x23, x22, #63
	add v0.2d, v0.2d, v1.2d
	lsl x22, x22, #1
	shl v3.2d, v3.2d, #29
	add x16, x1, x9
	add v2.2d, v2.2d, v3.2d
	add x17, x10, x21
	shl v5.2d, v5.2d, #29
	mul x24, x16, x17
	add v4.2d, v4.2d, v5.2d
	umulh x17, x16, x17
	shl v7.2d, v7.2d, #29
	adds x22, x22, x24
	adc x23, x23, x17
	add v6.2d, v6.2d, v7.2d
	add x16, x2, x8
	shl v18.2d, v18.2d, #29
	add x17, x11, x20
	add v8.2d, v8.2d, v18.2d
	mul x24, x16, x17
	shl v20.2d, v20.2d, #29
	umulh x17, x16, x17
	add v19.2d, v19.2d, v20.2d
	adds x22, x22, x24
	shl v22.2d, v22.2d, #29
	adc x23, x23, x17
	add v21.2d, v21.2d, v22.2d
	add x16, x3, x7
	shl v24.2d, v24.2d, #29
	add x17, x12, x19
	mul x24, x16, x17
	add v23.2d, v23.2d, v24.2d
	umulh x17, x16, x17
	shl v26.2d, v26.2d, #29
	adds x22, x22, x24
	add v25.2d, v25.2d, v26.2d
	adc x23, x23, x17
	zip1 v27.2d, v0.2d, v2.2d
	add x16, x4, x6
	zip2 v28.2d, v0.2d, v2.2d
	add x17, x13, x15
	str q27, [x0, #576]
	mul x24, x16, x17
	str q28, [x0, #720]
	umulh x17, x16, x17
	zip1 v27.2d, v4.2d, v6.2d
	adds x22, x22, x24
	adc x23, x23, x17
	zip2 v28.2d, v4.2d, v6.2d
	ldp x16, x17, [x0, #272]
	str q27, [x0, #592]
	subs x22, x22, x16
	str q28, [x0, #736]
	sbc x23, x23, x17
	zip1 v27.2d, v8.2d, v19.2d
	adds x22, x22, x25
	zip2 v28.2d, v8.2d, v19.2d
	adc x23, x23, x26
	str q27, [x0, #608]
	and x16, x22, #0x3ffffffffffffff
	str q28, [x0, #752]
	extr x25, x23, x22, #58
	zip1 v27.2d, v21.2d, v23.2d
	str x16, [x0, #496]
	lsr x26, x23, #58
	zip2 v28.2d, v21.2d, v23.2d
	ldp x16, x17, [x0, #432]
	str q27, [x0, #624]
	extr x26, x26, x25, #57
	str q28, [x0, #768]
	lsl x25, x25, #1
	zip1 v27.2d, v25.2d, v25.2d
	and x25, x25, #0x3ffffffffffffff
	zip2 v28.2d, v25.2d, v25.2d
	add x16, x16, x25
	str q27, [x0, #640]
	add x17, x17, x26
	str q28, [x0, #784]
	stp x16, x17, [x0, #432]
	ldr q9, [x0, #720]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #288]
	ldr q12, [x0, #1728]
	add v10.2d, v10.2d, v12.2d
	ldr q12, [x0, #576]
	sub v10.2d, v10.2d, v12.2d
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #304]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #592]
	sub v10.2d, v10.2d, v12.2d
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #320]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #608]
	sub v10.2d, v10.2d, v12.2d
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #336]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #624]
	sub v10.2d, v10.2d, v12.2d
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #352]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #640]
	sub v10.2d, v10.2d, v12.2d
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #720]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #288]
	ldr q12, [x0, #576]
	add v10.2d, v10.2d, v12.2d
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #304]
	ldr q12, [x0, #592]
	add v10.2d, v10.2d, v12.2d
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #320]
	ldr q12, [x0, #608]
	add v10.2d, v10.2d, v12.2d
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #336]
	ldr q12, [x0, #624]
	add v10.2d, v10.2d, v12.2d
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #352]
	ldr q12, [x0, #640]
	add v10.2d, v10.2d, v12.2d
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x30, #0
	bl {vg_p521_mul58_neon_scalar}
	add x30, x27, #0
	ldr q8, [x0, #1744]
	ldr q9, [x0, #1760]
	ldr q10, [x0, #1776]
	ldr q11, [x0, #1792]
	ldr q12, [x0, #1808]
	ldr q13, [x0, #1824]
	ldr q14, [x0, #1840]
	ldr q15, [x0, #1856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
